#!/usr/bin/env python3
"""Full gate on commit-matched Linux checkouts, run as parallel shards over ssh

Usage: GATE_SHARD_<NAME>=host:/abs/checkout ... ci/full_gate_shards.py --out DIR
       ci/full_gate_shards.py --resume DIR | --validate DIR [--expect-commit SHA] | --selftest
Runs the prover and node gates as shards (base, fold, bridge, node) on remote checkouts that
must be at the local HEAD commit, then collects and cross-checks their logs and receipts.
Each shard job runs detached on its host, so a dropped connection does not stop it and
--resume picks it up again. --validate re-checks a finished output directory.
"""
import argparse
import concurrent.futures
from collections import defaultdict, deque
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shlex
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent.parent
SHARDS = ("base", "fold", "bridge", "node")
SSH_KEEPALIVE = ("-o", "ServerAliveInterval=30", "-o", "ServerAliveCountMax=20")
SSH_POLL = (*SSH_KEEPALIVE, "-o", "ConnectTimeout=15", "-o", "BatchMode=yes")


def ssh_bash(host, *args):
    return ["ssh", *SSH_POLL, host, shlex.join(["bash", "-s", "--", *args])]


REMOTE = r"""set -euo pipefail
cd "$1"
[ "$(git rev-parse HEAD)" = "$2" ] || { echo "wrong commit" >&2; exit 2; }
[ -z "$(git status --porcelain --untracked-files=no)" ] || { echo "dirty tracked checkout" >&2; exit 2; }
export PATH="$HOME/.cargo/bin:$PATH" CI=1
if [ -f release-evidence/worker.env ]; then
  source release-evidence/worker.env
fi
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-8}" RAYON_NUM_THREADS="${RAYON_NUM_THREADS:-32}"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-32}" RUST_TEST_THREADS="${RUST_TEST_THREADS:-1}"
export RUSTFLAGS="${RUSTFLAGS:--C target-cpu=native}"
if [ "${6:-}" = preflight ]; then
  GATE_TIER=full GATE_SHARD=base GATE_EXPECT_SHA="$2" bash ci/prover-gate.sh --preflight
elif [ "$3" = node ]; then
  command -v g++-13 >/dev/null || { echo "node shard requires g++-13" >&2; exit 2; }
  CC=gcc-13 CXX=g++-13 NODE_GATE_TIER=full NODE_CTEST_TIER=full NODE_RECEIPT_EVIDENCE_DIR="$5" bash ci/node-gate.sh
else
  GATE_RUN_CACHE_DIR="${7:-}" GATE_RUN_ID="${8:-}" GATE_LOG_DIR="$5/prover-logs" GATE_TIER=full GATE_SHARD="$3" GATE_EXPECT_SHA="$2" GATE_HEAVY="$4" bash ci/prover-gate.sh
fi
"""
NODE_EVIDENCE = r'''set -euo pipefail
cd "$1"
[ "$(git rev-parse HEAD)" = "$2" ]
export PATH="$HOME/.cargo/bin:$PATH" CI=1
if [ -f release-evidence/worker.env ]; then
  source release-evidence/worker.env
fi
export CC=gcc-13 CXX=g++-13 NODE_EVIDENCE_OUT="$4"
python3 ci/node_evidence.py --check --receipt-from "$3/receipt-run.json"
'''
JOB = r'''#!/usr/bin/env bash
printf '%s\n' "$$" > "$6/pid"
date +%s > "$6/started"
set +e
bash -s -- "$1" "$2" "$3" "$4" "$5" "" "${7:-}" "${8:-}" <<'GATE_SCRIPT'
''' + REMOTE + r'''GATE_SCRIPT
rc=$?
printf 'remote_job: exit %s\n' "$rc" >> "$6/log"
date +%s > "$6/finished"
printf '%s\n' "$rc" > "$6/exit.tmp"
mv "$6/exit.tmp" "$6/exit"
exit "$rc"
'''
LAUNCH = r'''set -euo pipefail
dir=$1
mkdir -p "$dir"
if mkdir "$dir/claimed" 2>/dev/null; then
  cat > "$dir/job.sh" <<'DETACHED_JOB'
''' + JOB + r'''DETACHED_JOB
  nohup setsid bash "$dir/job.sh" "$2" "$3" "$4" "$5" "$dir/receipt" "$dir" "${6:-}" "${7:-}" \
    > "$dir/log" 2>&1 < /dev/null &
fi
'''
STATUS = r'''dir=$1
if [ -f "$dir/exit" ]; then
  printf 'EXIT %s %s %s\n' "$(cat "$dir/exit")" "$(cat "$dir/started")" "$(cat "$dir/finished")"
elif [ -f "$dir/pid" ]; then
  if kill -0 "$(cat "$dir/pid")" 2>/dev/null; then echo RUNNING; else echo DIED; fi
elif [ -d "$dir/claimed" ]; then echo STARTING;
else echo MISSING; fi
'''

CACHE = r'''set -euo pipefail
dir=$1
owner="$2 $3"
if [ "$4" = new ]; then
  umask 077
  mkdir "$dir"
  printf '%s\n' "$owner" > "$dir/owner"
elif [ ! -e "$dir" ] && [ "$4" = resume ]; then
  umask 077
  mkdir "$dir"
  printf '%s\n' "$owner" > "$dir/owner"
fi
[ ! -L "$dir" ] && [ -f "$dir/owner" ]
[ "$(cat "$dir/owner")" = "$owner" ] || { echo "cache belongs to another run or source" >&2; exit 2; }
if [ "$4" = cleanup ]; then rm -rf -- "$dir/fold-cache"; fi
'''


def proof_cache_layout(targets, run_id):
    if not re.fullmatch(r"[0-9a-f]{32}", run_id):
        raise ValueError("invalid proof-cache run identity")
    return {location(target)[0]: f"/tmp/specie-full-gate-{run_id}-proof-cache"
            for shard, target in targets.items() if shard not in ("base", "node")}


def prepare_caches(caches, run_id, commit, mode):
    for host, path in sorted(caches.items()):
        p = subprocess.run(ssh_bash(host, path, run_id, commit, mode),
                           input=CACHE.encode(), capture_output=True)
        if p.returncode:
            raise ValueError(f"{host}: proof-cache {mode} failed: {p.stderr.decode(errors='replace')[-1000:]}")


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def location(value):
    match = re.fullmatch(r"([A-Za-z0-9_.@-]+):(/[-A-Za-z0-9_./]+)", value)
    if not match or ".." in Path(match[2]).parts:
        raise ValueError(f"expected host:/absolute/checkout without spaces: {value!r}")
    return match.groups()


def proof_partition(shard):
    if shard in ("fold", "bridge"):
        return shard, 1, 1
    match = re.fullmatch(r"(fold|bridge)-([1-9][0-9]*)-of-([1-9][0-9]*)", shard)
    if not match:
        raise ValueError(f"invalid proof partition: {shard}")
    family, part, count = match[1], int(match[2]), int(match[3])
    if not 1 <= part <= count <= 31:
        raise ValueError(f"invalid proof partition: {shard}")
    return family, part, count


def shard_names(counts):
    if set(counts) != {"fold", "bridge"} or any(type(n) is not int or not 1 <= n <= 31 for n in counts.values()):
        raise ValueError("partition counts must name fold and bridge, each between 1 and 31")
    names = ["base"]
    for family in ("fold", "bridge"):
        count = counts[family]
        names.extend([family] if count == 1 else [f"{family}-{i}-of-{count}" for i in range(1, count + 1)])
    return (*names, "node")


def expand_targets(values):
    targets, counts = {}, {}
    for family in SHARDS:
        locations = [v.strip() for v in values[family].split(",")]
        if family not in ("fold", "bridge") and len(locations) != 1:
            raise ValueError(f"{family} requires one checkout")
        for value in locations:
            location(value)
        if family in ("fold", "bridge"):
            counts[family] = len(locations)
        names = [family] if len(locations) == 1 else [f"{family}-{i}-of-{len(locations)}" for i in range(1, len(locations) + 1)]
        targets.update(zip(names, locations))
    shard_names(counts)
    return targets, counts


def partition_plan(shard, data, status="PASS"):
    family, part, count = proof_partition(shard)
    planned = re.findall(rf"^proof_plan: {family} ([0-9]+) (.+)$", data, re.M)
    tasks = re.findall(rf"^proof_task: {re.escape(shard)} ([0-9]+) (.+)$", data, re.M)
    done = re.findall(rf"^proof_partition: {status} {re.escape(shard)} total=([0-9]+) selected=([0-9]+)$", data, re.M)
    plan, selected = dict(planned), dict(tasks)
    if (len(done) != 1 or len(planned) != len(plan) or len(tasks) != len(selected)
            or not plan or set(plan) != {str(i) for i in range(len(plan))}):
        raise ValueError(f"{shard}: missing, duplicate or noncontiguous proof plan")
    expected = {i: label for i, label in plan.items() if int(i) % count + 1 == part}
    if not expected or selected != expected or tuple(map(int, done[0])) != (len(plan), len(selected)):
        raise ValueError(f"{shard}: proof assignments differ from the complete partition plan")
    return plan


def source_proof_plans(counts, heavy):
    plans = {}
    with tempfile.TemporaryDirectory(prefix="specie-proof-plan-") as td:
        for family in ("fold", "bridge"):
            env = dict(os.environ, GATE_TIER="full", GATE_SHARD=family,
                       GATE_HEAVY="1" if heavy else "0", GATE_LOG_DIR=td)
            p = subprocess.run(["bash", str(ROOT / "ci/prover-gate.sh"), "--proof-plan"],
                               cwd=ROOT, env=env, capture_output=True, text=True)
            if p.returncode:
                raise ValueError(f"cannot read {family} proof plan: {p.stderr[-1000:]}")
            plans[family] = partition_plan(family, p.stdout, "PLAN")
            if counts[family] > len(plans[family]):
                raise ValueError(f"{family} has {len(plans[family])} proof commands, fewer than {counts[family]} checkouts")
    return plans


def markers(shard, commit, heavy):
    if shard == "node":
        return ("node-gate: OK (all tiers ran + passed)", "remote_job: exit 0")
    required = [f"prover_shard: PASS {shard} {commit}", "remote_job: exit 0"]
    if shard == "base":
        required += ["fold_vk_pin: PASS 2/2 production circuits and metadata",
                     "JOINT GATE GREEN — C++/Rust/AIR differentials"]
    if shard == "fold" and heavy:
        required.append("fold_heavy: PASS 2/2 serial acceptance binaries")
    elif shard.startswith("fold-") and heavy:
        _, part, count = proof_partition(shard)
        required.append(f"fold_heavy: PASS assigned partition {part}/{count}")
    return tuple(required)


def verdict(exit_code, missing, copy_error, remote_state):
    if exit_code is None and remote_state not in ("DIED", "MISSING"):
        return "PENDING"
    return "PASS" if exit_code == 0 and not missing and not copy_error else "FAIL"


def remote_status(host, remote_dir):
    p = subprocess.run(ssh_bash(host, remote_dir),
                       input=STATUS.encode(), capture_output=True)
    return p.stdout.decode(errors="replace").strip() if p.returncode == 0 else None


def copy_remote(host, source, destination):
    for attempt in range(3):
        p = subprocess.run(["scp", *SSH_POLL, "-r", f"{host}:{source}", str(destination)],
                           capture_output=True, text=True)
        if p.returncode == 0:
            return None
        if attempt < 2:
            time.sleep(10)
    return p.stderr[-1000:] or f"could not copy {source}"


def preflight(target, commit, out):
    host, checkout = location(target)
    started = time.monotonic()
    log = out / "preflight.log"
    with log.open("wb") as f:
        p = subprocess.run(ssh_bash(host, checkout, commit, "base", "0", "", "preflight"),
                           input=REMOTE.encode(), stdout=f, stderr=subprocess.STDOUT)
    passed = p.returncode == 0 and f"prover_preflight: PASS {commit}" in log.read_text(errors="replace")
    return {"status": "PASS" if passed else "FAIL", "exit": p.returncode,
            "commit": commit, "seconds": round(time.monotonic() - started, 1),
            "log": log.name, "log_sha256": sha256(log)}


def run(shard, target, commit, heavy, node_evidence, out, remote_dir, cache_dir="", run_id=""):
    host, checkout = location(target)
    receipt = f"{remote_dir}/receipt"
    log = out / f"{shard}.log"
    started = time.time()
    subprocess.run(ssh_bash(host, remote_dir, checkout, commit, shard,
                           "1" if heavy else "0", cache_dir, run_id),
                   input=LAUNCH.encode(), capture_output=True)
    status = None
    while True:
        status = remote_status(host, remote_dir)
        if status and status.startswith("EXIT "):
            break
        if status in ("DIED", "MISSING") or (status == "STARTING" and time.time() - started > 180):
            break
        if status is None and time.time() - started > 1800:
            break
        time.sleep(60)
    copy_error = copy_remote(host, f"{remote_dir}/log", log)
    if copy_error and not log.exists():
        log.write_text(copy_error + "\n")
    data = log.read_text(errors="replace")
    if shard != "node" and not copy_error and f"prover gate logs: {receipt}/prover-logs" in data:
        tests = out / f"{shard}-tests"
        tests.mkdir(exist_ok=True)
        copy_error = copy_remote(host, f"{receipt}/prover-logs/.", tests)
    missing = [x for x in markers(shard, commit, heavy) if x not in data]
    match = re.fullmatch(r"EXIT ([0-9]+) ([0-9]+) ([0-9]+)", status or "")
    exit_code = int(match[1]) if match else None
    seconds = int(match[3]) - int(match[2]) if match else round(time.time() - started, 1)
    result = {"shard": shard, "host": host, "checkout": checkout, "commit": commit,
              "exit": exit_code, "seconds": seconds,
              "log": log.name, "log_sha256": sha256(log), "missing_markers": missing,
              "status": verdict(exit_code, missing, copy_error, status)}
    if copy_error:
        result["log_error"] = copy_error
    if exit_code is None:
        result["remote_status"] = status
    if shard == "node" and result["status"] == "PASS":
        local_receipt = Path(os.environ.get("NODE_RECEIPT_EVIDENCE_DIR", out / "receipt-capture"))
        local_receipt.mkdir(parents=True, exist_ok=True)
        copied_error = copy_remote(host, f"{receipt}/.", local_receipt)
        receipt_file = local_receipt / "receipt-run.json"
        if copied_error or not receipt_file.is_file():
            result["status"] = "FAIL"
            result["receipt_error"] = copied_error or "receipt-run.json missing"
        else:
            result["receipt_sha256"] = sha256(receipt_file)
        if result["status"] == "PASS" and node_evidence:
            remote_evidence = f"{receipt}/node-evidence.json"
            evidence_log = out / "node-evidence.log"
            with evidence_log.open("wb") as f:
                p = subprocess.run(ssh_bash(host, checkout, commit, receipt, remote_evidence),
                                   input=NODE_EVIDENCE.encode(), stdout=f,
                                   stderr=subprocess.STDOUT)
            local_evidence = out / "node-evidence.json"
            copied_error = copy_remote(host, remote_evidence, local_evidence) if p.returncode == 0 else None
            if p.returncode or copied_error or not local_evidence.is_file():
                result["status"] = "FAIL"
                result["node_evidence_error"] = (copied_error if p.returncode == 0 else
                                                 f"node evidence exited {p.returncode}")
            else:
                evidence = json.loads(local_evidence.read_text())
                provenance = evidence.get("receipt_provenance", {})
                if provenance.get("mode") != "full_gate_capture" or provenance.get("manifest_sha256") != sha256(receipt_file):
                    result["status"] = "FAIL"
                    result["node_evidence_error"] = "node evidence does not bind the copied receipt"
                else:
                    provenance["manifest_file"] = os.path.relpath(receipt_file, ROOT)
                    local_evidence.write_text(json.dumps(evidence, indent=2) + "\n")
                result["node_evidence_sha256"] = sha256(local_evidence)
            result["node_evidence_log_sha256"] = sha256(evidence_log)
    return result


def verify(out, expected_commit=None):
    record = json.loads((out / "full-gate-shards.json").read_text())
    commit = record.get("commit")
    errors = []
    if not re.fullmatch(r"[0-9a-f]{40}", str(commit)) or (expected_commit and commit != expected_commit):
        errors.append("wrong or malformed source commit")
    pre = record.get("preflight")
    if pre is not None:
        log = out / "preflight.log"
        if (pre.get("status") != "PASS" or pre.get("exit") != 0 or pre.get("commit") != commit
                or pre.get("log") != log.name or not log.is_file()
                or pre.get("log_sha256") != sha256(log)
                or f"prover_preflight: PASS {commit}" not in log.read_text(errors="replace")):
            errors.append("preflight failed, changed or bound to another commit")
    counts = record.get("partition_counts")
    expected_shards = shard_names(counts) if counts is not None else SHARDS
    rows = record.get("shards", {})
    if set(rows) != set(expected_shards):
        errors.append("shard set differs from the complete base/fold/bridge/node layout")
    caches = record.get("proof_caches", {})
    run_id = record.get("run_id", "")
    if caches or run_id:
        targets = {s: f"{r.get('host')}:{r.get('checkout')}" for s, r in rows.items()}
        try:
            if caches != proof_cache_layout(targets, run_id):
                errors.append("proof-cache layout differs from the run identity and proof hosts")
        except ValueError as error:
            errors.append(str(error))
    plans = {}
    for shard in expected_shards:
        row = rows.get(shard, {})
        if row.get("status") != "PASS" or row.get("exit") != 0 or row.get("commit") != commit:
            errors.append(f"{shard}: failed or bound to another commit")
        log = out / f"{shard}.log"
        if row.get("log") != log.name or not log.is_file() or row.get("log_sha256") != sha256(log):
            errors.append(f"{shard}: log missing or changed")
        elif any(m not in log.read_text(errors="replace") for m in markers(shard, commit, record.get("heavy"))):
            errors.append(f"{shard}: required result absent from log")
        if not caches and log.is_file() and re.search(r"^proof_cache: ", log.read_text(errors="replace"), re.M):
            errors.append(f"{shard}: cache identity present in log but absent from record")
        if caches and shard not in ("base", "node") and log.is_file():
            cache = caches.get(row.get("host"))
            marker = f"proof_cache: {run_id} {commit} {cache}"
            if log.read_text(errors="replace").splitlines().count(marker) != 1:
                errors.append(f"{shard}: missing or inconsistent shared-cache identity")
        if counts is not None and shard not in ("base", "node") and log.is_file():
            try:
                plan = partition_plan(shard, log.read_text(errors="replace"))
                family = proof_partition(shard)[0]
                if family in plans and plans[family] != plan:
                    errors.append(f"{shard}: proof plan differs from another partition")
                if record.get("proof_plans", {}).get(family) != plan:
                    errors.append(f"{shard}: proof plan differs from the source plan")
                plans[family] = plan
            except ValueError as e:
                errors.append(str(e))
    node = rows.get("node", {})
    receipt = Path(os.environ.get("NODE_RECEIPT_EVIDENCE_DIR", out / "receipt-capture")) / "receipt-run.json"
    if not receipt.is_file() or node.get("receipt_sha256") != sha256(receipt):
        errors.append("node receipt missing or changed")
    if record.get("node_evidence"):
        evidence = out / "node-evidence.json"
        log = out / "node-evidence.log"
        if not evidence.is_file() or node.get("node_evidence_sha256") != sha256(evidence):
            errors.append("node evidence missing or changed")
        if not log.is_file() or node.get("node_evidence_log_sha256") != sha256(log):
            errors.append("node evidence log missing or changed")
    return errors


def selftest():
    assert verdict(None, ["completion marker"], "SSH disconnected", None) == "PENDING"
    assert verdict(None, ["completion marker"], None, "DIED") == "FAIL"
    assert verdict(0, [], None, "EXIT 0 1 2") == "PASS"
    commit = "a" * 40
    with tempfile.TemporaryDirectory(prefix="specie-gate-shards-") as td:
        out = Path(td)
        rows = {}
        for shard in SHARDS:
            log = out / f"{shard}.log"
            log.write_text("\n".join(markers(shard, commit, True)) + "\n")
            rows[shard] = {"status": "PASS", "exit": 0, "commit": commit,
                           "log": log.name, "log_sha256": sha256(log)}
        receipt_dir = out / "receipt-capture"
        receipt_dir.mkdir()
        receipt = receipt_dir / "receipt-run.json"
        receipt.write_text("{}\n")
        rows["node"]["receipt_sha256"] = sha256(receipt)
        record = {"commit": commit, "heavy": True, "node_evidence": False, "shards": rows}
        (out / "full-gate-shards.json").write_text(json.dumps(record))
        assert not verify(out, commit)
        pre_log = out / "preflight.log"
        pre_log.write_text(f"prover_preflight: PASS {commit}\n")
        record["preflight"] = {"status": "PASS", "exit": 0, "commit": commit,
                               "log": pre_log.name, "log_sha256": sha256(pre_log)}
        (out / "full-gate-shards.json").write_text(json.dumps(record))
        assert not verify(out, commit)
        pre_log.write_text("lost preflight result\n")
        assert verify(out, commit)
        pre_log.write_text(f"prover_preflight: PASS {commit}\n")
        assert verify(out, "b" * 40)
        bridge_log = out / "bridge.log"
        bridge_log.write_text("lost result\n")
        assert verify(out, commit)
        bridge_log.write_text("\n".join(markers("bridge", commit, True)) + "\n")
        evidence = out / "node-evidence.json"
        evidence.write_text("{}\n")
        evidence_log = out / "node-evidence.log"
        evidence_log.write_text("completed\n")
        record["node_evidence"] = True
        rows["node"]["node_evidence_sha256"] = sha256(evidence)
        rows["node"]["node_evidence_log_sha256"] = sha256(evidence_log)
        (out / "full-gate-shards.json").write_text(json.dumps(record))
        assert not verify(out, commit)
        evidence.write_text("changed\n")
        assert verify(out, commit)
        evidence.write_text("{}\n")
        rows.pop("fold")
        (out / "full-gate-shards.json").write_text(json.dumps(record))
        assert verify(out, commit)
    print("full gate shard controls: commit, missing lane, changed logs/preflight, and changed node evidence rejected")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path)
    mode.add_argument("--resume", type=Path)
    mode.add_argument("--validate", type=Path)
    mode.add_argument("--selftest", action="store_true")
    parser.add_argument("--expect-commit")
    args = parser.parse_args()
    if args.selftest:
        selftest()
        return 0
    if args.validate:
        try:
            errors = verify(args.validate, args.expect_commit)
        except (OSError, ValueError) as e:
            errors = [str(e)]
        for error in errors:
            print("  !! " + error)
        print("full gate shards: " + ("PASS" if not errors else "FAILED"))
        return 1 if errors else 0
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    if subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"], cwd=ROOT).strip():
        parser.error("tracked local checkout is dirty; commit before running shards")
    if args.resume:
        out = args.resume
        try:
            manifest = json.loads((out / "shard-run.json").read_text())
        except (OSError, ValueError) as e:
            parser.error(f"cannot resume {out}: {e}")
        if manifest["commit"] != commit:
            parser.error("resume requires the checkout at the original commit")
        targets = manifest["targets"]
        remote_dirs = manifest["remote_dirs"]
        heavy = manifest["heavy"]
        node_evidence = manifest["node_evidence"]
        preflight_record = manifest.get("preflight")
        counts = manifest.get("partition_counts")
        proof_plans = manifest.get("proof_plans")
        caches = manifest.get("proof_caches", {})
        run_id = manifest.get("run_id", "")
        if caches or run_id:
            try:
                expected_caches = proof_cache_layout(targets, run_id)
            except ValueError as error:
                parser.error(str(error))
            if caches != expected_caches:
                parser.error("resume proof-cache layout differs from its run identity")
    else:
        out = args.out
        values = {}
        for shard in SHARDS:
            key = f"GATE_SHARD_{shard.upper()}"
            if not os.environ.get(key):
                parser.error(f"set {key}=host:/absolute/checkout (fold/bridge accept comma-separated lists)")
            values[shard] = os.environ[key]
        try:
            targets, counts = expand_targets(values)
        except ValueError as e:
            parser.error(str(e))
        heavy = os.environ.get("GATE_HEAVY", "0") == "1"
        node_evidence = os.environ.get("GATE_SHARD_NODE_EVIDENCE") == "1"
        try:
            proof_plans = source_proof_plans(counts, heavy)
        except ValueError as e:
            parser.error(str(e))
        run_id = secrets.token_hex(16)
        remote_dirs = {s: f"/tmp/specie-full-gate-{run_id}-{s}" for s in targets}
        caches = proof_cache_layout(targets, run_id)
        try:
            out.mkdir(parents=True, exist_ok=False)
        except FileExistsError:
            parser.error(f"output directory exists: {out}")
        print("full gate: running base preflight before starting proof shards", flush=True)
        preflight_record = preflight(targets["base"], commit, out)
        if preflight_record["status"] != "PASS":
            print(f"full gate: preflight FAILED; no shards started; see {out / 'preflight.log'}", flush=True)
            return 1
        (out / "shard-run.json").write_text(json.dumps({"commit": commit, "targets": targets,
            "remote_dirs": remote_dirs, "heavy": heavy,
            "node_evidence": node_evidence, "preflight": preflight_record,
            "partition_counts": counts, "proof_plans": proof_plans,
            "run_id": run_id, "proof_caches": caches}, indent=2) + "\n")
    try:
        prepare_caches(caches, run_id, commit, "resume" if args.resume else "new")
    except ValueError as error:
        print(f"full gate: {error}; no shards started", flush=True)
        return 1
    print(f"full gate shards: {commit} (heavy={int(heavy)}, {'resume' if args.resume else 'new'})", flush=True)
    expected_shards = shard_names(counts) if counts is not None else SHARDS
    if set(targets) != set(expected_shards):
        parser.error("manifest is missing a required partition")
    queues = defaultdict(deque)
    for shard in expected_shards:
        queues[location(targets[shard])[0]].append(shard)
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(queues)) as pool:
        jobs, results = {}, {}

        def start_next(host):
            if queues[host]:
                shard = queues[host].popleft()
                job = pool.submit(run, shard, targets[shard], commit, heavy, node_evidence,
                                  out, remote_dirs[shard],
                                  caches.get(host, "") if shard not in ("base", "node") else "", run_id)
                jobs[job] = (shard, host)

        for host in queues:
            start_next(host)
        while jobs:
            job = next(concurrent.futures.as_completed(jobs))
            shard, host = jobs.pop(job)
            try:
                results[shard] = job.result()
            except Exception as e:
                results[shard] = {"shard": shard, "status": "FAIL", "error": str(e)}
            r = results[shard]
            print(f"  {shard}: {r['status']} ({r.get('seconds', '?')}s, exit {r.get('exit', '?')})", flush=True)
            if r["status"] == "PENDING":
                for waiting in queues[host]:
                    results[waiting] = {"shard": waiting, "status": "PENDING",
                                        "reason": f"waiting for {shard} on {host}"}
                queues[host].clear()
            else:
                start_next(host)
    record = {"commit": commit, "heavy": heavy, "node_evidence": node_evidence,
              "shards": results, "preflight": preflight_record,
              "partition_counts": counts, "proof_plans": proof_plans,
              "run_id": run_id, "proof_caches": caches}
    (out / "full-gate-shards.json").write_text(json.dumps(record, indent=2) + "\n")
    if any(results[s]["status"] != "PASS" for s in expected_shards):
        if any(results[s]["status"] == "PENDING" for s in expected_shards):
            print(f"monorepo gate: PENDING — resume with --resume {out}", flush=True)
        else:
            print("monorepo gate: FAILED — see individual shard logs", flush=True)
        return 1
    errors = verify(out, commit)
    if errors:
        for error in errors:
            print("  !! " + error)
        print("monorepo gate: FAILED — incomplete or inconsistent partition evidence")
        return 1
    try:
        prepare_caches(caches, run_id, commit, "cleanup")
    except ValueError as error:
        print(f"full gate: completed, but cache cleanup failed: {error}", file=sys.stderr)
    print("fold_vk_pin: PASS 2/2 production circuits and metadata")
    if heavy:
        print("fold_heavy: PASS 2/2 serial acceptance binaries")
    print(f"monorepo gate: GREEN (full prover base/fold/bridge and full node passed at {commit})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
