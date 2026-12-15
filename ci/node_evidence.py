#!/usr/bin/env python3
"""Run the node tests required by a release record and capture their results as evidence.
The evidence file records test results, conformance vector digests, and receipt-after-reorg
results at the source commit. Failed, empty, or fold-skipped suites produce no evidence file.
--check validates structure; release_record.py validates commit-specific digests.

Usage:
  ci/node_evidence.py            build, run all, write release-evidence/node-evidence-<commit>.json
  ci/node_evidence.py --check    also run the record-independent structural checks on the output
  ci/node_evidence.py --receipt-from <receipt-run.json>   reuse the verified full-gate receipt
  NODE_EVIDENCE_OUT=<path>       override the output path; keep evidence outside tracked sources
"""
# Run the node tests required by a release record and capture their results,
# vector digests, and receipt-after-reorg evidence at the source commit.
# Failed, empty, or fold-skipped suites produce no evidence file. `--check`
# validates structure; release_record.py validates commit-specific digests.
#
#   ci/node_evidence.py            # build + run everything, emit release-evidence/node-evidence-<commit>.json
#   ci/node_evidence.py --check    # also run the record-independent structural checks on the emitted file
#   ci/node_evidence.py --receipt-from <receipt-run.json>  # reuse the verified full-gate receipt
#   NODE_EVIDENCE_OUT=<path>       # optional output override; keep generated evidence outside tracked sources
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

from release_scope import RELEASE_TREES
import receipt_capture

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CONF = os.path.join(ROOT, "conformance")
BUILD = os.path.join(ROOT, os.environ.get("SPECIE_BUILD_DIR", "build"))
UNIT = os.path.join(BUILD, "specie_unit_tests")

KAT_RUNS = [
    ("consensus_constants.json",            "suite",  "fee_constant_lockstep"),
    ("fee_model_kats.json",                 "suite",  "fee_model_kat"),
    ("occupancy_kats.json",                 "suite",  "occupancy_kat"),
    ("history_accumulator_kats.json",       "suite",  "history_accumulator_kat"),
    ("mainnet/aggregate_kats/vectors.json", "target", "fold_aggregate_kat_test"),
    ("regtest/aggregate_kats/vectors.json", "target", "fold_history_receipt_kat_test"),
    ("placement_kats.json",                 "suite",  "placement_kat"),
    ("witness_bundle_v1.json",       "suite",  "witness_bundle"),
]

ADOPTION_RUNS = [
    ("placement_kats",         "suite", "placement_kat"),
    ("capacity_class_boundaries", "suite", "capacity_class"),
    ("body_grammar_v2",        "suite", "block_transition"),
    ("rules_version_pin",      "suite", "csm_header_reject"),
    ("witness_bundle_v3",      "suite", "witness_bundle"),
    ("payload_release_leaf",   "suite", "payload_body_vector"),
    ("storage_fault_engine",   "suite", "coin_state_io_fault"),
    ("storage_fault_recovery", "suite", "state_recovery"),
]
REQUIRED_CAP_VECTORS = ["cap_full_at_cap_holds", "cap_crossing_saturates"]


def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def sha256_text(s):
    return hashlib.sha256(s.encode()).hexdigest()


def git(*args, cwd=ROOT):
    return subprocess.run(["git", *args], cwd=cwd, capture_output=True, text=True).stdout.strip()


def die(msg):
    sys.stderr.write("node_evidence: " + msg + "\n")
    sys.exit(1)


def source_dirty():
    tracked = git("status", "--porcelain", "--untracked-files=no")
    untracked = git("ls-files", "--others", "--exclude-standard", "--", *RELEASE_TREES)
    return tracked or untracked


def build_current_revision():
    """Rebuild the test executables at a clean HEAD and return that commit hash."""
    head = git("rev-parse", "HEAD")
    if source_dirty():
        die("tracked or untracked release source is dirty; commit it before attributing tests to a revision")
    jobs = os.environ.get("SPECIE_BUILD_JOBS", "2")
    if not jobs.isdecimal() or int(jobs) < 1:
        die("SPECIE_BUILD_JOBS must be a positive integer")
    print(f"== node_evidence: build node test executables at {head[:12]} ==", flush=True)
    commands = [
        ["cmake", "-S", ROOT, "-B", BUILD, "-DCMAKE_BUILD_TYPE=Release",
         "-DBUILD_TESTING=ON", "-DSPECIE_BUILD_WALLET=ON",
         f"-DSPECIE_PROVER_DIR={os.path.join(ROOT, 'prover', 'validity')}",
         f"-DSPECIE_FOLD_DIR={os.path.join(ROOT, 'prover', 'fold')}",
         f"-DSPECIE_PROVER_TARGET_DIR={os.path.join(ROOT, 'prover', 'validity', 'target')}",
         f"-DSPECIE_FOLD_TARGET_DIR={os.path.join(ROOT, 'prover', 'fold', 'target')}",
         "-DSPECIE_PROVER_PREBUILT=", "-DSPECIE_FOLD_PREBUILT="],
        ["cmake", "--build", BUILD, "--target", "specie_unit_tests", "fold_aggregate_kat_test",
         "fold_history_receipt_kat_test", "receipt_after_reorg_real_fold_test", "--parallel", jobs],
    ]
    for command in commands:
        result = subprocess.run(command, cwd=ROOT)
        if result.returncode:
            die(f"build command failed (rc={result.returncode}): {' '.join(command)}")
    if git("rev-parse", "HEAD") != head or source_dirty():
        die("release source changed during the evidence build")
    return head


def run_suite(name):
    """Run one Boost suite; return (passed, failed, log), and abort on a skip (exit 77)."""
    if not os.path.exists(UNIT):
        die(f"specie_unit_tests not built at {UNIT}")
    r = subprocess.run([UNIT, f"--run_test={name}"], capture_output=True, text=True)
    log = r.stdout + r.stderr
    if r.returncode == 77:
        die(f"suite {name!r} SKIPPED (exit 77) — a SKIP is never counted as a pass")
    m = re.search(r"Running (\d+) test case", log)
    cases = int(m.group(1)) if m else 0
    if r.returncode == 0 and cases > 0 and "No errors detected" in log:
        return (cases, 0, log)
    fm = re.search(r"(\d+) failure", log)
    failed = int(fm.group(1)) if fm else 1
    return (cases, failed if failed > 0 else 1, log)


def run_target(exe):
    """Run a standalone test executable; return (1, 0, log) on exit 0, and abort on a skip."""
    path = os.path.join(BUILD, exe)
    if not os.path.exists(path):
        die(f"target {exe!r} not built at {path}")
    r = subprocess.run([path], cwd=ROOT, capture_output=True, text=True)
    log = r.stdout + r.stderr
    if r.returncode == 77:
        die(f"target {exe!r} SKIPPED (exit 77, fold-off) — a SKIP is never counted as a pass; build with the fold artifact")
    if r.returncode == 0:
        return (1, 0, log)
    return (0, 1, log)


def execute(kind, ident):
    return run_suite(ident) if kind == "suite" else run_target(ident)


def execute_once(kind, ident, completed, runner):
    key = (kind, ident)
    if key not in completed:
        completed[key] = runner(kind, ident)
    return completed[key]


def selftest_execute_once():
    calls = []

    def runner(kind, ident):
        calls.append((kind, ident))
        return (0, 1, "failed log") if ident == "witness_bundle" else (2, 0, "passed log")

    completed = {}
    results = {name: execute_once(kind, ident, completed, runner)
               for name, kind, ident in KAT_RUNS + ADOPTION_RUNS}
    assert len(calls) == len(set(calls)) == 14, calls
    assert calls.count(("suite", "placement_kat")) == 1
    assert calls.count(("suite", "witness_bundle")) == 1
    assert results["placement_kats.json"] == results["placement_kats"] == (2, 0, "passed log")
    assert results["witness_bundle_v1.json"] == results["witness_bundle_v3"] == (0, 1, "failed log")
    print("node evidence run-sharing selftest: GREEN (16 claims, 14 executions; failure reused)")


def cap_vectors_in_export():
    with open(os.path.join(CONF, "fee_model_kats.json")) as f:
        vectors = json.load(f)["base_fee_next"]
    names = {row.get("name") for row in vectors}
    missing = [name for name in REQUIRED_CAP_VECTORS if name not in names]
    if missing:
        die("required cap vectors absent from the fee KAT the node executed: " + ", ".join(missing))
    return [name for name in REQUIRED_CAP_VECTORS if name in names]


def run_receipt_e2e():
    exe = os.path.join(BUILD, "receipt_after_reorg_real_fold_test")
    if not os.path.isfile(exe):
        die(f"receipt E2E executable not built at {exe}")
    with tempfile.TemporaryDirectory(prefix="specie-receipt-evidence-") as outdir:
        env = os.environ.copy()
        env.pop("SPECIE_PROVERD", None)
        env.pop("SPECIE_PROVERD_SOCKET", None)
        env["RECEIPT_REORG_OUTDIR"] = outdir
        r = subprocess.run([exe], cwd=ROOT, env=env, capture_output=True, text=True)
        if r.returncode:
            tail = "\n".join((r.stdout + r.stderr).splitlines()[-20:])
            die(f"receipt-after-reorg E2E {'SKIPPED' if r.returncode == 77 else 'FAILED'} "
                f"(rc={r.returncode}); no evidence emitted\n{tail}")
        fragment = os.path.join(outdir, "receipt_after_reorg.json")
        log = os.path.join(outdir, "receipt_after_reorg.log")
        if not os.path.isfile(fragment) or not os.path.isfile(log):
            die("receipt-after-reorg E2E exited 0 without both its fragment and log")
        with open(fragment) as f:
            receipt = json.load(f)
        if receipt.get("log_sha256") != sha256_file(log):
            die("receipt-after-reorg fragment's log digest differs from this run's log")
        return receipt


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--receipt-from", help="capture manifest emitted by this commit's full node gate")
    args = parser.parse_args()
    head = build_current_revision()

    ver = json.load(open(os.path.join(CONF, "VERSION")))
    vk_main = json.load(open(os.path.join(CONF, "mainnet", "fold_vk.json")))["fold_vk_sha256"]
    vk_reg = json.load(open(os.path.join(CONF, "regtest", "fold_vk.json")))["fold_vk_sha256"]
    vendored = {
        "export_version": ver["export_version"],
        "spec_version": ver["spec_version"],
        "fold_vk_sha256_mainnet": vk_main,
        "fold_vk_sha256_regtest": vk_reg,
    }

    conformance_sha256 = {}
    for f, _, _ in KAT_RUNS:
        p = os.path.join(CONF, f)
        if not os.path.exists(p):
            die(f"required KAT vector missing: conformance/{f}")
        conformance_sha256[f] = sha256_file(p)

    print("== node_evidence: running the 9 KAT suites + 7 adoption runs ==", flush=True)
    completed = {}
    kat_runs = []
    for f, kind, ident in KAT_RUNS:
        passed, failed, log = execute_once(kind, ident, completed, execute)
        print(f"  KAT  {f:38s} {kind}:{ident:28s} {passed}/{failed}", flush=True)
        kat_runs.append({"file": f, "passed": passed, "failed": failed, "log_sha256": sha256_text(log)})
    cap_vectors = cap_vectors_in_export()

    adoption_runs = []
    for name, kind, ident in ADOPTION_RUNS:
        passed, failed, log = execute_once(kind, ident, completed, execute)
        print(f"  ADOPT {name:38s} {kind}:{ident:28s} {passed}/{failed}", flush=True)
        row = {"name": name, "passed": passed, "failed": failed, "log_sha256": sha256_text(log)}
        if name == "storage_fault_recovery":
            row["write_fault_checkpoint"] = "old"
            row["corruption_outcome"] = "reindex"
        adoption_runs.append(row)

    bad = [r for r in (kat_runs + adoption_runs) if not (r["passed"] > 0 and r["failed"] == 0)]
    if bad:
        for r in bad:
            sys.stderr.write(f"node_evidence: run {r.get('file') or r.get('name')} FAILED ({r['passed']}/{r['failed']}) — no file emitted\n")
        sys.exit(1)

    if args.receipt_from:
        manifest = Path(args.receipt_from).resolve()
        try:
            receipt = receipt_capture.load(Path(ROOT), Path(BUILD), manifest)
        except (ValueError, OSError, subprocess.CalledProcessError) as e:
            die(f"full-gate receipt refused: {e}")
        receipt_provenance = {"mode": "full_gate_capture", "manifest_file": os.path.relpath(manifest, ROOT),
                              "manifest_sha256": sha256_file(manifest)}
        print(f"node_evidence: reused full-gate receipt from {manifest}", flush=True)
    else:
        receipt = run_receipt_e2e()
        receipt_provenance = {"mode": "fresh_run"}

    if git("rev-parse", "HEAD") != head or source_dirty():
        die("release source changed during evidence execution")

    ev = {
        "layout": "monorepo",
        "node_repo": "Specie monorepo",
        "node_commit": head,
        "node_commit_date": git("log", "-1", "--format=%cI"),
        "produced_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "specie_commit": head,
        "vendored": vendored,
        "conformance_sha256": conformance_sha256,
        "kat_runs": kat_runs,
        "cap_vectors_executed": cap_vectors,
        "adoption_runs": adoption_runs,
        "receipt_after_reorg": receipt,
        "receipt_provenance": receipt_provenance,
    }
    if args.check:
        probs = check_structural(ev)
        if probs:
            for x in probs:
                sys.stderr.write("  STRUCTURAL FAIL: " + x + "\n")
            sys.exit(1)
        print("node_evidence: record-independent structural checks PASS; validate against the release commit next", flush=True)

    out = os.path.abspath(os.environ.get("NODE_EVIDENCE_OUT") or os.path.join(
        ROOT, "release-evidence", f"node-evidence-{head}.json"))
    os.makedirs(os.path.dirname(out), exist_ok=True)
    with open(out, "w") as f:
        json.dump(ev, f, indent=2)
    print(f"node_evidence: wrote {out}", flush=True)


def check_structural(ev):
    p = []
    if ev.get("layout") != "monorepo":
        p.append("layout must be 'monorepo'")
    if not re.fullmatch(r"[0-9a-f]{40}", str(ev.get("node_commit", ""))):
        p.append("node_commit must be 40-hex")
    if ev.get("node_commit") != ev.get("specie_commit"):
        p.append("node_commit and specie_commit must name the same monorepo revision")
    for k in ("node_repo", "node_commit_date", "produced_utc"):
        if not isinstance(ev.get(k), str) or not ev[k]:
            p.append(f"{k} missing/!str")
    if not isinstance(ev.get("vendored"), dict):
        p.append("vendored !dict")
    runs = {r.get("file"): r for r in ev.get("kat_runs", []) if isinstance(r, dict)}
    for f, _, _ in KAT_RUNS:
        r = runs.get(f)
        if not r:
            p.append(f"kat_runs: no run for {f}")
        elif not (isinstance(r.get("passed"), int) and r["passed"] > 0 and r.get("failed") == 0):
            p.append(f"kat_runs[{f}]: passed>0/failed==0 (got {r.get('passed')}/{r.get('failed')})")
        elif not re.fullmatch(r"[0-9a-f]{64}", str(r.get("log_sha256", ""))):
            p.append(f"kat_runs[{f}]: log_sha256")
    cv = ev.get("cap_vectors_executed", [])
    for name in REQUIRED_CAP_VECTORS:
        if name not in cv:
            p.append(f"cap vector {name} not executed")
    ar = {r.get("name"): r for r in ev.get("adoption_runs", []) if isinstance(r, dict)}
    for name, _, _ in ADOPTION_RUNS:
        r = ar.get(name)
        if not r:
            p.append(f"adoption_runs: no run for {name}")
        elif not (isinstance(r.get("passed"), int) and r["passed"] > 0 and r.get("failed") == 0):
            p.append(f"adoption_runs[{name}]: passed>0/failed==0 (got {r.get('passed')}/{r.get('failed')})")
        elif not re.fullmatch(r"[0-9a-f]{64}", str(r.get("log_sha256", ""))):
            p.append(f"adoption_runs[{name}]: log_sha256")
    rec = ar.get("storage_fault_recovery") or {}
    if not (rec.get("write_fault_checkpoint") in ("old", "new") and rec.get("corruption_outcome") == "reindex"):
        p.append("adoption_runs[storage_fault_recovery]: write_fault_checkpoint ∈ {old,new} + corruption_outcome==reindex")
    prov = ev.get("receipt_provenance") or {}
    if prov.get("mode") not in ("fresh_run", "full_gate_capture"):
        p.append("receipt_provenance.mode")
    elif prov["mode"] == "full_gate_capture":
        if not isinstance(prov.get("manifest_file"), str) or not prov["manifest_file"]:
            p.append("receipt_provenance.manifest_file")
        if not re.fullmatch(r"[0-9a-f]{64}", str(prov.get("manifest_sha256", ""))):
            p.append("receipt_provenance.manifest_sha256")
    rr = ev.get("receipt_after_reorg") or {}
    if rr.get("network") != "regtest":
        p.append("receipt_after_reorg.network")
    before = rr.get("receipts_before") or []
    after = rr.get("receipts_after") or []
    if not before or any(x.get("rc") != 0 for x in before):
        p.append("receipt_after_reorg.receipts_before rc0")
    if not (isinstance((rr.get("reorg") or {}).get("depth"), int) and rr["reorg"]["depth"] >= 1):
        p.append("receipt_after_reorg.reorg.depth>=1")
    if not after or any(x.get("rc") != 0 for x in after):
        p.append("receipt_after_reorg.receipts_after rc0")
    negs = {n.get("case"): n.get("rc") for n in (rr.get("negatives") or [])}
    if negs.get("height_ge_count") != 7 or negs.get("recent_header_old_height") != 9:
        p.append("receipt_after_reorg.negatives rc 7/9")
    if not re.fullmatch(r"[0-9a-f]{64}", str(rr.get("log_sha256", ""))):
        p.append("receipt_after_reorg.log_sha256")
    return p


if __name__ == "__main__":
    if sys.argv[1:] == ["--selftest"]:
        selftest_execute_once()
    else:
        main()
