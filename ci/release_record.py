#!/usr/bin/env python3
"""Assemble and validate the release record for one source commit.

The record binds one clean source commit to the executed results of every required lane (full
gate, prover suite, release acceptance, surface closure, binding coverage, mutation matrices),
both fold VK digests, the build configuration, and the node's executed-evidence file. Optional
formal-audit and Verus attachments are recorded separately and never change the verdict. The
verdict is COMPLETE only when every required step passes; anything skipped is MISSING and the
record says INCOMPLETE.

  assemble --tag T [--node-evidence F] [--quick] [--skip STEP ...] [--out DIR]
  validate --record F
  validate-node-evidence --file F [--source SHA]
  attach-formal --tag T --formal-evidence F
  attach-verus --tag T --verus-evidence F
  attach --tag T --node-evidence F
  selftest
"""
import argparse
import copy
import datetime
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

import receipt_capture

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RELEASE_OUTPUT_ROOT = os.path.join(ROOT, "release-evidence")
REQUIRED_KATS = [
    "consensus_constants.json", "fee_model_kats.json", "occupancy_kats.json",
    "history_accumulator_kats.json", "mainnet/aggregate_kats/vectors.json", "regtest/aggregate_kats/vectors.json",
    "placement_kats.json", "witness_bundle_v1.json",
]
from release_scope import RELEASE_TREES, object_oid_at
REQUIRED_CAP_VECTORS = ["cap_full_at_cap_holds", "cap_crossing_saturates"]
REQUIRED_ADOPTION_RUNS = {
    "placement_kats":        "placement_kats.json replayed through the node's connect path (validate_placement + ledger_apply_block_placed): policy, alternate, every named negative by reject code, the sparse-hole block",
    "capacity_class_boundaries": "the direct node capacity-class suite checks signature and segment load at every class boundary, including maturation and release terms",
    "body_grammar_v2":       "a v1 body (no slot fields / no matured section) is REJECTED at the tip; a v2 coinbase-only block at the derived emission validates + folds",
    "rules_version_pin":     "a header whose rulesVersion differs from the RULES_VERSION constant in prover/validity/src/header.rs is rejected at the tip",
    "witness_bundle_v3":     "witness_bundle.cpp reproduces the bridge section of witness_bundle_v1.json byte-for-byte for all three op tags (bridge_flag = 1)",
    "payload_release_leaf":  "SerializeBlockBody appends one release_leaf per op-4 after the transactions; the payload root over coinbase, transactions, and release leaves equals payload_kats.json body_vector_release.root. A negative rejects the 184-byte leaf with no index. node/test/consensus/reference/check_payload.cpp checks leaf serialization; the node adoption run checks leaf-set assembly.",
    "storage_fault_engine":  "the engine fault-injection gate (make -C node/consensus test-indexed_engine_inc_io)",
    "storage_fault_recovery": "node-level recovery: an injected WRITE fault mid-commit halts, and on restart the node opens a NEW engine, reads the recovered m/meta root, reconciles it with the block index (old XOR new checkpoint, either accepted) and resumes; an injected CORRUPTION refuses the root and enters REINDEX",
}
RUNNERS = ["requirements", "block_tx24", "fold_bridge", "fold_release", "fold_step", "fold_wrap", "registry_index"]
MUTANTS_OUT = os.path.join(ROOT, "ci", "mutants_out")
sys.path.insert(0, os.path.join(ROOT, "ci"))
from mutants_lib import expected_verdict, evidence_hash  # noqa: E402
STEPS = {
    "surface_closure":   (["bash", "ci/surface_closure.sh"], ROOT, True),
    # release.sh defers this gate self-test to the record so its own log binds the verdict.
    "binding_coverage":  (["python3", "ci/check_binding_coverage.py"], ROOT, True),
    "gate_full":         (["bash", "ci/gate.sh"], ROOT, True),
    "prover_suite":      (["cargo", "test", "--release"], os.path.join(ROOT, "prover", "validity"), True),
    "release_acceptance": (["bash", "ci/release_acceptance.sh", "--daemon-only"], ROOT, True),
}
QUICK_STEPS = ["surface_closure", "binding_coverage"]
REQUIRED_OUTPUT = {
    "gate_full": ("fold_vk_pin: PASS 2/2 production circuits and metadata",
                  "fold_heavy: PASS 2/2 serial acceptance binaries"),
    "release_acceptance": ("PASS  server_roundtrip::server_prove_block1_roundtrip_prod_fri",),
}
VERUS_RUNNER = "formal/verus/verify_all.sh --with-diff-tests"


def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def git(*args):
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()


def sha256_at(commit, relpath):
    """sha256 of a tracked file's bytes at a commit, read from git rather than the working tree."""
    out = subprocess.run(["git", "show", f"{commit}:{relpath}"], cwd=ROOT, capture_output=True, check=True).stdout
    return hashlib.sha256(out).hexdigest()


def release_trees_hash(commit):
    """One digest over the tree object ids of RELEASE_TREES at a commit."""
    ids = [object_oid_at(ROOT, commit, t) for t in RELEASE_TREES]
    return hashlib.sha256("\n".join(ids).encode()).hexdigest()


def artifacts_at(commit):
    """VK pins, required vector digests and export/spec versions read at a commit."""
    vk = {}
    for net, d in (("mainnet", "mainnet/"), ("regtest", "regtest/")):
        js = json.loads(subprocess.run(["git", "show", f"{commit}:conformance/{d}fold_vk.json"], cwd=ROOT, capture_output=True, check=True).stdout)
        vk[net] = {"fold_vk_sha256": js["fold_vk_sha256"]}
    ver = json.loads(subprocess.run(["git", "show", f"{commit}:conformance/VERSION"], cwd=ROOT, capture_output=True, check=True).stdout)
    return {"vk": vk, "kats": {f: sha256_at(commit, f"conformance/{f}") for f in REQUIRED_KATS},
            "build": {"export_version": ver["export_version"], "spec_version": ver["spec_version"]}}


def source_info():
    dirty = [l for l in git("status", "--porcelain", "--untracked-files=no").splitlines() if l.strip()]
    return {"head": git("rev-parse", "HEAD"), "branch": git("rev-parse", "--abbrev-ref", "HEAD"),
            "describe": git("describe", "--always", "--dirty"), "dirty_files": dirty}


def vk_info():
    out = {}
    for net, d in (("mainnet", "mainnet/"), ("regtest", "regtest/")):
        js = json.load(open(os.path.join(ROOT, "conformance", d, "fold_vk.json")))
        out[net] = {"fold_vk_sha256": js["fold_vk_sha256"], "fold_vk_bin_sha256": sha256_file(os.path.join(ROOT, "conformance", d, "fold_vk.bin")),
                    "fri": js.get("fri"), "classes": js.get("classes"), "degree_bits": js.get("degree_bits"), "status": js.get("status")}
        if out[net]["fold_vk_sha256"] != out[net]["fold_vk_bin_sha256"]:
            out[net]["bytes_match_digest"] = False
        else:
            out[net]["bytes_match_digest"] = True
    return out


def build_info():
    def ver(cmd):
        try:
            return subprocess.run(cmd, capture_output=True, text=True).stdout.strip()
        except Exception as e:  # noqa: BLE001
            return f"unavailable: {e}"
    version = json.load(open(os.path.join(ROOT, "conformance", "VERSION")))
    cargo = open(os.path.join(ROOT, "prover", "fold", "specie-fold", "Cargo.toml")).read()
    m = re.search(r'^default\s*=\s*\[(.*?)\]', cargo, re.M)
    return {"rustc": ver(["rustc", "--version"]), "cargo": ver(["cargo", "--version"]),
            "export_version": version.get("export_version"), "spec_version": version.get("spec_version"),
            "fold_default_features": [s.strip().strip('"') for s in m.group(1).split(",") if s.strip()] if m else [],
            "SPECIE_FOLD_PROD": "1", "ring_depth": {"mainnet": 7, "regtest": 3}}


def run_step(name, out_dir, env_extra=None):
    cmd, cwd, required = STEPS[name]
    log = os.path.join(out_dir, f"{name}.log")
    env = dict(os.environ, **(env_extra or {}))
    t0 = time.time()
    with open(log, "w") as f:
        f.write(f"$ (cd {os.path.relpath(cwd, ROOT) or '.'} && {' '.join(cmd)})\n")
        f.flush()
        p = subprocess.run(cmd, cwd=cwd, stdout=f, stderr=subprocess.STDOUT, env=env)
    text = open(log, errors="ignore").read()
    summary = next((l for l in reversed(text.splitlines()) if l.startswith("====")), "")
    missing_output = [marker for marker in REQUIRED_OUTPUT.get(name, ()) if marker not in text]
    return {"required": required, "status": "PASS" if p.returncode == 0 and not missing_output else "FAIL", "exit": p.returncode,
            "seconds": round(time.time() - t0, 1), "log": os.path.relpath(log, ROOT), "log_sha256": sha256_file(log),
            "command": " ".join(cmd), "environment": env_extra or {}, "summary": summary[:200],
            "missing_output": missing_output}


def mutation_matrices(head, base=None):
    """Per-runner mutation matrix status at head: PASS, FAIL, INCOMPLETE, STALE or MISSING."""
    base = base or MUTANTS_OUT
    out = {}
    for r in RUNNERS:
        rdir = os.path.join(base, r)
        runs = sorted(d for d in (os.path.join(rdir, x) for x in (os.listdir(rdir) if os.path.isdir(rdir) else [])) if os.path.isfile(os.path.join(d, "matrix.json")))
        if not runs:
            out[r] = {"status": "MISSING", "why": "no local run recorded"}; continue
        loaded = [(d, json.load(open(os.path.join(d, "matrix.json")))) for d in runs]
        try:
            want = evidence_hash(r, head)
        except subprocess.CalledProcessError:
            want = None
        at_head = [(d, m) for d, m in loaded if not os.path.basename(d).endswith("-dirty")
                   and (m.get("head") == head or (want is not None and m.get("evidence_hash") is not None and m["evidence_hash"] == want))]
        if not at_head:
            out[r] = {"status": "STALE", "head": loaded[-1][1].get("head"), "run_dir": os.path.relpath(runs[-1], ROOT),
                      "why": "no clean run at this commit (nor at a commit with identical runner evidence trees)"}; continue
        latest_d, latest = at_head[-1]
        info = {"head": head, "run_dir": os.path.relpath(latest_d, ROOT), "runs": [os.path.relpath(d, ROOT) for d, _ in at_head],
                "rows": len(latest.get("rows", [])), "problems": len(latest.get("problems", [])),
                "matrix_sha256": sha256_file(os.path.join(latest_d, "matrix.json"))}
        expected, disagree, last_obs = None, False, {}
        for d, m in at_head:
            exp = m.get("expected_rows")
            if exp is not None:
                if expected is None: expected = list(exp)
                elif list(exp) != expected: disagree = True
            for row in m.get("rows", []):
                last_obs[row["name"]] = {"verdict": row.get("verdict"), "expected": expected_verdict(row.get("expected", "")),
                                         "run": os.path.relpath(d, ROOT), "ok": row.get("verdict") == expected_verdict(row.get("expected", ""))}
        if disagree:
            out[r] = dict(info, status="FAIL", why="runs at this commit disagree on the expected row set (matrix.json edited?)"); continue
        if expected is None:
            out[r] = dict(info, status="INCOMPLETE", why="no run at this commit records its expected row set — re-run the runner (it now records it)",
                          missing_rows=None); continue
        missing_rows = [n for n in expected if n not in last_obs]
        failed_rows = [n for n in expected if n in last_obs and not last_obs[n]["ok"]]
        failed_rows += [n for n, o in last_obs.items() if n not in expected and not o["ok"]]
        status = "FAIL" if failed_rows else ("INCOMPLETE" if missing_rows else "PASS")
        out[r] = dict(info, status=status, expected=len(expected), covered=len(expected) - len(missing_rows) - len([n for n in failed_rows if n in expected]),
                      missing_rows=missing_rows, failed_rows=failed_rows,
                      latest_observation={n: last_obs[n] for n in expected if n in last_obs})
    return out


def validate_node_evidence(ev, source_head, art):
    """Return the problems found in a node evidence file against the release; empty means valid."""
    vk, build = art["vk"], art["build"]
    p = []
    def need(k, typ=None):
        if k not in ev:
            p.append(f"missing field {k!r}"); return None
        if typ and not isinstance(ev[k], typ):
            p.append(f"field {k!r} has the wrong type"); return None
        return ev[k]
    if not re.fullmatch(r"[0-9a-f]{40}", str(ev.get("node_commit", ""))):
        p.append("node_commit must be a full 40-hex commit")
    elif ev["node_commit"] != source_head:
        p.append(f"node_commit {ev['node_commit'][:10]} != this monorepo release's source commit {source_head[:10]}")
    if ev.get("layout") != "monorepo":
        p.append("node evidence layout must be 'monorepo'")
    need("node_repo", str); need("node_commit_date", str); need("produced_utc", str)
    if ev.get("specie_commit") != source_head:
        p.append(f"specie_commit {str(ev.get('specie_commit'))[:10]} != this release's source commit {source_head[:10]}")
    v = need("vendored", dict) or {}
    if v.get("export_version") != build["export_version"] or v.get("spec_version") != build["spec_version"]:
        p.append(f"vendored export/spec {v.get('export_version')}/{v.get('spec_version')} != this repo's {build['export_version']}/{build['spec_version']}")
    for net in ("mainnet", "regtest"):
        if v.get(f"fold_vk_sha256_{net}") != vk[net]["fold_vk_sha256"]:
            p.append(f"vendored fold VK digest ({net}) != this release's pin")
    cs = need("conformance_sha256", dict) or {}
    for f in REQUIRED_KATS:
        ours = art["kats"][f]
        if cs.get(f) != ours:
            p.append(f"conformance_sha256[{f}] {'missing' if f not in cs else 'differs from this release'} — the node did not run THESE vectors")
    runs = {r.get("file"): r for r in (need("kat_runs", list) or []) if isinstance(r, dict)}
    for f in REQUIRED_KATS:
        r = runs.get(f)
        if r is None:
            p.append(f"kat_runs: no EXECUTED run recorded for {f}"); continue
        if not (isinstance(r.get("passed"), int) and r["passed"] > 0 and r.get("failed") == 0):
            p.append(f"kat_runs[{f}]: needs passed > 0 and failed == 0 (got {r.get('passed')}/{r.get('failed')})")
        if not re.fullmatch(r"[0-9a-f]{64}", str(r.get("log_sha256", ""))):
            p.append(f"kat_runs[{f}]: log_sha256 missing")
    cv = need("cap_vectors_executed", list) or []
    for name in REQUIRED_CAP_VECTORS:
        if name not in cv:
            p.append(f"cap vector {name!r} was not executed by the node")
    ar = {r.get("name"): r for r in (need("adoption_runs", list) or []) if isinstance(r, dict)}
    for name in REQUIRED_ADOPTION_RUNS:
        r = ar.get(name)
        if r is None:
            p.append(f"adoption_runs: no EXECUTED run recorded for {name!r} ({REQUIRED_ADOPTION_RUNS[name][:60]}…)"); continue
        if not (isinstance(r.get("passed"), int) and r["passed"] > 0 and r.get("failed") == 0):
            p.append(f"adoption_runs[{name}]: needs passed > 0 and failed == 0 (got {r.get('passed')}/{r.get('failed')})")
        if not re.fullmatch(r"[0-9a-f]{64}", str(r.get("log_sha256", ""))):
            p.append(f"adoption_runs[{name}]: log_sha256 missing")
    rec_ = ar.get("storage_fault_recovery") or {}
    if rec_ and not (rec_.get("write_fault_checkpoint") in ("old", "new") and rec_.get("corruption_outcome") == "reindex"):
        p.append("adoption_runs[storage_fault_recovery]: must record write_fault_checkpoint ('old'|'new' — which consistent checkpoint the restart recovered and reconciled) and corruption_outcome == 'reindex'")
    rr = need("receipt_after_reorg", dict) or {}
    rp = need("receipt_provenance", dict) or {}
    if rp.get("mode") == "fresh_run":
        pass
    elif rp.get("mode") == "full_gate_capture":
        rel = rp.get("manifest_file")
        manifest = (Path(ROOT) / rel).resolve() if isinstance(rel, str) else None
        if manifest is None or not manifest.is_relative_to(Path(ROOT)):
            p.append("receipt capture manifest must be a path under this repository")
        elif not manifest.is_file() or rp.get("manifest_sha256") != sha256_file(manifest):
            p.append("receipt capture manifest missing or digest differs")
        else:
            try:
                cap = json.loads(manifest.read_text())
                fragment, files = receipt_capture.receipt_files(manifest.parent)
                if cap.get("schema") != receipt_capture.SCHEMA or cap.get("test") != receipt_capture.TEST or cap.get("ctest_exit") != 0:
                    p.append("receipt capture does not name a successful CTest receipt")
                if cap.get("source_head") != source_head or cap.get("release_trees_sha256") != release_trees_hash(source_head):
                    p.append("receipt capture source differs from this release")
                for net, name in (("mainnet", "fold_vk_main_sha256"), ("regtest", "fold_vk_regtest_sha256")):
                    sub = "regtest/" if net == "regtest" else "mainnet/"
                    if cap.get(name) != sha256_at(source_head, f"conformance/{sub}fold_vk.bin"):
                        p.append(f"receipt capture {net} VK bytes differ from this release")
                for name in ("receipt_exe_sha256", "proverd_sha256", "fold_lib_sha256"):
                    if not re.fullmatch(r"[0-9a-f]{64}", str(cap.get(name, ""))):
                        p.append(f"receipt capture {name} missing")
                if cap.get("files_sha256") != files or fragment != rr:
                    p.append("receipt capture files or fragment differ from node evidence")
            except (OSError, ValueError) as e:
                p.append(f"receipt capture unreadable or invalid: {e}")
    else:
        p.append("receipt_provenance.mode must be fresh_run or full_gate_capture")
    if rr.get("network") != "regtest":
        p.append("receipt_after_reorg.network must be 'regtest'")
    before = rr.get("receipts_before") or []
    after = rr.get("receipts_after") or []
    if not before or any(x.get("rc") != 0 for x in before):
        p.append("receipt_after_reorg.receipts_before: at least one receipt, every rc == 0")
    reorg = rr.get("reorg") or {}
    if not (isinstance(reorg.get("depth"), int) and reorg["depth"] >= 1):
        p.append("receipt_after_reorg.reorg.depth must be >= 1")
    if not after or any(x.get("rc") != 0 for x in after):
        p.append("receipt_after_reorg.receipts_after: at least one receipt for a SURVIVING height, every rc == 0")
    negs = {n.get("case"): n.get("rc") for n in (rr.get("negatives") or []) if isinstance(n, dict)}
    if negs.get("height_ge_count") != 7:
        p.append("receipt negatives: 'height_ge_count' must return rc 7")
    if negs.get("recent_header_old_height") != 9:
        p.append("receipt negatives: 'recent_header_old_height' must return rc 9")
    if not re.fullmatch(r"[0-9a-f]{64}", str(rr.get("log_sha256", ""))):
        p.append("receipt_after_reorg.log_sha256 missing")
    return p


def attach(args):
    """Close an existing record with node evidence validated against the record's own commit and pins."""
    out_dir = args.out or os.path.join(RELEASE_OUTPUT_ROOT, args.tag)
    path = os.path.join(out_dir, "RELEASE-RECORD.json")
    if not os.path.exists(path):
        print(f"!! no record at {path} — run assemble first"); return 2
    rec = json.load(open(path))
    src_head = rec["source"]["head"]
    if rec["source"].get("release_scope") != list(RELEASE_TREES):
        print("!! record's release scope differs from this monorepo scope — assemble a NEW record"); return 2
    here = git("rev-parse", "HEAD")
    if release_trees_hash(here) != release_trees_hash(src_head):
        changed = [t for t in RELEASE_TREES if object_oid_at(ROOT, here, t) != object_oid_at(ROOT, src_head, t)]
        print(f"!! release trees at HEAD ({here[:10]}) differ from the record's commit ({src_head[:10]}): {', '.join(changed)} — assemble a NEW record"); return 2
    art = artifacts_at(src_head)
    if art["vk"]["mainnet"]["fold_vk_sha256"] != rec["vk"]["mainnet"]["fold_vk_sha256"] or art["vk"]["regtest"]["fold_vk_sha256"] != rec["vk"]["regtest"]["fold_vk_sha256"]:
        print("!! the record's VK pins do not match its own source commit — corrupt record"); return 2
    ev = json.load(open(args.node_evidence))
    probs = validate_node_evidence(ev, src_head, art)
    rec["node_evidence"] = {"file": os.path.relpath(os.path.abspath(args.node_evidence), ROOT), "sha256": sha256_file(args.node_evidence),
                            "node_repo": ev.get("node_repo"), "node_commit": ev.get("node_commit"), "status": "PASS" if not probs else "FAIL", "problems": probs,
                            "attached_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"), "attached_from": here,
                            "validated_against": src_head, "release_trees_hash": release_trees_hash(src_head)}
    for pr in probs: print("  !! " + pr)
    return finish_record(rec, out_dir)


def validate_formal_evidence(ev, rec, evidence_path):
    """Bind a separate formal audit to the release's production trees and its own log archive."""
    if not isinstance(ev, dict) or ev.get("schema") not in (2, 3):
        return ["formal audit evidence must be a schema-2 or schema-3 object"]
    if ev.get("schema") == 3:
        lanes = ev.get("lanes")
        if lanes is not None and not isinstance(lanes, list):
            return ["formal audit evidence 'lanes' must be a list"]
        if ev.get("carried") and not ev.get("corpus_stamp"):
            return ["formal audit carried lanes forward but records no corpus stamp to have keyed them on"]
    if ev.get("release_scope") != list(RELEASE_TREES):
        return ["formal audit release scope differs from the monorepo release scope"]
    if rec["source"].get("release_scope") != list(RELEASE_TREES):
        return ["release record's source scope differs from the formal audit scope"]
    p = []
    commit = ev.get("audit_commit", "")
    if not re.fullmatch(r"[0-9a-f]{40}", str(commit)):
        return ["formal audit commit is not a full commit id"]
    try:
        git("cat-file", "-e", f"{commit}^{{commit}}")
        actual_formal = git("rev-parse", f"{commit}:formal")
        actual_release = release_trees_hash(commit)
        wanted_release = release_trees_hash(rec["source"]["head"])
    except subprocess.CalledProcessError:
        return ["formal audit commit or its required trees are unavailable locally"]
    if ev.get("formal_tree") != actual_formal:
        p.append("formal audit's formal_tree does not match its commit")
    if ev.get("release_trees_hash") != actual_release or actual_release != wanted_release:
        p.append("formal audit did not cover this release's production trees")
    if ev.get("verdict") not in ("GREEN", "CONDITIONAL", "FAILED", "INCOMPLETE"):
        p.append("formal audit verdict must be GREEN, CONDITIONAL or FAILED")
    log_name = ev.get("log_file", "")
    if not isinstance(log_name, str) or not log_name or os.path.basename(log_name) != log_name:
        p.append("formal audit log_file must be a basename beside the evidence file")
    else:
        log_path = os.path.join(os.path.dirname(os.path.abspath(evidence_path)), log_name)
        if not os.path.isfile(log_path):
            p.append("formal audit log archive is missing")
        elif ev.get("log_sha256") != sha256_file(log_path):
            p.append("formal audit log digest does not match the archive")
    return p


def attach_formal(args):
    out_dir = args.out or os.path.join(RELEASE_OUTPUT_ROOT, args.tag)
    path = os.path.join(out_dir, "RELEASE-RECORD.json")
    if not os.path.exists(path):
        print(f"!! no record at {path} — run assemble first"); return 2
    rec = json.load(open(path))
    ev = json.load(open(args.formal_evidence))
    probs = validate_formal_evidence(ev, rec, args.formal_evidence)
    if probs:
        for pr in probs: print("  !! " + pr)
        return 2
    os.makedirs(out_dir, exist_ok=True)
    evidence_copy = os.path.join(out_dir, "formal-audit-evidence.json")
    log_copy = os.path.join(out_dir, "formal-audit-logs.tar.gz")
    log_source = os.path.join(os.path.dirname(os.path.abspath(args.formal_evidence)), ev["log_file"])
    if os.path.abspath(args.formal_evidence) != os.path.abspath(evidence_copy):
        shutil.copyfile(args.formal_evidence, evidence_copy)
    if os.path.abspath(log_source) != os.path.abspath(log_copy):
        shutil.copyfile(log_source, log_copy)
    rec["formal_audit"] = {
        "required": False, "status": ev["verdict"], "runner": "ci/formal_audit.sh",
        "audit_commit": ev["audit_commit"], "formal_tree": ev["formal_tree"],
        "release_trees_hash": ev["release_trees_hash"],
        "file": os.path.basename(evidence_copy), "log_file": os.path.basename(log_copy),
        "log_sha256": ev["log_sha256"], "evidence_sha256": sha256_file(evidence_copy),
        "attached_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
    }
    return finish_record(rec, out_dir)


def validate_verus_evidence(ev, rec, evidence_path):
    """Bind an optional Verus verification run to this release's production and relayer trees."""
    if not isinstance(ev, dict) or ev.get("schema") != 1:
        return ["verus evidence must be a schema-1 object"]
    if ev.get("release_scope") != list(RELEASE_TREES):
        return ["verus release scope differs from the monorepo release scope"]
    if rec["source"].get("release_scope") != list(RELEASE_TREES):
        return ["release record's source scope differs from the verus scope"]
    p = []
    if ev.get("command") != VERUS_RUNNER or ev.get("with_diff_tests") is not True:
        p.append(f"verus evidence must record {VERUS_RUNNER}")
    commit = ev.get("verus_commit", "")
    if not re.fullmatch(r"[0-9a-f]{40}", str(commit)):
        return ["verus commit is not a full commit id"]
    try:
        git("cat-file", "-e", f"{commit}^{{commit}}")
        actual_verus = git("rev-parse", f"{commit}:formal/verus")
        actual_relayer = git("rev-parse", f"{commit}:relayer")
        wanted_relayer = git("rev-parse", f"{rec['source']['head']}:relayer")
        actual_release = release_trees_hash(commit)
        wanted_release = release_trees_hash(rec["source"]["head"])
    except subprocess.CalledProcessError:
        return ["verus commit or its required trees are unavailable locally"]
    if ev.get("verus_tree") != actual_verus:
        p.append("verus evidence's verus_tree does not match its commit")
    if ev.get("release_trees_hash") != actual_release or actual_release != wanted_release:
        p.append("verus evidence did not cover this release's production trees")
    if ev.get("relayer_tree") != actual_relayer or actual_relayer != wanted_relayer:
        p.append("verus evidence did not cover this release's relayer tree")
    verdict = ev.get("verdict")
    if verdict not in ("PASS", "FAIL"):
        p.append("verus verdict must be PASS or FAIL")
    suites = ev.get("suites")
    if not isinstance(suites, list) or not suites or not all(isinstance(s, str) and s for s in suites):
        p.append("verus evidence must list the executed suites")
    log_name = ev.get("log_file", "")
    if not isinstance(log_name, str) or not log_name or os.path.basename(log_name) != log_name:
        p.append("verus log_file must be a basename beside the evidence file")
    else:
        log_path = os.path.join(os.path.dirname(os.path.abspath(evidence_path)), log_name)
        if not os.path.isfile(log_path):
            p.append("verus log file is missing")
        elif ev.get("log_sha256") != sha256_file(log_path):
            p.append("verus log digest does not match the log file")
        elif verdict == "PASS":
            text = open(log_path, errors="ignore").read()
            if not re.search(r"^ALL [1-9][0-9]* VERUS SUITES PASSED$", text, re.M):
                p.append("verus PASS log is missing the suite completion summary")
            if ("DIFFERENTIAL TESTS: formal/verus/diff_tests" not in text
                    or not re.search(r"^test result: ok\. [1-9][0-9]* passed; 0 failed;", text, re.M)):
                p.append("verus PASS log is missing a passing diff_tests result")
    return p


def attach_verus(args):
    out_dir = args.out or os.path.join(RELEASE_OUTPUT_ROOT, args.tag)
    path = os.path.join(out_dir, "RELEASE-RECORD.json")
    if not os.path.exists(path):
        print(f"!! no record at {path} — run assemble first"); return 2
    rec = json.load(open(path))
    ev = json.load(open(args.verus_evidence))
    probs = validate_verus_evidence(ev, rec, args.verus_evidence)
    if probs:
        for pr in probs: print("  !! " + pr)
        return 2
    os.makedirs(out_dir, exist_ok=True)
    evidence_copy = os.path.join(out_dir, "verus-evidence.json")
    log_copy = os.path.join(out_dir, "verus.log")
    log_source = os.path.join(os.path.dirname(os.path.abspath(args.verus_evidence)), ev["log_file"])
    if os.path.abspath(args.verus_evidence) != os.path.abspath(evidence_copy):
        shutil.copyfile(args.verus_evidence, evidence_copy)
    if os.path.abspath(log_source) != os.path.abspath(log_copy):
        shutil.copyfile(log_source, log_copy)
    rec["verus"] = {
        "required": False, "status": ev["verdict"], "runner": VERUS_RUNNER,
        "verus_commit": ev["verus_commit"], "verus_tree": ev["verus_tree"],
        "relayer_tree": ev["relayer_tree"], "release_trees_hash": ev["release_trees_hash"],
        "with_diff_tests": ev["with_diff_tests"], "suites": ev["suites"],
        "file": os.path.basename(evidence_copy), "log_file": os.path.basename(log_copy),
        "log_sha256": ev["log_sha256"], "evidence_sha256": sha256_file(evidence_copy),
        "attached_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
    }
    return finish_record(rec, out_dir)


def assemble(args):
    src = source_info()
    if src["dirty_files"] and not args.allow_dirty:
        print("!! working tree has uncommitted tracked changes — a release record binds a COMMIT:\n   " + "\n   ".join(src["dirty_files"]))
        return 2
    out_dir = args.out or os.path.join(RELEASE_OUTPUT_ROOT, args.tag)
    os.makedirs(out_dir, exist_ok=True)
    rec = {"tag": args.tag, "created_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
           "source": src, "vk": vk_info(), "build": build_info(), "steps": {}, "mutation_matrices": {}, "node_evidence": None,
           "formal_audit": {"required": False, "status": "NOT_RUN", "runner": "ci/formal_audit.sh"},
           "verus": {"required": False, "status": "NOT_RUN", "runner": VERUS_RUNNER}}
    todo = QUICK_STEPS if args.quick else list(STEPS)
    for name in STEPS:
        if name not in todo or name in args.skip:
            rec["steps"][name] = {"required": STEPS[name][2], "status": "MISSING", "why": "skipped" if name in args.skip else "not run in --quick mode"}
            continue
        env = ({"GATE_TIER": "full", "GATE_HEAVY": "1", "CI": "1",
                "NODE_RECEIPT_EVIDENCE_DIR": os.path.abspath(os.path.join(out_dir, "receipt-capture"))}
               if name == "gate_full" else {})
        if name == "gate_full" and os.environ.get("GATE_SHARD_BASE"):
            env.update({"GATE_SHARD_OUT": os.path.abspath(os.path.join(out_dir, "gate-shards")),
                        "GATE_SHARD_NODE_EVIDENCE": "1"})
        print(f"== {name} …", flush=True)
        rec["steps"][name] = run_step(name, out_dir, env)
        print(f"   {rec['steps'][name]['status']} in {rec['steps'][name]['seconds']} s — {rec['steps'][name]['summary']}", flush=True)
    rec["mutation_matrices"] = mutation_matrices(src["head"])
    if args.node_evidence:
        ev = json.load(open(args.node_evidence))
        probs = validate_node_evidence(ev, src["head"], artifacts_at(src["head"]))
        rec["node_evidence"] = {"file": os.path.relpath(os.path.abspath(args.node_evidence), ROOT), "sha256": sha256_file(args.node_evidence),
                                "node_repo": ev.get("node_repo"), "node_commit": ev.get("node_commit"), "status": "PASS" if not probs else "FAIL", "problems": probs}
    else:
        rec["node_evidence"] = {"status": "MISSING", "why": "no --node-evidence file supplied"}
    rec["source"]["release_trees_hash"] = release_trees_hash(src["head"])
    rec["source"]["release_scope"] = list(RELEASE_TREES)
    return finish_record(rec, out_dir)


def finish_record(rec, out_dir):
    """Compute the verdict from a populated record and write RELEASE-RECORD.json and .md."""
    failed = [n for n, s in rec["steps"].items() if s["status"] == "FAIL" and s["required"]]
    missing = [n for n, s in rec["steps"].items() if s["status"] == "MISSING" and s["required"]]
    for r, m in rec["mutation_matrices"].items():
        if m["status"] == "FAIL": failed.append(f"mutation:{r}" + (" (latest observation failed: " + "; ".join(x[:40] for x in m["failed_rows"][:4]) + ")" if m.get("failed_rows") else (" (" + str(m.get("why", "")) + ")" if m.get("why") else "")))
        elif m["status"] == "INCOMPLETE":
            mr = m.get("missing_rows")
            missing.append(f"mutation:{r} (INCOMPLETE: " + (f"{len(mr)} of {m.get('expected')} rows not covered at this commit — " + "; ".join(x[:40] for x in mr[:4]) + ("…" if len(mr) > 4 else "") if mr else str(m.get("why", ""))) + ")")
        elif m["status"] in ("MISSING", "STALE"): missing.append(f"mutation:{r}" + (" (stale run @" + str(m.get("head", ""))[:10] + ")" if m["status"] == "STALE" else ""))
    if rec["node_evidence"]["status"] == "FAIL":
        failed.append("node_evidence")
    elif rec["node_evidence"]["status"] == "MISSING":
        missing.append("node_evidence")
    for net in ("mainnet", "regtest"):
        if not rec["vk"][net]["bytes_match_digest"]:
            failed.append(f"vk:{net}:bytes≠digest")
    rec["failed"], rec["missing"] = failed, missing
    rec["verdict"] = "COMPLETE" if not failed and not missing else "INCOMPLETE"
    jp = os.path.join(out_dir, "RELEASE-RECORD.json")
    json.dump(rec, open(jp, "w"), indent=2)
    open(os.path.join(out_dir, "RELEASE-RECORD.md"), "w").write(render_md(rec))
    print(f"\n==== release record {rec['tag']}: {rec['verdict']} — {jp}")
    if failed: print("  FAILED : " + ", ".join(failed))
    if missing: print("  MISSING: " + ", ".join(missing))
    return 0 if rec["verdict"] == "COMPLETE" else 1


def render_md(rec):
    L = [f"# Release record `{rec['tag']}` — **{rec['verdict']}**", "",
         f"- source: `{rec['source']['head']}` ({rec['source']['branch']}, {rec['source']['describe']}); created {rec['created_utc']}",
         f"- fold VK mainnet `{rec['vk']['mainnet']['fold_vk_sha256']}` · regtest `{rec['vk']['regtest']['fold_vk_sha256']}` (bytes match digest: {rec['vk']['mainnet']['bytes_match_digest']} / {rec['vk']['regtest']['bytes_match_digest']})",
         f"- build: {rec['build']['rustc']}; export v{rec['build']['export_version']} / spec {rec['build']['spec_version']}; FRI {rec['vk']['mainnet']['fri']}; classes {rec['vk']['mainnet']['classes']}; fold features {rec['build']['fold_default_features']}",
         "", "| step | required | status | seconds | log sha256 |", "|---|---|---|---|---|"]
    for n, s in rec["steps"].items():
        L.append(f"| {n} | {'yes' if s['required'] else 'no'} | {s['status']} | {s.get('seconds', '')} | `{s.get('log_sha256', '')[:16]}` {s.get('why', '')} |")
    L += ["", "| mutation matrix | status | head | covered / expected | runs at head | problems / why |", "|---|---|---|---|---|---|"]
    for r, m in rec["mutation_matrices"].items():
        cov = f"{m.get('covered', '')} / {m.get('expected', '')}" if "expected" in m else ""
        why = m.get("why", "") or (("missing: " + "; ".join(x[:30] for x in m["missing_rows"])) if m.get("missing_rows") else "") \
            or (("latest observation failed: " + "; ".join(x[:30] for x in m["failed_rows"])) if m.get("failed_rows") else "")
        L.append(f"| {r} | {m['status']} | `{str(m.get('head', ''))[:10]}` | {cov} | {len(m.get('runs', []))} | {m.get('problems', '')} {why} |")
    ne = rec["node_evidence"]
    L += ["", f"- node evidence: **{ne['status']}**" + (f" — {ne.get('node_repo')} @ `{ne.get('node_commit')}`" if ne.get("node_commit") else f" — {ne.get('why', '')}")]
    fa = rec.get("formal_audit", {"status": "NOT_RUN"})
    L.append(f"- formal audit: **{fa['status']}** (separate; not required for this release verdict)" +
             (f" — commit `{fa['audit_commit']}`, log sha256 `{fa['log_sha256']}`" if fa.get("audit_commit") else ""))
    ve = rec.get("verus", {"status": "NOT_RUN"})
    L.append(f"- verus: **{ve['status']}** (optional; not required for this release verdict)" +
             (f" — commit `{ve['verus_commit']}`, log sha256 `{ve['log_sha256']}`" if ve.get("verus_commit") else ""))
    for pr in ne.get("problems", []):
        L.append(f"  - !! {pr}")
    if rec["failed"]: L.append(f"- FAILED: {', '.join(rec['failed'])}")
    if rec["missing"]: L.append(f"- MISSING: {', '.join(rec['missing'])}")
    L.append("")
    L.append("A rebake is artifact generation plus selected checks; this record is the release verdict. COMPLETE only when every required lane PASSED at this commit and the consuming node's EXECUTED evidence validated.")
    return "\n".join(L) + "\n"


def validate(args):
    rec = json.load(open(args.record))
    probs = []
    head = git("rev-parse", "HEAD")
    if rec["source"].get("release_scope") != list(RELEASE_TREES):
        probs.append("record's release scope differs from the current monorepo scope")
    if rec["source"].get("release_trees_hash") != release_trees_hash(head):
        probs.append("record's release tree hash differs from the current monorepo sources")
    if rec["source"]["head"] != head:
        probs.append(f"record is for {rec['source']['head'][:10]}, tree is at {head[:10]}")
    vk = vk_info()
    for net in ("mainnet", "regtest"):
        if rec["vk"][net]["fold_vk_sha256"] != vk[net]["fold_vk_sha256"]:
            probs.append(f"{net} VK digest in the record != the tree's pin")
    for n, s in rec["steps"].items():
        if s.get("status") != "PASS":
            continue
        log = os.path.join(ROOT, s.get("log", ""))
        if not s.get("log") or not os.path.isfile(log):
            probs.append(f"step {n}: recorded PASS log is missing")
        elif sha256_file(log) != s.get("log_sha256"):
            probs.append(f"step {n}: log changed since the record was written")
        else:
            text = open(log, errors="ignore").read()
            for marker in REQUIRED_OUTPUT.get(n, ()):
                if marker not in text:
                    probs.append(f"step {n}: required result is absent from its log: {marker}")
        if n == "gate_full" and s.get("environment", {}).get("GATE_SHARD_OUT") and s.get("status") == "PASS":
            shard_dir = s["environment"]["GATE_SHARD_OUT"]
            env = dict(os.environ, NODE_RECEIPT_EVIDENCE_DIR=s["environment"]["NODE_RECEIPT_EVIDENCE_DIR"])
            checked = subprocess.run([sys.executable, os.path.join(ROOT, "ci", "full_gate_shards.py"),
                                      "--validate", shard_dir, "--expect-commit", rec["source"]["head"]],
                                     cwd=ROOT, env=env, capture_output=True, text=True)
            if checked.returncode:
                probs.append("full gate shard evidence changed: " + checked.stdout.strip()[-500:])
    ne = rec.get("node_evidence", {})
    if ne.get("status") == "PASS":
        evidence = os.path.join(ROOT, ne.get("file", ""))
        if not ne.get("file") or not os.path.isfile(evidence):
            probs.append("attached node evidence file is missing")
        elif sha256_file(evidence) != ne.get("sha256"):
            probs.append("attached node evidence file changed")
        else:
            try:
                node_file = json.load(open(evidence))
                probs.extend(validate_node_evidence(node_file, rec["source"]["head"],
                                                    artifacts_at(rec["source"]["head"])))
            except (OSError, ValueError) as e:
                probs.append(f"attached node evidence unreadable or invalid: {e}")
    fa = rec.get("formal_audit", {})
    if fa.get("status") in ("GREEN", "CONDITIONAL", "FAILED", "INCOMPLETE"):
        base = os.path.dirname(os.path.abspath(args.record))
        evidence_path = os.path.join(base, fa.get("file", ""))
        log_path = os.path.join(base, fa.get("log_file", ""))
        if not os.path.isfile(evidence_path) or sha256_file(evidence_path) != fa.get("evidence_sha256"):
            probs.append("attached formal evidence file is missing or changed")
        elif not os.path.isfile(log_path) or sha256_file(log_path) != fa.get("log_sha256"):
            probs.append("attached formal audit log is missing or changed")
        else:
            probs.extend(validate_formal_evidence(json.load(open(evidence_path)), rec, evidence_path))
    ve = rec.get("verus", {})
    if ve.get("status") in ("PASS", "FAIL"):
        base = os.path.dirname(os.path.abspath(args.record))
        evidence_path = os.path.join(base, ve.get("file", ""))
        log_path = os.path.join(base, ve.get("log_file", ""))
        if not os.path.isfile(evidence_path) or sha256_file(evidence_path) != ve.get("evidence_sha256"):
            probs.append("attached verus evidence file is missing or changed")
        elif not os.path.isfile(log_path) or sha256_file(log_path) != ve.get("log_sha256"):
            probs.append("attached verus log is missing or changed")
        else:
            ev_data = json.load(open(evidence_path))
            if ev_data.get("verdict") != ve.get("status"):
                probs.append("attached verus status does not match evidence verdict")
            if ev_data.get("verus_commit") != ve.get("verus_commit"):
                probs.append("attached verus commit does not match evidence commit")
            probs.extend(validate_verus_evidence(ev_data, rec, evidence_path))
    elif ve.get("status") not in (None, "NOT_RUN"):
        probs.append(f"unexpected verus status: {ve.get('status')}")
    for pr in probs: print("  !! " + pr)
    print(f"==== record {rec['tag']}: {rec['verdict']}; bindings {'hold' if not probs else 'BROKEN'} ====")
    return 0 if not probs else 1


def _ar(ev, name):
    for r in ev["adoption_runs"]:
        if r.get("name") == name:
            return r
    raise KeyError(f"no adoption run named {name!r}")


def _ar_drop(ev, name):
    ev["adoption_runs"] = [r for r in ev["adoption_runs"] if r.get("name") != name]


def selftest(_args):
    """Run positive and negative controls of the evidence validator against this tree."""
    import tempfile
    with tempfile.TemporaryDirectory(prefix="release-step-selftest-", dir=ROOT) as td:
        for name, marker in REQUIRED_OUTPUT.items():
            original = STEPS[name]
            try:
                STEPS[name] = ([sys.executable, "-c", "print('completed without evidence')"], ROOT, True)
                result = run_step(name, td)
                assert result["status"] == "FAIL" and result["missing_output"] == list(marker)
                STEPS[name] = ([sys.executable, "-c", f"print({chr(10).join(marker)!r})"], ROOT, True)
                assert run_step(name, td)["status"] == "PASS"
            finally:
                STEPS[name] = original
    print("  release step controls: zero-evidence exits are rejected; required results pass")
    with tempfile.TemporaryDirectory(prefix="release-acceptance-selftest-") as td:
        cargo = Path(td) / "cargo"
        cargo.write_text("#!/bin/sh\nfor arg in \"$@\"; do last=$arg; done\n"
                         "printf '%s\\n' \"$last\" >> \"$CALLS\"\n"
                         "printf 'test %s ... ok\\n' \"$last\"\n"
                         "echo 'test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out'\n")
        cargo.chmod(0o755)
        calls = Path(td) / "calls"
        env = dict(os.environ, PATH=td + os.pathsep + os.environ.get("PATH", ""),
                   TMPDIR=td, CALLS=str(calls))
        expected = ["server_prove_block1_roundtrip_prod_fri",
                    "mainnet_fold_vk_pin_matches_the_circuit",
                    "regtest_fold_vk_pin_matches_the_circuit"]
        for args, wanted in [((), expected), (("--daemon-only",), expected[:1])]:
            calls.write_text("")
            result = subprocess.run(["bash", "ci/release_acceptance.sh", *args], cwd=ROOT,
                                    env=env, capture_output=True, text=True)
            assert result.returncode == 0, (args, result.stdout, result.stderr)
            assert calls.read_text().splitlines() == wanted, (args, calls.read_text())
    print("  release acceptance controls: full mode runs three tests; record mode runs only the daemon")
    src, vk, build = source_info(), vk_info(), build_info()
    src["release_scope"] = list(RELEASE_TREES)
    src["release_trees_hash"] = release_trees_hash(src["head"])
    art = artifacts_at(src["head"])
    good = {"layout": "monorepo", "node_repo": "Specie monorepo", "node_commit": src["head"], "node_commit_date": "2026-09-14", "produced_utc": "2026-09-14T00:00:00Z",
            "specie_commit": src["head"],
            "vendored": {"export_version": build["export_version"], "spec_version": build["spec_version"],
                         "fold_vk_sha256_mainnet": vk["mainnet"]["fold_vk_sha256"], "fold_vk_sha256_regtest": vk["regtest"]["fold_vk_sha256"]},
            "conformance_sha256": dict(art["kats"]),
            "kat_runs": [{"file": f, "passed": 3, "failed": 0, "log_sha256": "b" * 64} for f in REQUIRED_KATS],
            "cap_vectors_executed": REQUIRED_CAP_VECTORS,
            "adoption_runs": [dict({"name": n, "passed": 2, "failed": 0, "log_sha256": "e" * 64},
                                   **({"write_fault_checkpoint": "new", "corruption_outcome": "reindex"} if n == "storage_fault_recovery" else {}))
                              for n in REQUIRED_ADOPTION_RUNS],
            "receipt_after_reorg": {"network": "regtest", "receipts_before": [{"height": 1, "rc": 0, "out_id": "c" * 64}],
                                    "reorg": {"depth": 2}, "receipts_after": [{"height": 1, "rc": 0, "out_id": "c" * 64}],
                                    "negatives": [{"case": "height_ge_count", "rc": 7}, {"case": "recent_header_old_height", "rc": 9}],
                                    "log_sha256": "d" * 64},
            "receipt_provenance": {"mode": "fresh_run"}}
    assert validate_node_evidence(good, src["head"], art) == [], validate_node_evidence(good, src["head"], art)
    print("  positive control: a complete evidence file validates")
    with tempfile.TemporaryDirectory(prefix="receipt-record-selftest-", dir=ROOT) as td:
        directory = Path(td)
        cap_ev = copy.deepcopy(good)
        log = directory / "receipt_after_reorg.log"
        log.write_text("executed receipt proof\n")
        cap_ev["receipt_after_reorg"]["log_sha256"] = sha256_file(log)
        (directory / "receipt_after_reorg.json").write_text(json.dumps(cap_ev["receipt_after_reorg"]))
        (directory / "ctest.xml").write_text(
            f'<testsuite><testcase name="{receipt_capture.TEST}" status="run"/></testsuite>')
        _, file_hashes = receipt_capture.receipt_files(directory)
        manifest = directory / "receipt-run.json"
        record = {"schema": receipt_capture.SCHEMA, "test": receipt_capture.TEST, "ctest_exit": 0,
                  "source_head": src["head"], "release_trees_sha256": release_trees_hash(src["head"]),
                  "fold_vk_main_sha256": sha256_at(src["head"], "conformance/mainnet/fold_vk.bin"),
                  "fold_vk_regtest_sha256": sha256_at(src["head"], "conformance/regtest/fold_vk.bin"),
                  "receipt_exe_sha256": "a" * 64, "proverd_sha256": "b" * 64,
                  "fold_lib_sha256": "c" * 64, "files_sha256": file_hashes}
        manifest.write_text(json.dumps(record))
        cap_ev["receipt_provenance"] = {"mode": "full_gate_capture",
                                         "manifest_file": os.path.relpath(manifest, ROOT),
                                         "manifest_sha256": sha256_file(manifest)}
        assert validate_node_evidence(cap_ev, src["head"], art) == []
        (directory / "ctest.xml").write_text(
            f'<testsuite><testcase name="{receipt_capture.TEST}" status="notrun"><skipped/></testcase></testsuite>')
        assert any("receipt capture" in x for x in validate_node_evidence(cap_ev, src["head"], art))
        (directory / "ctest.xml").write_text(
            f'<testsuite><testcase name="{receipt_capture.TEST}" status="run"/></testsuite>')
        record["fold_vk_regtest_sha256"] = "f" * 64
        manifest.write_text(json.dumps(record))
        cap_ev["receipt_provenance"]["manifest_sha256"] = sha256_file(manifest)
        assert any("regtest VK" in x for x in validate_node_evidence(cap_ev, src["head"], art))
        print("  receipt capture controls: matching archive accepted; skip and stale VK rejected")
    with tempfile.TemporaryDirectory(prefix="formal-evidence-selftest-") as td:
        log_path = os.path.join(td, "formal-audit-logs.tar.gz")
        with open(log_path, "wb") as f: f.write(b"formal audit test log")
        evidence_path = os.path.join(td, "formal-audit-evidence.json")
        fev = {"schema": 2, "release_scope": list(RELEASE_TREES), "audit_commit": src["head"], "formal_tree": git("rev-parse", f"{src['head']}:formal"),
               "release_trees_hash": release_trees_hash(src["head"]), "verdict": "GREEN",
               "log_file": os.path.basename(log_path), "log_sha256": sha256_file(log_path)}
        frec = {"source": {"head": src["head"], "release_scope": list(RELEASE_TREES)}}
        assert validate_formal_evidence(fev, frec, evidence_path) == []
        narrower = dict(fev, release_scope=[t for t in RELEASE_TREES if t != "node"])
        assert any("release scope" in x for x in validate_formal_evidence(narrower, frec, evidence_path))
        s3 = dict(fev, schema=3, corpus_stamp="e" * 64, carried=2,
                  lanes=[{"cmd": "ci/lean/validate_refchain_tip.sh ", "stamp": "f" * 64,
                          "verdict": "PASS", "carried_from": src["head"]}])
        assert validate_formal_evidence(s3, frec, evidence_path) == [], validate_formal_evidence(s3, frec, evidence_path)
        print("  positive control: schema-3 evidence with a carried lane validates")
        bad_carry = dict(s3); bad_carry.pop("corpus_stamp")
        assert any("corpus stamp" in x for x in validate_formal_evidence(bad_carry, frec, evidence_path))
        bad_lanes = dict(s3, lanes={"not": "a list"})
        assert any("must be a list" in x for x in validate_formal_evidence(bad_lanes, frec, evidence_path))
        assert any("schema-2 or schema-3" in x for x in validate_formal_evidence(dict(fev, schema=4), frec, evidence_path))
        print("  negative controls: a carried verdict with no corpus stamp, a malformed lanes field, and schema 4 all refuse")
        node_path = os.path.join(td, "node-evidence.json")
        with open(node_path, "w") as f: json.dump(good, f)
        release_rec = {"tag": "formal-selftest", "created_utc": "2026-10-24T00:00:00Z", "source": src,
                       "vk": vk, "build": build, "steps": {}, "mutation_matrices": {},
                       "node_evidence": {"status": "PASS", "file": os.path.relpath(node_path, ROOT),
                                         "sha256": sha256_file(node_path)},
                       "formal_audit": {"required": False, "status": "NOT_RUN"}}
        finish_record(release_rec, td)
        with open(evidence_path, "w") as f: json.dump(fev, f)
        assert attach_formal(argparse.Namespace(tag="formal-selftest", out=td, formal_evidence=evidence_path)) == 0
        for word in ("CONDITIONAL", "INCOMPLETE"):
            cond = dict(fev, verdict=word)
            with open(evidence_path, "w") as f: json.dump(cond, f)
            assert attach_formal(argparse.Namespace(tag="formal-selftest", out=td, formal_evidence=evidence_path)) == 0
            attached = json.load(open(os.path.join(td, "RELEASE-RECORD.json")))
            assert attached["formal_audit"]["status"] == word and attached["verdict"] == "COMPLETE", (word, attached)
        print("  formal attachment: CONDITIONAL and INCOMPLETE both attach without claiming green")
        red = dict(fev, verdict="FAILED")
        with open(evidence_path, "w") as f: json.dump(red, f)
        assert attach_formal(argparse.Namespace(tag="formal-selftest", out=td, formal_evidence=evidence_path)) == 0
        attached = json.load(open(os.path.join(td, "RELEASE-RECORD.json")))
        assert attached["formal_audit"]["status"] == "FAILED" and attached["verdict"] == "COMPLETE"
        assert validate(argparse.Namespace(record=os.path.join(td, "RELEASE-RECORD.json"))) == 0
        with open(node_path, "a") as f: f.write("changed")
        assert validate(argparse.Namespace(record=os.path.join(td, "RELEASE-RECORD.json"))) == 1
        with open(node_path, "w") as f: json.dump(good, f)
        print("  node attachment control: changed evidence file rejected by record validation")
        bad = dict(fev, release_trees_hash="0" * 64)
        assert any("production trees" in x for x in validate_formal_evidence(bad, frec, evidence_path))
        bad = dict(fev, formal_tree="0" * 40)
        assert any("formal_tree" in x for x in validate_formal_evidence(bad, frec, evidence_path))
        with open(log_path, "ab") as f: f.write(b"changed")
        assert any("log digest" in x for x in validate_formal_evidence(fev, frec, evidence_path))
        assert validate(argparse.Namespace(record=os.path.join(td, "RELEASE-RECORD.json"))) == 1
        print("  formal evidence controls: matching commit/trees/log PASS; changed production, model or log rejected")
    with tempfile.TemporaryDirectory(prefix="verus-evidence-selftest-") as td:
        vlog_path = os.path.join(td, "verus.log")
        vlog_good = (
            "SUITE: formal/verus/base_fee\n"
            "DIFFERENTIAL TESTS: formal/verus/diff_tests\n"
            "test result: ok. 12 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out\n"
            "ALL 13 VERUS SUITES PASSED\n"
        )
        with open(vlog_path, "w") as f:
            f.write(vlog_good)
        vev_path = os.path.join(td, "verus-evidence.json")
        vev = {
            "schema": 1, "command": VERUS_RUNNER, "with_diff_tests": True,
            "release_scope": list(RELEASE_TREES), "verus_commit": src["head"],
            "verus_tree": git("rev-parse", f"{src['head']}:formal/verus"),
            "relayer_tree": git("rev-parse", f"{src['head']}:relayer"),
            "release_trees_hash": release_trees_hash(src["head"]),
            "suites": ["base_fee"], "verdict": "PASS",
            "log_file": os.path.basename(vlog_path), "log_sha256": sha256_file(vlog_path),
        }
        vrec = {"source": {"head": src["head"], "release_scope": list(RELEASE_TREES)}}
        assert validate_verus_evidence(vev, vrec, vev_path) == [], validate_verus_evidence(vev, vrec, vev_path)
        assert any(VERUS_RUNNER in x for x in validate_verus_evidence(dict(vev, with_diff_tests=False), vrec, vev_path))
        assert any("release scope" in x for x in validate_verus_evidence(
            dict(vev, release_scope=[t for t in RELEASE_TREES if t != "node"]), vrec, vev_path))
        assert any("production trees" in x for x in validate_verus_evidence(
            dict(vev, release_trees_hash="0" * 64), vrec, vev_path))
        assert any("verus_tree" in x for x in validate_verus_evidence(
            dict(vev, verus_tree="0" * 40), vrec, vev_path))
        assert any("relayer tree" in x for x in validate_verus_evidence(
            dict(vev, relayer_tree="0" * 40), vrec, vev_path))
        no_diff_log = os.path.join(td, "verus-nodiff.log")
        with open(no_diff_log, "w") as f:
            f.write("ALL 13 VERUS SUITES PASSED\n")
        assert any("diff_tests" in x for x in validate_verus_evidence(
            dict(vev, log_file=os.path.basename(no_diff_log), log_sha256=sha256_file(no_diff_log)),
            vrec, vev_path))
        node_path = os.path.join(td, "node-evidence.json")
        with open(node_path, "w") as f:
            json.dump(good, f)
        release_rec = {
            "tag": "verus-selftest", "created_utc": "2026-10-24T00:00:00Z", "source": src,
            "vk": vk, "build": build, "steps": {}, "mutation_matrices": {},
            "node_evidence": {"status": "PASS", "file": os.path.relpath(node_path, ROOT),
                              "sha256": sha256_file(node_path)},
            "formal_audit": {"required": False, "status": "NOT_RUN", "runner": "ci/formal_audit.sh"},
            "verus": {"required": False, "status": "NOT_RUN", "runner": VERUS_RUNNER},
        }
        assert finish_record(release_rec, td) == 0
        rec_path = os.path.join(td, "RELEASE-RECORD.json")
        assert json.load(open(rec_path))["verus"]["status"] == "NOT_RUN"
        assert "- verus: **NOT_RUN**" in open(os.path.join(td, "RELEASE-RECORD.md")).read()
        assert validate(argparse.Namespace(record=rec_path)) == 0
        with open(vev_path, "w") as f:
            json.dump(vev, f)
        assert attach_verus(argparse.Namespace(tag="verus-selftest", out=td, verus_evidence=vev_path)) == 0
        attached = json.load(open(rec_path))
        assert attached["verus"]["status"] == "PASS" and attached["verdict"] == "COMPLETE"
        assert validate(argparse.Namespace(record=rec_path)) == 0
        vfail = dict(vev, verdict="FAIL")
        with open(vev_path, "w") as f:
            json.dump(vfail, f)
        assert attach_verus(argparse.Namespace(tag="verus-selftest", out=td, verus_evidence=vev_path)) == 0
        attached = json.load(open(rec_path))
        assert attached["verus"]["status"] == "FAIL" and attached["verdict"] == "COMPLETE"
        assert validate(argparse.Namespace(record=rec_path)) == 0
        attached["verus"]["status"] = "PASS"
        json.dump(attached, open(rec_path, "w"))
        assert validate(argparse.Namespace(record=rec_path)) == 1
        attached["verus"]["status"] = "FAIL"
        json.dump(attached, open(rec_path, "w"))
        with open(vlog_path, "a") as f:
            f.write("tampered\n")
        assert any("log digest" in x for x in validate_verus_evidence(vev, vrec, vev_path))
        assert validate(argparse.Namespace(record=rec_path)) == 1
        print("  verus evidence controls: NOT_RUN/PASS/FAIL attach without changing verdict; drift and tampering rejected")
    def mutated(f):
        e = copy.deepcopy(good); f(e); return validate_node_evidence(e, src["head"], art)
    cases = {
        "stale conformance vector": lambda e: e["conformance_sha256"].__setitem__("occupancy_kats.json", "0" * 64),
        "KAT run with a failure": lambda e: e["kat_runs"][2].__setitem__("failed", 1),
        "cap vector not executed": lambda e: e["cap_vectors_executed"].remove("cap_crossing_saturates"),
        "receipt after reorg rc 9": lambda e: e["receipt_after_reorg"]["receipts_after"][0].__setitem__("rc", 9),
        "receipt provenance missing": lambda e: e.pop("receipt_provenance"),
        "wrong VK digest": lambda e: e["vendored"].__setitem__("fold_vk_sha256_regtest", "0" * 64),
        "wrong specie commit": lambda e: e.__setitem__("specie_commit", "f" * 40),
        "wrong node commit": lambda e: e.__setitem__("node_commit", "f" * 40),
        "missing negative": lambda e: e["receipt_after_reorg"].__setitem__("negatives", []),
        "adoption run omitted (placement)": lambda e: _ar_drop(e, "placement_kats"),
        "adoption run with a failure (witness_bundle_v3)": lambda e: _ar(e, "witness_bundle_v3").__setitem__("failed", 1),
        "adoption run with a failure (payload_release_leaf)": lambda e: _ar(e, "payload_release_leaf").__setitem__("failed", 1),
        "storage recovery without the checkpoint reconciliation": lambda e: _ar(e, "storage_fault_recovery").pop("write_fault_checkpoint"),
        "storage corruption not reindexed": lambda e: _ar(e, "storage_fault_recovery").__setitem__("corruption_outcome", "reopen"),
        "stale placement vectors": lambda e: e["conformance_sha256"].__setitem__("placement_kats.json", "1" * 64),
        "stale stream-2 v3 vectors": lambda e: e["conformance_sha256"].__setitem__("witness_bundle_v1.json", "1" * 64),
        "placement vectors not executed": lambda e: e["kat_runs"].__delitem__([r["file"] for r in e["kat_runs"]].index("placement_kats.json")),
    }
    for name, f in cases.items():
        probs = mutated(f)
        assert probs, f"negative control {name!r} was NOT rejected"
        print(f"  negative control: {name} → rejected ({probs[0][:70]})")
    older = git("log", "-1", "--format=%H", "--diff-filter=M", "--", *RELEASE_TREES)
    if older:
        parent = git("rev-parse", f"{older}^")
        assert release_trees_hash(parent) != release_trees_hash(src["head"]), "a commit that modified a release tree must change release_trees_hash"
        assert release_trees_hash(src["head"]) == release_trees_hash(src["head"])
        print(f"  attach gate control: release trees differ across {parent[:10]}..{src['head'][:10]} → an attach from there would be REFUSED")
    tmpl = json.load(open(os.path.join(ROOT, "ci", "node-evidence.template.json")))
    assert validate_node_evidence(tmpl, src["head"], art), "the TEMPLATE must not validate as-is"
    print("  template control: the unfilled template is rejected")
    import tempfile, shutil
    H = "c" * 40
    EXP = ["CONTROL x", "row A", "row B", "row C"]
    def run(base, runner, name, rows, expected_rows=EXP, head=H, problems=None, evidence=None):
        d = os.path.join(base, runner, name); os.makedirs(d)
        rec = {"runner": runner, "head": head, "problems": problems or [],
               "rows": [{"name": n, "verdict": v, "expected": e} for n, v, e in rows], "expected_rows": expected_rows}
        if evidence is not None: rec["evidence_hash"] = evidence
        json.dump(rec, open(os.path.join(d, "matrix.json"), "w"))
    def status(base, runner="fold_release"):
        m = mutation_matrices(H, base=base)[runner]; return m["status"], m.get("missing_rows")
    full = [("CONTROL x", "KILLED", "KILLED"), ("row A", "KILLED", "KILLED"), ("row B", "SURVIVED", "SURVIVED (backstop)"), ("row C", "KILLED", "KILLED")]
    tmp = tempfile.mkdtemp()
    try:
        run(tmp, "fold_release", "01-" + H[:10], full)
        assert status(tmp) == ("PASS", []), status(tmp)
        print("  matrix control: one complete clean run at the commit → PASS")
        b = os.path.join(tmp, "subset"); run(b, "fold_release", "01-" + H[:10], full[:2])
        s, mr = status(b); assert s == "INCOMPLETE" and mr == ["row B", "row C"], (s, mr)
        print("  matrix negative: a subset run alone → INCOMPLETE (missing rows listed)")
        run(b, "fold_release", "02-" + H[:10], [full[0], full[2], full[3]])
        assert status(b) == ("PASS", []), status(b)
        print("  matrix control: two subset runs at the commit that together cover every row → PASS")
        b = os.path.join(tmp, "dirty"); run(b, "fold_release", "01-" + H[:10] + "-dirty", full)
        assert status(b)[0] == "STALE", status(b)
        print("  matrix negative: a -dirty run is not evidence → STALE")
        b = os.path.join(tmp, "legacy"); run(b, "fold_release", "01-" + H[:10], full, expected_rows=None)
        assert status(b)[0] == "INCOMPLETE", status(b)
        print("  matrix negative: a run without its expected row set → INCOMPLETE")
        b = os.path.join(tmp, "wrongverdict"); run(b, "fold_release", "01-" + H[:10], [full[0], full[1], ("row B", "KILLED", "SURVIVED (backstop)"), full[3]])
        m = mutation_matrices(H, base=b)["fold_release"]
        assert m["status"] == "FAIL" and m["failed_rows"] == ["row B"], (m["status"], m.get("failed_rows"))
        print("  matrix negative: a row whose latest observation differs from its expected verdict → FAIL on that row")
        b = os.path.join(tmp, "problems"); run(b, "fold_release", "01-" + H[:10], full)
        run(b, "fold_release", "02-" + H[:10], [full[0], ("row A", "BUILDFAIL", "KILLED"), full[2], full[3]], problems=["row A: BUILDFAIL — not a verdict"])
        s, _ = status(b); m = mutation_matrices(H, base=b)["fold_release"]
        assert s == "FAIL" and m["failed_rows"] == ["row A"], (s, m.get("failed_rows"))
        print("  matrix negative: an unscored row (BUILDFAIL) in the latest run → FAIL on that row")
        b = os.path.join(tmp, "otherhead"); run(b, "fold_release", "01-" + "d" * 10, full, head="d" * 40)
        assert status(b)[0] == "STALE", status(b)
        print("  matrix negative: a run at another commit → STALE")
        b = os.path.join(tmp, "laterfail")
        run(b, "fold_release", "01-" + H[:10], full)
        run(b, "fold_release", "02-" + H[:10], [full[0], ("row A", "SURVIVED", "KILLED")], problems=["row A: UNREVIEWED SURVIVOR — got SURVIVED, expected KILLED"])
        run(b, "fold_release", "03-" + H[:10], [full[0], full[2]])
        m = mutation_matrices(H, base=b)["fold_release"]
        assert m["status"] == "FAIL" and m["failed_rows"] == ["row A"], (m["status"], m.get("failed_rows"))
        print("  matrix negative: full pass, then row A re-run fails, then an unrelated subset passes → FAIL (row A's latest observation)")
        run(b, "fold_release", "04-" + H[:10], [full[0], full[1]])
        assert status(b) == ("PASS", []), status(b)
        print("  matrix control: a later clean re-run of row A resolves it → PASS")
        b = os.path.join(tmp, "controlfail"); run(b, "fold_release", "01-" + H[:10], full)
        run(b, "fold_release", "02-" + H[:10], [("CONTROL x", "SURVIVED", "KILLED")], problems=["CONTROL did not KILL"])
        assert status(b)[0] == "FAIL", status(b)
        print("  matrix negative: a later CONTROL failure is not cleared by the earlier full pass")
        real = git("rev-parse", "HEAD")
        try:
            parent = git("rev-parse", "HEAD~1")
        except subprocess.CalledProcessError:
            # A single-commit repository has no parent; any other commit will do, so write an unreferenced
            # one over the same tree (no branch moves).
            parent = subprocess.run(
                ["git", "-c", "user.name=selftest", "-c", "user.email=selftest@example.invalid",
                 "commit-tree", real + "^{tree}", "-p", real, "-m", "release_record selftest"],
                cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()
        eh_head, eh_parent = evidence_hash("fold_release", real), evidence_hash("fold_release", parent)
        b = os.path.join(tmp, "eh1"); run(b, "fold_release", "01-" + parent[:10], full, head=parent, evidence=eh_head)
        st = mutation_matrices(real, base=b)["fold_release"]["status"]
        assert st == "PASS", f"a run at another commit with the SAME evidence hash must count: {st}"
        print("  matrix control (evidence hash): a run at another commit whose runner evidence trees are identical → counts (PASS)")
        b = os.path.join(tmp, "eh2"); run(b, "fold_release", "01-" + parent[:10], full, head=parent, evidence="0" * 64)
        st = mutation_matrices(real, base=b)["fold_release"]["status"]
        assert st == "STALE", f"a run at another commit with a DIFFERENT evidence hash must not count: {st}"
        print("  matrix negative (evidence hash): a run at another commit whose evidence trees differ → STALE")
        b = os.path.join(tmp, "eh3"); run(b, "fold_release", "01-" + parent[:10], full, head=parent)
        st = mutation_matrices(real, base=b)["fold_release"]["status"]
        assert st == "STALE", f"a run without a recorded evidence hash counts only at its exact commit: {st}"
        print("  matrix negative (evidence hash): a run at another commit with NO recorded hash → STALE (exact-commit only)")
        _ = eh_parent
    finally:
        shutil.rmtree(tmp)
    print("==== release_record selftest: GREEN ====")
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    a = sub.add_parser("assemble"); a.add_argument("--tag", required=True); a.add_argument("--node-evidence"); a.add_argument("--quick", action="store_true")
    a.add_argument("--skip", nargs="*", default=[]); a.add_argument("--out"); a.add_argument("--allow-dirty", action="store_true")
    v = sub.add_parser("validate"); v.add_argument("--record", required=True)
    n = sub.add_parser("validate-node-evidence"); n.add_argument("--file", required=True); n.add_argument("--source", help="the release's source commit (default: HEAD)")
    t = sub.add_parser("attach"); t.add_argument("--tag", required=True); t.add_argument("--node-evidence", required=True); t.add_argument("--out")
    f = sub.add_parser("attach-formal"); f.add_argument("--tag", required=True); f.add_argument("--formal-evidence", required=True); f.add_argument("--out")
    vr = sub.add_parser("attach-verus"); vr.add_argument("--tag", required=True); vr.add_argument("--verus-evidence", required=True); vr.add_argument("--out")
    sub.add_parser("selftest")
    args = ap.parse_args()
    if args.cmd == "assemble": return assemble(args)
    if args.cmd == "validate": return validate(args)
    if args.cmd == "selftest": return selftest(args)
    if args.cmd == "attach": return attach(args)
    if args.cmd == "attach-formal": return attach_formal(args)
    if args.cmd == "attach-verus": return attach_verus(args)
    ev = json.load(open(args.file)); src, vk, build = source_info(), vk_info(), build_info()
    head = git("rev-parse", args.source) if args.source else src["head"]
    probs = validate_node_evidence(ev, head, artifacts_at(head))
    for pr in probs: print("  !! " + pr)
    print("==== node evidence: " + ("VALID" if not probs else f"{len(probs)} problem(s)") + " ====")
    return 0 if not probs else 1


if __name__ == "__main__":
    raise SystemExit(main())
