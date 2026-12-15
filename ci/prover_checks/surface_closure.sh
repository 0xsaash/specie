#!/usr/bin/env bash
# Surface closure for the prover gate: enumerates test harnesses and conformance vectors from disk and
# requires each to be covered by the gate or listed with a reasoned exemption. A harness that no
# gate target reaches, or a vector no checker reads, makes this script fail.
# It complements the node's own surface-closure check and reads the consensus Makefile, ci/gate.sh and
# ci/prover-gate.sh to compute which make targets the gate reaches.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
fail=0

python3 - "$ROOT" <<'PY'
import os, sys, re, sys
root = sys.argv[1]
stv  = os.path.join(root, "node", "consensus")
harness_dir = os.path.join(root, "node", "test", "consensus", "reference")
mk   = open(os.path.join(stv, "Makefile")).read().replace("\\\n", " ").splitlines()  # join \-continuations FIRST

# --- parse the Makefile: target -> (deps, sources compiled by its recipe) ---------------------------------
deps, srcs, cur = {}, {}, None
for line in mk:
    m = re.match(r'^([a-zA-Z][a-zA-Z0-9_.-]*)\s*:(?!=)(.*)$', line)
    if m and not line.startswith('\t'):
        cur = m.group(1)
        deps.setdefault(cur, []).extend(m.group(2).split())
        srcs.setdefault(cur, set())
    elif line.startswith('\t') and cur:
        srcs.setdefault(cur, set()).update(re.findall(r'([A-Za-z0-9_.-]+\.cpp)', line))
    elif not line.strip():
        cur = None

# --- transitive reachability from the gate roots ---------------------------------------------------------
def closure(roots):
    seen, stack = set(), list(roots)
    while stack:
        t = stack.pop()
        if t in seen: continue
        seen.add(t)
        stack.extend(deps.get(t, []))
    return seen
gate_sh = open(os.path.join(root, "ci", "prover-gate.sh")).read()
union_gate = open(os.path.join(root, "ci", "gate.sh")).read()
if "ci/prover-gate.sh" not in union_gate:
    print("  ERROR    ci/gate.sh no longer invokes the prover component gate")
    sys.exit(2)
# Skip make flags before the target name when reading gate commands.
gate_targets = set(re.findall(r'make\s+(?:-\S+\s+)*([a-z][a-z0-9_-]*)', gate_sh))
roots = {"check", "check-engines"} | gate_targets
reach = closure(roots)

# --- EXEMPTIONS: each needs a reason ---------------------------------------------------------------------
EXEMPT = {
 "state_engine_scale.cpp":       "perf benchmark, not a correctness gate (Makefile: 'NOT a gate')",
 "indexed_engine_scale.cpp":     "perf benchmark, not a correctness gate",
 "check_width_invariants.cpp":   "IS in check (guard); listed for clarity",
}

on_disk = sorted(f for f in os.listdir(harness_dir) if f.endswith(".cpp"))
src2tgt = {}
for t, ss in srcs.items():
    for s in ss: src2tgt.setdefault(s, []).append(t)

print("== 1. TEST CLOSURE — every harness reachable from the GATE (check, check-engines, ci/gate.sh) ==")
orphan = 0
for f in on_disk:
    ts = src2tgt.get(f, [])
    if not ts:
        if f in EXEMPT: continue
        print(f"  ORPHAN   {f:<34} no Makefile target compiles it"); orphan += 1; continue
    if not any(t in reach for t in ts):
        if f in EXEMPT:
            print(f"  exempt   {f:<34} {EXEMPT[f]}"); continue
        print(f"  UNGATED  {f:<34} target(s) {ts} not reachable from any gate root"); orphan += 1
print(f"  {len(on_disk)} harnesses, {orphan} unaccounted, {len(EXEMPT)} exempt (with reasons)")

# --- 2. vector closure -----------------------------------------------------------------------------------
conf = os.path.join(root, "conformance")
vectors = sorted(f for f in os.listdir(conf) if f.endswith(".json"))
consumers = []
skip_dirs = {"target", ".git", "worktrees", "vendor", "node_modules", "build", "build-mono"}
for d, dirs, fs in os.walk(root):
    dirs[:] = [name for name in dirs if name not in skip_dirs]
    for f in fs:
        if f.endswith((".rs", ".cpp", ".py", ".sh")):
            try: consumers.append(open(os.path.join(d, f), errors="ignore").read())
            except OSError: pass
blob = "\n".join(consumers)
print("\n== 2. VECTOR CLOSURE — every conformance vector has a consumer ==")
unread = 0
# Reject an almost empty source walk, including one caused by the worktrees skip.
if len(blob) < 100_000:
    print(f"  ERROR    the source walk collected only {len(blob)} bytes — it found essentially no .rs/.cpp/.py/.sh")
    print( "           files. If this ran from inside a nested worktree, the /worktrees/ skip above excluded")
    print( "           the entire tree. Re-run from a checkout whose path does not contain /worktrees/.")
    sys.exit(2)
for v in vectors:
    if v not in blob:
        print(f"  UNREAD   {v:<40} no node/test/checker references it"); unread += 1
print(f"  {len(vectors)} vectors, {unread} unread")

# --- 3. rust test closure (fold) — FILE level, EVERY tier block ---------------------------------------------
FOLD_EXEMPT = {
  # Expensive: each bakes a fold circuit. Measured where noted; run by hand / for a release.
  # Expensive cases are measured and run separately.
  "prove_roundtrip":        "~452s, bakes the fold; consensus_gate already covers the wrap path",
  "block_from_body_multi_io":  "715s measured; multi-in/out shapes covered natively in prover/validity/ block_tx24 tests",
  "aggproof_rule_e2e":         "684s measured; aggproof proof of concept, not a consensus invariant",
  # Targeted regression cases run separately from the routine closure.
  "cabi_empty_repro":       "targeted repro of a fixed C-ABI empty-input panic",
  "depth3_three_blocks_repro": "targeted repro (regtest depth-3 chain)",
  "prove_after_churn_repro":   "targeted repro of a fixed churn-then-prove case",
  "cabi_fuzz_no_panic":     "fuzz lane; run by hand with a round count",
  "pow_blake3_cost_delta":  "measurement, not an assertion gate",
  "gpu_p2_tree":            "needs the `gpu` feature and a CUDA host (cfg-gated out otherwise); cpu_layout gates the same paths on CPU",
  "history_fold":           "on-demand direct-circuit history test; production checks run in bridge_regtest_maturation_fold",
  "release_verify_timing":  "its only test is #[ignore]d (perf/timing harness) — see the manifest row",
  "tier1_chain_release_produce": "its only test is #[ignore]d (the F5 chain-fixture regenerator, run by hand with SPECIE_FOLD_PROD=1) — see the manifest row",
  "class_boundary_prove":   "its only test is #[ignore]d (A8 boundary acceptance: bakes and PROVES a block at\n                            8c-1 segments, ~7 min with the sample cache warm) — see the manifest row",
  "class_boundary_placement_probe": "its only test is #[ignore]d (1.6s diagnostic scan, no bake) — see the\n                            manifest row",
  "bridge_op_slot_cost":    "per-op-slot build+prove COST probe (times lock/register/release to size bridge K) — a measurement, not a correctness gate; the op-slots themselves are gated by bridge_op_from_bundle + the bridge e2e",
}
fold_tests_dir = os.path.join(root, "prover", "fold", "specie-fold", "tests")
fold_tests = sorted(f[:-3] for f in os.listdir(fold_tests_dir) if f.endswith(".rs"))
gate_sh_txt = gate_sh

def gate_lines_with_tier(text):
    depth, full_depths, out = 0, [], []
    for line in text.splitlines():
        # count shell KEYWORDS only: strip quoted strings and comments first (prose says "if the gate…" a lot)
        code = re.sub(r'"[^"]*"|\'[^\']*\'', '""', line)
        code = re.sub(r'(^|\s)#.*$', '', code)
        opens = len(re.findall(r'(?<![A-Za-z0-9_/.-])if\s', code))
        closes = len(re.findall(r'(?<![A-Za-z0-9_/.-])fi(?![A-Za-z0-9_/.-])', code))
        if re.search(r'if\s+\[\s*"\$TIER"\s*=\s*full\s*\]', line):
            full_depths.append(depth + 1)
        depth += opens
        tier = "full" if any(depth >= d for d in full_depths) else "fast"
        out.append((tier, line))
        depth -= closes
        full_depths = [d for d in full_depths if depth >= d]
    assert depth == 0, f"gate.sh if/fi nesting did not balance (depth {depth}) — the tier tracker cannot be trusted"
    return out
tiered = gate_lines_with_tier(gate_sh_txt)
# Scripts the gate CALLS (e.g. a dedicated test helper) run their own `cargo test --test …`; those count at the
# tier of the calling line — a test run only through a helper script is still gated.
expanded = []
for tier, line in tiered:
    expanded.append((tier, line))
    for helper in re.findall(r'ci/([a-z_0-9]+\.sh)', line):
        hp = os.path.join(root, "ci", helper)
        if helper != "gate.sh" and os.path.exists(hp):
            expanded.extend((tier, l) for l in open(hp).read().splitlines())
file_tier = {}          # test file -> set of tiers whose commands name it with --test
ign_sched = []          # (tier, file, filter-or-None) for every command carrying `-- --ignored`
for tier, line in expanded:
    files = re.findall(r"--test\s+([a-z_0-9]+)", line)
    for f in files:
        file_tier.setdefault(f, set()).add(tier)
    if "--ignored" in line and files:
        # cargo's positional filter is a SUBSTRING match on the test name; `--test F -- --ignored` with no filter
        # runs EVERY #[ignore]d fn of F; `--test F filt -- --ignored` runs only those whose name contains `filt`.
        m = re.search(r"--test\s+[a-z_0-9]+\s+(?:--exact\s+)?([a-z_][a-z_0-9]*)?\s*--\s", line)
        filt = m.group(1) if m else None
        for f in files: ign_sched.append((tier, f, filt))
def ignored_fn_tiers(base, fn):
    return {tier for tier, f, filt in ign_sched if f == base and (filt is None or filt in fn)}
# every non-#[ignore]d fn in a file runs when the file is named; a file whose ONLY tests are #[ignore]d is not
# "run" by being named without `--ignored` — closure #4 handles those functions individually.
# OPT-IN tests: named inside a `if [ "${GATE_HEAVY:-0}" = "1" ]; then ... fi` block in gate.sh. The tier
# parse above cannot see that conditional, so without this it reports them as ordinary full-tier coverage —
# claiming a test runs when the default tier SKIPS it. That is the exact blind spot that let
# block_from_body_roundtrip sit in no lane until a review caught it, so it is called out separately.
def optin_tests(text):
    out, otherwise, depth, inblock, in_else = set(), set(), 0, False, False
    for line in text.split("\n"):
        st = line.strip()
        if st.startswith("if ") and "GATE_HEAVY" in st:
            inblock, depth, in_else = True, 1, False; continue
        if inblock:
            if st == "else" and depth == 1:
                in_else = True; continue
            if st.startswith("if "): depth += 1
            elif st in ("fi", "fi;") or st.startswith("fi "):
                depth -= 1
                if depth <= 0: inblock = False; continue
            (otherwise if in_else else out).update(re.findall(r"--test\s+(\S+)", line))
    return out - otherwise
OPTIN = optin_tests(gate_sh_txt)

print("\n== 3. RUST TEST CLOSURE — every fold test FILE run by a gate root (tier from ALL tier blocks) ==")
ungated = 0
for t in fold_tests:
    tiers = file_tier.get(t, set())
    if t in OPTIN:
        print(f"  OPT-IN   {t:<34} ONLY under GATE_HEAVY=1 — the DEFAULT tier does not run it"); continue
    if tiers:
        if "fast" in tiers: continue
        print(f"  gated*   {t:<34} full tier only (PR-to-main + nightly), skipped on plain push"); continue
    if t in FOLD_EXEMPT:
        print(f"  exempt   {t:<34} {FOLD_EXEMPT[t]}"); continue
    print(f"  UNGATED  {t:<34} not in any gate --test list"); ungated += 1
nfull = sum(1 for t in fold_tests if file_tier.get(t) == {"full"})
print(f"  {len(fold_tests)} fold test files, {sum(1 for t in fold_tests if t in file_tier)} gated ({nfull} full-tier only), "
      f"{ungated} unaccounted, {len(FOLD_EXEMPT)} exempt")

# --- 4. #[ignore]d TEST FUNCTION CLOSURE — fold AND prover, against the EXPLICIT MANIFEST ------------------
# Whole-crate / whole-file `cargo test` SKIPS #[ignore]d functions, so a scheduled FILE says nothing about its
# #[ignore]d functions (server_roundtrip is in the full tier; its prod-FRI daemon roundtrip never ran). This
# closure enumerates EVERY #[ignore]d test function in both crates from disk and requires each to be in
# ci/test_manifest.tsv with a disposition it VERIFIES: `lane:<tier>` (named on a `-- --ignored` gate command in
# that tier), `release` (named in ci/release_acceptance.sh), or `exempt` (with a reason; a guard may not be
# exempt). A manifest row with no function on disk is stale and RED; a function with no row is DARK and RED.
def enumerate_tests(tdir):
    fns = []   # (file, fn, ignored)
    for fn_file in sorted(os.listdir(tdir)):
        if not fn_file.endswith(".rs"): continue
        lines = open(os.path.join(tdir, fn_file)).read().splitlines()
        base = fn_file[:-3]
        for i, l in enumerate(lines):
            if not re.match(r'\s*#\[test\]', l): continue
            ignored = any(re.match(r'\s*#\[ignore', lines[k]) for k in range(max(0, i - 3), min(len(lines), i + 4)))
            name = next((m.group(1) for j in range(i + 1, min(i + 6, len(lines)))
                         for m in [re.search(r'\bfn\s+([a-z_0-9]+)', lines[j])] if m), None)
            if name: fns.append((base, name, ignored))
    return fns
crates = {"fold": enumerate_tests(fold_tests_dir), "prover": enumerate_tests(os.path.join(root, "prover", "validity", "tests"))}
manifest = {}
for raw in open(os.path.join(root, "ci", "test_manifest.tsv")).read().splitlines():
    if not raw.strip() or raw.startswith("#"): continue
    crate, key, disp, reason = (raw.split("\t") + ["", "", ""])[:4]
    manifest[(crate, key)] = (disp, reason)
release_sh = open(os.path.join(root, "ci", "release_acceptance.sh")).read()
release_named = set(re.findall(r"[a-z_][a-z_0-9]+", release_sh))
print("\n== 4. #[ignore]d TEST FUNCTION CLOSURE — fold + prover, every function scheduled by name or exempt (ci/test_manifest.tsv) ==")
ign_orphan, seen = 0, set()
for crate, fns in crates.items():
    total, n_ign = len(fns), sum(1 for _, _, ig in fns if ig)
    print(f"  [{crate}] {total} test functions in {len({b for b,_,_ in fns})} files, {n_ign} #[ignore]d")
    for base, fn, ignored in fns:
        if not ignored: continue
        key = f"{base}::{fn}"; seen.add((crate, key))
        row = manifest.get((crate, key))
        if row is None:
            print(f"  DARK     {crate}/{key:<70} #[ignore]d, NOT in the manifest"); ign_orphan += 1; continue
        disp, reason = row
        if disp.startswith("lane:"):
            want = disp[5:]
            have = ignored_fn_tiers(base, fn)
            if want in have: print(f"  gated    {crate}/{key:<70} scheduled by a {want}-tier -- --ignored command"); continue
            print(f"  BAD-LANE {crate}/{key:<70} manifest says {disp} but gate names it in tiers {sorted(have) or 'NONE'}"); ign_orphan += 1
        elif disp == "release":
            if fn in release_named: print(f"  release  {crate}/{key:<70} named in ci/release_acceptance.sh (required by rebake)"); continue
            print(f"  NOT-REL  {crate}/{key:<70} manifest says release but ci/release_acceptance.sh does not name it"); ign_orphan += 1
        elif disp == "exempt":
            if reason.strip(): print(f"  exempt   {crate}/{key:<70} {reason}"); continue
            print(f"  NO-REASON {crate}/{key:<69} exempt without a reason"); ign_orphan += 1
        else:
            print(f"  BAD-DISP {crate}/{key:<70} unknown disposition {disp!r}"); ign_orphan += 1
for (crate, key), (disp, _) in manifest.items():
    if (crate, key) not in seen:
        print(f"  STALE    {crate}/{key:<70} manifest row has no #[ignore]d function on disk"); ign_orphan += 1
print(f"  {sum(1 for f in crates.values() for _,_,ig in f if ig)} #[ignore]d functions, {len(manifest)} manifest rows, {ign_orphan} problems")


# ---------------------------------------------------------------------------------------------------
print("\n== 5. VERIFICATION-LANE CLOSURE — every ci/lean/validate_*.sh is named by a gate root ==")
#
# GROUND TRUTH is the filesystem, as everywhere else here: the lanes on disk, not a registry of them.
lane_roots = {
    "ci/formal_audit.sh": "independent formal audit (not a release prerequisite)",
    "ci/gate.sh": "a gate tier",
    "ci/formal_audit_per_kind.sh": "the opt-in J2 tier (per-fixture non-vacuity lanes; NOT part of the full audit)",
    "ci/formal_audit_production.sh": "the production tier (production-depth lanes; scheduled, NON-GATING — the merge gate is the regtest tier)",
}
# COMMENTED-OUT TEXT IS NOT AN INVOCATION. A plain substring search passes when the call is still
# present but disabled with a leading `#`, which is the most likely way a lane gets switched off — so
# each root is reduced to its NON-COMMENT lines first. This establishes textual presence on a live line,
# not runtime reachability; a line inside a branch that never executes would still count.
def _live_lines(text):
    out = []
    for line in text.splitlines():
        code = line.split("#", 1)[0]
        if code.strip():
            out.append(code)
    return out

root_text = {}
for r in lane_roots:
    try:
        root_text[r] = _live_lines(open(os.path.join(root, r)).read())
    except OSError:
        print(f"  MISSING  {r} — cannot verify lane scheduling against it"); root_text[r] = []
lane_dir = os.path.join(root, "ci", "lean")
lanes = sorted(f for f in os.listdir(lane_dir)
               if f.startswith("validate_") and f.endswith(".sh")) if os.path.isdir(lane_dir) else []
lane_orphan = 0
for lane in lanes:
    rel = f"ci/lean/{lane}"
    named = [r for r, lines in root_text.items() if any(rel in ln for ln in lines)]
    if named:
        print(f"  gated    {rel:<44} named in {', '.join(lane_roots[r] for r in named)}")
    else:
        print(f"  DARK     {rel:<44} on disk but no gate root invokes it on a live line")
        lane_orphan += 1
formal_workflow = os.path.join(root, ".github", "workflows", "formal-audit.yml")
formal_workflow_text = open(formal_workflow).read() if os.path.exists(formal_workflow) else ""
# Without a workflow, the audit must be a documented manual entry point: the script exists and ci/README.md
# says on a live line that it has no workflow and is run by hand.
try:
    ci_readme_lines = _live_lines(open(os.path.join(root, "ci", "README.md")).read())
except OSError:
    ci_readme_lines = []
formal_manual = os.path.exists(os.path.join(root, "ci", "formal_audit.sh")) and any(
    "`bash ci/formal_audit.sh` has no workflow and is run by hand" in ln for ln in ci_readme_lines)
if all(x in formal_workflow_text for x in ("workflow_dispatch:", "schedule:", "bash ci/formal_audit.sh")):
    print("  scheduled ci/formal_audit.sh has independent path, weekly and manual triggers")
elif formal_manual:
    print("  manual   ci/formal_audit.sh is a documented manual entry point (ci/README.md)")
else:
    print("  DARK     ci/formal_audit.sh has no independent workflow entry point")
    lane_orphan += 1
print(f"  {len(lanes)} verification lane(s), {lane_orphan} problem(s)")
if not lanes:
    print("  NOTE     no ci/lean/validate_*.sh on disk — this closure asserts nothing")

print("\n== 6. KAT HARNESS CLOSURE — every formal/kat/run_*.sh harness is gated ==")
#
# The harness NAMES do not match their drivers one-for-one (`run.sh` drives the `dig` harness; `run_sig.sh`
# is gated by its own lane rather than by `validate_kat.sh`), so the mapping below is hand-kept — and
# ASSERTED: a `run_*.sh` with no entry is a problem, so a NEW harness fails this closure until it is either
# gated or exempted with a reason. That is the property that matters; an unmapped driver cannot pass.
kat_driver_harness = {
    "run.sh": "dig", "run_accept.sh": "accept", "run_bridge.sh": "bridge",
    "run_env.sh": "env", "run_exec.sh": "exec", "run_payload.sh": "payload",
    "run_pow.sh": "pow",
}
# a driver gated by its OWN lane rather than through validate_kat.sh
kat_driver_own_lane = {"run_sig.sh": "ci/lean/validate_refchain_sig.sh"}
# NOT harnesses: shared steps and helpers these drivers source, and the mutation drivers, which are
# DISCRIMINATION probes run against a harness by hand rather than agreement harnesses of their own.
kat_not_a_harness = {
    "export_step.sh": "shared export step, sourced by the run_*.sh drivers",
    "corpus_hash.sh": "helper: hashes the built corpus for provenance",
    "build_corpus.sh": "helper: builds the corpus a driver then hashes",
    "verify_clone.sh": "helper: checks a build checkout is usable",
    "mutate_bridge.sh": "DISCRIMINATION probe, run by hand against the bridge harness",
    "mutate_exec.sh": "DISCRIMINATION probe, run by hand against the exec harness",
    "mutate_payload.sh": "DISCRIMINATION probe, run by hand against the payload harness",
    "mutate_pow.sh": "DISCRIMINATION probe, run by hand against the pow harness",
    "mutate_sig.sh": "DISCRIMINATION probe, run by hand against the sig harness",
}
kat_dir = os.path.join(root, "formal", "kat")
rel_text = {r: _live_lines(open(os.path.join(root, r)).read()) for r in lane_roots if os.path.exists(os.path.join(root, r))}
kat_orphan = 0
# the harness names a gate root actually hands to `ci/lean/validate_kat.sh`, parsed rather than searched
kat_named_in_roots = set()
for _lines in rel_text.values():
    for _ln in _lines:
        _m = re.search(r'for\s+_kat\s+in\s+([a-z0-9 _]+);\s*do', _ln)
        if _m:
            kat_named_in_roots |= set(_m.group(1).split())
        _m2 = re.search(r'validate_kat\.sh"?\s+"?([a-z0-9_]+)"?', _ln)
        if _m2 and _m2.group(1) not in ("--print-manifest",):
            kat_named_in_roots.add(_m2.group(1))
drivers = sorted(f for f in os.listdir(kat_dir) if f.endswith(".sh")) if os.path.isdir(kat_dir) else []
for d in drivers:
    if d in kat_not_a_harness and kat_not_a_harness[d]:
        print(f"  helper   {d:<24} {kat_not_a_harness[d]}")
        continue
    if d in kat_driver_own_lane:
        lane = kat_driver_own_lane[d]
        if any(lane in ln for lines in rel_text.values() for ln in lines):
            print(f"  gated    {d:<24} by {lane}, named in a gate root")
        else:
            print(f"  DARK     {d:<24} its lane {lane} is not named by any gate root")
            kat_orphan += 1
        continue
    if d in kat_driver_harness:
        h = kat_driver_harness[d]
        # the harness must be named on a live line of a gate root, AND the lane must know it.
        #
        in_root = h in kat_named_in_roots
        lane_src = open(os.path.join(root, "ci/lean/validate_kat.sh")).read() if os.path.exists(os.path.join(root, "ci/lean/validate_kat.sh")) else ""
        in_lane = f"\n  {h})" in lane_src or f"  {h})" in lane_src
        if in_root and in_lane:
            print(f"  gated    {d:<24} harness '{h}' via ci/lean/validate_kat.sh, named in a gate root")
        elif not in_lane:
            print(f"  DARK     {d:<24} ci/lean/validate_kat.sh has no case for harness '{h}'")
            kat_orphan += 1
        else:
            print(f"  DARK     {d:<24} harness '{h}' is not named on a live line of any gate root")
            kat_orphan += 1
        continue
    print(f"  UNMAPPED {d:<24} a driver this closure does not account for — gate it or exempt it by name")
    kat_orphan += 1
print(f"  {len(drivers)} formal/kat driver(s), {kat_orphan} problem(s)")

sys.exit(1 if (orphan or unread or ungated or ign_orphan or lane_orphan or kat_orphan) else 0)
PY
rc=$?
[ $rc -eq 0 ] && echo "" && echo "==== surface closure: GREEN ====" || { echo ""; echo "==== surface closure: FAILED ===="; }
exit $rc
