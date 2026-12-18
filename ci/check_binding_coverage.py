#!/usr/bin/env python3
"""Check the evidence claims and tiers in ci/binding_coverage.tsv.

Each row names a binding and claims up to three kinds of evidence. Registered (R): a marker, connect
substring or helper exists in the fold sources or tests. Scheduled/executed (S, E): the named fold
test exists, is not an unscheduled #[ignore], sits in a gate lane, and has a passing execution
record on disk. Mutation (m, M): the named mutant row exists and expects the stated verdict, and a
local run demonstrated it. Prints a tier string per binding and exits 1 if any claim fails.
S is not E, and m is not M: configured is weaker than demonstrated.
"""

import glob
import importlib.util
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FOLD_TESTS = os.path.join(ROOT, "prover", "fold", "specie-fold", "tests")
FOLD_SRC = os.path.join(ROOT, "prover", "fold", "specie-fold", "src")


def strip_comments(src):
    return "\n".join(l.split("//", 1)[0] for l in src.splitlines())


def classed_body():
    src = strip_comments(open(os.path.join(FOLD_SRC, "canonicity.rs")).read())
    i = src.find("pub fn build_cyclic_ivc_canonicity_classed(")
    j = src.find("builder.try_build_with_options", i)
    return src[i:j]


def helper_body(fn):
    for f in ("gadgets.rs", "testkit.rs"):
        src = strip_comments(open(os.path.join(FOLD_SRC, f)).read())
        i = src.find(f"pub fn {fn}(")
        if i >= 0:
            after = src[i + 1:]
            j = after.find("\npub fn ")
            return after[: j if j >= 0 else len(after)]
    return None


def testkit_src():
    return strip_comments(open(os.path.join(FOLD_SRC, "testkit.rs")).read())


def check_registered(spec):
    kind, _, arg = spec.partition(":")
    if kind == "marker":
        for f in glob.glob(os.path.join(FOLD_TESTS, "*.rs")):
            if arg in open(f).read():
                return True, f"marker in {os.path.basename(f)}"
        return False, "marker not found in fold tests"
    if kind == "connect":
        if arg in classed_body():
            return True, "in the classed fold body"
        if arg in testkit_src():
            return True, "in testkit (composed wrap)"
        return False, "substring not in the classed body or testkit"
    if kind == "helper":
        fn, _, sub = arg.partition("|")
        body = helper_body(fn)
        if body is None:
            return False, f"helper {fn} not found"
        return (sub in body), (f"in {fn}" if sub in body else f"substring not in {fn}")
    return False, f"unknown registered kind {kind!r}"


def test_fns():
    """Map each (fold test file, test function) to whether it is marked #[ignore]."""
    out = {}
    for f in sorted(glob.glob(os.path.join(FOLD_TESTS, "*.rs"))):
        lines = open(f).read().splitlines()
        base = os.path.basename(f)[:-3]
        for i, l in enumerate(lines):
            if not re.match(r"\s*#\[test\]", l):
                continue
            ignored = any(re.match(r"\s*#\[ignore", lines[k]) for k in range(max(0, i - 3), min(len(lines), i + 4)))
            for j in range(i + 1, min(i + 6, len(lines))):
                m = re.search(r"\bfn\s+([a-z_0-9]+)", lines[j])
                if m:
                    out[(base, m.group(1))] = ignored
                    break
    return out


def gated_files():
    """Return the fold test files that the prover gate lanes run."""
    union = open(os.path.join(ROOT, "ci", "gate.sh")).read()
    assert "ci/prover-gate.sh" in union, "the monorepo gate no longer invokes the prover component"
    gate = open(os.path.join(ROOT, "ci", "prover-gate.sh")).read()
    text = gate
    for helper in set(re.findall(r"ci/([a-z_0-9]+\.sh)", gate)):
        p = os.path.join(ROOT, "ci", helper)
        if helper != "gate.sh" and os.path.exists(p):
            text += "\n" + open(p).read()
    return set(re.findall(r"--test\s+([a-z_0-9]+)", text))


def manifest_scheduled():
    rows = set()
    p = os.path.join(ROOT, "ci", "test_manifest.tsv")
    for raw in open(p).read().splitlines():
        if raw.strip() and not raw.startswith("#"):
            crate, key, disp = (raw.split("\t") + ["", "", ""])[:3]
            if crate == "fold" and disp != "exempt":
                rows.add(key)
    return rows


def check_consensus_coverage_citations(gated):
    """Resolve every file::fn citation in prover/validity/tests/consensus_coverage.rs `negative:` legs."""
    cov_path = os.path.join(ROOT, "prover", "validity", "tests", "consensus_coverage.rs")
    if not os.path.exists(cov_path):
        return 0, ["prover/validity/tests/consensus_coverage.rs is missing"]
    all_tests = {}
    search_roots = [
        ("validity_tests", os.path.join(ROOT, "prover", "validity", "tests")),
        ("validity_src", os.path.join(ROOT, "prover", "validity", "src")),
        ("fold_tests", FOLD_TESTS),
        ("fold_src", FOLD_SRC),
    ]
    for kind, base_dir in search_roots:
        for dirpath, _, filenames in os.walk(base_dir):
            for fname in sorted(filenames):
                if not fname.endswith(".rs"):
                    continue
                mod = fname[:-3]
                lines = open(os.path.join(dirpath, fname)).read().splitlines()
                for i, l in enumerate(lines):
                    if not re.match(r"\s*#\[test\]", l):
                        continue
                    ignored = any(
                        re.match(r"\s*#\[ignore", lines[k])
                        for k in range(max(0, i - 3), min(len(lines), i + 4))
                    )
                    for j in range(i + 1, min(i + 6, len(lines))):
                        m = re.search(r"\bfn\s+([a-z_0-9]+)", lines[j])
                        if m:
                            all_tests[(mod, m.group(1))] = (kind, ignored)
                            break
    val_sweep = set()
    sweep_table = os.path.join(ROOT, "ci", "validity_tests.tsv")
    excluded_val = set()
    if os.path.exists(sweep_table):
        for raw in open(sweep_table).read().splitlines():
            if raw.strip() and not raw.startswith("#"):
                parts = raw.rstrip("\n").split("\t")
                if parts:
                    excluded_val.add(parts[0])
    for fname in os.listdir(os.path.join(ROOT, "prover", "validity", "tests")):
        if fname.endswith(".rs") and fname[:-3] not in excluded_val:
            val_sweep.add(fname[:-3])
    all_scheduled = set()
    manifest = os.path.join(ROOT, "ci", "test_manifest.tsv")
    if os.path.exists(manifest):
        for raw in open(manifest).read().splitlines():
            if raw.strip() and not raw.startswith("#"):
                _, key, disp = (raw.split("\t") + ["", "", ""])[:3]
                if disp != "exempt":
                    all_scheduled.add(key)
    src = open(cov_path).read()
    refs = []
    for m in re.finditer(r'negative:\s*"([^"]*)"', src):
        for ref in re.findall(r"\b([a-z][a-z0-9_]*)::([a-z][a-z0-9_]*)\b", m.group(1)):
            refs.append(ref)
    probs = []
    for mod, fn in sorted(set(refs)):
        info = all_tests.get((mod, fn))
        if info is None:
            probs.append(f"consensus_coverage.rs: cited negative test `{mod}::{fn}` does not exist as a #[test]")
            continue
        kind, ignored = info
        if ignored and f"{mod}::{fn}" not in all_scheduled:
            probs.append(f"consensus_coverage.rs: cited negative test `{mod}::{fn}` is #[ignore]d and not manifest-scheduled")
            continue
        if kind == "fold_tests" and mod not in gated:
            probs.append(f"consensus_coverage.rs: cited negative test file `{mod}` (fold) is in no gate lane")
        elif kind == "validity_tests" and mod not in gated and mod not in val_sweep:
            probs.append(f"consensus_coverage.rs: cited negative test file `{mod}` (validity) is in no gate lane")
    return len(set(refs)), probs


def load_runner(name):
    p = os.path.join(ROOT, "ci", f"mutants_{name}.py")
    if not os.path.exists(p):
        return None
    sys.path.insert(0, os.path.join(ROOT, "ci"))
    spec = importlib.util.spec_from_file_location(f"mutants_{name}", p)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def execution_record(base, fn):
    """Return the newest (status, head) execution record of a fold test, or None."""
    pat = re.compile(r"^test " + re.escape(fn) + r" \.\.\. (ok|FAILED)", re.M)
    best = None
    cands = glob.glob(os.path.join(ROOT, "ci", "mutants_out", "*", "*", f"00_baseline_guard_{base}__{fn}.log"))
    cands += glob.glob(os.path.join(ROOT, "ci", "test_runs", f"{base}__{fn}*.log"))
    for p in sorted(cands, key=os.path.getmtime):
        m = pat.search(open(p, errors="ignore").read())
        if not m:
            continue
        head = ""
        rev = os.path.join(os.path.dirname(p), "revision.txt")
        if os.path.exists(rev):
            hm = re.search(r"^head: ([0-9a-f]{40})", open(rev).read(), re.M)
            head = hm.group(1)[:10] if hm else ""
        best = (m.group(1), head)
    return best


def latest_local_verdict(runner, row_name):
    runs = sorted(glob.glob(os.path.join(ROOT, "ci", "mutants_out", runner, "*", "matrix.json")))
    for m in reversed(runs):
        try:
            data = json.load(open(m))
        except Exception:
            continue
        for r in data.get("rows", []):
            if r["name"] == row_name:
                return r["verdict"], data.get("head", "")[:10]
    return None, None


def main():
    rows = []
    for raw in open(os.path.join(ROOT, "ci", "binding_coverage.tsv")).read().splitlines():
        if not raw.strip() or raw.startswith("#"):
            continue
        cols = (raw.split("\t") + [""] * 6)[:6]
        rows.append(dict(zip(["family", "binding", "registered", "executed", "mutation", "note"], cols)))
    fns = test_fns()
    gated = gated_files()
    scheduled = manifest_scheduled()
    runners = {}
    problems, tiers = [], []
    sys.path.insert(0, os.path.join(ROOT, "ci"))
    from mutants_lib import expected_verdict  # noqa: E402

    print("== BINDING COVERAGE — R registered · E executed · M mutation-discriminating ==")
    for r in rows:
        tier = []
        ok, why = check_registered(r["registered"])
        if ok:
            tier.append("R")
        else:
            problems.append(f"{r['binding']}: REGISTERED claim failed — {why}")
        if r["executed"] != "NONE":
            all_ok = True
            for ref in r["executed"].split(";"):
                crate, _, key = ref.partition("/")
                base, _, fn = key.partition("::")
                if crate != "fold":
                    problems.append(f"{r['binding']}: executed ref {ref} — only fold/ tests are indexed"); all_ok = False; continue
                if (base, fn) not in fns:
                    problems.append(f"{r['binding']}: executed test {key} does not exist"); all_ok = False; continue
                if fns[(base, fn)] and key not in scheduled:
                    problems.append(f"{r['binding']}: executed test {key} is #[ignore]d and not manifest-scheduled"); all_ok = False; continue
                if base not in gated:
                    problems.append(f"{r['binding']}: executed test file {base} is in no gate lane"); all_ok = False
            if all_ok:
                tier.append("S")
                recs = [execution_record(ref.partition("/")[2].partition("::")[0], ref.partition("::")[2]) for ref in r["executed"].split(";")]
                if recs and all(x and x[0] == "ok" for x in recs):
                    tier.append("E")
                    exec_detail = " [ran @" + ",".join(sorted({x[1] or "?" for x in recs})) + "]"
                else:
                    exec_detail = " [no execution record]"
            else:
                exec_detail = ""
        mut_detail = ""
        if r["executed"] == "NONE": exec_detail = ""
        if r["mutation"] != "NONE":
            spec, _, want = r["mutation"].rpartition("=")
            runner, _, prefix = spec.partition(":")
            mod = runners.get(runner) or load_runner(runner)
            runners[runner] = mod
            if mod is None:
                problems.append(f"{r['binding']}: mutation runner {runner} not found")
            else:
                match = [m for m in mod.MUTANTS if m[0].startswith(prefix)]
                if not match:
                    problems.append(f"{r['binding']}: no row starting with {prefix!r} in mutants_{runner}.py")
                else:
                    exp = expected_verdict(match[0][4] if len(match[0]) > 4 else match[0][3])
                    if exp != want:
                        problems.append(f"{r['binding']}: row {match[0][0]!r} expects {exp}, registry says {want}")
                    else:
                        tier.append("m")
                        v, sha = latest_local_verdict(runner, match[0][0])
                        if v == want:
                            tier.append("M")
                            mut_detail = f" (demonstrated: {v} @{sha})"
                        elif v:
                            mut_detail = f" (last local run: {v} @{sha})"
                            problems.append(f"{r['binding']}: latest local {runner} run says {v}, expected {want}")
                        else:
                            mut_detail = " (configured; no local run)"
        t = "".join(tier)
        tiers.append((r["family"], r["binding"], t))
        print(f"  {t:<5} {r['family']:<20} {r['binding'][:52]:<52} {r['note'][:50]}{exec_detail}{mut_detail}")
    reg_only = [b for _, b, t in tiers if t == "R"]
    n = lambda pred: sum(1 for _, _, t in tiers if pred(t))
    print(f"\n  {len(rows)} bindings — R {n(lambda t: 'R' in t)} · S {n(lambda t: 'S' in t)} · E (executed, record on disk) {n(lambda t: 'E' in t)}"
          f" · m (mutation configured) {n(lambda t: 'm' in t)} · M (mutation DEMONSTRATED locally) {n(lambda t: 'M' in t)}")
    print(f"  scheduled but no execution record: {n(lambda t: 'S' in t and 'E' not in t)} · mutation configured but not demonstrated locally: {n(lambda t: 'm' in t and 'M' not in t)}")
    if reg_only:
        print("  REGISTERED-ONLY (an alarm, not coverage): " + "; ".join(reg_only))
    print("  (S is not E; m is not M. Demonstration lives in ci/mutants_out; the release record requires it at the release commit.)")
    cov_count, cov_probs = check_consensus_coverage_citations(gated)
    problems.extend(cov_probs)
    print(f"  consensus_coverage.rs negative citations: {cov_count} unique test(s) resolved ({len(cov_probs)} problem(s))")
    if problems:
        print("\n==== binding coverage: FAILED ====")
        for p in problems:
            print("  !! " + p)
        return 1
    print("\n==== binding coverage: every claim verified ====")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
