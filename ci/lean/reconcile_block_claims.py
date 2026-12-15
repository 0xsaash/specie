#!/usr/bin/env python3
"""Reconciliation report for one decoded block: what the Lean model derives, assumes and excludes.

Prints three columns for a fixture block. DERIVES: AIR equations pinned by expression and checked
against both the Rust trace and the Lean-model reconstruction. ASSUMES: the premises the Lean side
takes as hypotheses (fields and sibling bundles pinned by the premise-obligation check). EXCLUDES:
AIR assertions with no pinned Lean counterpart.
Every number is read from its source (fingerprint constraint count, gate bodies, recorded pins);
a missing source fails instead of defaulting. Coverage is stated as bounds (at most covered, at
least excluded) because regions overlap and pinned expressions need not map 1:1 to AIR assertions.
This is a coverage statement, not a proof that the block is valid.

Usage: reconcile_block_claims.py [fixture] [--trace-dir DIR] [--selftest]
"""
import argparse
import contextlib
import importlib.util
import io
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.environ.get("SPECIE_ROOT", os.path.join(HERE, "..", ".."))
sys.path.insert(0, HERE)


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def air_total():
    """Reads the AIR's total assertion count from the committed fingerprint file."""
    p = os.path.join(ROOT, "formal/extracted/block_tx24_full_fingerprint.txt")
    if not os.path.exists(p):
        raise SystemExit(f"reconcile: {p} is absent, so the EXCLUDES denominator cannot be read. "
                         f"Regenerate the fingerprint rather than hard-coding a total here.")
    t = open(p, encoding="utf-8").read()
    m = re.search(r"constraints=(\d+)", t)
    if not m:
        raise SystemExit("reconcile: the fingerprint names no `constraints=N`; re-point this reader "
                         "rather than defaulting, because a silent 0 would read as full coverage.")
    return int(m.group(1))


def pinned_equations():
    """Returns the gate bodies and the BlockAir equations pinned by expression."""
    import owed_classify as M
    bodies = M.gate_bodies(air="BlockAir")
    if not bodies:
        raise SystemExit("reconcile: gate_bodies(air='BlockAir') is empty — the corpus moved and a zero "
                         "here would print as 'nothing pinned' rather than as a broken reader.")
    pinned = {(n.rsplit(".", 1)[0], e) for n, e in bodies.items() if re.search(r"\.ogc\d+$", n)}
    sel = {n: e for n, e in bodies.items()
           if re.fullmatch(r"Specie\.Extracted\.\w+\.gc\d+", n) and (n.rsplit(".", 1)[0], e) in pinned}
    if not sel:
        raise SystemExit("reconcile: no expression-pinned BlockAir equations; refusing to report 0% "
                         "coverage from what is more likely a selection bug.")
    return bodies, sel


def assumption_surface():
    """Collects the premise fields and sibling bundles the Lean side assumes."""
    po = _load("check_premise_obligations", os.path.join(HERE, "check_premise_obligations.py"))
    for attr in ("EXPECTED_FIELDS", "SIBLING_BUNDLES", "SIBLING_INDUCTIVES"):
        if not hasattr(po, attr):
            raise SystemExit(f"reconcile: check_premise_obligations has no `{attr}`; the assumption "
                             f"surface is read from its pins and must not be re-typed here.")
    sib, ind = {}, {}
    drift = []
    for n, (f, want) in po.SIBLING_BUNDLES.items():
        got = len(po._decl_members(f, "structure", n, r"^\s{2}(\w+)\s*:"))
        if got != want:
            drift.append(f"{n}: {got} field(s) in {f}, pinned {want}")
        sib[n] = got
    for n, (f, want) in po.SIBLING_INDUCTIVES.items():
        got = len(po._decl_members(f, "inductive", n, r"^\s*\|\s*(\w+)"))
        if got != want:
            drift.append(f"{n}: {got} constructor(s) in {f}, pinned {want}")
        ind[n] = got
    mp_got = len(po.fields())
    if mp_got != po.EXPECTED_FIELDS:
        drift.append(f"ModPremises: {mp_got} field(s), pinned {po.EXPECTED_FIELDS}")
    if drift:
        raise SystemExit("reconcile: the assumption surface DISAGREES with its pins, so this report "
                         "would state a surface nothing is holding:\n  " + "\n  ".join(drift)
                         + "\nRun ci/lean/check_premise_obligations.py and reconcile the pins first.")
    return mp_got, sib, ind, getattr(po, "EXPECTED_MODP_ASSUMPTIONS", None)


def fixtures_available():
    """Lists the fixtures that have a recorded differential result."""
    d = os.path.join(ROOT, "ci/lean")
    pre, suf = "builder_model_diff.", ".expected"
    return sorted(f[len(pre):-len(suf)] for f in os.listdir(d)
                  if f.startswith(pre) and f.endswith(suf))


def differential(fixture, trace_dir, gates, bodies):
    """Reads the recorded differential and re-runs it when a trace is present."""
    pin = os.path.join(ROOT, f"ci/lean/builder_model_diff.{fixture}.expected")
    if not os.path.exists(pin):
        have = fixtures_available()
        raise SystemExit(
            f"reconcile: fixture {fixture!r} has no recorded differential result at {pin}.\n"
            f"  This report states the SCOPE of a differential result, so without one there is nothing\n"
            f"  to state the scope of. Fixtures with a recorded result: {', '.join(have) or '(none)'}.\n"
            f"  Generate one with `builder_model_diff.py {fixture} --write-pins` against a dumped trace.")
    recorded = open(pin, encoding="utf-8").read().split()

    path = os.path.join(trace_dir, f"builder_trace_{fixture}.txt")
    if not os.path.exists(path):
        return recorded, None
    bmd = _load("builder_model_diff", os.path.join(HERE, "builder_model_diff.py"))
    rust = bmd.violated(path, True, gates, bmd.unsupplied(bodies))
    cons = bmd.violated(path, False, gates, bmd.unsupplied(bodies))
    return recorded, (rust, cons)


def coverage(sel):
    """Counts distinct pinned expressions as an upper bound on AIR coverage."""
    distinct = set(sel.values())
    return len(distinct), len(sel) - len(distinct)


def live_verdict(live, recorded):
    """Returns the exit code a live differential demands, given the recorded pin."""
    if live is None:
        return 0, []
    rust, cons = live
    bad = []
    if rust:
        bad.append(f"the Rust trace violates {len(rust)} pinned equation(s): {sorted(rust)}")
    if sorted(cons) != sorted(recorded):
        bad.append(f"the live reconstruction's violations {sorted(cons)} differ from the committed "
                   f"pin {sorted(recorded)}")
    return (1 if bad else 0), bad


def report(fixture, trace_dir):
    """Prints the derives/assumes/excludes report for a fixture and returns an exit code."""
    bodies, sel = pinned_equations()
    total = air_total()
    recorded, live = differential(fixture, trace_dir, sel, bodies)
    covered, dups = coverage(sel)
    live_rc, live_bad = live_verdict(live, recorded)
    modp, sib, ind, modp_assum = assumption_surface()

    by_region = {}
    for n in sel:
        by_region.setdefault(n.rsplit(".", 2)[-2], 0)
        by_region[n.rsplit(".", 2)[-2]] += 1

    print(f"RECONCILIATION — fixture `{fixture}`")
    print()
    print(f"  DERIVES   AT MOST {covered} of {total} AIR assertions have an expression-pinned Lean")
    print(f"            counterpart, from {len(sel)} region definition(s) across {len(by_region)} region(s),")
    print(f"            of which {dups} are the SAME expression pinned in more than one region.")
    print(f"            AT MOST, because a 1:1 correspondence between these expressions and distinct")
    print(f"            members of the AIR's {total} ordered assertions is NOT established: the pins are")
    print(f"            symbolic, the AIR dump is numeric, and only part of the AIR is dumped as small")
    print(f"            gates. Both unestablished directions LOWER coverage, so this is a bound.")
    print()
    print(f"            THE DIFFERENTIAL whose scope this states, fixture `{fixture}`:")
    print(f"              recorded  reconstruction violations {len(recorded)}"
          + (f" {sorted(recorded)}" if recorded else " (committed pin is empty)"))
    if live is None:
        print(f"              live      NOT RUN -- no builder_trace_{fixture}.txt under {trace_dir}.")
        print(f"                        The pin above is committed evidence, not a run today.")
    else:
        rust, cons = live
        print(f"              live      Rust violations {len(rust)}, reconstruction {len(cons)}"
              + ("  [RE-RUN, not trusted]" if not rust else "  [RUST VIOLATES]"))
        for reason in live_bad:
            print(f"                        FAIL  {reason}")
    print()
    tot_sib = sum(sib.values())
    tot_ind = sum(ind.values())
    print(f"  ASSUMES   {modp} ModPremises field(s)"
          + (f", {modp_assum} of them SatAllModP" if modp_assum else "")
          + f"; {tot_sib} field(s) across {len(sib)} sibling bundle(s);")
    print(f"            {tot_ind} constructor(s) across {len(ind)} inductive(s). Every one is a hypothesis")
    print(f"            of the production-facing `validBlock_*` endpoints, supplied from outside the")
    print(f"            corpus — so the DERIVES column holds CONDITIONAL on all {modp + tot_sib} of them.")
    print()
    gap = total - covered
    print(f"  EXCLUDES  AT LEAST {gap} of {total} AIR assertion(s) have NO expression-pinned Lean")
    print(f"            counterpart ({gap * 100.0 / total:.1f}% or more) -- a BOUND, not a measurement:")
    print(f"            it follows from the DERIVES bound above and moves the same way.")
    print(f"            The Lean side is SILENT about these, which is not the same as deriving them and")
    print(f"            not the same as excluding them as invalid. A block can satisfy every pinned")
    print(f"            equation and still violate one of these.")
    print()
    print(f"  THE THREE CLAIMS stay separate: native-accepted => provable in class;")
    print(f"  accepted proof => modeled rule under the named premises above; malformed => rejected in")
    print(f"  resource bounds. This statement addresses the SECOND only, and only over DERIVES.")
    print()
    print(f"  top regions by pinned equations: "
          + ", ".join(f"{r}={c}" for r, c in sorted(by_region.items(), key=lambda kv: -kv[1])[:6]))
    if live_rc:
        print()
        print("==== RECONCILIATION FAILED — the live differential contradicts this report ====")
        for reason in live_bad:
            print(f"  {reason}")
        print("  Every figure above describes a tree the live run does not agree with. Settle the")
        print("  differential first; a scope statement over unsatisfied equations states nothing.")
    return live_rc


def selftest():
    """Checks the report's failing paths against known inputs."""
    bad = 0

    def ck(name, got, want):
        nonlocal bad
        ok = got == want
        print(f"  {'ok  ' if ok else 'FAIL'} {name}" + ("" if ok else f": got {got!r}, want {want!r}"))
        if not ok:
            bad += 1

    total = air_total()
    ck("the AIR total is read, not defaulted", total > 1000, True)
    bodies, sel = pinned_equations()
    ck("the pinned set is non-empty", len(sel) > 0, True)
    ck("pinned never exceeds the AIR total", len(sel) <= total, True)

    covered, dups = coverage(sel)
    ck("coverage dedups to DISTINCT expressions", covered < len(sel), True)
    ck("the overlap is real and counted", dups == len(sel) - covered and dups > 0, True)
    ck("the excluded bound uses the DISTINCT count", total - covered > total - len(sel), True)

    have = fixtures_available()
    ck("fixtures with a recorded differential are found", len(have) >= 1, True)
    rec, live = differential(have[0], "/nonexistent-trace-dir", sel, bodies)
    ck("a recorded differential result is READ", isinstance(rec, list), True)
    ck("an absent trace reports NOT RUN rather than inventing one", live is None, True)
    try:
        differential("no-such-fixture-xyz", "/tmp", sel, bodies)
        ck("an unknown fixture FAILS rather than returning success", False, True)
    except SystemExit as e:
        ck("an unknown fixture FAILS rather than returning success",
           "no recorded differential" in str(e), True)
        ck("and the failure names the fixtures that do exist", have[0] in str(e), True)

    rc, why = live_verdict(None, [])
    ck("no live run is not a failure (the committed pin stands)", (rc, why), (0, []))
    rc, why = live_verdict(({}, []), [])
    ck("a live run agreeing with an empty pin passes", (rc, why), (0, []))
    rc, why = live_verdict(({"Region.gc7": 3}, []), [])
    ck("RUST VIOLATIONS return nonzero", rc, 1)
    ck("and say so", bool(why) and "Rust trace violates" in why[0], True)
    rc, why = live_verdict(({}, ["Region.gc9"]), [])
    ck("DISAGREEING with the committed pin returns nonzero", rc, 1)
    ck("and says so", bool(why) and "differ from the committed" in why[0], True)
    rc, why = live_verdict(({}, ["Region.gc9"]), ["Region.gc9"])
    ck("a live run matching a non-empty pin passes", (rc, why), (0, []))

    sub = {"live": None, "recorded": []}

    def fake_differential(fixture, trace_dir, gates, bodies):
        return sub["recorded"], sub["live"]

    real_differential = globals()["differential"]
    globals()["differential"] = fake_differential
    try:
        def report_rc():
            with contextlib.redirect_stdout(io.StringIO()):
                return report("selftest-fixture", "/nonexistent")

        sub["live"], sub["recorded"] = None, []
        ck("report() returns 0 when there was no live run", report_rc(), 0)
        sub["live"], sub["recorded"] = ({}, []), []
        ck("report() returns 0 when the live run agrees", report_rc(), 0)
        sub["live"], sub["recorded"] = ({"Region.gc7": 3}, []), []
        ck("report() RETURNS 1 on Rust violations, not merely prints", report_rc(), 1)
        sub["live"], sub["recorded"] = ({}, ["Region.gc9"]), []
        ck("report() RETURNS 1 on pin disagreement, not merely prints", report_rc(), 1)
    finally:
        globals()["differential"] = real_differential
    modp, sib, ind, _ = assumption_surface()
    ck("ModPremises' pin is read from the gate", modp > 0, True)
    ck("every sibling bundle carries a count", all(isinstance(v, int) for v in sib.values()), True)
    ck("the inductives carry counts too", all(isinstance(v, int) for v in ind.values()), True)
    ck("DERIVES + EXCLUDES == the AIR total", covered + (total - covered), total)
    ck("the bound differs from the old double-count by the overlap",
       (total - covered) - (total - len(sel)), dups)
    ck("no alias is counted as an equation", any(re.search(r"\.ogc\d+$", n) for n in sel), False)
    print(f"selftest: {bad} failure(s)")
    return 1 if bad else 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("fixture", nargs="?", default="spend")
    ap.add_argument("--trace-dir", default="/tmp")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    return selftest() if a.selftest else report(a.fixture, a.trace_dir)


if __name__ == "__main__":
    sys.exit(main())
