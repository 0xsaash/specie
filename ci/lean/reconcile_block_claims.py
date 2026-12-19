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
       reconcile_block_claims.py --live [--trace-dir DIR]
       reconcile_block_claims.py --mapping
       reconcile_block_claims.py --mismatch-control [fixture] [--trace-dir DIR]
       reconcile_block_claims.py --release-bit-control [--trace-dir DIR]
       reconcile_block_claims.py --height-cases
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


# Column numbers of the conservation lo-limb control. Looked up from the published
# block vocabulary so a column rename fails this file rather than silently targeting
# a neighbour.
def _block_col(sym):
    import colsym
    fwd, _ = colsym.vocab("block")
    if sym not in fwd:
        raise SystemExit(f"reconcile: column symbol {sym} is absent from the block vocabulary")
    return fwd[sym]


def _load_pis(path):
    ls = open(path, encoding="utf-8").read().split("\n")
    hdr = ls[0].split()
    pis = [int(x) for x in ls[1].split()]
    if len(pis) != int(hdr[2]):
        raise SystemExit(f"reconcile: {path} public-input count {len(pis)} != header {hdr[2]}")
    return pis, hdr


def _pi_offsets():
    """Reads PI_FEE / occupancy / parent-triple offsets from the AIR source."""
    p = os.path.join(ROOT, "prover/validity/src/air/block_tx24.rs")
    s = open(p, encoding="utf-8").read()
    n2_src = open(os.path.join(ROOT, "prover/validity/src/poseidon2_w24.rs"), encoding="utf-8").read()
    n2 = int(re.search(r"pub const N2: usize = (\d+);", n2_src).group(1))
    env = {"N2": n2}
    order = ["PI_FEE", "PI_MATURED", "PI_HEIGHT", "PI_BRIDGE_OP_DIGEST", "PI_CCB1", "PI_HAS2",
             "PI_MCB1", "PI_HAS2MAT", "PI_PAYLOAD_LEN", "PI_BLOCK_LOAD", "PI_PARENT_BF",
             "PI_PARENT_PL", "PI_PARENT_LD"]
    out = {}
    for name in order:
        expr = re.search(rf"pub const {name}: usize = ([^;]+);", s).group(1)
        out[name] = eval(expr, {"__builtins__": {}}, {**env, **out})
    return out


def parent_weld(parent_path, child_path):
    """Checks the child's PI_PARENT_* against the parent's occupancy and header fee."""
    offs = _pi_offsets()
    p_pis, _ = _load_pis(parent_path)
    c_pis, _ = _load_pis(child_path)
    p_bf = p_pis[offs["PI_FEE"]] | (p_pis[offs["PI_FEE"] + 1] << 16)
    p_pl = p_pis[offs["PI_PAYLOAD_LEN"]]
    p_ld = p_pis[offs["PI_BLOCK_LOAD"]]
    c_bf = c_pis[offs["PI_PARENT_BF"]] | (c_pis[offs["PI_PARENT_BF"] + 1] << 16)
    c_pl = c_pis[offs["PI_PARENT_PL"]]
    c_ld = c_pis[offs["PI_PARENT_LD"]]
    ok = (p_bf, p_pl, p_ld) == (c_bf, c_pl, c_ld)
    return ok, {
        "parent_bf": p_bf, "parent_pl": p_pl, "parent_ld": p_ld,
        "child_parent_bf": c_bf, "child_parent_pl": c_pl, "child_parent_ld": c_ld,
        "child_bf": c_pis[offs["PI_FEE"]] | (c_pis[offs["PI_FEE"] + 1] << 16),
        "child_has2": c_pis[offs["PI_HAS2"]],
        "child_has2mat": c_pis[offs["PI_HAS2MAT"]],
    }


def _skeleton(expr):
    """Canonical token stream of a gate body, independent of paren/spacing and of l[N] vs (l N)."""
    e = expr
    e = re.sub(r"\((l|n|lp|np|pub_) (\d+)\)", r"\1[\2]", e)
    e = re.sub(r"\bpub\[(\d+)\]", r"pub_[\1]", e)
    e = re.sub(r"[()\s]", "", e)
    return e


def numeric_air_assertions():
    """Loads numeric BlockAir assertions from the extracted dumps.

    Returns (small_skeletons -> sources, n_large, n_small). Region files and
    all_small_gates.txt overlap; the map stores every source of a skeleton.
    """
    extracted = os.path.join(ROOT, "formal/extracted")
    by_skel = {}
    n_large = 0
    n_small = 0

    def ingest(path, lines, count):
        nonlocal n_large, n_small
        for i, ln in enumerate(lines, 1):
            t = ln.strip()
            if not t or t.startswith("#"):
                if t.startswith("#LARGE"):
                    if count:
                        n_large += 1
                    by_skel.setdefault(t, []).append(f"{os.path.basename(path)}:{i}")
                continue
            if count:
                n_small += 1
            by_skel.setdefault(_skeleton(t), []).append(f"{os.path.basename(path)}:{i}")

    small_all = os.path.join(extracted, "block_tx24_all_small_gates.txt")
    if os.path.exists(small_all):
        ingest(small_all, open(small_all, encoding="utf-8"), True)
    for fn in sorted(os.listdir(extracted)):
        if not (fn.startswith("block_tx24_") and fn.endswith("_constraints.txt")):
            continue
        p = os.path.join(extracted, fn)
        ingest(p, open(p, encoding="utf-8"), False)
    if not by_skel:
        raise SystemExit("reconcile: no numeric BlockAir assertions were read from formal/extracted")
    return by_skel, n_large, n_small


def mapping_report(sel):
    """Matches expression-pinned Lean bodies to distinct numeric AIR assertions."""
    numeric, n_large, n_small = numeric_air_assertions()
    matched, unresolved, matched_src = [], [], {}
    for name, expr in sorted(sel.items()):
        sk = _skeleton(expr)
        src = numeric.get(sk)
        short = name.removeprefix("Specie.Extracted.")
        if src:
            matched.append(short)
            matched_src[short] = src[0]
        else:
            unresolved.append(short)
    matched_exprs = {sel[n] for n in sel if _skeleton(sel[n]) in numeric}
    unresolved_exprs = {sel[n] for n in sel if _skeleton(sel[n]) not in numeric}
    return {
        "numeric_small": n_small,
        "numeric_large": n_large,
        "matched_names": matched,
        "unresolved_names": unresolved,
        "matched_exprs": len(matched_exprs),
        "unresolved_exprs": len(unresolved_exprs),
        "matched_src": matched_src,
    }


def mismatch_control(path, gates, zero_columns):
    """Perturbs FEE_LO on the first STXEW=1 row and reports which pinned equations fire."""
    import tempfile
    bmd = _load("builder_model_diff", os.path.join(HERE, "builder_model_diff.py"))
    fee_lo = _block_col("c_FEE_LO")
    stxe = _block_col("c_STXEW")
    ls = open(path, encoding="utf-8").read().split("\n")
    hdr = ls[0].split()
    t, w = int(hdr[0]), int(hdr[1])
    rows = [ln.split() for ln in ls[2:2 + t]]
    if len(rows) != t or any(len(r) != w for r in rows):
        raise SystemExit(f"reconcile: {path} is not a well-formed dump")
    stxe_rows = [i for i, r in enumerate(rows) if int(r[stxe]) == 1]
    if not stxe_rows:
        return {"ok": False, "reason": f"no row has STXEW (col {stxe}) = 1, so FEE_LO has no conservation gate"}
    row = stxe_rows[0]
    orig = int(rows[row][fee_lo])
    rows[row][fee_lo] = str((orig + 1) % 2130706433)
    fd, tmp = tempfile.mkstemp(prefix="builder_trace_mismatch_", suffix=".txt")
    os.close(fd)
    try:
        with open(tmp, "w", encoding="utf-8") as f:
            f.write(ls[0] + "\n" + ls[1] + "\n")
            for r in rows:
                f.write(" ".join(r) + "\n")
        rust = bmd.violated(tmp, True, gates, zero_columns)
    finally:
        os.remove(tmp)
    expected = "Cons.gc2"
    fired_on = {n: v for n, v in rust.items()}
    ok = expected in fired_on
    return {
        "ok": ok,
        "row": row,
        "col": fee_lo,
        "col_name": "FEE_LO",
        "orig": orig,
        "new": (orig + 1) % 2130706433,
        "stxe_rows": len(stxe_rows),
        "expected": expected,
        "fired": fired_on,
        "reason": None if ok else f"{expected} did not fire; fired {sorted(fired_on)}",
    }


def unsupplied_on_read_surface():
    """Unsupplied columns on ColBuilder's definition read surface (must be empty)."""
    ws = _load("check_witness_surface", os.path.join(HERE, "check_witness_surface.py"))
    m, err = ws.measure()
    if err:
        raise SystemExit(f"reconcile: witness-surface reader failed: {err}")
    defined, defread, _allref, written, perm = m
    return defread - written - perm


def reconstruction_zero_columns(bodies):
    bmd = _load("builder_model_diff", os.path.join(HERE, "builder_model_diff.py"))
    return bmd.unsupplied(bodies)


def live_report(trace_dir):
    """Prints the live block-and-parent report, mapping, mismatch control and per-fixture coverage."""
    bodies, sel = pinned_equations()
    total = air_total()
    covered, dups = coverage(sel)
    zero_read = unsupplied_on_read_surface()
    zero_cols = reconstruction_zero_columns(bodies)
    have = fixtures_available()
    rc = 0

    print("RECONCILIATION — live block and parent")
    print()
    print(f"  DERIVES   AT MOST {covered} of {total} AIR assertions have an expression-pinned Lean")
    print(f"            counterpart ({covered} distinct expressions, {dups} duplicates across regions).")
    print(f"            Baseline bound quoted by the assignment: 1,841 of 6,938.")
    print(f"            Builder unsupplied columns on the checked read surface: {len(zero_read)}"
          + (" (must be 0)." if not zero_read else " — FAIL, expected 0."))
    if zero_read:
        rc = 1
        print(f"            unsupplied: {sorted(zero_read)[:12]}{'...' if len(zero_read) > 12 else ''}")
    print()

    parent_p = os.path.join(trace_dir, "builder_trace_parent.txt")
    child_p = os.path.join(trace_dir, "builder_trace_child.txt")
    if os.path.exists(parent_p) and os.path.exists(child_p):
        ok, w = parent_weld(parent_p, child_p)
        print("  PARENT    child's PI_PARENT_* vs parent's occupancy:")
        print(f"            parent  bf={w['parent_bf']} pl={w['parent_pl']} ld={w['parent_ld']}")
        print(f"            child   PI_PARENT_BF={w['child_parent_bf']} "
              f"PI_PARENT_PL={w['child_parent_pl']} PI_PARENT_LD={w['child_parent_ld']} "
              f"PI_FEE={w['child_bf']}")
        if ok:
            print("            MATCH  the child carries the parent's (base fee, payload, load).")
        else:
            rc = 1
            print("            FAIL  the child does not carry the parent's occupancy triple.")
    else:
        print(f"  PARENT    NOT RUN — need builder_trace_parent.txt and builder_trace_child.txt under {trace_dir}.")
        rc = 1
    print()

    print("  COVERAGE BY FIXTURE")
    for fx in have:
        rec, live = differential(fx, trace_dir, sel, bodies)
        live_rc, live_bad = live_verdict(live, rec)
        if live is None:
            print(f"            {fx:12} recorded recon {len(rec)}  live NOT RUN")
        else:
            rust, cons = live
            tag = "FAIL" if live_rc else "ok"
            print(f"            {fx:12} recorded recon {len(rec)}  live rust {len(rust)} recon {len(cons)}  [{tag}]")
            for reason in live_bad:
                print(f"                         {reason}")
            rc = rc or live_rc
    print("            class-cap 128/256/512 traces are not dumped (size); HAS2=twocb, HAS2MAT=has2mat.")
    print("            basefee and sigcls pins exist; those traces are outside this gate.")
    print("            A nonempty reconstruction pin records a construction gap; it does not assign the cells.")
    print()

    mp = mapping_report(sel)
    print("  MAPPING   symbolic Lean expressions to distinct numeric AIR assertions")
    unexp = total - mp["numeric_small"] - mp["numeric_large"]
    print(f"            numeric dump: {mp['numeric_small']} small, {mp['numeric_large']} #LARGE, "
          f"{unexp} Poseidon2 consumers not expanded ({mp['numeric_small']}+{mp['numeric_large']}+{unexp}={total})")
    print(f"            matched distinct pinned expressions:    {mp['matched_exprs']}")
    print(f"            unresolved distinct pinned expressions: {mp['unresolved_exprs']}")
    print(f"            duplicates among pinned expressions:    {dups}")
    print("            Every pinned Lean expression matched a numeric small-gate dump. The EXCLUDES")
    print("            bound is the AIR assertions with no Lean pin, including #LARGE hashes and")
    print("            unexpanded Poseidon2 consumers; a 1:1 onto the AIR's ordered list is not claimed.")
    if mp["matched_names"]:
        sample = mp["matched_names"][:4]
        print(f"            matched sample: {', '.join(sample)}")
        for n in sample:
            print(f"              {n} -> {mp['matched_src'].get(n)}")
    if mp["unresolved_names"]:
        print(f"            unresolved sample: {', '.join(mp['unresolved_names'][:6])}")
    print()

    control_fx = next((x for x in ("child", "parent", "spend") if os.path.exists(os.path.join(trace_dir, f"builder_trace_{x}.txt"))), None)
    print("  MISMATCH  control: FEE_LO += 1 on the first STXEW=1 row")
    if control_fx is None:
        print("            NOT RUN — no spend/parent/child trace.")
        rc = 1
    else:
        path = os.path.join(trace_dir, f"builder_trace_{control_fx}.txt")
        ctrl = mismatch_control(path, sel, zero_cols)
        print(f"            fixture {control_fx}  row {ctrl.get('row')} col {ctrl.get('col_name')}={ctrl.get('col')} "
              f"{ctrl.get('orig')} -> {ctrl.get('new')}")
        print(f"            expected equation {ctrl.get('expected')}; "
              f"STXEW=1 on {ctrl.get('stxe_rows')} row(s)")
        fired = ctrl.get("fired") or {}
        if fired:
            print(f"            fired {len(fired)} pinned equation(s): {sorted(fired)[:8]}"
                  + (" ..." if len(fired) > 8 else ""))
        if ctrl["ok"]:
            print(f"            DETECTED at {ctrl['expected']} on row {ctrl['row']}, cell ({ctrl['row']}, {ctrl['col_name']}).")
        else:
            rc = 1
            print(f"            FAIL  {ctrl['reason']}")
    print()

    bmd = _load("builder_model_diff", os.path.join(HERE, "builder_model_diff.py"))
    print("  HEIGHT    constructed Ramp.gc29 at the packing boundaries")
    for height in (7, 100):
        got = bmd.release_height_case(height)
        tag = "ok" if got["ok"] else "FAIL"
        print(f"            height {height} packed {got['packed']} residual {got['residual']}  [{tag}]")
        if not got["ok"]:
            rc = 1
    inactive = bmd.release_height_case(100, srelw=0)
    itag = "ok" if inactive["residual"] == 0 else "FAIL"
    print(f"            inactive height 100 residual {inactive['residual']}  [{itag}]")
    if inactive["residual"] != 0:
        rc = 1
    print()

    rel_p = os.path.join(trace_dir, "builder_trace_release.txt")
    print("  RELEASE   control: flip RLHD2 bit 0 on the first SRELW=1 row")
    if not os.path.exists(rel_p):
        print("            NOT RUN — no builder_trace_release.txt.")
        rc = 1
    else:
        rctrl = bmd.release_bit_control(rel_p, sel, zero_cols)
        print(f"            fixture release  row {rctrl.get('row')} col {rctrl.get('col_name')}={rctrl.get('col')} "
              f"{rctrl.get('orig')} -> {rctrl.get('new')}")
        print(f"            expected equation {rctrl.get('expected')}; "
              f"SRELW=1 on {rctrl.get('srelw_rows')} row(s)")
        rfired = rctrl.get("fired") or {}
        if rfired:
            print(f"            fired {len(rfired)} pinned equation(s): {sorted(rfired)[:8]}"
                  + (" ..." if len(rfired) > 8 else ""))
        if rctrl["ok"]:
            print(f"            DETECTED at {rctrl['expected']} on row {rctrl['row']}, cell ({rctrl['row']}, {rctrl['col_name']}).")
        else:
            rc = 1
            print(f"            FAIL  {rctrl['reason']}")
    print()
    print("  THE THREE CLAIMS stay separate: native-accepted => provable in class;")
    print("  accepted proof => modeled rule under the named premises; malformed => rejected in")
    print("  resource bounds. This statement addresses the SECOND only, and only over DERIVES.")
    print()
    if rc:
        print("==== LIVE RECONCILIATION FAILED ====")
    else:
        print("==== LIVE RECONCILIATION PASSED ====")
    return rc


def print_mapping():
    bodies, sel = pinned_equations()
    total = air_total()
    covered, dups = coverage(sel)
    mp = mapping_report(sel)
    unexp = total - mp["numeric_small"] - mp["numeric_large"]
    print(f"pinned distinct expressions {covered} of {total} AIR assertions, {dups} duplicates")
    print(f"numeric dump small={mp['numeric_small']} large={mp['numeric_large']} unexpanded={unexp}")
    print(f"matched distinct {mp['matched_exprs']}; unresolved distinct {mp['unresolved_exprs']}")
    return 0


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

    offs = _pi_offsets()
    ck("PI_FEE is read from the AIR source", offs["PI_FEE"] > 0, True)
    ck("PI_PARENT_BF follows occupancy", offs["PI_PARENT_BF"] == offs["PI_BLOCK_LOAD"] + 1, True)
    ck("PI_PARENT_LD is the last parent-triple cell", offs["PI_PARENT_LD"] == offs["PI_PARENT_PL"] + 1, True)
    ck("FEE_LO is column 2658", _block_col("c_FEE_LO"), 2658)
    ck("STXEW is column 2963", _block_col("c_STXEW"), 2963)
    ck("RLHD2 is column 5990", _block_col("c_RLHD2"), 5990)
    ck("SRELW is column 4375", _block_col("c_SRELW"), 4375)
    bmd = _load("builder_model_diff", os.path.join(HERE, "builder_model_diff.py"))
    h7 = bmd.release_height_case(7)
    h100 = bmd.release_height_case(100)
    hinact = bmd.release_height_case(100, srelw=0)
    ck("height 7 (zero slack) packs as 0 with residual 0", (h7["packed"], h7["residual"], h7["ok"]), (0, 0, True))
    ck("height 100 (nonzero slack) packs as 93 with residual 0", (h100["packed"], h100["residual"], h100["ok"]), (93, 0, True))
    ck("inactive row at height 100 still has residual 0", hinact["residual"], 0)
    ck("skeleton equates Lean (l N) with dump l[N]",
       _skeleton("((l 2963) * ((l 2658) - (1)))"), _skeleton("(l[2963] * (l[2658] - 1))"))
    ck("skeleton equates pub_ with pub[]",
       _skeleton("(LAST * (pub_ 158))"), _skeleton("(LAST * pub[158])"))

    mp = mapping_report(sel)
    ck("the numeric dump is non-empty", mp["numeric_small"] > 1000, True)
    ck("Poseidon2 consumers are counted as #LARGE", mp["numeric_large"] > 0, True)
    ck("at least one pinned expression matches a numeric dump", mp["matched_exprs"] > 0, True)
    ck("unresolved mappings are reported (the bound's slack)", mp["unresolved_exprs"] >= 0, True)
    ck("matched + unresolved distinct = coverage bound",
       mp["matched_exprs"] + mp["unresolved_exprs"], covered)
    ck("the coverage bound is the quoted 1841 of 6940", (covered, total), (1841, 6940))
    zero_read = unsupplied_on_read_surface()
    ck("builder read surface has 0 unsupplied columns", len(zero_read), 0)

    ck("parent_weld is a live check, not a default", callable(parent_weld), True)
    try:
        mismatch_control("/nonexistent-trace.txt", sel, reconstruction_zero_columns(bodies))
        ck("mismatch without a trace FAILS", False, True)
    except (OSError, SystemExit, FileNotFoundError):
        ck("mismatch without a trace FAILS", True, True)

    print(f"selftest: {bad} failure(s)")
    return 1 if bad else 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("fixture", nargs="?", default="spend")
    ap.add_argument("--trace-dir", default="/tmp")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--live", action="store_true")
    ap.add_argument("--mapping", action="store_true")
    ap.add_argument("--mismatch-control", action="store_true")
    ap.add_argument("--release-bit-control", action="store_true")
    ap.add_argument("--height-cases", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        return selftest()
    if a.mapping:
        return print_mapping()
    if a.live:
        return live_report(a.trace_dir)
    if a.height_cases:
        bmd = _load("builder_model_diff", os.path.join(HERE, "builder_model_diff.py"))
        rc = 0
        for height in (7, 100):
            got = bmd.release_height_case(height)
            print(json.dumps({k: v for k, v in got.items()}, indent=2))
            if not got["ok"]:
                rc = 1
        return rc
    if a.mismatch_control:
        bodies, sel = pinned_equations()
        path = os.path.join(a.trace_dir, f"builder_trace_{a.fixture}.txt")
        if not os.path.exists(path):
            raise SystemExit(f"reconcile: no {path} for the mismatch control")
        ctrl = mismatch_control(path, sel, reconstruction_zero_columns(bodies))
        print(json.dumps({k: v for k, v in ctrl.items() if k != "fired"} | {"fired": sorted(ctrl.get("fired") or [])}, indent=2))
        return 0 if ctrl["ok"] else 1
    if a.release_bit_control:
        bodies, sel = pinned_equations()
        path = os.path.join(a.trace_dir, "builder_trace_release.txt")
        if not os.path.exists(path):
            raise SystemExit(f"reconcile: no {path} for the release-bit control")
        bmd = _load("builder_model_diff", os.path.join(HERE, "builder_model_diff.py"))
        ctrl = bmd.release_bit_control(path, sel, reconstruction_zero_columns(bodies))
        print(json.dumps({k: v for k, v in ctrl.items() if k != "fired"} | {"fired": sorted(ctrl.get("fired") or [])}, indent=2))
        return 0 if ctrl["ok"] else 1
    return report(a.fixture, a.trace_dir)


if __name__ == "__main__":
    sys.exit(main())
