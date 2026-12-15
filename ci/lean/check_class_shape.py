#!/usr/bin/env python3
"""Pin `ClassShape` to the production capacity formula and class table.

formal/Specie/Block/ClassShape.lean restates three things by hand that production defines:
  * `sigClasses = [128, 256, 512]`  <->  `state_machine::SIG_CLASSES`
  * `CapacityFormula.load_def`      <->  `block_capacity_load`
                                         = max(total_inputs, s_real / SEG_PER_SIG_EQUIV + 1)
  * the `/ 8` in that formula       <->  `SEG_PER_SIG_EQUIV = 8`
check_lean_consts.py pins `NAME = literal` pairs only; it cannot see a list or an arithmetic shape.
A wrong class boundary silently changes which class the placing lemma proves a block fits.

Usage: check_class_shape.py [--selftest]   (no flag: the gate; --selftest: negative controls)
"""
import os
import re
import sys

ROOT = os.environ.get("SPECIE_ROOT", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
LEAN = os.path.join(ROOT, "formal/Specie/Block/ClassShape.lean")
RUST = os.path.join(ROOT, "prover/validity/src/state_machine.rs")


def rust_facts(src):
    """Extracts the class table, divisor and capacity-rule shapes from the production Rust source."""
    out = {}
    m = re.search(r"pub const SIG_CLASSES: \[u64; \d+\] = \[([^\]]*)\]", src)
    out["classes"] = [int(x) for x in re.findall(r"\d+", m.group(1))] if m else None
    m = re.search(r"pub const SEG_PER_SIG_EQUIV: u64 = (\d+)", src)
    out["per_sig"] = int(m.group(1)) if m else None
    out["formula"] = bool(re.search(
        r"core::cmp::max\(total_inputs,\s*s_real\s*/\s*SEG_PER_SIG_EQUIV\s*\+\s*1\)", src))
    counts = ("n_coinbase_outputs", "total_inputs", "total_outputs", "n_v2_txs", "n_v3_txs", "n_releases")
    def body(name):
        match = re.search(r"pub fn " + name + r"\([^)]*\)\s*-> u64\s*\{([^}]*)\}", src)
        return re.sub(r"\s+", "", match[1]) if match else ""
    out["segs"] = (body("block_segment_count") == "+".join(counts)
                   and body("block_capacity_segs") == "block_segment_count(" + ",".join(counts) + ")+n_matured")
    out["find"] = bool(re.search(r"SIG_CLASSES\.iter\(\)\.copied\(\)\.find\(\|&c\|\s*c\s*>=\s*load\)", src))
    return out


def lean_facts(src):
    """Extracts the class table, divisor and class shape from the Lean source."""
    out = {}
    m = re.search(r"def sigClasses : List Nat := \[([^\]]*)\]", src)
    out["classes"] = [int(x) for x in re.findall(r"\d+", m.group(1))] if m else None
    m = re.search(r"load_def[^=]*=\s*max \(tin : Int\) \(\(\(ncb \+ tin \+ tout \+ nv2 \+ nv3 \+ nm \+ nr\) / (\d+) \+ 1 : Nat\) : Int\)",
                  re.sub(r"\s+", " ", src))
    out["per_sig"] = int(m.group(1)) if m else None
    out["shape"] = all(bool(re.search(x, src)) for x in (
        r"def classT \(C : Nat\) : Nat := 256 \* C",
        r"def classSegs \(C : Nat\) : Nat := 8 \* C - 1",
        r"def classH : Nat := 32",
        r"classSegs C \* classH < classT C"))
    out["find"] = bool(re.search(r"sigClasses\.find\? \(fun c => decide \(load ≤ \(c : Int\)\)\)", src))
    return out


def judge(rs, ls):
    """Compares the production and Lean facts and returns a list of mismatches."""
    bad = []
    if rs["classes"] is None:
        bad.append("could not read SIG_CLASSES from state_machine.rs")
    if ls["classes"] is None:
        bad.append("could not read `sigClasses` from Block/ClassShape.lean")
    if rs["classes"] and ls["classes"] and rs["classes"] != ls["classes"]:
        bad.append("class table: Lean %s, production %s" % (ls["classes"], rs["classes"]))
    if rs["per_sig"] is None or ls["per_sig"] is None:
        bad.append("could not read the segments-per-signature divisor (Lean %s, production %s)"
                   % (ls["per_sig"], rs["per_sig"]))
    elif rs["per_sig"] != ls["per_sig"]:
        bad.append("divisor: Lean `/ %d`, production SEG_PER_SIG_EQUIV = %d" % (ls["per_sig"], rs["per_sig"]))
    if not rs["formula"]:
        bad.append("production `block_capacity_load` is no longer max(total_inputs, s_real / SEG_PER_SIG_EQUIV + 1)")
    if not rs["segs"]:
        bad.append("production `block_capacity_segs` no longer adds n_matured + n_releases (the capacity count)")
    if not rs["find"]:
        bad.append("production class rule is no longer `find(|&c| c >= load)`")
    if not ls["find"]:
        bad.append("Lean `classOf` is no longer the smallest class >= load")
    if not ls["shape"]:
        bad.append("the named class shape (T = 256C, segs = 8C-1, h = 32) or the padding-tail inequality in `shape_of_class` moved")
    return bad


def selftest():
    """Mutates each fact in turn and asserts that the judge reports every mutation."""
    r, l = open(RUST, encoding="utf-8").read(), open(LEAN, encoding="utf-8").read()
    assert not judge(rust_facts(r), lean_facts(l)), "baseline must be clean"
    cases = [
        ("a class dropped from the Lean table", r, l.replace("def sigClasses : List Nat := [128, 256, 512]", "def sigClasses : List Nat := [128, 256]", 1)),
        ("a class changed in production", re.sub(r"(pub const SIG_CLASSES: \[u64; 3\] = \[128, 256, )512", r"\g<1>2048", r, count=1), l),
        ("the divisor changed in Lean", r, re.sub(r"nr\) / 8 \+ 1", "nr) / 4 + 1", l, count=1)),
        ("the capacity +1 dropped in production",
         re.sub(r"s_real / SEG_PER_SIG_EQUIV \+ 1\)", "s_real / SEG_PER_SIG_EQUIV)", r, count=1), l),
        ("matured dropped from the production count",
         r.replace("n_releases) + n_matured", "n_releases)", 1), l),
        ("releases dropped from the segment count", r.replace("n_v3_txs + n_releases\n}", "n_v3_txs\n}", 1), l),
        ("the class rule flipped in production", r.replace("c >= load", "c > load", 1), l),
        ("the segment count of a class changed in Lean",
         r, l.replace("def classSegs (C : Nat) : Nat := 8 * C - 1", "def classSegs (C : Nat) : Nat := 8 * C", 1)),
    ]
    for name, rr, ll in cases:
        assert rr != r or ll != l, "%s: mutation changed nothing" % name
        assert judge(rust_facts(rr), lean_facts(ll)), "NOT CAUGHT: %s" % name
    print("selftest: %d mutations of the class table / formula / rule are all caught" % len(cases))


def main():
    if "--selftest" in sys.argv:
        selftest()
        return 0
    rs = rust_facts(open(RUST, encoding="utf-8").read())
    ls = lean_facts(open(LEAN, encoding="utf-8").read())
    bad = judge(rs, ls)
    print("classes: Lean %s, production %s; divisor: Lean %s, production %s"
          % (ls["classes"], rs["classes"], ls["per_sig"], rs["per_sig"]))
    if bad:
        for b in bad:
            print("  CLASSSHAPE  %s" % b)
        return 1
    print("OK: the class table, the capacity formula and the class rule match production")
    return 0


if __name__ == "__main__":
    sys.exit(main())
