#!/usr/bin/env python3
"""Emit formal/Specie/Machines/PubWeldSat.lean: the gates welding a mux to a public input.

24 gate obligations have the shape `(lp G) * ((sel * a + (1 - sel) * b) - pub_ K)`: on the rows the
selector G picks, a two-way mux over trace columns equals public cell K. The selectors here
(`msdbind`, `rsdbind`) are pinned by layout to a single row, so each gate is one weld between
a public input and the trace at that row.
The public half of a trace is chosen, not computed, so nothing derives these. They are discharged by
`PubWelds`, a statement about the construction with one field per gate. The guard's 0/1-ness is a
separate hypothesis because the gate is false for a guard outside {0,1}.

Usage: gen_pub_weld.py (no arguments; honours SPECIE_ROOT).
"""
import importlib.util
import os
import re
import glob
import sys

import sys as _sys
_sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gate_roots as _gate_roots


def bundle_gates():
    return _gate_roots.root_gates()


ROOT = os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
D = os.path.join(ROOT, "formal/Specie")
OUT = os.path.join(D, "Machines/PubWeldSat.lean")

spec = importlib.util.spec_from_file_location("gcb", os.path.join(ROOT, "ci/lean/gen_col_builder.py"))
gcb = importlib.util.module_from_spec(spec)
sys.modules["gcb"] = gcb
spec.loader.exec_module(gcb)

BODY = re.compile(r"^def (o?gc\d+) \(l n lp np pub_ : Row\) \(FIRST LAST TRANS : Int\) : Int := (.*)$")
FAM = re.compile(
    r"^\(\(lp (\d+)\) \* \(\(\(\(l (\d+)\) \* \(l (\d+)\)\) \+ \(\(\(1\) - \(l \2\)\) \* \(l (\d+)\)\)\)"
    r" - \(pub_ (\d+)\)\)\)$")
FAM1 = re.compile(r"^\(\(lp (\d+)\) \* \(\(l (\d+)\) - \(pub_ (\d+)\)\)\)$")


def region_modules():
    out = {}
    for f in sorted(glob.glob(os.path.join(D, "**", "*.lean"), recursive=True),
                    key=lambda p: (os.path.basename(p).endswith("Proof.lean"), p)):
        mod = os.path.relpath(f, D)[:-5].replace(os.sep, '.')
        for l in open(f).read().splitlines():
            m = re.match(r"^namespace (Specie\.Extracted\.[A-Za-z0-9_]+)$", l)
            if m:
                out.setdefault(m.group(1), mod)
    return out


def gate_bodies():
    out = {}
    for f in glob.glob(os.path.join(D, "**", "*.lean"), recursive=True):
        ns = None
        for l in open(f).read().splitlines():
            if l.startswith("namespace "):
                ns = l.split()[1]
            m = BODY.match(l)
            if m and ns:
                out[ns + "." + m.group(1)] = m.group(2).strip()
    return out


def modpremises_gates():
    file_defs, ns_file = {}, {}
    for f in glob.glob(os.path.join(D, "**", "*.lean"), recursive=True):
        lines = open(f).read().splitlines(); dd = {}
        for i, l in enumerate(lines):
            if l.startswith("namespace "):
                ns_file.setdefault(l.split()[1], os.path.basename(f))
            m = re.match(r"^def ([A-Za-z_][A-Za-z_0-9'_]*)\s*:\s*List Gate\s*:=\s*(.*)$", l)
            if m:
                body = m.group(2); j = i + 1
                while body.count("[") > body.count("]") and j < len(lines):
                    body += " " + lines[j].strip(); j += 1
                dd[m.group(1)] = body.strip()
        if dd:
            file_defs[os.path.basename(f)] = dd

    def ids(fname, body, seen=0, acc=None):
        if acc is None: acc = []
        if seen > 8: return acc
        for lit in re.findall(r"\[([^\[\]]*)\]", body):
            for tok in lit.split(","):
                tok = tok.strip()
                if tok: acc.append(tok)
        for tok in re.findall(r"(?<![\w.'])([A-Za-z_][A-Za-z_0-9'_]*)(?![\w.'])",
                              re.sub(r"\[[^\[\]]*\]", "", body)):
            if tok in file_defs.get(fname, {}):
                ids(fname, file_defs[fname][tok], seen + 1, acc)
        return acc

    src = open(os.path.join(D, "Machines/AuthorizationModP.lean")).read().splitlines()
    n = next(i for i, l in enumerate(src) if l.startswith("structure ModPremises"))
    k, sat = n + 1, []
    while k < len(src):
        l = src[k]
        if l.startswith(("structure ", "def ", "theorem ", "end ")): break
        m = re.match(r"^  ([A-Za-z_][A-Za-z_0-9]*) : (.*)$", l)
        if m:
            name, rest = m.group(1), m.group(2); j = k + 1
            while j < len(src) and src[j].startswith("      ") and not re.match(r"^  [A-Za-z_]", src[j]):
                rest += " " + src[j].strip(); j += 1
            if rest.strip().startswith("SatAllModP"): sat.append(rest.strip())
            k = j; continue
        k += 1
    out = []
    for ty in sat:
        arg = re.match(r"^SatAllModP t (.+)$", ty).group(1).strip()
        if arg.startswith("["):
            out += ids("AuthorizationModP.lean", arg)
        else:
            ns, _, dn = arg.rpartition(".")
            fn = ns_file.get(ns) or ns_file.get("Specie." + ns) or "AuthorizationModP.lean"
            if dn in file_defs.get(fn, {}):
                out += ids(fn, file_defs[fn][dn])
    return sorted(set(out))


HEADER = '''-- THE PUBLIC-INPUT WELD GATES.  GENERATED by ci/lean/gen_pub_weld.py -- do not edit.
--
-- 24 gate obligations have the shape `(lp G) * ((sel * a + (1 - sel) * b) - pub_ K)`: on the rows selector
-- G picks, a two-way mux over trace columns equals public cell K. These selectors (`msdbind`, `rsdbind`)
-- are pinned by their layout to a SINGLE row, so each gate is one weld between a public input and the
-- trace at that row.
--
-- Nothing derives these. The public half of a trace is chosen, not computed, so what discharges them is a
-- statement about the construction: `PubWelds`, one field per gate, naming exactly the mux and the cell.
--
-- The guard's 0/1-ness is a SEPARATE hypothesis, not an afterthought: for a guard outside {0,1} the gate is
-- `g * (mux - pub)` with `g` arbitrary, which the weld alone does not kill.
import Specie.Machines.KoalaLift
%%IMPORTS%%
set_option linter.unusedVariables false
set_option maxRecDepth 20000

namespace Specie.Machines.PubWeldSat

open Specie.Trace Specie.Lift

variable {t : Trace}

'''


def main():
    bodies = gate_bodies()
    fam = []
    for g in sorted(set(modpremises_gates()) | set(bundle_gates())):
        b = bodies.get(g)
        if b is None:
            continue
        m = FAM.match(b)
        if m:
            guard, sel, a, bb, pub = (int(m.group(1)), int(m.group(2)),
                                      int(m.group(3)), int(m.group(4)), int(m.group(5)))
            fam.append((g, guard, sel, a, bb, pub))
            continue
        m = FAM1.match(b)
        if m:
            fam.append((g, int(m.group(1)), None, int(m.group(2)), None, int(m.group(3))))
    assert fam, "no public-weld gates matched - the shape or the premise lists moved"

    regions = sorted(set(g.split(".")[2] for g, *_ in fam))
    rmods = region_modules()
    missing = [r for r in regions if "Specie.Extracted." + r not in rmods]
    assert not missing, "no module declares namespace(s): %s" % missing
    guards = sorted(set(q for _, q, _, _, _, _ in fam))

    o = [HEADER.replace("%%IMPORTS%%",
                        "".join("import Specie.%s\n" % rmods["Specie.Extracted." + r]
                                for r in regions))]
    o.append("/-- the guard columns these gates use -/\ndef weldGuards : List Nat :=\n  [%s]\n\n"
             % ", ".join(str(q) for q in guards))
    o.append("/-- **the guards are selectors**: 0 or 1 on every row -/\n")
    o.append("def GuardsBool (t : Trace) : Prop :=\n"
             "  ∀ c ∈ weldGuards, ∀ r, t.pp r c = 0 ∨ t.pp r c = 1\n\n")
    o.append("/-- **the obligation**: on the rows each guard picks, the mux equals its public cell -/\n")
    o.append("structure PubWelds (t : Trace) : Prop where\n")
    for g, guard, sel, a, bb, pub in fam:
        fld = g.replace("Specie.Extracted.", "").replace(".", "_")
        expr = ("t.main r %d * t.main r %d + (1 - t.main r %d) * t.main r %d" % (sel, a, sel, bb)
                if sel is not None else "t.main r %d" % a)
        o.append("  %s : ∀ r, t.pp r %d = 1 → %s = t.pub_ %d\n"
                 % (fld, guard, expr, pub))
    o.append("\n")
    for g, guard, sel, a, bb, pub in fam:
        fld = g.replace("Specie.Extracted.", "").replace(".", "_")
        o.append("theorem sat_%s (hb : GuardsBool t) (W : PubWelds t) :\n"
                 "    SatModP t %s := by\n" % (fld, g))
        o.append("  intro r _\n")
        expr = ("t.main r %d * t.main r %d + (1 - t.main r %d) * t.main r %d" % (sel, a, sel, bb)
                if sel is not None else "t.main r %d" % a)
        o.append("  show t.pp r %d * (%s - t.pub_ %d) %% 2130706433 = 0\n"
                 % (guard, expr, pub))
        o.append("  rcases hb %d (by simp [weldGuards]) r with h0 | h1\n" % guard)
        o.append("  · rw [h0]; simp\n")
        o.append("  · rw [h1, W.%s r h1]; simp\n" % fld)

    o.append("\n/-- **NON-VACUITY.** A trace whose guards are all zero satisfies both hypotheses, so the\n"
             "    %d theorems above are not statements about an empty set. -/\n" % len(fam))
    o.append("theorem welds_satisfiable :\n")
    o.append("    GuardsBool { T := 1, main := fun _ _ => 0, pp := fun _ _ => 0, pub_ := fun _ => 0 }\n")
    o.append("    ∧ PubWelds { T := 1, main := fun _ _ => 0, pp := fun _ _ => 0, pub_ := fun _ => 0 } :=\n")
    o.append("  ⟨fun _ _ _ => Or.inl rfl, by constructor <;> intro r h <;> simp at h⟩\n")
    o.append("\nend Specie.Machines.PubWeldSat\n")

    text = "".join(o)
    open(OUT, "w").write(text)
    print("wrote %s: %d public-weld gates over %d guards (%d lines)"
          % (OUT, len(fam), len(guards), text.count("\n")))


if __name__ == "__main__":
    main()
