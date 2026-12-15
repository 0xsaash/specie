#!/usr/bin/env python3
"""Emit formal/Specie/Machines/BitSat.lean: the booleanity gates, discharged from one fact per column.

255 of the 1332 gate obligations in `ModPremises` are booleanity, in two shapes: 254 are
`(l C) * ((l C) - 1)` and one carries a `pp` guard. Such a gate frees a bit rather than defining its
column, so nothing can be derived; what discharges it is a property of the construction, that the
column holds 0 or 1 on every row. The generated module states this once per column as `BitsBool`,
so the obligation becomes checkable per column instead of spread over 255 `SatModP` statements.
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
    """Return the gates a root names other than through a lift list."""
    return _gate_roots.root_gates()


ROOT = os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
D = os.path.join(ROOT, "formal/Specie")
OUT = os.path.join(D, "Machines/BitSat.lean")

spec = importlib.util.spec_from_file_location("gcb", os.path.join(ROOT, "ci/lean/gen_col_builder.py"))
gcb = importlib.util.module_from_spec(spec)
sys.modules["gcb"] = gcb
spec.loader.exec_module(gcb)

BODY = re.compile(r"^def (o?gc\d+) \(l n lp np pub_ : Row\) \(FIRST LAST TRANS : Int\) : Int := (.*)$")
PLAIN = re.compile(r"^\(\(l (\d+)\) \* \(\(l \1\) - \(1\)\)\)$")
GUARDED = re.compile(r"^\(\(\(lp (\d+)\) \* \(l (\d+)\)\) \* \(\(l \2\) - \(1\)\)\)$")


def region_modules():
    """Map each extracted-gate namespace to the module that defines its gates."""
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
    """Map each qualified gate name to its body text."""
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
    """List the gate ids named by the `SatAllModP` fields of `ModPremises`."""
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


HEADER = '''-- THE BOOLEANITY GATES, DISCHARGED PER COLUMN.  GENERATED by ci/lean/gen_bit_sat.py -- do not edit.
--
-- 255 of the 1332 gate obligations `ModPremises` carries are booleanity, in exactly two shapes: 254 are
-- `(l C) * ((l C) - 1)` and one carries a `pp` guard.
--
-- A booleanity gate does NOT define its column. It frees a bit: it says the cell is 0 or 1 and leaves the
-- choice open. So there is nothing for the column builder to derive and nothing it can supply -- what
-- discharges the gate is a property of the CONSTRUCTION, that the column holds 0 or 1 on every row.
--
-- This reduces the 255 gate statements to one fact per column, `BitsBool`. The obligation does not go away;
-- it becomes per-column and checkable instead of being spread across 255 `SatModP` statements.
import Specie.Machines.KoalaLift
%%IMPORTS%%
set_option linter.unusedVariables false
-- 249 columns in one list: `simp`'s membership check on it exceeds the default recursion depth
set_option maxRecDepth 20000

namespace Specie.Machines.BitSat

open Specie.Trace Specie.Lift

variable {t : Trace}

/-- **A 0/1 COLUMN SATISFIES ITS BOOLEANITY GATE.** -/
theorem bit_sat {C : Nat} (h : ∀ r, t.main r C = 0 ∨ t.main r C = 1) :
    SatModP t (fun l _ _ _ _ _ _ _ => l C * (l C - 1)) := by
  intro r _
  -- beta-reduce the gate first: `rw` cannot see `t.main r C` under the un-applied lambda
  show t.main r C * (t.main r C - 1) % 2130706433 = 0
  rcases h r with h0 | h1
  · rw [h0]; simp
  · rw [h1]; simp

/-- the guarded variant: the guard multiplies a product that is already zero -/
theorem bit_sat_guarded {C G : Nat} (h : ∀ r, t.main r C = 0 ∨ t.main r C = 1) :
    SatModP t (fun l _ lp _ _ _ _ _ => lp G * l C * (l C - 1)) := by
  intro r _
  show t.pp r G * t.main r C * (t.main r C - 1) % 2130706433 = 0
  rcases h r with h0 | h1
  · rw [h0]; simp
  · rw [h1]; simp

'''


def main():
    bodies = gate_bodies()
    plain, guarded = [], []
    for g in sorted(set(modpremises_gates()) | set(bundle_gates())):
        b = bodies.get(g)
        if b is None:
            continue
        m = PLAIN.match(b)
        if m:
            plain.append((g, int(m.group(1))))
            continue
        m = GUARDED.match(b)
        if m:
            guarded.append((g, int(m.group(2)), int(m.group(1))))
    assert plain, "no booleanity gates matched - the shape or the premise lists moved"

    allg = plain + [(g, c, None) for g, c, _ in guarded]
    cols = sorted(set([c for _, c in plain] + [c for _, c, _ in guarded]))
    regions = sorted(set(g.split(".")[2] for g, *_ in plain + guarded))
    rmods = region_modules()
    missing = [r for r in regions if "Specie.Extracted." + r not in rmods]
    assert not missing, "no module declares namespace(s): %s" % missing

    o = [HEADER.replace("%%IMPORTS%%",
                        "".join("import Specie.%s\n" % rmods["Specie.Extracted." + r]
                                for r in regions))]
    o.append("/-- the %d columns the booleanity gates name -/\n" % len(cols))
    o.append("def bitCols : List Nat :=\n  [%s]\n\n" % ", ".join(str(c) for c in cols))
    o.append("/-- **the obligation**: every booleanity column holds 0 or 1 on every row -/\n")
    o.append("def BitsBool (t : Trace) : Prop :=\n"
             "  ∀ c ∈ bitCols, ∀ r, t.main r c = 0 ∨ t.main r c = 1\n\n")

    for g, c in plain:
        short = g.replace("Specie.Extracted.", "").replace(".", "_")
        o.append("theorem sat_%s (h : BitsBool t) : SatModP t %s :=\n" % (short, g))
        o.append("  bit_sat (h %d (by simp [bitCols]))\n" % c)
    for g, c, gc in guarded:
        short = g.replace("Specie.Extracted.", "").replace(".", "_")
        o.append("theorem sat_%s (h : BitsBool t) : SatModP t %s :=\n" % (short, g))
        o.append("  bit_sat_guarded (G := %d) (h %d (by simp [bitCols]))\n" % (gc, c))

    o.append("\n/-- **NON-VACUITY.** The all-zero main half satisfies the obligation, so the %d theorems\n"
             "    above are not statements about an empty set. -/\n" % len(allg))
    o.append("theorem bitsBool_satisfiable :\n")
    o.append("    BitsBool { T := 1, main := fun _ _ => 0, pp := fun _ _ => 0, pub_ := fun _ => 0 } :=\n")
    o.append("  fun _ _ _ => Or.inl rfl\n")
    o.append("\nend Specie.Machines.BitSat\n")

    text = "".join(o)
    open(OUT, "w").write(text)
    print("wrote %s: %d booleanity gates (%d plain, %d guarded) over %d columns (%d lines)"
          % (OUT, len(allg), len(plain), len(guarded), len(cols), text.count("\n")))


if __name__ == "__main__":
    main()
