#!/usr/bin/env python3
"""Emit formal/Specie/Machines/HoldSat.lean: the HOLD gates, from the builder's recurrence definitions.

A hold is TRANS * (1 - G) * (n C - l C): on transition rows where G is off, column C is unchanged.
The builder defines recurrence columns as cC (r+1) = G * load + (1 - G) * cC r, so
    cC (r+1) - cC r = G * (load - cC r)
and (1 - G) * G = 0 whenever G is 0/1. One lemma, hold_of_rec, plus the guard's 0/1-ness per gate
(a hypothesis: for a guard outside {0,1} the hold is false of a recurrence column).
Only gates whose guard is the builder's load guard are emitted, compared through `canon` after
both are rewritten into the trace's vocabulary. canon normalises recursively and sorts only
commutative operands, so a * b is never equated with a + b; emitted proofs are unchecked here.
"""
import importlib.util
import os
import re
import glob
import sys
import collections

import sys as _sys
_sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gate_roots as _gate_roots


_PROVED_ELSEWHERE = set()


def proved_elsewhere():
    """Gates another module (DefBridge, AnchorSat) already proves, which this one skips."""
    out = set()
    for fn in sorted(glob.glob(os.path.join(D, "DefBridge*.lean"))) + [os.path.join(D, "Machines/AnchorSat.lean")]:
        if not os.path.exists(fn):
            continue
        for m in re.finditer(r"^theorem sat_[A-Za-z0-9_]+ .*?:\n?\s*SatModP t "
                             r"(Specie\.Extracted\.[A-Za-z0-9_.]+) :=", open(fn).read(), re.M | re.S):
            out.add(m.group(1))
    return out



def bundle_gates():
    """Gates a root names other than through a lift list, via gate_roots."""
    return _gate_roots.root_gates()


ROOT = os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
D = os.path.join(ROOT, "formal/Specie")
OUT = os.path.join(D, "Machines/HoldSat.lean")
RESID = os.path.join(D, "HoldSatResidual.txt")
EXCLUDE = os.environ.get("HOLD_EXCLUDE", os.path.join(ROOT, "ci/lean/hold_exclusions.txt"))

spec = importlib.util.spec_from_file_location("gcb", os.path.join(ROOT, "ci/lean/gen_col_builder.py"))
gcb = importlib.util.module_from_spec(spec)
sys.modules["gcb"] = gcb
spec.loader.exec_module(gcb)

BODY = re.compile(r"^def (o?gc\d+) \(l n lp np pub_ : Row\) \(FIRST LAST TRANS : Int\) : Int := (.*)$")
HOLD = re.compile(r"^\(TRANS \* \((.*)\s\*\s\(\(n (\d+)\) - \(l \2\)\)\)\)$")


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


def builder_step():
    cb = open(os.path.join(D, "Machines/ColBuilder.lean")).read().splitlines()
    out = {}
    for i, l in enumerate(cb):
        m = re.match(r"^def c(\d+) \(free pp : Nat → Row\) \(pub : Row\) : Nat → Int$", l)
        if not m:
            continue
        for k in range(i + 1, min(i + 4, len(cb))):
            mm = re.match(r"^\s*\| r\+1 => (.*)$", cb[k])
            if mm:
                out[int(m.group(1))] = mm.group(1); break
    return out


def mirrored_step(st, col):
    """Checks the step has the shape H * (own previous value) + (1 - H) * load."""
    lead = lead_factor(st)
    rest = st[len(lead):].lstrip()
    return rest.startswith("* ((c%d free pp pub r))" % col)


def lead_factor(s):
    d, i = 0, 0
    while i < len(s):
        if s[i] == "(":
            d += 1
        elif s[i] == ")":
            d -= 1
        elif d == 0 and s.startswith(" * ", i):
            break
        i += 1
    return s[:i]


def strip_outer(e):
    e = e.strip()
    while e.startswith("(") and e.endswith(")"):
        d, ok = 0, True
        for i, ch in enumerate(e):
            if ch == "(": d += 1
            elif ch == ")":
                d -= 1
                if d == 0 and i < len(e) - 1: ok = False; break
        if not ok: break
        e = e[1:-1].strip()
    return e


def unminus(e):
    t = strip_outer(e)
    m = re.match(r"^\(?1\)?\s*-\s*(.*)$", t)
    return m.group(1).strip() if m else None


def to_trace(e):
    """Rewrites gate vocabulary into the trace's rows."""
    e = re.sub(r"\(l (\d+)\)", r"(t.main r \1)", e)
    e = re.sub(r"\(n (\d+)\)", r"(t.main (r + 1) \1)", e)
    e = re.sub(r"\(lp (\d+)\)", r"(t.pp r \1)", e)
    e = re.sub(r"\(np (\d+)\)", r"(t.pp (r + 1) \1)", e)
    e = re.sub(r"\(pub_ (\d+)\)", r"(t.pub_ \1)", e)
    return e


def builder_to_trace(e):
    """Rewrites builder vocabulary into the trace's rows, for comparison only."""
    e = re.sub(r"\bc(\d+) free pp pub r\b", r"(t.main r \1)", e)
    e = re.sub(r"\bc(\d+) free pp pub \(r\+1\)", r"(t.main (r + 1) \1)", e)
    e = re.sub(r"free r (\d+)", r"(t.main r \1)", e)
    e = re.sub(r"free \(r\+1\) (\d+)", r"(t.main (r + 1) \1)", e)
    e = re.sub(r"pp r (\d+)", r"(t.pp r \1)", e)
    e = re.sub(r"pp \(r\+1\) (\d+)", r"(t.pp (r + 1) \1)", e)
    return e


def _split_top(e, op):
    """Splits `e` on `op` at paren depth 0."""
    parts, d, last = [], 0, 0
    i = 0
    while i < len(e):
        c = e[i]
        if c == "(":
            d += 1
        elif c == ")":
            d -= 1
        elif d == 0 and e.startswith(op, i):
            parts.append(e[last:i])
            last = i + len(op)
            i += len(op) - 1
        i += 1
    parts.append(e[last:])
    return parts


def colize(e, gcells, col):
    """Spells a guard as the goal does: t.main r K becomes col K fr t.pp t.pub_ r."""
    for k in gcells:
        if k == col:
            continue
        e = re.sub(r"t\.main r %d\b" % k,
                   "Specie.Machines.ColBuilder.col %d fr t.pp t.pub_ r" % k, e)
    return e


def canon_seq(e):
    """A guard's cells in source order, with parens and spacing normalised only."""
    e = " ".join(e.split())
    return "|".join(" ".join(t.split()) for t in
                    re.findall(r"t\.(?:main|pp)\s+(?:\(r \+ 1\)|r)\s+\d+|t\.pub_\s+\d+", e))


def canon(e):
    """Canonical guard form: order-normalised but operator-preserving."""
    e = strip_outer(" ".join(e.split()))
    for op, commutative in ((" - ", False), (" + ", True), (" * ", True)):
        parts = _split_top(e, op)
        if len(parts) > 1:
            sub = [canon(p) for p in parts]
            if commutative:
                sub = sorted(sub)
            return "(" + op.strip().join(sub) + ")"
    return e


HEADER = '''-- THE HOLD GATES, FROM THE BUILDER'S RECURRENCES.  GENERATED by ci/lean/gen_hold_sat.py -- do not edit.
--
-- A hold is `TRANS * (1 - G) * (n C - l C)`: on transition rows where G is off, column C does not change.
-- The builder defines its recurrence columns as `cC (r+1) = G * load + (1 - G) * cC r`, so the difference
-- is `G * (load - cC r)` and `(1 - G) * G = 0` whenever G is 0/1.
--
-- So the family is one lemma plus, per gate, the 0/1-ness of its guard. That hypothesis is load-bearing,
-- not decoration: for a guard outside {0,1} the hold is simply false of a recurrence column.
--
-- `HoldSatResidual.txt` lists the holds this does NOT discharge, with reasons. The largest group matches
-- only after identifying the builder's `cN free pp pub r` with the trace's column N -- true under `Built`,
-- but it needs a rewrite inside the guard that is not attempted here.
import Specie.Machines.DefBridge
%%IMPORTS%%
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.HoldSat

open Specie.Trace Specie.Lift
open Specie.Machines.DefBridge

variable {t : Trace} {fr : Nat → Specie.Machines.ColBuilder.Row}


/-- **A GUARDED RECURRENCE HOLDS OFF ITS GUARD.** -/
theorem hold_of_rec {G load prev nxt : Int}
    (hstep : nxt = G * load + (1 - G) * prev) (hG : G = 0 ∨ G = 1) :
    (1 - G) * (nxt - prev) = 0 := by
  rcases hG with h | h <;> rw [hstep, h] <;> ring

/-- the MIRRORED step, `nxt = (1 - G) * prev + (1 - (1 - G)) * load`: the lead factor is the hold
    coefficient. Same conclusion, same hypothesis. -/
theorem hold_of_rec_inv {G load prev nxt : Int}
    (hstep : nxt = (1 - G) * prev + (1 - (1 - G)) * load) (hG : G = 0 \u2228 G = 1) :
    (1 - G) * (nxt - prev) = 0 := by
  rcases hG with h | h <;> rw [hstep, h] <;> ring

%%COLEQ%%
'''


def main():
    global _PROVED_ELSEWHERE
    _PROVED_ELSEWHERE = proved_elsewhere()
    bodies = gate_bodies()
    steps = builder_step()
    excluded = set()
    if os.path.exists(EXCLUDE):
        excluded = set(l.strip() for l in open(EXCLUDE)
                       if l.strip() and not l.startswith('#'))
    emit, skipped = [], []
    for g in sorted(set(modpremises_gates()) | set(bundle_gates())):
        b = bodies.get(g)
        if b is None:
            continue
        m = HOLD.match(b)
        if not m:
            continue
        H, col = m.group(1).strip(), int(m.group(2))
        st = steps.get(col)
        if g in _PROVED_ELSEWHERE:
            skipped.append((g, col, "already proved by another module -- this generator's route does not fit the column"))
            continue
        if st is None:
            skipped.append((g, col, "column has no recurrence definition"))
            continue
        G_gate = unminus(H)
        if G_gate is None:
            skipped.append((g, col, "hold guard is not of the form 1 - G"))
            continue
        G_builder = lead_factor(st)
        gt, gb = to_trace(G_gate), builder_to_trace(G_builder)
        mirrored = False
        if canon(gt) != canon(gb):
            ub = unminus(G_builder)
            gb2 = builder_to_trace(ub) if ub is not None else None
            if gb2 is not None and canon(gt) == canon(gb2) and mirrored_step(st, col):
                if "+" in gt:
                    skipped.append((g, col, "mirrored step, but the guard is a SUM: 0/1 needs a threaded "
                                            "one-hot discharge at the construction, which does not exist yet"))
                    continue
                gb, mirrored = gb2, True
            else:
                skipped.append((g, col, "hold guard is not the builder's load guard"))
                continue
        guard_cells = sorted(set(int(x) for x in re.findall(r"\(l (\d+)\)", G_gate)))
        if g in excluded:
            skipped.append((g, col, "the builder's step is not syntactically "
                                     "`G * load + (1 - G) * prev` for this guard"))
            continue
        bridge = None
        if canon_seq(gt) != canon_seq(gb):
            lhs = colize(strip_outer(gt), guard_cells, col)
            rhs = colize(strip_outer(gb), guard_cells, col)
            bridge = (lhs, rhs)
        emit.append((g, col, strip_outer(gt), guard_cells, bridge, mirrored))

    assert emit, "no hold gates emitted - the shapes or the premise lists moved"
    regions = sorted(set(e[0].split(".")[2] for e in emit))
    rmods = region_modules()
    missing = [r for r in regions if "Specie.Extracted." + r not in rmods]
    assert not missing, "no module declares namespace(s): %s" % missing
    cols = sorted(set(e[1] for e in emit))

    coleq = []
    for c in cols:
        coleq.append("/-- the dispatch meets column %d -/\n"
                     "theorem colEq_%d (free pp : Nat → Specie.Machines.ColBuilder.Row) "
                     "(pub : Specie.Machines.ColBuilder.Row) (r : Nat) :\n"
                     "    Specie.Machines.ColBuilder.col %d free pp pub r "
                     "= Specie.Machines.ColBuilder.c%d free pp pub r := rfl\n" % (c, c, c, c))

    o = [HEADER.replace("%%IMPORTS%%",
                        "".join("import Specie.%s\n" % rmods["Specie.Extracted." + r] for r in regions))
         .replace("%%COLEQ%%", "\n".join(coleq))]

    o.append("/-- **the obligation**: each hold gate's guard is a 0/1 value on every row. Bundled so the\n"
             "    assembly takes one hypothesis rather than one per gate. -/\n")
    o.append("structure HoldGuards (t : Trace) : Prop where\n")
    for g, col, gt, gcells, _bridge, _mir in emit:
        short = g.replace("Specie.Extracted.", "").replace(".", "_")
        o.append("  %s : ∀ r, %s = 0 ∨ %s = 1\n" % (short, gt, gt))
    o.append("\n")

    for g, col, gt, gcells, bridge, mir in emit:
        short = g.replace("Specie.Extracted.", "").replace(".", "_")
        o.append("theorem sat_%s (B : Specie.Machines.DefBridge.BuiltF fr t) (HG : HoldGuards t) :\n"
                 "    SatModP t %s := by\n" % (short, g))
        o.append("  intro r hr\n  by_cases hT : r + 1 < t.T\n")
        o.append("  · have hnr : nextRow t.T r = r + 1 := nextRow_succ hT\n")
        o.append("    have h1 : t.main r %d = Specie.Machines.ColBuilder.c%d fr t.pp t.pub_ r := by\n"
                 "      rw [B %d r]; rfl\n" % (col, col, col))
        o.append("    have h2 : t.main (r + 1) %d "
                 "= Specie.Machines.ColBuilder.c%d fr t.pp t.pub_ (r + 1) := by\n"
                 "      rw [B %d (r + 1)]; rfl\n" % (col, col, col))
        gnext = sorted(set(int(x) for x in re.findall(r"t\.main \(r \+ 1\) (\d+)", gt)) - {col})
        grw = "".join(", hg%d" % k for k in gcells if k != col) + "".join(", hgn%d" % k for k in gnext)
        for k in gcells:
            if k == col: continue
            o.append("    have hg%d : t.main r %d = Specie.Machines.ColBuilder.col %d fr t.pp t.pub_ r := by\n"
                     "      rw [B %d r]\n" % (k, k, k, k))
        for k in gnext:
            o.append("    have hgn%d : t.main (r + 1) %d = Specie.Machines.ColBuilder.col %d fr t.pp t.pub_ (r + 1) := by\n"
                     "      rw [B %d (r + 1)]\n" % (k, k, k, k))
        o.append("    have hGv := HG.%s r\n" % short)
        for k in gcells:
            if k == col: continue
            o.append("    rw [hg%d] at hGv\n" % k)
        for k in gnext:
            o.append("    rw [hgn%d] at hGv\n" % k)
        if bridge is None:
            o.append("    have key : (1 - %s) * (t.main (r + 1) %d - t.main r %d) = 0 := by\n"
                     "      rw [h1, h2%s]\n      exact %s rfl hGv\n"
                     % (gt, col, col, grw, "hold_of_rec_inv" if mir else "hold_of_rec"))
        else:
            o.append("    have key : (1 - %s) * (t.main (r + 1) %d - t.main r %d) = 0 := by\n"
                     "      rw [h1, h2%s]\n"
                     "      -- the gate writes this guard's factors in the other order than the builder;\n"
                     "      -- `rfl` below unfolds `col N` but cannot commute, so bridge the two spellings\n"
                     "      have hc : %s = %s := by ring\n"
                     "      rw [hc] at hGv \u22a2\n"
                     "      exact %s rfl hGv\n"
                     % (gt, col, col, grw, bridge[0], bridge[1], "hold_of_rec_inv" if mir else "hold_of_rec"))
        o.append("    simp only [%s, hnr, Specie.Trace.trans, if_pos hT, one_mul, key]\n    simp\n" % g)
        o.append("  · have h0 : Specie.Trace.trans t.T r = 0 := by\n"
                 "      unfold Specie.Trace.trans; rw [if_neg hT]\n")
        o.append("    simp only [%s, h0, zero_mul]\n    simp\n" % g)

    o.append("\nend Specie.Machines.HoldSat\n")
    text = "".join(o)
    open(OUT, "w").write(text)

    rs = ["-- THE HOLD GATES THIS MODULE DOES NOT DISCHARGE.  GENERATED -- do not edit.\n--\n"]
    for reason, n in collections.Counter(r for _, _, r in skipped).most_common():
        rs.append("-- %4d  %s\n" % (n, reason))
    rs.append("--\n")
    for g, col, reason in skipped:
        rs.append("--   %s  (column %d) -- %s\n" % (g, col, reason))
    open(RESID, "w").write("".join(rs))

    print("wrote %s: %d hold gates over %d columns (%d lines); %d residual"
          % (OUT, len(emit), len(cols), text.count("\n"), len(skipped)))
    for reason, n in collections.Counter(r for _, _, r in skipped).most_common():
        print("   residual %4d: %s" % (n, reason[:80]))


def selftest():
    """Controls on the guard comparator, since a broken comparator fails silently."""
    cases = [
        ("((t.main r 2956) * (t.main r 2953))",
         "((((t.main r 2953))) * (((t.main r 2956))))", True,
         "the same product, reversed, with extra parens -- the 66-hold false negative"),
        ("(a * b)", "(a + b)", False, "SOUND: a product is not a sum"),
        ("(a - b)", "(b - a)", False, "SOUND: subtraction does not commute"),
        ("(x * (y + z))", "((z + y) * x)", True, "commutativity nested inside a factor"),
        ("(t.pp r 3)", "(t.pp r 4)", False, "different cells stay different"),
        ("((1 - a) * b)", "(b * (1 - a))", True, "a `1 - g` factor reorders"),
    ]
    ok = True
    for a, b, want, why in cases:
        got = canon(a) == canon(b)
        if got != want:
            print("  DEAD  canon: %s -- expected %s, got %s" % (why, want, got))
            ok = False
        else:
            print("  ok    canon: %s" % why)

    a, b = "((t.main r 2956) * (t.main r 2953))", "((t.main r 2953) * (t.main r 2956))"
    if canon(a) == canon(b) and canon_seq(a) != canon_seq(b):
        print("  ok    canon_seq is strictly order-sensitive where canon is not")
    else:
        print("  DEAD  canon_seq does not discriminate factor order")
        ok = False

    print("==== gen_hold_sat selftest: %s ====" %
          ("every control fires" if ok else "A CONTROL DID NOT FIRE"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(selftest() if "--selftest" in sys.argv else (main() or 0))
