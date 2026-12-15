#!/usr/bin/env python3
"""Emit the DEF-gate bridge: `SatModP t ogcN` from the column builder's satisfaction proofs.

The builder proves each derived column satisfies its defining equation as an integer equation over
its own environment at rows r and r+1. ModPremises wants the same gate mod p over the trace's rows
with plonky3's cyclic next row. Three links close the gap: Built t (trace columns are the builder's
columns), colEq_<C> (the dispatch `col C` meets the column cC) and nextRow_succ (the cyclic next row
is r+1 exactly where TRANS is on). Only gates guarded by TRANS or a pp selector are emitted; a gate
reading the next row without a TRANS guard is skipped, since at the last row it reads row 0.
Skipped gates are listed in the module as an explicit residual list.
Usage: gen_def_bridge.py [region ...]     (no args = every region)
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


def bundle_gates():
    return _gate_roots.root_gates()


ROOT = os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
D = os.path.join(ROOT, "formal/Specie")
CHUNKS = int(os.environ.get("DEF_CHUNKS", "8"))
EXCLUDE = os.environ.get("DEF_EXCLUDE",
                         os.path.join(ROOT, "ci/lean/def_bridge_exclusions.txt"))

spec = importlib.util.spec_from_file_location("gcb", os.path.join(ROOT, "ci/lean/gen_col_builder.py"))
gcb = importlib.util.module_from_spec(spec)
sys.modules["gcb"] = gcb
spec.loader.exec_module(gcb)


def used_equations():
    _, _, _, _, _, origin, used, _, _ = gcb.build()
    out = {}
    for col, eqs in used.items():
        for acc, g, rhs in eqs:
            body = origin.get((col, acc, tuple(sorted(g)), rhs))
            if body is not None:
                out.setdefault((col, acc), set()).add(body.strip())
    return out

BODY = re.compile(r"^def (o?gc\d+) \(l n lp np pub_ : Row\) \(FIRST LAST TRANS : Int\) : Int := (.*)$")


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


BUNDLE_STRUCTS = [("DerivGates", "Machines/DerivedRanges.lean"), ("MatGates", "Machines/MaturationGates.lean"),
                  ("AccGates", "Machines/AccumulatorRanges.lean"), ("SecAccGates", "Machines/AccumulatorRanges.lean")]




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


def gate_aliases():
    out = {}
    pat = re.compile(r"^def ([A-Za-z_][A-Za-z_0-9'_]*) : Gate := (Specie\.Extracted\.[A-Za-z0-9_]+\.o?gc\d+)\s*$")
    for f in glob.glob(os.path.join(D, "**", "*.lean"), recursive=True):
        ns = None
        for l in open(f).read().splitlines():
            if l.startswith("namespace "):
                ns = l.split()[1]
            m = pat.match(l)
            if m and ns:
                out[ns + "." + m.group(1)] = m.group(2)
    cnt = {}
    for k in out:
        cnt[k.rsplit(".", 1)[1]] = cnt.get(k.rsplit(".", 1)[1], 0) + 1
    for k, v in list(out.items()):
        bare = k.rsplit(".", 1)[1]
        if cnt[bare] == 1:
            out[bare] = v
    return out


def primed_columns():
    out = set()
    for l in open(os.path.join(D, "Machines/ColBuilder.lean")).read().splitlines():
        m = re.match(r"^theorem sat_c(\d+)' \(E : Env free pp\) \(r : Nat\) :$", l)
        if m:
            out.add(int(m.group(1)))
    return out


def doubled_columns():
    out = set()
    for l in open(os.path.join(D, "Machines/ColBuilder.lean")).read().splitlines():
        m = re.match(r"^theorem sat_c(\d+)'' \(E : Env free pp\) \(r : Nat\) :$", l)
        if m:
            out.add(int(m.group(1)))
    return out


def sat_columns():
    cols = {}
    lines = open(os.path.join(D, "Machines/ColBuilder.lean")).read().splitlines()
    for i, l in enumerate(lines):
        m = re.match(r"^theorem sat_c(\d+) \(E : Env free pp\) \(r : Nat\) :$", l)
        if not m:
            continue
        n = int(m.group(1))
        stmt = []
        for j in range(i + 1, min(i + 12, len(lines))):
            if lines[j].startswith("theorem "):
                break
            stmt.append(lines[j])
            if lines[j].rstrip().endswith(":= by"):
                break
        body = "\n".join(stmt)
        cols.setdefault(n, set()).add(
            "n" if ("c%d free pp pub (r+1)" % n) in body else "l")
    return cols


def translate(e):
    e = re.sub(r"\(l (\d+)\)", r"(t.main r \1)", e)
    e = re.sub(r"\(n (\d+)\)", r"(t.main (r + 1) \1)", e)
    e = re.sub(r"\(lp (\d+)\)", r"(t.pp r \1)", e)
    e = re.sub(r"\(np (\d+)\)", r"(t.pp (r + 1) \1)", e)
    e = re.sub(r"\(pub_ (\d+)\)", r"(t.pub_ \1)", e)
    return e


def strip_outer_parens(e):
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


HEADER = '''-- THE DEF-GATE BRIDGE -- chunk %d.  GENERATED by ci/lean/gen_def_bridge.py -- do not edit.
--
-- Each theorem turns the column builder's integer satisfaction proof for a derived column into the
-- `SatModP` the composition's premise bundle asks for. The skeleton is the one `Specie/Block/DefBridgeProbe.lean`
-- established: rewrite the trace's column to the builder's (`Built`), meet the dispatch accessor with the
-- column (`colEq_*`, rfl but not up to ring), and use `nextRow T r = r + 1` where TRANS is on.
import Specie.Machines.DefBridge
'''

PRELUDE_CORE = '''
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

namespace Specie.Machines.DefBridge

open Specie.Trace Specie.Lift

variable {t : Trace} {fr : Nat → Specie.Machines.ColBuilder.Row}
'''

CORE = '''-- THE DEF-GATE BRIDGE -- the shared core.  GENERATED by ci/lean/gen_def_bridge.py -- do not edit.
--
-- `Built` is the whole content: it says the trace's columns carry the values the column builder derives for
-- them. For a genuinely free column the builder's accessor returns `free r c`, so `Built` is an identity
-- there and says nothing; all of its force is on the derived columns. It is a HYPOTHESIS here -- producing
-- it is the construction's job, not this module's.
import Specie.Machines.ColBuilder
import Specie.Machines.KoalaLift
%%IMPORTS%%
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.DefBridge

open Specie.Trace Specie.Lift

variable {t : Trace} {fr : Nat → Specie.Machines.ColBuilder.Row}

/-- **the trace IS the construction** on every column the builder derives -/
def Built (t : Trace) : Prop :=
  ∀ c r, t.main r c = Specie.Machines.ColBuilder.col c t.main t.pp t.pub_ r

/-- the same obligation against the FREE ASSIGNMENT the construction was built from. `traceOfFree`
    satisfies this by `rfl` for every column; the fixpoint form above cannot be satisfied that way,
    which is why the gate theorems below take this one. -/
def BuiltF (fr : Nat → Specie.Machines.ColBuilder.Row) (t : Trace) : Prop :=
  ∀ c r, t.main r c = Specie.Machines.ColBuilder.col c fr t.pp t.pub_ r

/-- the cyclic next row is the successor wherever the transition selector is on -/
theorem nextRow_succ {T r : Nat} (h : r + 1 < T) : nextRow T r = r + 1 :=
  Nat.mod_eq_of_lt h

%%COLEQ%%
%%WRAPQUIET%%
end Specie.Machines.DefBridge
'''


DERIVED = set()


def main():
    global DERIVED
    want = set(sys.argv[1:])
    excluded = set()
    if EXCLUDE and os.path.exists(EXCLUDE):
        excluded = set(l.strip() for l in open(EXCLUDE) if l.strip()
                       and not l.startswith("#"))
    bodies = gate_bodies()
    satcols = sat_columns()
    USED = used_equations()
    PRIMED = primed_columns()
    DOUBLED = doubled_columns()
    DERIVED = set(int(x) for x in re.findall(
        r'^def c(\d+) \(free pp', open(os.path.join(D, 'Machines/ColBuilder.lean')).read(), re.M))

    emit, skipped = [], []
    aliases = gate_aliases()
    n_alias = 0
    for g in sorted(set(modpremises_gates()) | set(bundle_gates())):
        if g in aliases:
            g = aliases[g]; n_alias += 1
        b = bodies.get(g)
        if b is None:
            continue
        m = re.match(r"^Specie\.Extracted\.([A-Za-z0-9_]+)\.(o?gc\d+)$", g)
        if not m:
            continue
        region, gname = m.group(1), m.group(2)
        if want and region not in want:
            continue
        try:
            res = gcb.classify(b)
        except Exception:
            continue
        if not res or res[0] != "DEF":
            continue
        col = res[2]
        if col not in satcols:
            skipped.append((g, col, "the builder does not prove this column"))
            continue
        if b.strip() not in USED.get((col, res[1]), ()):
            skipped.append((g, col, "not the equation the builder used to define this column -- another "
                                    "gate determines the same cell and this one is a further constraint"))
            continue
        if res[1] not in satcols[col]:
            skipped.append((g, col, "the builder's lemma solves the OTHER row of this column -- this gate "
                                    "and the one it proves are different constraints"))
            continue
        try:
            fs = [strip_outer_parens(f) for f in gcb.factors(b)]
        except Exception:
            skipped.append((g, col, "the guard could not be factored"))
            continue
        has_trans = any(f == "TRANS" for f in fs)
        mentions_next = bool(re.search(r"\((?:n|np) \d+\)", b))
        wrap = mentions_next and not has_trans
        guard_cols = sorted(set(int(mm.group(1)) for f in gcb.factors(b)
                                for mm in re.finditer(r"^\(?lp (\d+)\)?$", strip_outer_parens(f))))
        if wrap and len(guard_cols) != 1:
            skipped.append((g, col,
                            "reads the next row with no TRANS guard and no single pp selector to quiet"))
            continue
        if any(f in ("FIRST", "LAST") for f in fs):
            skipped.append((g, col, "guarded by FIRST or LAST, not handled here"))
            continue
        if g in excluded:
            skipped.append((g, col, "the builder's lemma does not prove THIS gate "
                                     "(a second constraint on a column defined by another)"))
            continue
        emit.append((g, region, gname, col, b, has_trans, mentions_next, wrap, guard_cols))

    for old_chunk in glob.glob(os.path.join(D, "DefBridge[0-9]*.lean")):
        os.remove(old_chunk)
    regions = sorted(set(e[1] for e in emit))
    cols = sorted(set(e[3] for e in emit))

    coleq = []
    for c in cols:
        coleq.append(
            "/-- the dispatch meets column %d -/\n"
            "theorem colEq_%d (free pp : Nat → Specie.Machines.ColBuilder.Row) "
            "(pub : Specie.Machines.ColBuilder.Row) (r : Nat) :\n"
            "    Specie.Machines.ColBuilder.col %d free pp pub r = Specie.Machines.ColBuilder.c%d free pp pub r := rfl\n"
            % (c, c, c, c))
    rmods = region_modules()
    missing = [r for r in regions if "Specie.Extracted." + r not in rmods]
    assert not missing, "no module declares namespace(s): %s" % missing
    core = CORE.replace("%%IMPORTS%%",
                        "".join("import Specie.%s\n" % rmods["Specie.Extracted." + r]
                                for r in regions))
    core = core.replace("%%COLEQ%%", "\n".join(coleq))
    wraps = [(g, gc[0]) for g, _, _, _, _, _, _, w, gc in emit if w]
    if wraps:
        wq = ["/-- **the obligation** for the gates that read the next row under a `pp` guard: that\n"
              "    guard is off on the last row, where the cyclic next row wraps to row 0. Bundled so\n"
              "    the assembly takes one hypothesis rather than one per gate. -/\n",
              "structure WrapQuiet (t : Trace) : Prop where\n"]
        for g, gc in wraps:
            wq.append("  %s : t.pp (t.T - 1) %d = 0\n"
                      % (g.replace("Specie.Extracted.", "").replace(".", "_"), gc))
        core = core.replace("%%WRAPQUIET%%", "".join(wq) + "\n")
    else:
        core = core.replace("%%WRAPQUIET%%", "")
    open(os.path.join(D, "Machines/DefBridge.lean"), "w").write(core)

    per = (len(emit) + CHUNKS - 1) // max(CHUNKS, 1)
    files = []
    for ci in range(CHUNKS):
        lo, hi = ci * per, min((ci + 1) * per, len(emit))
        if lo >= hi:
            continue
        o = [HEADER % ci, PRELUDE_CORE, "\n"]
        for g, region, gname, col, b, has_trans, mentions_next, wrap, guard_cols in emit[lo:hi]:
            short = "%s_%s" % (region, gname)
            fs = gcb.factors(b)
            solved = [f for f in fs
                      if re.search(r"\(l %d\)" % col, f) or re.search(r"\(n %d\)" % col, f)]
            def unit(f):
                return strip_outer_parens(f) == "1"
            guard = [f for f in fs
                     if f not in solved and strip_outer_parens(f) != "TRANS" and not unit(f)]
            key = translate(b if not has_trans else
                            " * ".join(f for f in fs
                                       if strip_outer_parens(f) != "TRANS" and not unit(f)) or "(0)")
            rws = []
            if ("(t.main r %d)" % col) in key:
                rws.append("h1")
            if ("(t.main (r + 1) %d)" % col) in key:
                rws.append("h2")
            if not rws:
                continue
            cstr = ("".join("(%s) * " % translate(f) for f in guard)) if guard else ""
            hdefs = []
            if "h1" in rws:
                hdefs.append("    have h1 : t.main r %d = Specie.Machines.ColBuilder.c%d fr t.pp t.pub_ r := by\n"
                             "      rw [B %d r]; rfl\n" % (col, col, col))
            if "h2" in rws:
                hdefs.append("    have h2 : t.main (r + 1) %d "
                             "= Specie.Machines.ColBuilder.c%d fr t.pp t.pub_ (r + 1) := by\n"
                             "      rw [B %d (r + 1)]; rfl\n" % (col, col, col))
            others = []
            for mm in re.finditer(r"\(l (\d+)\)", b):
                k = int(mm.group(1))
                if k != col: others.append((0, k))
            for mm in re.finditer(r"\(n (\d+)\)", b):
                k = int(mm.group(1))
                if k != col: others.append((1, k))
            seen_o = set()
            for off, k in others:
                if (off, k) in seen_o: continue
                seen_o.add((off, k))
                rowtxt = "r" if off == 0 else "(r + 1)"
                nm = "hc%d_%d" % (off, k)
                tgt = ("fr %s %d" % (rowtxt, k)) if k not in DERIVED else (
                    "Specie.Machines.ColBuilder.c%d fr t.pp t.pub_ %s" % (k, rowtxt))
                hdefs.append("    have %s : t.main %s %d = %s := by\n      rw [B %d %s]; rfl\n"
                             % (nm, rowtxt, k, tgt, k, rowtxt))
                rws.append(nm)
            sig = ("theorem sat_%s (B : BuiltF fr t) (E : Specie.Machines.ColBuilder.Env fr t.pp)" % short)
            if wrap:
                sig += " (WQ : WrapQuiet t) :"
            else:
                sig += " :"
            o.append("%s\n    SatModP t %s := by\n" % (sig, g))
            if has_trans or wrap:
                o.append("  intro r hr\n  by_cases hT : r + 1 < t.T\n")
                o.append("  \u00b7 have hnr : nextRow t.T r = r + 1 := nextRow_succ hT\n")
                o.append("    have hs := Specie.Machines.ColBuilder.sat_c%d (pub := t.pub_) E r\n" % col)
                if col in PRIMED:
                    o.append("    have hs' := Specie.Machines.ColBuilder.sat_c%d' (pub := t.pub_) E r\n" % col)
                if col in DOUBLED:
                    o.append("    have hs'' := Specie.Machines.ColBuilder.sat_c%d'' (pub := t.pub_) E r\n" % col)
                o.extend(hdefs)
                alts = ["linear_combination %shs" % cstr, "linear_combination hs"]
                if col in PRIMED:
                    alts += ["linear_combination %shs'" % cstr, "linear_combination hs'"]
                if col in DOUBLED:
                    alts += ["linear_combination %shs''" % cstr, "linear_combination hs''"]
                o.append("    have key : %s = 0 := by\n      rw [%s]\n"
                         "      -- some `sat_c` statements already carry the guard and some do not, so the\n"
                         "      -- coefficient is tried both ways rather than guessed; a PAIR column also\n"
                         "      -- has a primed twin, and which of the two is this gate's equation depends\n"
                         "      -- on which one the builder chose as the definition\n"
                         "      first\n%s"
                         % (key, ", ".join(rws),
                            "".join("        | %s\n" % a for a in alts)))
                if has_trans:
                    o.append("    simp only [%s, hnr, Specie.Trace.trans, if_pos hT, one_mul, key]\n"
                             "    simp\n" % g)
                    o.append("  \u00b7 have h0 : Specie.Trace.trans t.T r = 0 := by\n"
                             "      unfold Specie.Trace.trans; rw [if_neg hT]\n")
                    o.append("    simp only [%s, h0, zero_mul]\n    simp\n" % g)
                else:
                    o.append("    simp only [%s, hnr, key]\n    simp\n" % g)
                    o.append("  \u00b7 have hlast : r = t.T - 1 := by omega\n")
                    o.append("    simp only [%s, hlast, WQ.%s, zero_mul]\n    simp\n" % (g, short))
            else:
                o.append("  intro r hr\n")
                o.append("  have hs := Specie.Machines.ColBuilder.sat_c%d (pub := t.pub_) E r\n" % col)
                if col in PRIMED:
                    o.append("  have hs' := Specie.Machines.ColBuilder.sat_c%d' (pub := t.pub_) E r\n" % col)
                if col in DOUBLED:
                    o.append("  have hs'' := Specie.Machines.ColBuilder.sat_c%d'' (pub := t.pub_) E r\n" % col)
                o.extend(h.replace("    have", "  have").replace("      rw", "    rw") for h in hdefs)
                alts = ["linear_combination %shs" % cstr, "linear_combination hs"]
                if col in PRIMED:
                    alts += ["linear_combination %shs'" % cstr, "linear_combination hs'"]
                if col in DOUBLED:
                    alts += ["linear_combination %shs''" % cstr, "linear_combination hs''"]
                o.append("  have key : %s = 0 := by\n    rw [%s]\n    first\n%s"
                         % (key, ", ".join(rws),
                            "".join("      | %s\n" % a for a in alts)))
                o.append("  simp only [%s, key]\n  simp\n" % g)
        o.append("\nend Specie.Machines.DefBridge\n")
        name = "Machines/DefBridge%d.lean" % ci
        open(os.path.join(D, name), "w").write("".join(o))
        files.append(name)

    resid = ["-- THE DEF GATES THIS BRIDGE DOES NOT DISCHARGE.  GENERATED -- do not edit.\n",
             "--\n",
             "-- Listed so the obligation is visible rather than absent. The largest group reads the next\n",
             "-- row under a `pp` guard instead of TRANS: at the cyclic last row it reads row 0, which the\n",
             "-- builder's `r+1` statements say nothing about, so a generated bridge there would be unsound.\n",
             "--\n"]
    byreason = collections.Counter(r for _, _, r in skipped)
    for reason, n in byreason.most_common():
        resid.append("-- %4d  %s\n" % (n, reason))
    resid.append("--\n")
    for g, col, reason in skipped:
        resid.append("--   %s  (column %d) -- %s\n" % (g, col, reason))
    open(os.path.join(D, "DefBridgeResidual.txt"), "w").write("".join(resid))

    print("emitted %d bridges over %d columns in %d chunk(s); %d skipped"
          % (len(emit), len(cols), len(files), len(skipped)))
    for reason, n in byreason.most_common():
        print("   skipped %4d: %s" % (n, reason))


if __name__ == "__main__":
    main()
