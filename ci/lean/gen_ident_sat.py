#!/usr/bin/env python3
"""Emit formal/Specie/Machines/IdentSat.lean: owed gates that are identities of the construction.

Each owed gate is evaluated symbolically through the builder's own definitions (the compiled
expressions builder_eval.py runs). Cells of the current and next row become polynomials in opaque
atoms: layout selectors pp, free cells, and recurrence columns at the current row. Modulo
    x*x = x   for every atom that is a bit (Env.pp01, Env.free01, Env.witBit01)
    x*y = 0   for every pair Env makes exclusive (ppDisj, mainDisj, mixDisj)
(already a Groebner basis: leading terms x^2, x*y) the gate reduces to 0. The quotients of the
reduction are the certificate, which Lean checks with linear_combination.

A gate that does not reduce to 0, or uses anything non-polynomial (division, modulus, a
comparison, a public input), is not emitted and stays in the residual. Nothing here is trusted:
a wrong certificate is a compile error.
"""
import os, re, sys, collections
ROOT = os.environ.get("SPECIE_ROOT", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
D = os.path.join(ROOT, "formal/Specie")
sys.path.insert(0, os.path.join(ROOT, "ci/lean"))
import owed_classify as M  # noqa: E402
import builder_eval as BE  # noqa: E402
import gen_range_of as R  # noqa: E402

BASE = 1000


class Unsupported(Exception):
    pass


class Poly:
    __slots__ = ("t",)

    def __init__(self, t=None):
        self.t = {k: v for k, v in (t or {}).items() if v}

    @staticmethod
    def const(c):
        return Poly({(): c}) if c else Poly()

    @staticmethod
    def var(v):
        return Poly({((v, 1),): 1})

    def _c(self, o):
        if isinstance(o, Poly):
            return o
        if isinstance(o, bool):
            return Poly.const(int(o))
        if isinstance(o, int):
            return Poly.const(o)
        raise Unsupported(type(o))

    def __add__(self, o):
        o = self._c(o); t = dict(self.t)
        for k, v in o.t.items():
            t[k] = t.get(k, 0) + v
        return Poly(t)
    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.t.items()})

    def __sub__(self, o):
        return self + (-self._c(o))

    def __rsub__(self, o):
        return self._c(o) - self

    def __mul__(self, o):
        o = self._c(o); t = {}
        for k1, v1 in self.t.items():
            for k2, v2 in o.t.items():
                d = dict(k1)
                for x, e in k2:
                    d[x] = d.get(x, 0) + e
                k = tuple(sorted(d.items()))
                t[k] = t.get(k, 0) + v1 * v2
        return Poly(t)
    __rmul__ = __mul__

    def __floordiv__(self, o): raise Unsupported("//")
    __rfloordiv__ = __floordiv__
    def __mod__(self, o): raise Unsupported("%")
    __rmod__ = __mod__
    def __pow__(self, o): raise Unsupported("**")
    def __lt__(self, o): raise Unsupported("<")
    __le__ = __gt__ = __ge__ = __lt__
    def __bool__(self): raise Unsupported("bool")


cb = open(os.path.join(D, "Machines/ColBuilder.lean"), encoding="utf-8").read()
point, rec = BE.load_builder()
built = set(point) | set(rec)


def lst(name):
    m = re.search(r"def %s : List Nat := \[(.*?)\]" % name, cb, re.S)
    return {int(x) for x in re.findall(r"\d+", m.group(1))} if m else set()


def pairs(name):
    m = re.search(r"def %s : List \(Nat × Nat\) := \[(.*?)\]" % name, cb, re.S)
    return {(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*(\d+)\)", m.group(1))} if m else set()


PPB, FRB = lst("ppCols") | lst("ppExtCols"), lst("freeBitCols") | lst("witBitCols")
PPD, MAIND, MIXD = pairs("ppDisjPairs"), pairs("mainDisjPairs"), pairs("mixDisjPairs")
envof = open(os.path.join(D, "Machines/EnvOf.lean"), encoding="utf-8").read()
PPL = {int(x) for x in re.findall(r"theorem pp_(\d+)\b", envof)}


def layout_implications():
    """Pairs (a, b) where pp a = 1 forces pp b = 1 on the real layout for h >= 4."""
    ok = {(a, b) for a in PPL for b in PPL if a != b}
    dj = {(a, b) for a in PPL for b in PPL if a != b}
    nonvac = set()
    for segs, h in ((3, 4), (3, 5), (5, 19), (4, 20), (6, 32)):
        m = BE.Model(11, segs=segs, h=h, n=1, T=segs * h + 4)
        for r in range(segs * h + 3):
            row = {k: m.Pp(r, k) for k in PPL}
            for (a, b) in list(dj):
                if row[a] * row[b]:
                    dj.discard((a, b))
            for (a, b) in list(ok):
                if row[a] > row[b]:
                    ok.discard((a, b))
                elif row[a] == 1:
                    nonvac.add((a, b))
    return ok & nonvac, dj


IMPL, DJL = layout_implications()
PPD = PPD | DJL


class Sym:
    def __init__(self):
        self.memo = {}

    def F(self, row, c):
        return Poly.var(("f", c, row - BASE))

    def Pp(self, row, k):
        return Poly.var(("p", k, row - BASE))

    def PUB(self, k):
        raise Unsupported("pub")

    def C(self, c, row):
        if (c, row) in self.memo:
            return self.memo[(c, row)]
        env = dict(F=self.F, Pp=self.Pp, C=self.C, PUB=self.PUB, r=row)
        if c in point:
            v = eval(point[c], {}, env)
        elif c in rec:
            if row == BASE:
                v = Poly.var(("c", c, 0))
            elif row == BASE + 1:
                v = eval(rec[c][1], {}, dict(env, r=row - 1))
            else:
                raise Unsupported("row")
        else:
            v = self.F(row, c)
        if isinstance(v, (int, bool)):
            v = Poly.const(int(v))
        self.memo[(c, row)] = v
        return v

    def M(self, row, c):
        return self.C(c, row) if c in built else self.F(row, c)


def gate_poly(body):
    if re.search(r"\b(FIRST|LAST)\b", body):
        raise Unsupported("FIRST/LAST")
    py = re.sub(r"\(l (\d+)\)", r"M(%d,\1)" % BASE, body)
    py = re.sub(r"\(n (\d+)\)", r"M(%d,\1)" % (BASE + 1), py)
    py = re.sub(r"\(lp (\d+)\)", r"Pp(%d,\1)" % BASE, py)
    py = re.sub(r"\(np (\d+)\)", r"Pp(%d,\1)" % (BASE + 1), py)
    py = re.sub(r"\(pub_ (\d+)\)", r"PUB(\1)", py)
    s = Sym()
    v = eval(compile(py, "gate", "eval"), {}, dict(M=s.M, Pp=s.Pp, PUB=s.PUB, TRANS=Poly.const(1)))
    return v if isinstance(v, Poly) else Poly.const(int(v))


def is_bit(v):
    kind, k, _ = v
    return (kind == "p" and k in PPB) or (kind == "f" and k in FRB)


def disjoint(a, b):
    (ka, na, oa), (kb, nb, ob) = a, b
    if oa != ob:
        return False
    if ka == "p" and kb == "p":
        return (na, nb) in PPD or (nb, na) in PPD
    if ka == "f" and kb == "f":
        return (na, nb) in MAIND or (nb, na) in MAIND
    if ka == "p" and kb == "f":
        return (na, nb) in MIXD
    if ka == "f" and kb == "p":
        return (nb, na) in MIXD
    return False


def reduce_cert(p, use_impl=False):
    """Reduces p to (quotients per generator, normal form) with p = sum Q_g * g + NF."""
    Q = collections.defaultdict(Poly)
    nf = Poly()
    for mono, coef in p.t.items():
        m = dict(mono)
        while True:
            hit = next((x for x, e in m.items() if e >= 2 and is_bit(x)), None)
            if hit is not None:
                q = dict(m); q[hit] -= 2
                if q[hit] == 0: del q[hit]
                Q[("sq", hit)] = Q[("sq", hit)] + Poly({tuple(sorted(q.items())): coef})
                m[hit] -= 1
                continue
            vs = sorted(x for x in m if is_bit(x))
            pvs = sorted(x for x in m if x[0] == "p")
            im = None if not use_impl else next(((a, b) for a in pvs for b in pvs if a[2] == b[2] and (a[1], b[1]) in IMPL and a != b), None)
            if im is not None:
                a, b = im
                q = dict(m)
                for x in (a, b):
                    q[x] -= 1
                    if q[x] == 0: del q[x]
                Q[("imp", im)] = Q[("imp", im)] + Poly({tuple(sorted(q.items())): coef})
                del m[b]
                continue
            pr = next(((a, b) for i, a in enumerate(vs) for b in vs[i + 1:] if disjoint(a, b)), None)
            if pr is not None:
                q = dict(m)
                for x in pr:
                    q[x] -= 1
                    if q[x] == 0: del q[x]
                Q[("dj", pr)] = Q[("dj", pr)] + Poly({tuple(sorted(q.items())): coef})
                m = None
            break
        if m is not None:
            nf = nf + Poly({tuple(sorted(m.items())): coef})
    return Q, nf


FR = "fr"
PPA = "(Specie.Machines.LayoutJoint.ppAll segs h n)"


def lean_atom(v):
    kind, k, off = v
    row = "r" if off == 0 else "(r + %d)" % off
    if kind == "p":
        return "Specie.Machines.LayoutJoint.ppAll segs h n %s %d" % (row, k)
    if kind == "f":
        return "fr %s %d" % (row, k)
    return "Specie.Machines.ColBuilder.c%d fr %s pub r" % (k, PPA)


def lean_poly(p):
    terms = []
    for mono, coef in sorted(p.t.items()):
        fs = []
        for x, e in mono:
            a = "(" + lean_atom(x) + ")"
            fs += [a] * e
        body = " * ".join(fs) if fs else "1"
        terms.append("(%d) * %s" % (coef, body) if fs else "(%d)" % coef)
    return " + ".join(terms) if terms else "0"


def hyp_name(g):
    kind, x = g
    if kind == "sq":
        return "hs_%s_%d_%d" % (x[0], x[1], x[2])
    (a, b) = x
    if kind == "imp":
        return "hi_%d_%d_%d" % (a[1], b[1], a[2])
    return "hd_%s_%d_%d_%s_%d_%d" % (a[0], a[1], a[2], b[0], b[1], b[2])


def hyp_decl(g):
    """Returns the Lean have-statement proving a generator from the Env fact."""
    kind, x = g
    if kind == "sq":
        k, n, off = x
        A = lean_atom(x)
        row = "r" if off == 0 else "(r+%d)" % off
        if k == "p":
            fact = ("E.pp01 %s %d (by simp [ppCols])" if n in lst("ppCols") else "E.ppExt01 %s %d (by simp [ppExtCols])") % (row, n)
        else:
            fact = ("E.free01 %s %d (by simp [freeBitCols])" if n in lst("freeBitCols") else "E.witBit01 %s %d (by simp [witBitCols])") % (row, n)
        return ("  have %s : (%s) * (%s) = (%s) := by\n    have e := %s\n    try simp only [traceOfFree] at e\n    rcases e with h | h <;> simp [h]\n"
                % (hyp_name(g), A, A, A, fact))
    a, b = x
    row = "r" if a[2] == 0 else "(r+%d)" % a[2]
    if kind == "imp":
        return ("  have %s : (%s) * (%s) = (%s) := by\n    rw [Specie.Machines.EnvOf.pp_%d, Specie.Machines.EnvOf.pp_%d]\n    generalize segs * h = m\n    split_ifs <;> first | rfl | (exfalso; omega) | (rename_i h1 h2; obtain ⟨rfl, _⟩ := h1; simp_all) | simp_all\n"
                % (hyp_name(g), lean_atom(a), lean_atom(b), lean_atom(a), a[1], b[1]))
    if a[0] == "p" and b[0] == "p" and a[1] in PPL and b[1] in PPL:
        return ("  have %s : (%s) * (%s) = 0 := by\n    rw [Specie.Machines.EnvOf.pp_%d, Specie.Machines.EnvOf.pp_%d]\n    generalize segs * h = m\n    split_ifs <;> first | rfl | (exfalso; omega) | (rename_i h1 h2; obtain ⟨rfl, _⟩ := h1; simp_all) | simp_all\n"
                % (hyp_name(g), lean_atom(a), lean_atom(b), a[1], b[1]))
    if a[0] == "p" and b[0] == "p":
        fact = "E.ppDisj %s %d %d (by simp [ppDisjPairs])" % ((row,) + ((a[1], b[1]) if (a[1], b[1]) in PPD else (b[1], a[1])))
        la, lb = ((a, b) if (a[1], b[1]) in PPD else (b, a))
    elif a[0] == "f" and b[0] == "f":
        fact = "E.mainDisj %s %d %d (by simp [mainDisjPairs])" % ((row,) + ((a[1], b[1]) if (a[1], b[1]) in MAIND else (b[1], a[1])))
        la, lb = ((a, b) if (a[1], b[1]) in MAIND else (b, a))
    else:
        pa, fb = (a, b) if a[0] == "p" else (b, a)
        fact = "E.mixDisj %s %d %d (by simp [mixDisjPairs])" % (row, pa[1], fb[1])
        la, lb = pa, fb
    return ("  have %s : (%s) * (%s) = 0 := by\n    have e := %s\n    try simp only [traceOfFree] at e\n    simpa using e\n"
            % (hyp_name(g), lean_atom(la), lean_atom(lb), fact))


per, bodies, al = M.owed_by_field(), M.gate_bodies(), M.aliases()
prev = os.path.join(D, "Machines/IdentSat.lean")
mine = set(re.findall(r"SatModP t (Specie\.Extracted\.[A-Za-z0-9_]+\.o?gc\d+)", open(prev, encoding="utf-8").read())) if os.path.exists(prev) else set()
owed = sorted({g for gs in per.values() for g in gs} | mine)
SKIP = os.path.join(ROOT, "ci/lean/ident_sat.skip")
skip = set(open(SKIP).read().split()) if os.path.exists(SKIP) else set()

out_gates, why = [], collections.Counter()
for g in owed:
    ext = al.get(g, g)
    mm = re.match(r"^Specie\.Extracted\.([A-Za-z0-9_]+)\.(o?gc\d+)$", ext)
    b = bodies.get(ext, "")
    if not mm or not b or ext in skip:
        continue
    try:
        p = gate_poly(b)
        Q, nf = reduce_cert(p)
        if nf.t:
            Q, nf = reduce_cert(p, True)
    except Unsupported as e:
        why["unsupported " + str(e)] += 1
        continue
    if nf.t:
        why["does not reduce"] += 1
        continue
    out_gates.append((mm.group(1), mm.group(2), b, Q))

head = """-- OWED GATES THAT ARE IDENTITIES OF THE CONSTRUCTION, WITH CERTIFICATES.  GENERATED by ci/lean/gen_ident_sat.py -- do not edit.
--
-- Each gate, evaluated through the builder's own definitions, reduces to 0 modulo `x*x = x` (layout selectors / witness bits) and `x*y = 0`
-- (the pairs `Env` makes exclusive). The generator computes the quotients; Lean checks them with `linear_combination`.
import Specie.Machines.ShapeSat
__IMPORTS__

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Specie.Machines.IdentSat

open Specie.Trace Specie.Lift Specie.Machines.ConstructProbe Specie.Machines.DefBridge Specie.Machines.SelDataSat Specie.Machines.ColBuilder

theorem vanish_of {e : Int} (h : e = 0) : e % 2130706433 = 0 := by simp [h]

variable {fr : Nat → Specie.Machines.ColBuilder.Row} {t : Trace}
""".replace("\\u2192", "→")
defs = {n: refs for n, kind, body, refs in R.columns()}
regs = sorted({reg for reg, _, _, _ in out_gates})
head = head.replace("__IMPORTS__", "\n".join("import Specie.Extracted%s" % r_ for r_ in regs))
mods = {}
for dp, _, fns in os.walk(D):
    for f in sorted(fns):
        if f.startswith("Extracted") and f.endswith(".lean") and not f.endswith("Proof.lean"):
            p = os.path.join(dp, f)
            for l in open(p, encoding="utf-8"):
                m_ = re.match(r"^namespace Specie\.Extracted\.([A-Za-z0-9_]+)$", l)
                if m_:
                    mods.setdefault(m_.group(1), os.path.relpath(p, D)[:-5].replace(os.sep, "."))
                    break
head = head.replace("\n".join("import Specie.Extracted%s" % r_ for r_ in regs), "\n".join("import Specie.%s" % mods[r_] for r_ in regs if r_ in mods))
o = [head]
for reg, name, b, Q in out_gates:
    lcols = sorted({int(x) for x in re.findall(r"\(l (\d+)\)", b)})
    ncols = sorted({int(x) for x in re.findall(r"\(n (\d+)\)", b)})
    uses_next = bool(ncols) or bool(re.search(r"\(np \d+\)", b)) or "TRANS" in b
    gcols = sorted(set(lcols) | set(ncols))
    seen, st = set(), [c for c in gcols if c in built]
    while st:
        c = st.pop()
        if c in seen:
            continue
        seen.add(c)
        st += [k for k in defs.get(c, []) if k in built]
    unf = ", ".join("Specie.Machines.ColBuilder.c%d" % c for c in sorted(seen))
    rw = ["Specie.Machines.ColBuilder.col_%d" % c for c in gcols if c in built]
    rw += ["(show Specie.Machines.ColBuilder.col %d fr %s pub r = fr r %d from rfl)" % (c, PPA, c) for c in lcols if c not in built]
    rw += ["(show Specie.Machines.ColBuilder.col %d fr %s pub (r + 1) = fr (r + 1) %d from rfl)" % (c, PPA, c) for c in ncols if c not in built]
    gens = [g for g in sorted(Q, key=str) if Q[g].t]
    hyps = [hyp_decl(g) for g in gens]
    lc = " + ".join("(%s) * %s" % (lean_poly(Q[g]), hyp_name(g)) for g in gens) or "0"
    core = ["simp only [Specie.Extracted.%s.%s, traceOfFree%s]" % (reg, name, ", hn, Specie.Trace.trans, hT, ↓reduceIte" if uses_next else "")]
    if rw:
        core.append("simp only [%s]" % ", ".join(rw))
    if unf:
        core.append("simp only [%s]" % unf)
    for hd in hyps:
        core += hd.rstrip("\n").replace("\n  ", "\n").lstrip().split("\n") if False else [l_.rstrip() for l_ in hd.rstrip("\n").split("\n")]
    core += ["apply vanish_of", "linear_combination " + lc]
    prologue = ["  intro r hr", "  obtain ⟨T, segs, h, n, ss, s, wired, pub, v, hfr, ht, -, hh4, -⟩ := SR.ex", "  subst ht", "  have hmod1 : 1 % h = 1 := Nat.mod_eq_of_lt (by omega)"]
    if uses_next:
        txt = "\n".join(prologue) + "\n  by_cases hT : r + 1 < T\n  · have hn : nextRow T r = r + 1 := by simp [nextRow, Nat.mod_eq_of_lt hT]\n"
        txt += "\n".join(("    " + l_.lstrip() if not l_.startswith("  ") else "  " + l_) for l_ in core) + "\n"
        txt += ("  · have : Specie.Trace.trans T r = 0 := by simp [Specie.Trace.trans, hT]\n"
                "    simp only [Specie.Extracted.%s.%s, traceOfFree]\n    rw [this]; simp\n" % (reg, name))
    else:
        txt = "\n".join(prologue) + "\n" + "\n".join(("  " + l_.lstrip() if not l_.startswith("  ") else l_) for l_ in core) + "\n"
    o.append("\ntheorem sat_%s_%s (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : Specie.Machines.SelDataSat.SelRec fr t) (E : Specie.Machines.ColBuilder.Env fr t.pp) :\n"
             "    SatModP t Specie.Extracted.%s.%s := by\n%s" % (reg, name, reg, name, txt))
o.append("\nend Specie.Machines.IdentSat\n")
open(os.path.join(D, "Machines/IdentSat.lean"), "w", encoding="utf-8").write("".join(o).replace("→", "→"))
print("wrote Machines/IdentSat.lean: %d gates certified; not emitted: %s" % (len(out_gates), dict(why)))
