#!/usr/bin/env python3
"""Emit formal/Specie/Machines/CanonRange.lean: a range fact for every built column.

For each column that canon_certify.py certifies and this generator can prove, the output states
`0 <= c < p` (or `c = 0 ∨ c = 1` for bit columns), derived from `CanonEnv`.
Supported column bodies are polynomials over atoms, `%` atoms, and one top-level `if`.
Each proof splits on the bit atoms and closes every case with `simp` and `omega`.
"""
import contextlib, io, os, re, sys
ROOT = os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
sys.path.insert(0, os.path.join(ROOT, "ci/lean"))
_buf = io.StringIO()
with contextlib.redirect_stdout(_buf):
    import canon_certify as CC
P = CC.P
status, point, rec, FREEBIT, PPBOOL, PPRANGE = CC.status, CC.point, CC.rec, CC.FREEBIT, CC.PPBOOL, CC.PPRANGE
strip, split_top = CC.strip, CC.split_top

ROWRE = r"(\(\s*r\s*\+\s*1\s*\)|r|\d+)"
used_ppd, used_fd, used_mix = set(), set(), False

def rowtxt(r):
    r = r.replace(" ", "")
    return r if r in ("r", "0") or re.fullmatch(r"\d+", r) else r

def leaf_of(e, cself):
    """Classify a leaf expression as bit, value, range-bounded value, self reference or dependency."""
    e = e.strip()
    m = re.fullmatch(r"free %s (\d+)" % ROWRE, e)
    if m:
        c = int(m.group(2)); R = rowtxt(m.group(1))
        if c in CC.FREEBOX: return ("valb:%d" % CC.FREEBOX[c], e, "E.i%d %s" % (c, R))
        return ("bit", e, "E.fbit %s %d (by decide)" % (R, c)) if c in FREEBIT else ("val", e, "E.fval %s %d" % (R, c))
    m = re.fullmatch(r"pub (\d+)", e)
    if m: return ("val", e, "E.pubr %s" % m.group(1))
    m = re.fullmatch(r"pp %s (\d+)" % ROWRE, e)
    if m:
        k = int(m.group(2)); R = rowtxt(m.group(1))
        if k in PPRANGE: return ("valle:%d" % PPRANGE[k][1], e, "E.pr%d %s" % (k, R))
        return ("bit", e, "E.pbit %s %d (by decide)" % (R, k))
    m = re.fullmatch(r"c(\d+) free pp pub %s" % ROWRE, e)
    if m:
        d = int(m.group(1)); R = rowtxt(m.group(2))
        if d == cself: return ("self", e, "ih")
        st = status.get(d, "FAIL")
        if st == "BIT": return ("bit", e, "canon_c%d E %s" % (d, R))
        if st == "RANGE":
            if d in CC.BOUND: return ("valb:%d" % (CC.BOUND[d] + 1), e, "canon_c%d E %s" % (d, R))
            return ("val", e, "canon_c%d E %s" % (d, R))
        return None
    return None

CURMODE = [None]
UNF = set()
INL = [False]

def inline_text(d, rowtxt_):
    """Return the body of point column `d` with its row variable replaced by the use's row."""
    R = rowtxt_ if re.fullmatch(r"\w+", rowtxt_) else "(" + rowtxt_ + ")"
    return re.sub(r"\br\b", R, point[d])

def collect(e, cself, atoms):
    """Walk +, - and * recording leaves and `%` atoms; False if a term is unsupported."""
    e = strip(e)
    indicator = re.fullmatch(r"if (.+) then (.+) else (.+)", e)
    if indicator and {strip(indicator[2]), strip(indicator[3])} == {"0", "1"}:
        term = f"({e})"
        atoms[term] = ("bit", term, f"by by_cases hsel : {indicator[1]} <;> simp [hsel]")
        return True
    parts, _ = split_top(e, ["+", "-"])
    if len(parts) > 1: return all(collect(p, cself, atoms) for p in parts)
    parts, _ = split_top(e, ["*"])
    if len(parts) > 1: return all(collect(p, cself, atoms) for p in parts)
    if re.fullmatch(r"-?\d+", e): return True
    if e.startswith("-"): return collect(e[1:], cself, atoms)
    if INL[0]:
        m = re.fullmatch(r"c(\d+) free pp pub (%s)" % ROWRE, e)
        if m and int(m.group(1)) in point and int(m.group(1)) not in rec and int(m.group(1)) != cself and not re.search(r" / | % |\bif\b", point[int(m.group(1))]):
            d = int(m.group(1)); UNF.add(d)
            return collect(inline_text(d, m.group(2)), cself, atoms)
    parts, seps = split_top(e, ["%"])
    if len(parts) == 2 and re.fullmatch(r"\d+", parts[1].strip()):
        m = int(parts[1].strip()); txt = "(" + strip(parts[0]) + ") % " + parts[1].strip()
        if m == 2: atoms[txt] = ("bit", txt, "Int.emod_two_eq_zero_or_one _")
        else: atoms[txt] = ("valb:%d" % m, txt, "⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩")
        return True
    parts, seps = split_top(e, ["/"])
    if len(parts) == 2 and re.fullmatch(r"\d+", parts[1].strip()):
        m = int(parts[1].strip()); num = strip(parts[0])
        rng = CC.interval(num, status)
        if rng is None or rng[0] < 0: return False
        if not collect(num, cself, atoms): return False
        txt = "(" + num + ") / " + parts[1].strip()
        atoms[txt] = ("valb:%d" % (rng[1] // m + 1), txt, "by omega")
        return True
    lf = leaf_of(e, cself)
    if lf is None: return False
    atoms[lf[1]] = lf
    return True

def goal_of(expr, st, B=None):
    if st == "BIT": return "%s = 0 ∨ %s = 1" % (expr, expr)
    return "0 ≤ %s ∧ %s < %d" % (expr, expr, (B if B is not None else P - 1) + 1)

def poly_proof(e, st, cself, indent, ctx_exprs=None):
    atoms = {}
    if not collect(e, cself, atoms): return None
    lines = []
    names = {}
    bits = []
    for i, (txt, (kind, t, src)) in enumerate(atoms.items()):
        h = "a%d" % i; names[txt] = h
        if kind == "bit":
            lines.append("have %s : %s = 0 ∨ %s = 1 := %s" % (h, t, t, src)); bits.append(h)
            if "%" in t: lines.append("generalize %s = t%d at %s ⊢" % (t, i, h))
        elif kind == "self":
            lines.append("have %s := ih" % h)
            if status[cself] == "BIT": bits.append(h)
        else:
            if kind.startswith("valle:"): lines.append("have %s : 0 ≤ %s ∧ %s ≤ %d := %s" % (h, t, t, int(kind.split(":")[1]), src))
            else: lines.append("have %s : 0 ≤ %s ∧ %s < %d := %s" % (h, t, t, int(kind.split(":")[1]) if kind.startswith("valb:") else P, src))
            if "%" in t: lines.append("generalize %s = t%d at %s ⊢" % (t, i, h))
    if CURMODE[0] in ("side", "inline+side") or (any(re.fullmatch(r"pp %s 6" % ROWRE, t) for t in atoms) and any(re.fullmatch(r"free %s 4608" % ROWRE, t) for t in atoms)):
        rows = set()
        for txt in atoms:
            for mm in re.finditer(r"(?:free|pp) (%s) (?:2955|4608|4375|6|32|1)\b" % ROWRE, txt):
                rows.add(rowtxt(mm.group(1)))
        for R in sorted(rows):
            tag = re.sub(r"\W", "", R)
            lines.append("have s6_%s := E.side6 %s" % (tag, R))
            lines.append("have s32a_%s := E.p32a %s" % (tag, R))
            lines.append("have s32b_%s := E.p32b %s" % (tag, R))
            for k in (2955, 4608, 4375):
                lines.append("have sb%d_%s : 0 ≤ free %s %d ∧ free %s %d ≤ 1 := by rcases E.fbit %s %d (by decide) with h | h <;> omega" % (k, tag, R, k, R, k, R, k))
            for ka, kb in ((2954, 2955), (2955, 2969), (2955, 4374), (2955, 4376)):
                used_fd.add((ka, kb))
                lines.append("have x%d_%d_%s : free %s %d + free %s %d ≤ 1 := by rcases E.fdisj %s %d %d (by decide) with h | h <;> rcases E.fbit %s %d (by decide) with g | g <;> rcases E.fbit %s %d (by decide) with k | k <;> omega" % (ka, kb, tag, R, ka, R, kb, R, ka, kb, R, ka, R, kb))
            lines.append("have sp6_%s : 0 ≤ pp %s 6 ∧ pp %s 6 ≤ 1 := by rcases E.pbit %s 6 (by decide) with h | h <;> omega" % (tag, R, R, R))
    bl = [(txt, a) for txt, a in atoms.items() if a[0] == "bit"]
    for i, (t1, a1) in enumerate(bl):
        for t2, a2 in bl[i + 1:]:
            m1 = re.fullmatch(r"pp %s (\d+)" % ROWRE, t1); m2 = re.fullmatch(r"pp %s (\d+)" % ROWRE, t2)
            f1 = re.fullmatch(r"free %s (\d+)" % ROWRE, t1); f2 = re.fullmatch(r"free %s (\d+)" % ROWRE, t2)
            if m1 and m2 and m1.group(1).replace(" ", "") == m2.group(1).replace(" ", "") and CC.pp_disj(int(m1.group(2)), int(m2.group(2))):
                k1, k2 = int(m1.group(2)), int(m2.group(2)); used_ppd.add((k1, k2))
                lines.append("have d%d_%d : %s + %s ≤ 1 := by rcases E.pdisj %s %d %d (by decide) with h | h <;> rcases E.pbit %s %d (by decide) with g | g <;> rcases E.pbit %s %d (by decide) with k | k <;> omega" % (k1, k2, t1, t2, rowtxt(m1.group(1)), k1, k2, rowtxt(m1.group(1)), k1, rowtxt(m1.group(1)), k2))
            elif f1 and f2 and f1.group(1).replace(" ", "") == f2.group(1).replace(" ", ""):
                k1, k2 = int(f1.group(2)), int(f2.group(2))
                if k1 in (2954, 2955, 2969, 4374, 4376, 4375) and k2 in (2954, 2955, 2969, 4374, 4376, 4375) and {k1, k2} != {2955, 4375}:
                    used_fd.add((k1, k2))
                    lines.append("have e%d_%d : %s + %s ≤ 1 := by rcases E.fdisj %s %d %d (by decide) with h | h <;> rcases E.fbit %s %d (by decide) with g | g <;> rcases E.fbit %s %d (by decide) with k | k <;> omega" % (k1, k2, t1, t2, rowtxt(f1.group(1)), k1, k2, rowtxt(f1.group(1)), k1, rowtxt(f1.group(1)), k2))
    for t1, a1 in atoms.items():
        for t2, a2 in atoms.items():
            m1 = re.fullmatch(r"pp r ([01])", t1)
            if m1 and t2 == "pp (r+1) 3":
                lines.append("have x%s3 : %s + %s ≤ 1 := E.x%s3 r" % (m1.group(1), t1, t2, m1.group(1)))
    cases = ""
    hs = [names[t] for t, a in atoms.items() if a[0] == "bit" or (a[0] == "self" and status[cself] == "BIT")]
    if hs:
        segs_ = []
        for i, h in enumerate(hs):
            rest_ = hs[i + 1:]
            clr = ("clear " + " ".join(rest_) + "; ") if rest_ else ""
            segs_.append("rcases %s with %s | %s <;> (try (exfalso; %somega))" % (h, h, h, clr))
        cases = " <;> ".join(segs_) + " <;> "
    simpset = ", ".join(hs)
    tail = ("simp [%s] <;> omega" % simpset) if hs else "first | omega | simp"
    return lines, cases + tail

def arms_lean(c):
    return [point[c]] if c in point else list(rec[c])

def split_if(e):
    e = strip(e)
    m = re.match(r"if (.*?) then (.*) else (.*)$", e)
    return m

def gen_column(c, order_ok):
    st = status[c]
    out = []
    CURMODE[0] = CC.MODES.get(c); INL[0] = (CURMODE[0] or "").startswith("inline"); UNF.clear()
    def body(expr, indent, cself):
        m = split_if(expr)
        if m:
            cond, a, b = m.group(1), m.group(2), m.group(3)
            pa = body(a, indent + "    ", cself); pb = body(b, indent + "    ", cself)
            if pa is None or pb is None: return None
            ind = lambda t: "\n".join("  " + l for l in t.split("\n"))
            return "by_cases hc : (%s)\n· rw [if_pos hc]\n%s\n· rw [if_neg hc]\n%s" % (cond, ind(pa), ind(pb))
        r = poly_proof(expr, st, cself, indent)
        if r is None: return None
        lines, fin = r
        return "\n".join(lines + [fin])
    name = "canon_c%d" % c
    if c in CC.COUNTGEO or c in CC.COUNTPOS:
        seed_, step_ = rec[c]
        INL[0] = False; UNF.clear()
        r_ = poly_proof(step_, st, c, "    ")
        if r_ is None: return None
        lines_, fin_ = r_
        geo_ = c in CC.COUNTGEO
        extra_ = ["have g := E.geo r", "have p50 := E.pr50 r"] if geo_ else ["have g := hWg r", "have hh := hWh r", "have w0 := hW0 r", "have w1 := hW0 (r+1)", "have p51 := E.pr51 r"]
        body_ = "\n      ".join(lines_ + extra_ + [fin_])
        inv_ = ("0 ≤ c%d free pp pub r ∧ (c%d free pp pub r = 0 ∨ c%d free pp pub r < pp r 50)" % (c, c, c)) if geo_ else ("0 ≤ c%d free pp pub r ∧ c%d free pp pub r ≤ 3 * W r" % (c, c))
        pre_ = "" if geo_ else "  obtain ⟨W, hW0, hWg, hWh⟩ := E.hw\n"
        zero_ = "omega" if geo_ else "have := hW0 0; omega"
        fin2_ = "have k := key r; have p := E.pr50 r; constructor <;> omega" if geo_ else "have k := key r; have w := hW0 r; constructor <;> omega"
        return ("theorem %s (E : CanonEnv free pp pub) : ∀ r : Nat,\n    0 ≤ c%d free pp pub r ∧ c%d free pp pub r < %d := by\n%s"
                "  have key : ∀ r : Nat, %s := by\n"
                "    intro r\n    induction r with\n    | zero => first | (simp only [c%d]; %s) | simp [c%d]\n    | succ r ih =>\n      simp only [c%d]\n      %s\n"
                "  intro r\n  %s\n") % (name, c, c, CC.BOUND.get(c, P - 1) + 1, pre_, inv_, c, zero_, c, c, body_, fin2_)
    if c in CC.COUNTLIM:
        D = CC.COUNTD[c]
        seed_, step_ = rec[c]
        INL[0] = False; UNF.clear()
        rz = poly_proof(seed_, st, c, "    ")
        rs = poly_proof(step_, st, c, "    ")
        if rz is None or rs is None: return None
        bz = "\n      ".join(rz[0] + ["have l0 := E.lim 0", "have hm := qm 0", rz[1]])
        bs = "\n      ".join(rs[0] + ["have l1 := E.lim (r+1)", "have hq0 := q0 r", "have hm := qm r", rs[1]])
        unf_ = ", ".join(["c%d" % c] + ["c%d" % d_ for d_ in sorted(UNF)])
        return ("theorem %s (E : CanonEnv free pp pub) : ∀ r : Nat,\n    0 ≤ c%d free pp pub r ∧ c%d free pp pub r < %d := by\n"
                "  obtain ⟨Q, S, hS, q3, q0, qm⟩ := E.hq\n"
                "  have key : ∀ r : Nat, 0 ≤ c%d free pp pub r ∧ c%d free pp pub r ≤ %d * (Q r + 1) ∧ c%d free pp pub r ≤ %d * (S + 1) := by\n"
                "    intro r\n    induction r with\n    | zero =>\n      simp only [c%d]\n      %s\n    | succ r ih =>\n      simp only [%s]\n      %s\n"
                "  intro r\n  have k := key r\n  constructor <;> omega\n") % (name, c, c, CC.BOUND.get(c, P - 1) + 1, c, c, D, c, D, c, bz, unf_, bs)
    if c in CC.COUNTD:
        D = CC.COUNTD[c]
        seed_, step_ = rec[c]
        INL[0] = CC.COUNTINL[c]; UNF.clear()
        r_ = poly_proof(step_, st, c, "    ")
        if r_ is None: return None
        lines_, fin_ = r_
        unf_ = ", ".join(["c%d" % c] + ["c%d" % d_ for d_ in sorted(UNF)])
        g1_ = CC.COUNTGATE.get(c) == "PP1"
        body_ = "\n      ".join(lines_ + ["have hq := %s r" % ("q1" if g1_ else "q3"), "have hm := qm r", fin_])
        return ("theorem %s (E : CanonEnv free pp pub) : ∀ r : Nat,\n    0 ≤ c%d free pp pub r ∧ c%d free pp pub r < %d := by\n"
                + ("  obtain ⟨Q, S, hS, q1, qm⟩ := E.hq1\n" if g1_ else "  obtain ⟨Q, S, hS, q3, q0, qm⟩ := E.hq\n") +
                "  have key : ∀ r : Nat, 0 ≤ c%d free pp pub r ∧ c%d free pp pub r ≤ %d * Q r ∧ c%d free pp pub r ≤ %d * S := by\n"
                "    intro r\n    induction r with\n    | zero => simp only [c%d]; omega\n    | succ r ih =>\n      simp only [%s]\n      %s\n"
                "  intro r\n  have k := key r\n  constructor <;> omega\n") % (name, c, c, CC.BOUND.get(c, P - 1) + 1, c, c, D, c, D, c, unf_, body_)
    if c in point:
        pb = body(point[c], "    ", c)
        if pb is None: return None
        stmt = goal_of("c%d free pp pub r" % c, st, CC.BOUND.get(c))
        unf = ", ".join(["c%d" % c] + ["c%d" % d for d in sorted(UNF)])
        return ("theorem %s (E : CanonEnv free pp pub) (r : Nat) :\n    %s := by\n  simp only [%s]\n  %s\n" %
                (name, stmt, unf, pb.replace("\n", "\n  ")))
    seed, step = rec[c]
    ps = body(seed, "    ", c); pt = body(step, "    ", c)
    if ps is None or pt is None: return None
    stmt = goal_of("c%d free pp pub r" % c, st, CC.BOUND.get(c))
    unf = ", ".join(["c%d" % c] + ["c%d" % d for d in sorted(UNF)])
    return ("theorem %s (E : CanonEnv free pp pub) : ∀ r : Nat,\n    %s := by\n  intro r\n  induction r with\n  | zero =>\n    simp only [%s]\n    %s\n  | succ r ih =>\n    simp only [%s]\n    %s\n" %
            (name, stmt, unf, ps.replace("\n", "\n    "), unf, pt.replace("\n", "\n    ")))

cert = sorted(c for c in CC.BUILT if status[c] != "FAIL")
def deps_of(c):
    out = set()
    for a in arms_lean(c):
        atoms = {}
        for m in re.finditer(r"\bc(\d+) free pp pub", a): out.add(int(m.group(1)))
    return out - {c}
order, seen = [], set()
def visit(c):
    if c in seen: return
    seen.add(c)
    for d in sorted(deps_of(c)):
        if d in CC.BUILT and status[d] != "FAIL": visit(d)
    order.append(c)
for c in cert: visit(c)

LIMIT = int(os.environ.get("LIMIT", "100000"))
bodies, skipped = [], []
emitted = set()
for c in order:
    if len(bodies) >= LIMIT: break
    txt = gen_column(c, None)
    deps = deps_of(c)
    leafdeps = {int(x) for a in arms_lean(c) for x in re.findall(r"(?<![%\(])\bc(\d+) free pp pub", a)}
    if txt is None or any((d in CC.BUILT and status[d] != "FAIL" and d not in emitted and d in leafdeps) for d in deps):
        skipped.append(c); continue
    bodies.append(txt); emitted.add(c)

hdr = '''-- CANON RANGE LEMMAS (GENERATED by ci/lean/gen_canon_range.py from the certificates of ci/lean/canon_certify.py): each built column is in [0, p) (or a bit) given only `CanonEnv`.
import Specie.Machines.ColBuilder

set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

namespace Specie.Machines.CanonRange

open Specie.Machines.ColBuilder

attribute [local simp] guardedMul_apply

def canonFreeBits : List Nat := %s
def canonPPBits : List Nat := %s
def canonPPDisj : List (Nat × Nat) := %s
def canonFDisj : List (Nat × Nat) := %s

structure CanonEnv (free pp : Nat → Row) (pub : Row) : Prop where
  fval : ∀ r c, 0 ≤ free r c ∧ free r c < %d
  fbit : ∀ r c, c ∈ canonFreeBits → free r c = 0 ∨ free r c = 1
  pubr : ∀ k, 0 ≤ pub k ∧ pub k < %d
  pbit : ∀ r k, k ∈ canonPPBits → pp r k = 0 ∨ pp r k = 1
%s  pdisj : ∀ r a b, (a, b) ∈ canonPPDisj → pp r a = 0 ∨ pp r b = 0
  fdisj : ∀ r a b, (a, b) ∈ canonFDisj → free r a = 0 ∨ free r b = 0
  side6 : ∀ r, free r 4608 + free r 4375 + pp r 6 ≤ free r 2955
  p32a : ∀ r, pp r 32 ≤ pp r 6
  p32b : ∀ r, pp r 32 ≤ pp r 1
  hq : ∃ (Q : Nat → Nat) (S : Nat), S ≤ 8191 ∧ (∀ r, pp r 3 = 1 → Q (r+1) = Q r + 1 ∧ Q r < S) ∧ (∀ r, pp (r+1) 0 = 1 → Q (r+1) = Q r + 1 ∧ Q r < S) ∧ ∀ r, Q r ≤ Q (r+1)
  hq1 : ∃ (Q : Nat → Nat) (S : Nat), S ≤ 8191 ∧ (∀ r, pp r 1 = 1 → Q (r+1) = Q r + 1 ∧ Q r < S) ∧ ∀ r, Q r ≤ Q (r+1)
  geo : ∀ r, pp r 49 = 1 → 1 ≤ pp r 50 ∧ pp (r+1) 50 = 4 * pp r 50
  hw : ∃ W : Nat → Int, (∀ r, 0 ≤ W r ∧ W r ≤ 213) ∧ (∀ r, pp r 44 + pp r 45 = 1 → W (r+1) = W r + pp r 51) ∧ (∀ r, pp r 44 + pp r 45 = 0 → pp r 55 = 1 → W r ≤ W (r+1))
  lim : ∀ r, (pp r 0 = 1 ∨ r = 0) → (free r 2954 = 1 ∨ (free r 2955 = 1 ∧ free r 4375 = 0) ∨ free r 4374 = 1) → 0 ≤ free r 0 ∧ free r 0 < 65536 ∧ 0 ≤ free r 1 ∧ free r 1 < 65536
  i5391 : ∀ r, 0 ≤ free r 5391 ∧ free r 5391 < 65536
  i5392 : ∀ r, 0 ≤ free r 5392 ∧ free r 5392 < 65536
  x03 : ∀ r, pp r 0 + pp (r+1) 3 ≤ 1
  x13 : ∀ r, pp r 1 + pp (r+1) 3 ≤ 1

variable {free pp : Nat → Row} {pub : Row}

''' % (sorted(FREEBIT), sorted(k for k in PPBOOL), sorted(used_ppd), sorted(used_fd), P, P,
       "".join("  pr%d : ∀ r, 0 ≤ pp r %d ∧ pp r %d ≤ %d\n" % (k, k, k, hi) for k, (lo, hi) in sorted(PPRANGE.items())))
out = hdr + "\n".join(bodies) + "\nend Specie.Machines.CanonRange\n"
open(os.path.join(ROOT, "formal/Specie/Machines/CanonRange.lean"), "w").write(out)
print("emitted %d of %d certified columns; skipped %d" % (len(bodies), len(cert), len(skipped)))
print("skipped:", CC.groups(sorted(skipped))[:400])
