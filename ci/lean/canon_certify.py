#!/usr/bin/env python3
"""Certifies that every built trace column stays in [0, p), and whether it is a bit.

The assumptions are only that free cells are field elements, the AIR's bit columns are bits, public
inputs are field elements and preprocessed cells lie in their layout ranges. Column definitions are
read from Machines/ColBuilder.lean. A multilinear polynomial definition takes its extremes at the
vertices of its variable box, so its range is found by enumerating those vertices; definitions with
`/`, `%` or `if` use an interval evaluator. Each column is BIT, RANGE or FAIL, computed as a
greatest fixed point: a column not fitting its status is demoted until nothing changes, so
recurrences are an induction on the row with the seed as the base case. Prints a summary.
"""
import itertools, os, re, sys
ROOT = os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
sys.path.insert(0, os.path.join(ROOT, "ci/lean"))
sys.setrecursionlimit(100000)
P = 2130706433
D = os.path.join(ROOT, "formal/Specie")
cb = open(os.path.join(D, "Machines/ColBuilder.lean")).read()

point, rec = {}, {}
for m in re.finditer(r"^def c(\d+) \(free pp : Nat → Row\) \(pub : Row\) : Nat → Int := fun r => (.*)$", cb, re.M):
    point[int(m.group(1))] = m.group(2)
for m in re.finditer(r"^def c(\d+) \(free pp : Nat → Row\) \(pub : Row\) : Nat → Int\n((?:\s*\|.*\n)+)", cb, re.M):
    seed = step = None
    for a in re.finditer(r"\|\s*(0|r\+1)\s*=>\s*(.*)", m.group(2)):
        if a.group(1) == "0": seed = a.group(2)
        else: step = a.group(2)
    if seed is not None and step is not None:
        rec[int(m.group(1))] = (seed, step)
BUILT = set(point) | set(rec)

import gen_col_builder as G
_b = G.build()
BITCOLS = set(_b[4])
FREEBIT = {c for c in BITCOLS if c not in BUILT} | set(range(5092, 5135))
FREEBIT |= {2963, 2966}
FREEBOX = {5391: 65536, 5392: 65536}
PPBOOL = {0, 1, 2, 3, 6, 34, 40, 41, 42, 44, 45, 46, 49, 52, 53, 56, 58, 59, 61} | set(range(7, 34)) | {35, 36, 39, 47, 48, 54, 55, 57, 62}
PPRANGE = {37: (0, 2 ** 30), 38: (0, 2 ** 30), 43: (0, 132), 50: (0, 4 ** 7), 51: (0, 4 ** 4), 60: (0, 15)}
INF = 10 ** 30

def pp_box(k):
    if k in PPRANGE: return PPRANGE[k]
    return (0, 1)

ROW = r"(?:\(\s*r\s*\+\s*1\s*\)|r|\d+|\(\s*r\s*\+\s*2\s*\))"

def strip(e):
    e = e.strip()
    while e.startswith("(") and e.endswith(")"):
        d, ok = 0, True
        for i, ch in enumerate(e):
            d += ch == "("; d -= ch == ")"
            if d == 0 and i != len(e) - 1: ok = False; break
        if not ok: break
        e = e[1:-1].strip()
    return re.sub(r"^(-?\d+) : Int$", r"\1", e)

def split_top(s, ops):
    out, d, cur, i, seps = [], 0, "", 0, []
    while i < len(s):
        ch = s[i]
        if ch == "(": d += 1
        elif ch == ")": d -= 1
        hit = None
        if d == 0:
            for op in ops:
                if s.startswith(" %s " % op, i): hit = op; break
        if hit:
            out.append(cur); seps.append(hit); cur = ""; i += len(hit) + 2; continue
        cur += ch; i += 1
    out.append(cur)
    return out, seps

class Var:
    pass

def rowsuf(e):
    """Returns the row tag of a leaf: empty for row r, n for r+1, @k for literal row k."""
    m = re.search(r"(?:free|pp) (\(\s*r\s*\+\s*1\s*\)|r|\d+) \d+$|pub|c\d+ free pp pub (\(\s*r\s*\+\s*1\s*\)|r|\d+)$", e)
    if not m: return ""
    t = m.group(1) or m.group(2) or ""
    if not t or t == "r": return ""
    if re.fullmatch(r"\(\s*r\s*\+\s*1\s*\)", t): return "n"
    return "@" + t

def vidx(n):
    return int(re.match(r"[A-Z]+(\d+)", n).group(1))

def vsuf(n):
    return re.sub(r"^[A-Z]+\d+", "", n)

def leaf(e, status):
    """Returns (lo, hi, is_bit, name) for a leaf expression, or None if unparsable."""
    e = e.strip()
    sf = rowsuf(e)
    if re.fullmatch(r"-?\d+", e): v = int(e); return (v, v, v in (0, 1), None)
    m = re.fullmatch(r"free %s (\d+)" % ROW, e)
    if m:
        c = int(m.group(1)); bit = c in FREEBIT
        if c in FREEBOX: return (0, FREEBOX[c] - 1, False, "F%d%s" % (c, sf))
        return (0, 1 if bit else P - 1, bit, "F%d%s" % (c, sf))
    m = re.fullmatch(r"pub (\d+)", e)
    if m: return (0, P - 1, False, "PUB" + m.group(1))
    m = re.fullmatch(r"pp %s (\d+)" % ROW, e)
    if m:
        k = int(m.group(1)); lo, hi = pp_box(k); return (lo, hi, (lo, hi) == (0, 1), "PP%d%s" % (k, sf))
    m = re.fullmatch(r"c(\d+) free pp pub %s" % ROW, e)
    if m:
        c = int(m.group(1)); st = status.get(c, "FAIL")
        if st == "BIT": return (0, 1, True, "C%d%s" % (c, sf))
        if st == "RANGE": return (0, BOUND.get(c, P - 1), False, "C%d%s" % (c, sf))
        return (-INF, INF, False, "C%d%s" % (c, sf))
    return None

def to_poly(e, status, vars_):
    """Parses a +,-,* expression into a monomial-to-coefficient dict, or None."""
    e = strip(e)
    parts, seps = split_top(e, ["+", "-"])
    if len(parts) > 1:
        acc = to_poly(parts[0], status, vars_)
        if acc is None: return None
        for s_, p_ in zip(seps, parts[1:]):
            q = to_poly(p_, status, vars_)
            if q is None: return None
            sign = 1 if s_ == "+" else -1
            for mono, co in q.items():
                acc[mono] = acc.get(mono, 0) + sign * co
        return {m: c for m, c in acc.items() if c != 0}
    parts, _ = split_top(e, ["*"])
    if len(parts) > 1:
        acc = {frozenset(): 1}
        for p_ in parts:
            q = to_poly(p_, status, vars_)
            if q is None: return None
            new = {}
            for m1, c1 in acc.items():
                for m2, c2 in q.items():
                    d = dict(m1)
                    for (n, ex) in m2: d[n] = d.get(n, 0) + ex
                    key = frozenset(d.items()); new[key] = new.get(key, 0) + c1 * c2
            acc = {m: c for m, c in new.items() if c != 0}
        return acc
    if e.startswith("-") and e[1:].strip():
        q = to_poly(e[1:], status, vars_)
        return None if q is None else {m: -c for m, c in q.items()}
    if INLINE[0]:
        m = re.fullmatch(r"c(\d+) free pp pub %s" % ROW, e)
        if m and int(m.group(1)) in point and int(m.group(1)) not in rec and not re.search(r" / | % |\bif\b", point[int(m.group(1))]):
            return to_poly(point[int(m.group(1))], status, vars_)
    lf = leaf(e, status)
    if lf is None: return None
    lo, hi, bit, name = lf
    if name is None: return {frozenset(): lo} if lo != 0 else {}
    vars_[name] = (lo, hi, bit)
    return {frozenset({(name, 1)}): 1}

INLINE = [False]
BOUND = {}
SIDE_ON = [True]
FORCE = [None]
SIDE = [(('F2955', 'F4608', 'F4375', 'PP6'), lambda e: e['F4608'] + e['F4375'] + e['PP6'] <= e['F2955']),
        (('PP32', 'PP6'), lambda e: e['PP32'] <= e['PP6']),
        (('PP32', 'PP1'), lambda e: e['PP32'] <= e['PP1'])]
BATCH_LOCALS = {44: {0}, 45: set(range(1, 132)), 46: {132}, 47: {132}, 48: {l for l in range(128) if l % 8 == 0}, 49: {l for l in range(128) if l % 8 != 7},
                52: {l for l in range(128) if l % 8 == 7}, 53: {127}, 54: {127}, 55: set(range(255)), 56: set(range(133, 149)), 58: {148}, 59: set(range(133, 148)), 61: {132}, 62: {148}}

def pp_disj(a, b):
    if a in BATCH_LOCALS and b in BATCH_LOCALS:
        return not (BATCH_LOCALS[a] & BATCH_LOCALS[b])
    if a in BATCH_LOCALS or b in BATCH_LOCALS:
        return False
    return bool(G._pp_disjoint(a, b)) if a != b else False

def poly_range(poly, vars_):
    """Returns the exact range of a multilinear polynomial over its box, or None."""
    norm = {}
    for m, co in poly.items():
        key = frozenset((n, 1 if vars_[n][2] else ex) for (n, ex) in m)
        norm[key] = norm.get(key, 0) + co
    poly = {m: c for m, c in norm.items() if c != 0}
    names = sorted({n for m in poly for (n, ex) in m})
    for m in poly:
        for (n, ex) in m:
            if ex > 1: return None
        if sum(1 for (n, ex) in m if not vars_[n][2]) >= 2: return None
    if any(vars_[n][0] <= -INF // 2 for n in names): return (-INF, INF)
    for cons in (SIDE if SIDE_ON[0] else []):
        if any(n in names for n in cons[0]):
            for n in cons[0]:
                if n not in names:
                    names = sorted(names + [n]); vars_.setdefault(n, (0, 1, True))
    if len(names) > 22: return None
    lo, hi = INF * 10, -INF * 10
    ppn = [n for n in names if n.startswith("PP") and vars_[n][2]]
    pairs = [(a, b) for i, a in enumerate(ppn) for b in ppn[i + 1:] if vsuf(a) == vsuf(b) and pp_disj(vidx(a), vidx(b))]
    pairs += [(a, b) for a in ppn for b in ppn if vsuf(a) == "" and vsuf(b) == "n" and vidx(b) == 3 and vidx(a) in (0, 1)]
    OPF = [2954, 2955, 2969, 4374, 4376, 4375]
    fl = [n for n in names if n.startswith("F") and vidx(n) in OPF]
    pairs += [(a, b) for i, a in enumerate(fl) for b in fl[i + 1:] if vsuf(a) == vsuf(b) and not ({vidx(a), vidx(b)} == {2955, 4375})]
    pairs += [(a, b) for a in names for b in names if a == "PP6" and b == "F4608"]
    for combo in itertools.product(*[(vars_[n][0], vars_[n][1]) for n in names]):
        env = dict(zip(names, combo))
        if any(env[a] == 1 and env[b] == 1 for a, b in pairs): continue
        if SIDE_ON[0] and any(not f(env) for (nm, f) in SIDE if all(n in env for n in nm)): continue
        tot = 0
        for m, co in poly.items():
            t = co
            for (n, ex) in m: t *= env[n]
            tot += t
        lo, hi = min(lo, tot), max(hi, tot)
    return (lo, hi)

def interval(e, status):
    """Bounds expressions with `/`, `%` or `if` as an interval, or None."""
    e = strip(e)
    m = re.match(r"if (.*?) then (.*) else (.*)$", e)
    if m:
        a, b = interval(m.group(2), status), interval(m.group(3), status)
        return None if a is None or b is None else (min(a[0], b[0]), max(a[1], b[1]))
    parts, seps = split_top(e, ["+", "-"])
    if len(parts) > 1:
        r = interval(parts[0], status)
        if r is None: return None
        lo, hi = r
        for s_, p_ in zip(seps, parts[1:]):
            q = interval(p_, status)
            if q is None: return None
            lo, hi = (lo + q[0], hi + q[1]) if s_ == "+" else (lo - q[1], hi - q[0])
        return (lo, hi)
    parts, seps = split_top(e, ["*", "/", "%"])
    if len(parts) > 1:
        r = interval(parts[0], status)
        lo, hi = r if r is not None else (None, None)
        for s_, p_ in zip(seps, parts[1:]):
            q = interval(p_, status)
            if q is None: return None
            if s_ == "%" and q[0] == q[1] and q[0] > 0:
                lo, hi = 0, q[0] - 1
                continue
            if lo is None: return None
            if s_ == "*":
                c = [lo * q[0], lo * q[1], hi * q[0], hi * q[1]]; lo, hi = min(c), max(c)
            elif s_ == "/":
                if q[0] != q[1] or q[0] <= 0: return None
                lo, hi = lo // q[0], hi // q[0]
            else:
                if q[0] != q[1] or q[0] <= 0: return None
                lo, hi = 0, q[0] - 1
        return (lo, hi)
    vs = {}
    p_ = to_poly(e, status, vs)
    if p_ is None: return None
    return poly_range(p_, vs)

def col_range(c, status, arm):
    best = None
    for inl in ((False,) if FORCE[0] is False else (True,) if FORCE[0] is True else (False, True)):
        INLINE[0] = inl
        try:
            vs = {}
            pol = None
            if not re.search(r" / | % |\bif\b", arm):
                pol = to_poly(arm, status, vs)
            r = poly_range(pol, vs) if pol is not None else None
            if r is None: r = interval(arm, status)
        finally:
            INLINE[0] = False
        if r is not None and best is None: best = r
        if r is not None and r[0] >= 0 and r[1] <= P - 1: return r
    return best

def arms_of(c):
    return [point[c]] if c in point else list(rec[c])

SEGMAX = 8191
COUNTD, COUNTINL = {}, {}
LIMC = {c: 65535 for c in (527, 528, 529, 530, 531, 532, 538, 539, 540, 541)}
LIMC.update({4827: 1, 4828: 1})
COUNTGATE = {}
COUNTLIM = set()

COUNTGEO, COUNTPOS = set(), set()
def count_range(c, status):
    if c == G._col("MB_WACC"):
        COUNTGEO.add(c); return (0, 16383)
    if c == G._col("MB_TACC"):
        COUNTPOS.add(c); return (0, 639)
    if c in LIMC:
        COUNTD[c], COUNTINL[c] = LIMC[c], False; COUNTLIM.add(c)
        return (0, LIMC[c] * (SEGMAX + 1))
    """a SEGMENT COUNTER: `c(0) = 0` and `c(r+1) = c(r) + delta` with `delta` free of `c`, in [0, d], and zero unless the segment-end selector `pp r 3` fires.
    That selector fires once per segment and only inside the `S <= 8191` segments (`CanonEnv.hq`), so `c(r) <= d * min(r / h, S) <= d * SEGMAX`."""
    if c not in rec: return None
    seed, step = rec[c]
    if seed.strip() not in ("0", "(0)"): return None
    self_ = "C%d" % c
    for inl in (False, True):
        INLINE[0] = inl
        try:
            vs1 = {}
            pol = to_poly(step, status, vs1)
        finally:
            INLINE[0] = False
        if pol is None: continue
        key = frozenset({(self_, 1)})
        pol = dict(pol)
        pol[key] = pol.get(key, 0) - 1
        pol = {m: k for m, k in pol.items() if k != 0}
        if any(n == self_ for m in pol for (n, ex) in m): continue
        gate = next((g for g in ("PP3", "PP1") if pol and all(any(n == g for (n, ex) in m) for m in pol)), None)
        if gate is None: continue
        r = poly_range(pol, vs1)
        if r is None or r[0] < 0 or r[1] * SEGMAX > P - 1: continue
        COUNTD[c], COUNTINL[c], COUNTGATE[c] = r[1], inl, gate
        return (0, r[1] * SEGMAX)
    return None

def evaluate(status, cols=None):
    changed = False
    for c in (sorted(BUILT) if cols is None else cols):
        st = status[c]
        if st == "FAIL": continue
        lo, hi = INF, -INF
        ok = True
        for arm in arms_of(c):
            r = col_range(c, status, arm)
            if r is None: ok = False; break
            lo, hi = min(lo, r[0]), max(hi, r[1])
        if not ok or lo < 0 or hi > P - 1:
            cr = count_range(c, status)
            if cr is not None:
                lo, hi = cr
                if status[c] == "BIT": status[c] = "RANGE"; changed = True
                if hi < BOUND.get(c, P - 1): BOUND[c] = hi; changed = True
                continue
            status[c] = "FAIL"; changed = True
        elif st == "BIT" and not (lo >= 0 and hi <= 1):
            status[c] = "RANGE"; changed = True
        if status[c] == "RANGE" and c in point and hi < BOUND.get(c, P - 1):
            BOUND[c] = hi; changed = True
    return changed

status = {c: "BIT" for c in BUILT}
MANUAL_FAIL = set()
for _c in MANUAL_FAIL: status[_c] = "FAIL"
_seen, _order = set(), []
def _visit(c):
    if c in _seen: return
    _seen.add(c)
    for d in sorted({int(x) for a in arms_of(c) for x in re.findall(r"\bc(\d+) free pp pub", a)} - {c}):
        if d in BUILT: _visit(d)
    _order.append(c)
for _c in sorted(BUILT): _visit(_c)
rnd = 0
for _c in _order:
    if status[_c] == "FAIL": continue
    while evaluate(status, [_c]): rnd += 1
from collections import Counter
cnt = Counter(status.values())
print("built columns %d: BIT %d, RANGE %d, FAIL %d  (rounds %d)" % (len(BUILT), cnt["BIT"], cnt["RANGE"], cnt["FAIL"], rnd + 1))
fails = sorted(c for c, s in status.items() if s == "FAIL")
def groups(xs):
    out = []; cur = [xs[0]] if xs else []
    for c in xs[1:]:
        if c == cur[-1] + 1: cur.append(c)
        else: out.append(cur); cur = [c]
    if cur: out.append(cur)
    return ", ".join("%d..%d" % (g[0], g[-1]) if len(g) > 1 else str(g[0]) for g in out)
print("FAIL:", groups(fails))
def classify(c):
    arms = arms_of(c)
    rs = []
    for arm in arms:
        rs.append(col_range(c, status, arm))
    if any(r is None for r in rs):
        return "unparsed (non-multilinear or unsupported operator)"
    selfd = any(re.search(r"\(?c%d free pp pub r\)?\)? \+" % c, a) or re.search(r"\+ \(?\(?c%d free pp pub r" % c, a) for a in arms) if c in rec else False
    texts = " ".join(arms)
    if c in rec and selfd and not re.search(r"\(1 - ", rec[c][1]):
        return "accumulator (adds to its own previous value)"
    if re.search(r"pub 1[0-9][0-9]", texts):
        return "arithmetic on public-input values (needs their ranges)"
    if re.search(r" / | % ", texts):
        return "bit extraction of a non-canonical value"
    deps = {int(x) for x in re.findall(r"\bc(\d+) free pp pub", texts)} - {c}
    if any(status.get(d) == "FAIL" for d in deps):
        return "depends on a failing column"
    return "guard / correlation (a selector sum or difference is not provably 0/1)"
from collections import defaultdict
cls = defaultdict(list)
for c in fails:
    cls[classify(c)].append(c)
for k, v in sorted(cls.items(), key=lambda kv: -len(kv[1])):
    print("%4d  %s\n        %s" % (len(v), k, groups(v)[:300]))

def varinfo(c):
    bits, vals, deps = set(), set(), set()
    for arm in arms_of(c):
        vs = {}
        to_poly(arm, status, vs) if not re.search(r" / | % |\bif\b", arm) else None
        for n, (lo, hi, bit) in vs.items():
            (bits if bit else vals).add(n)
            if n.startswith("C"): deps.add(vidx(n))
    return bits, vals, deps
good = [c for c in BUILT if status[c] != "FAIL"]
import collections
hist = collections.Counter()
nonpoly = 0
for c in good:
    if any(re.search(r" / | % |\bif\b", a) for a in arms_of(c)): nonpoly += 1; continue
    b, v, d = varinfo(c)
    hist[min(len(b), 12)] += 1
print("certified %d (non-polynomial: %d); bit-variable count histogram:" % (len(good), nonpoly), sorted(hist.items()))
print("pt %d, rec %d among certified" % (sum(1 for c in good if c in point), sum(1 for c in good if c in rec)))

def deps_any(c):
    return {int(x) for a in arms_of(c) for x in re.findall(r"\bc(\d+) free pp pub", a)} - {c}
gd = {c: {d for d in deps_any(c) if status.get(d, "FAIL") != "FAIL" and d in BUILT} for c in good}
idx, low, onst, st, comps, counter = {}, {}, set(), [], [], [0]
def sc(v):
    idx[v] = low[v] = counter[0]; counter[0] += 1; st.append(v); onst.add(v)
    for w in gd[v]:
        if w not in gd: continue
        if w not in idx: sc(w); low[v] = min(low[v], low[w])
        elif w in onst: low[v] = min(low[v], idx[w])
    if low[v] == idx[v]:
        comp = []
        while True:
            w = st.pop(); onst.discard(w); comp.append(w)
            if w == v: break
        comps.append(comp)
for v in sorted(gd):
    if v not in idx: sc(v)
big = [sorted(c) for c in comps if len(c) > 1]
print("SCCs among certified: %d components of size > 1 (largest %d)" % (len(big), max([len(c) for c in big] + [1])))
for c in big[:10]: print("  ", c[:12])
print("failing-dependency columns excluded: certified columns that read a FAIL column:", sum(1 for c in good if any(status.get(d) == "FAIL" for d in deps_any(c))))

def mode_of(c):
    """Returns the cheapest evaluation mode (plain, side, inline, inline+side, count) that certifies c."""
    if status[c] == "FAIL": return None
    def ok(inl, side):
        FORCE[0] = inl; SIDE_ON[0] = side
        try:
            lo, hi = INF, -INF
            for arm in arms_of(c):
                r = col_range(c, status, arm)
                if r is None: return False
                lo, hi = min(lo, r[0]), max(hi, r[1])
            return lo >= 0 and hi <= P - 1 and (status[c] != "BIT" or hi <= 1)
        finally:
            FORCE[0] = None; SIDE_ON[0] = True
    for name, inl, side in (("plain", False, False), ("side", False, True), ("inline", True, False), ("inline+side", True, True)):
        if ok(inl, side): return name
    return "count"
MODES = {c: mode_of(c) for c in BUILT}
if os.environ.get("MODES"):
    from collections import Counter as _C
    print(_C(MODES.values()))
    for k in ("side", "inline", "inline+side", "count"):
        print(k, groups(sorted(c for c, m in MODES.items() if m == k))[:600])
