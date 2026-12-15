#!/usr/bin/env python3
"""Executable model of the Lean `ColBuilder` columns and layout, used to triage the owed gates.

`Specie.Machines.ColBuilder.lean` defines each built column as arithmetic over `free r c`,
`pp r c` and other built columns. This script runs that arithmetic on random witnesses and
reports, per owed gate, whether it vanishes on every row (an identity of the construction
given the witness's op structure) or is nonzero (it needs a condition on the free assignment,
or the construction violates it). The witness is deliberately not a valid block: ops obey the
partition and one-hot predicates and tx versions follow the op; other cells are random.
It is a triage, not a proof: it can only show which gates are not identities.
"""
import os
import random
import re
import sys

ROOT = os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
F_DIR = os.path.join(ROOT, "formal/Specie")
P = 2130706433

sys.setrecursionlimit(200000)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import owed_classify as M  # noqa: E402


ROW = r"(\(r\s*\+\s*\d+\)|r|\d+)"


def tr(e):
    """Translates Lean arithmetic over free/pp/cN into Python over F/Pp/C/PUB."""
    e = re.sub(r"\bc(\d+) free pp pub " + ROW, r"C(\1,\2)", e)
    e = re.sub(r"\bfree " + ROW + r" (\d+)", r"F(\1,\2)", e)
    e = re.sub(r"\bpp " + ROW + r" (\d+)", r"Pp(\1,\2)", e)
    e = re.sub(r"\bpub (\d+)", r"PUB(\1)", e)
    return e


def load_builder():
    src = open(os.path.join(F_DIR, "Machines/ColBuilder.lean"), encoding="utf-8").read().splitlines()
    point, rec = {}, {}
    i = 0
    while i < len(src):
        m = re.match(r"^def c(\d+) \(free pp : Nat → Row\) \(pub : Row\) : Nat → Int(?: := fun r => (.*))?$", src[i])
        if not m:
            i += 1
            continue
        c = int(m.group(1))
        if m.group(2) is not None:
            body = tr(m.group(2))
            body = re.sub(r" / ", " // ", body)
            body = _lean_if_to_py(body)
            point[c] = compile(body, "c%d" % c, "eval")
            i += 1
            continue
        seed = step = None
        j = i + 1
        while j < len(src) and src[j].lstrip().startswith("|"):
            ms = re.match(r"^\s*\| 0 => (.*)$", src[j])
            mt = re.match(r"^\s*\| r\+1 => (.*)$", src[j])
            if ms:
                seed = ms.group(1)
            if mt:
                step = mt.group(1)
            j += 1
        if seed is not None and step is not None:
            rec[c] = (compile(tr(seed), "s%d" % c, "eval"), compile(tr(step), "t%d" % c, "eval"))
        i = j
    return point, rec


def _lean_if_to_py(e):
    e = e.strip()
    while e.startswith("(") and e.endswith(")"):
        d = 0
        for i, ch in enumerate(e):
            d += (ch == "(") - (ch == ")")
            if d == 0 and i < len(e) - 1:
                break
        else:
            e = e[1:-1].strip()
            continue
        break
    if not e.startswith("if "):
        return _lean_atom(e)
    toks = re.split(r"(\bif\b|\bthen\b|\belse\b|\(|\))", e)
    d, ifs, then_at, else_at, pos = 0, 0, None, None, 0
    for t in toks:
        if t == "(": d += 1
        elif t == ")": d -= 1
        elif d == 0 and t == "if": ifs += 1
        elif d == 0 and t == "then" and ifs == 1 and then_at is None: then_at = pos
        elif d == 0 and t == "else":
            ifs -= 1
            if ifs == 0 and else_at is None: else_at = pos
        pos += len(t)
    cond = e[3:then_at].strip()
    A = e[then_at + 4:else_at].strip()
    B = e[else_at + 4:].strip()
    return "((%s) if (%s) else (%s))" % (_lean_if_to_py(A), _lean_atom(cond), _lean_if_to_py(B))


def _lean_atom(x):
    nested = re.search(r"\(\s*if\b", x)
    if nested:
        start = nested.start()
        depth = 1
        for end in range(start + 1, len(x)):
            depth += (x[end] == "(") - (x[end] == ")")
            if depth == 0:
                return _lean_atom(x[:start]) + _lean_if_to_py(x[start+1:end]) + _lean_atom(x[end+1:])
        raise ValueError(f"unclosed conditional in builder expression: {x}")
    x = re.sub(r"\b([0-9]+) : Int\b", r"\1", x)
    x = x.replace("∧", " and ").replace("∨", " or ").replace("≤", "<=").replace("≠", "!=").replace("^", "**")
    x = re.sub(r"\(\((.*?) : Nat\) : Int\)", r"(\1)", x)
    x = re.sub(r"(?<![<>=!])=(?!=)", "==", x)
    return x


def load_pp():
    out = {}
    for fn, d, lo, hi in (("Machines/LayoutInstance.lean", "def ppOf", 0, 42),
                          ("Machines/LayoutJoint.lean", "def ppAll", 43, 10**9)):
        src = open(os.path.join(F_DIR, fn), encoding="utf-8").read()
        body = src[src.index(d):]
        body = body[:body.index("\n\n")]
        for m in re.finditer(r"(?:if|else if) c = (\d+) then\s+(.*?)(?=\n\s*else if c = |\n\s*else 0\b|\Z)", body, re.S):
            c = int(m.group(1))
            if lo <= c <= hi:
                txt = re.sub(r"\(\((.*?) : Nat\) : Int\)", r"(\1)", " ".join(m.group(2).split()))
                out[c] = ("expr", _lean_if_to_py(txt))
    return out


def free_bit_cols():
    s = open(os.path.join(F_DIR, "Machines/ColBuilder.lean"), encoding="utf-8").read()
    m = re.search(r"def freeBitCols : List Nat := \[(.*?)\]", s, re.S)
    return {int(x) for x in re.findall(r"\d+", m.group(1))}


class Model:
    def __init__(self, seed, segs=6, h=32, n=1, T=256):
        self.rng = random.Random(seed)
        self.segs, self.h, self.n, self.T = segs, h, n, T
        self.point, self.rec = load_builder()
        self.ppdef = load_pp()
        self.bits = free_bit_cols()
        self.memo, self.fcache, self.pcache = {}, {}, {}
        self.pub = {}
        fixed = {11: [1, 1, 3, 1, 0, 1], 23: [1, 1, 0, 1, 0, 3], 37: [1, 1, 5, 1, 0, 1]}
        self.ops = list(fixed[seed]) if seed in fixed and segs == 6 else \
            [1] + [self.rng.choice([0, 1, 2, 3, 4, 5]) for _ in range(segs - 1)]
        self.ver = [self.rng.choice([1, 2, 3]) for _ in range(segs)]
        self.rows = {}

    def op_at(self, r):
        k = r // self.h
        return self.ops[k] if k < self.segs and r < self.segs * self.h else None

    def PUB(self, k):
        if k not in self.pub:
            self.pub[k] = self.rng.randrange(P)
        return self.pub[k]

    def Pp(self, r, c):
        key = (r, c)
        if key in self.pcache:
            return self.pcache[key]
        d = self.ppdef.get(c)
        v = 0 if d is None else int(eval(d[1], {}, dict(r=r, segs=self.segs, h=self.h, n=self.n)))
        self.pcache[key] = v
        return v

    def F(self, r, c):
        key = (r, c)
        if key in self.fcache:
            return self.fcache[key]
        op, k = self.op_at(r), r // self.h
        sel = {2954: op == 0, 2955: op in (1, 4), 2969: op == 2, 4374: op == 3, 4376: op == 5, 4375: op == 4,
               2953: op in (0, 1, 2, 3, 4, 5)}
        if c in sel:
            v = int(sel[c])
        elif 5092 <= c < 5121:
            v = (self.PUB(162) >> (c - 5092)) & 1
        elif 5121 <= c < 5135:
            v = (self.PUB(163) >> (c - 5121)) & 1
        elif c == 4378:
            v = int(op == 3 and self.ver[k] == 2) if op is not None else 0
        elif c == 4380:
            v = int(op == 5 and self.ver[k] == 3) if op is not None else 0
        elif c == 4608:
            v = int(op == 1 and k == 1 and False)
        elif c in self.bits:
            v = self.rng.randrange(2)
        else:
            v = self.rng.randrange(P)
        self.fcache[key] = v
        return v

    def C(self, c, r):
        if r < 0:
            return 0
        key = (c, r)
        if key in self.memo:
            return self.memo[key]
        env = dict(F=self.F, Pp=self.Pp, C=self.C, PUB=self.PUB, r=r)
        if c in self.point:
            v = eval(self.point[c], {}, env)
        elif c in self.rec:
            seed, step = self.rec[c]
            v = eval(seed, {}, env) if r == 0 else eval(step, {}, dict(env, r=r - 1))
        else:
            v = self.F(r, c)
        self.memo[key] = v
        return v

    def M(self, r, c):
        return self.C(c, r) if (c in self.point or c in self.rec) else self.F(r, c)


def eval_gate(model, body):
    py = re.sub(r"\(l (\d+)\)", r"M(r,\1)", body)
    py = re.sub(r"\(n (\d+)\)", r"M(r+1,\1)", py)
    py = re.sub(r"\(lp (\d+)\)", r"Pp(r,\1)", py)
    py = re.sub(r"\(np (\d+)\)", r"Pp(r+1,\1)", py)
    py = re.sub(r"\(pub_ (\d+)\)", r"PUB(\1)", py)
    code = compile(py, "gate", "eval")
    T, vals = model.T, []
    for r in range(T):
        env = dict(M=model.M, Pp=model.Pp, PUB=model.PUB, r=r, FIRST=int(r == 0),
                   LAST=int(r + 1 == T), TRANS=int(r + 1 < T))
        vals.append(eval(code, {}, env) % P)
    return vals


def main():
    per, bodies, cd, pairs = M.owed_by_field(), M.gate_bodies(), M.col_defs(), M.disj_pairs()
    al = M.aliases()
    owed = sorted({g for v in per.values() for g in v})
    seeds = [11, 23, 37]
    models = [Model(s) for s in seeds]
    res, errs = {}, {}
    for g in owed:
        b = bodies.get(al.get(g, g), "")
        if not b:
            continue
        try:
            nz = []
            for mo in models:
                vals = eval_gate(mo, b)
                nz.append(sum(1 for v in vals if v))
            res[g] = nz
        except Exception as e:  # noqa: BLE001
            errs[g] = "%s: %s" % (type(e).__name__, str(e)[:60])
    return owed, res, errs, per, bodies, cd, pairs, al


if __name__ == "__main__":
    owed, res, errs, per, bodies, cd, pairs, al = main()
    ident = [g for g, nz in res.items() if all(x == 0 for x in nz)]
    print("owed %d: evaluated %d, errors %d" % (len(owed), len(res), len(errs)))
    print("  VANISH on every row of all 3 random witnesses: %d" % len(ident))
    print("  nonzero on at least one:                       %d" % (len(res) - len(ident)))
    import collections
    by = collections.defaultdict(lambda: [0, 0])
    for g, nz in res.items():
        route = M.classify(bodies.get(al.get(g, g), ""), cd, pairs)
        by[route][0 if all(x == 0 for x in nz) else 1] += 1
    print("\nby route (vanishing / nonzero):")
    for r, (a, b) in sorted(by.items(), key=lambda kv: -(kv[1][0] + kv[1][1])):
        print("  %-30s %3d / %3d" % (r, a, b))
    if errs:
        print("\nerrors:")
        for g, e in list(errs.items())[:8]:
            print("  %s  %s" % (g.replace("Specie.Extracted.", ""), e))
    _default_out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "eval_out.txt")
    open(os.environ.get("EVAL_OUT", os.path.normpath(_default_out)), "w").write(
        "\n".join("%s\t%s\t%s" % (g.replace("Specie.Extracted.", ""), "VANISH" if all(x == 0 for x in nz) else "NONZERO",
                                  ",".join(map(str, nz))) for g, nz in sorted(res.items())))
