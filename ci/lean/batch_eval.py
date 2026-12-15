#!/usr/bin/env python3
"""Evaluates the batch-region gates of the composed AIR on a synthetic but coherent witness.
The witness follows the shape of the Rust batch trace builder; permutation blocks are abstract, so
their output cells are free random field elements, and the selected output E is chosen by the
message digit. Columns come from the ColBuilder model.
Reports every gate of the wots, batch_msg_set and is_real regions that does not vanish on it.
Gates that read a public value are reported separately: that value is the welded digest, which
the weld theorem covers, not this check.
Environment: SPECIE_ROOT, NGROUPS, NREAL, REGIONS (comma-separated gate files).
"""
import os, re, sys, random
sys.path.insert(0, os.path.join(os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))), "ci/lean"))
sys.setrecursionlimit(1000000)
import builder_eval as B
from gen_col_builder import _col
P = B.P
N = int(os.environ.get("NGROUPS", "2"))
NREAL = int(os.environ.get("NREAL", str(N)))
G, CH, NMSG = 256, 133, 128

class BM(B.Model):
    def __init__(self, seed=5):
        super().__init__(seed, segs=1, h=32, n=N, T=N * G)
        self.rng = random.Random(seed)
        self.T = N * G
        self.cells = {}
        for g in range(N):
            kp = [self.rng.randrange(P) for _ in range(5)]
            ir = int(g < NREAL)
            msgd = [self.rng.randrange(4) for _ in range(NMSG)]
            cs = 384 - sum(msgd)
            digs = msgd + [(cs // 4 ** j) % 4 for j in range(5)]
            leaf = self.rng.randrange(1 << 16)
            kpx = [self.rng.randrange(P) for _ in range(4)]
            sibs = [[self.rng.randrange(P) for _ in range(12)] for _ in range(16)]
            for l in range(G):
                r = g * G + l
                ch = l < CH
                rnd = lambda: self.rng.randrange(P)
                a0 = [rnd() for _ in range(12)] if ch else [0] * 12
                p = [[rnd() for _ in range(12)] for _ in range(3)]
                d0, d1 = (digs[l] & 1, digs[l] >> 1) if ch else (0, 0)
                d = d0 + 2 * d1
                e = [p[2], p[1], p[0], a0][d]
                for i in range(12):
                    self.cells[(r, _col("MB_A0") + i)] = a0[i]
                    for k in range(3):
                        self.cells[(r, _col("MB_P1") + 215 * k + 191 + i)] = p[k][i]
                    self.cells[(r, _col("MB_E") + i)] = e[i]
                    for base in (_col("MB_BPERM"), _col("MB_ESDP"), _col("MB_MSP"), _col("MB_MSDP"), _col("MB_CPK")):
                        self.cells[(r, base + 191 + i)] = rnd()
                self.cells[(r, _col("MB_D0"))], self.cells[(r, _col("MB_D1"))] = d0, d1
                for i in range(5):
                    self.cells[(r, _col("MB_KPW") + i)] = kp[i] if ch else 0
                self.cells[(r, _col("MB_IS_REAL"))] = ir
                for i in range(12):
                    self.cells[(r, _col("XM_IPERM_191") + i)] = rnd()
                    self.cells[(r, _col("XM_OPERM_191") + i)] = rnd()
                    self.cells[(r, _col("XM_RSDP_191") + i)] = rnd()
                if 133 <= l <= 148:
                    lv = l - 133
                    for i in range(12):
                        self.cells[(r, _col("XM_SIB") + i)] = sibs[lv][i]
                    self.cells[(r, _col("XM_BIT"))] = (leaf >> lv) & 1
                    self.cells[(r, _col("XM_GIDX"))] = leaf >> lv
                    self.cells[(r, _col("XM_PIDX"))] = leaf >> (lv + 1)
                    for i in range(4):
                        self.cells[(r, _col("XM_KPX") + i)] = kpx[i]

    def Pp(self, r, c):
        if 56 <= c <= 62:
            n, l = N, r % G
            real = r < n * G
            return {56: int(real and 133 <= l <= 148), 57: 0, 58: int(real and l == 148), 59: int(real and 133 <= l < 148),
                    60: (l - 133) if real and 133 <= l <= 148 else 0, 61: int(real and l == 132),
                    62: int(r == (n - 1) * G + 148)}.get(c, 0)
        if c < 43 or c > 55:
            return 0
        n, l, g = N, r % G, r // G
        real = r < n * G
        v = {43: l if real and l < CH else 0,
             44: int(real and l == 0), 45: int(real and 1 <= l <= 131), 46: int(real and l == 132),
             47: int(r == (n - 1) * G + 132), 48: int(real and l < NMSG and l % 8 == 0),
             49: int(real and l < NMSG and l % 8 != 7), 50: 4 ** (l % 8) if real and l < NMSG else 0,
             51: (1 if l < NMSG else 4 ** (l - NMSG) if l < CH else 0) if real else 0,
             52: int(real and l < NMSG and l % 8 == 7), 53: int(real and l == 127),
             54: int(r == (n - 1) * G + 127), 55: int(real and l != 255)}[c]
        return v

    def F(self, r, c):
        return self.cells.get((r, c), 0)

def gates(path):
    return [ln.strip() for ln in open(path) if ln.strip() and not ln.startswith("#")]

def ev(m, body):
    py = re.sub(r"\bl\[(\d+)\]", r"M(r,\1)", body)
    py = re.sub(r"\bn\[(\d+)\]", r"M(r+1,\1)", py)
    py = re.sub(r"\blp\[(\d+)\]", r"Pp(r,\1)", py)
    py = re.sub(r"\bnp\[(\d+)\]", r"Pp(r+1,\1)", py)
    py = re.sub(r"\bpub\[(\d+)\]", r"PUB(\1)", py)
    code = compile(py, "g", "eval")
    bad = []
    for r in range(m.T):
        env = dict(M=m.M, Pp=m.Pp, PUB=m.PUB, r=r, FIRST=int(r == 0), LAST=int(r + 1 == m.T), TRANS=int(r + 1 < m.T))
        try:
            v = eval(code, {}, env) % P
        except Exception as e:  # noqa
            return ("ERR", str(e)[:60])
        if v:
            bad.append(r)
    return ("OK" if not bad else "BAD", bad[:6])

m = BM()
X = os.path.join(os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))), "formal/extracted") + os.sep
for name in os.environ.get("REGIONS", "block_wots24_wots_constraints.txt,block_wots24_batch_msg_set_constraints.txt").split(","):
    gs = gates(X + name)
    nbad = 0
    seen = {}
    for g in gs:
        pubg = "pub[" in g
        st, info = ev(m, g)
        if st != "OK":
            nbad += 1
            key = re.sub(r"\d+", "#", g)[:90]
            seen.setdefault(key, []).append((g, st, info, pubg))
    print("==", name, len(gs), "gates,", nbad, "not vanishing")
    for key, lst in seen.items():
        g, st, info, pubg = lst[0]
        print("  x%d %s %s %s%s" % (len(lst), st, info, "PUB " if pubg else "", g[:200]))
