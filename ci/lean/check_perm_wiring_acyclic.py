#!/usr/bin/env python3
"""Pin the shape of the honest perm wiring: acyclic within a row, depth at most 4.

Specie.Machines.PermWired gives each perm block's input as a linear form of the row's cells.
A cell may be a builder-defined column, and a builder column may read a perm output. Defining
an honest `wired` by recursion needs no same-row cycle through those references. This script
measures that from Machines/ColBuilder.lean and Machines/PermWired.lean and pins two facts:
there is no cycle (else `wiredOf` would be a fixpoint problem), and the per-block depth
histogram matches EXPECT. Same-row edges are a pointwise column's own row and `(r+1)`
references of a recurrence; its `r` references are the previous row and are not edges.
"""
import re, sys, collections
import os
ROOT = os.environ.get("SPECIE_ROOT", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
D = os.path.join(ROOT, "formal/Specie") + "/"
cb = open(D + "Machines/ColBuilder.lean", encoding="utf-8").read().splitlines()
pw = open(D + "Machines/PermWired.lean", encoding="utf-8").read()
wp = open(D + "Machines/WitnessPerm.lean", encoding="utf-8").read()
rng = [(int(a), int(b)) for a, b in re.findall(r"if (\d+) ≤ c ∧ c < (\d+) then toInt", wp)]
def perm_of(c):
    for a, b in rng:
        if a <= c < b: return a
    return None
same = collections.defaultdict(set)
i = 0
while i < len(cb):
    m = re.match(r"^def c(\d+) \(free pp : Nat → Row\) \(pub : Row\) : Nat → Int(?: := fun r => (.*))?$", cb[i])
    if not m: i += 1; continue
    c = int(m.group(1))
    if m.group(2) is not None:
        e = m.group(2)
        for k in re.findall(r"\bfree r (\d+)", e): same[("col", c)].add(("raw", int(k)))
        for k in re.findall(r"\bc(\d+) free pp pub r\b", e): same[("col", c)].add(("col", int(k)))
        i += 1; continue
    j = i + 1
    while j < len(cb) and cb[j].lstrip().startswith("|"):
        mt = re.match(r"^\s*\| r\+1 => (.*)$", cb[j])
        if mt:
            e = mt.group(1)
            for k in re.findall(r"\bfree \(r\+1\) (\d+)", e): same[("col", c)].add(("raw", int(k)))
            for k in re.findall(r"\bc(\d+) free pp pub \(r\+1\)", e): same[("col", c)].add(("col", int(k)))
        j += 1
    i = j
built = {c for (_, c) in same} | {int(m.group(1)) for l in cb for m in [re.match(r'^def c(\d+) \(free pp', l)] if m}
blocks = {}
for m in re.finditer(r"def wired_(\d+) .*?(?=\ndef wired_|\Z)", pw, re.S):
    b = int(m.group(1)); txt = m.group(0)
    deps = set()
    for k in re.findall(r"\(free r (\d+)\)", txt): deps.add(("col", int(k)) if int(k) in built else ("raw", int(k)))
    for k in re.findall(r"\(c(\d+) free pp pub r\)", txt): deps.add(("col", int(k)))
    blocks[b] = deps
print("perm blocks", len(blocks), "forms referencing built cols:", sum(1 for d in blocks.values() if any(k=="col" for k,_ in d)))
def succ(n):
    kind, c = n
    if kind == "perm": return {x for x in blocks.get(c, ())}
    if kind == "col": return set(same.get(("col", c), ()))
    if kind == "raw":
        b = perm_of(c)
        return {("perm", b)} if b is not None else set()
    return set()
state, cyc = {}, []
sys.setrecursionlimit(100000)
def dfs(n, path):
    if state.get(n) == 2: return
    if state.get(n) == 1:
        cyc.append(path[path.index(n):] + [n]); return
    state[n] = 1
    for s in succ(n):
        if s[0] == "raw" and perm_of(s[1]) is None: continue
        dfs(("perm", perm_of(s[1])) if s[0] == "raw" else s, path + [n])
    state[n] = 2
for b in blocks: dfs(("perm", b), [])
print("same-row cycles through perm blocks:", len(cyc))
if cyc:
    print("  WIRING  a same-row cycle: wiredOf would be a fixpoint, not a recursion"); sys.exit(1)
for c in cyc[:5]: print("  ", [x for x in c][:8])
depth = {}
def pd(b, seen=()):
    if b in depth: return depth[b]
    d = 0
    stack = list(blocks[b]); visited = set()
    while stack:
        n = stack.pop()
        if n in visited: continue
        visited.add(n)
        if n[0] == "raw":
            pb = perm_of(n[1])
            if pb is not None and pb != b: d = max(d, 1 + pd(pb, seen + (b,)))
        elif n[0] == "col": stack += list(same.get(n, ()))
    depth[b] = d
    return d
if not cyc:
    hist = sorted(collections.Counter(pd(b) for b in blocks).items())
    print("depths:", hist)
    EXPECT = [(0, 13), (1, 9), (2, 5), (3, 2), (4, 2)]
    if hist != EXPECT:
        print("  WIRING  depth histogram moved: pinned %s, measured %s" % (EXPECT, hist)); sys.exit(1)
    print("OK: the honest perm wiring is acyclic within a row (31 blocks, depth <= 4)")
