#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""vault_state_model.py: an executable model of walletd's single-signer backup and conflict state
machine (spec §vault, wr:multidevice) and a bounded model checker over it.

Modelled: install, passive copy bring-up, lock/unlock, cold boot, pay, vaultimport, conflicting
rewrite import, vaultsetlocation, and time. Multi-device enrollment (enroldevice) and peer-replica
merging are retired: at most one active ordinary signer holds sole whole-tree ownership [0, 2^H).
Knobs re-enable known defects; --selftest checks each knob alone trips its invariant.
Usage: vault_state_model.py [--depth N] [--max-states N] [--walks N] [--walk-len N] [--seed N]
       [--knob NAME] [--selftest] [--export FILE] [--export-traces FILE] [--export-count N]
Exported traces feed walletd_model_replay_test, which replays them through the real entry points.
"""
import argparse, json, random, sys
from dataclasses import dataclass, replace
from typing import Dict, FrozenSet, List, Optional, Set, Tuple

K_DEFAULT = 4
W_DEFAULT = 2
UNIT_LEAVES = 64
NORMAL_LEAF_COUNT_REAL = 48128
W_REAL = 2016
BRANCHES = (0, 1)
DEVICES = ("A", "B", "C")

Claim = Tuple[str, int, int, int]
Binding = Tuple[int, int, str]


class Knobs:
    def __init__(self, names=()):
        self.narrow_on_freeze = "narrow_on_freeze" in names
        self.drop_rewrite_record = "drop_rewrite_record" in names
        self.selfclaim_not_persisted = "selfclaim_not_persisted" in names
        self.cursor_not_persisted = "cursor_not_persisted" in names
        self.passive_copy_promotes = "passive_copy_promotes" in names
        self.freeze_not_persisted = "freeze_not_persisted" in names

    ALL = (
        "narrow_on_freeze",
        "drop_rewrite_record",
        "selfclaim_not_persisted",
        "cursor_not_persisted",
        "passive_copy_promotes",
        "freeze_not_persisted",
    )


@dataclass(frozen=True)
class Folder:
    replica: Optional[Tuple[FrozenSet[Claim], FrozenSet[Binding]]] = None
    bindings_dat: FrozenSet[Binding] = frozenset()
    frozen_branches: FrozenSet[int] = frozenset()
    local_ranges: FrozenSet[Claim] = frozenset()
    recovered: bool = False
    exists: bool = False
    cursor: Tuple[int, int] = (0, 0)
    backup_moved: bool = False


@dataclass(frozen=True)
class Mem:
    unlocked: bool = False
    claims: FrozenSet[Claim] = frozenset()
    frozen_sticky: FrozenSet[int] = frozenset()
    bindings: FrozenSet[Binding] = frozenset()
    cursor: Tuple[int, int] = (0, 0)
    recovered: bool = False
    passive_copy: bool = False


@dataclass(frozen=True)
class World:
    tip: int = 10
    folders: Tuple[Folder, ...] = tuple(Folder() for _ in DEVICES)
    mems: Tuple[Mem, ...] = tuple(Mem() for _ in DEVICES)
    forbidden_installs: int = 0
    signed: FrozenSet[Binding] = frozenset()
    last_leaf: Tuple[Tuple[int, int], ...] = tuple((-1, -1) for _ in DEVICES)

    def idx(self, d: str) -> int:
        return DEVICES.index(d)

    def folder(self, d: str) -> Folder:
        return self.folders[self.idx(d)]

    def mem(self, d: str) -> Mem:
        return self.mems[self.idx(d)]

    def with_folder(self, d: str, f: Folder) -> "World":
        fs = list(self.folders)
        fs[self.idx(d)] = f
        return replace(self, folders=tuple(fs))

    def with_mem(self, d: str, m: Mem) -> "World":
        ms = list(self.mems)
        ms[self.idx(d)] = m
        return replace(self, mems=tuple(ms))


def overlaps(a: Claim, b: Claim) -> bool:
    return a[1] == b[1] and a[2] < b[3] and b[2] < a[3]


def nested(inner: Claim, outer: Claim) -> bool:
    return inner[1] == outer[1] and outer[2] <= inner[2] and inner[3] <= outer[3] and (inner[2], inner[3]) != (outer[2], outer[3])


def conflicting(a: Claim, b: Claim) -> bool:
    if a[1] != b[1]:
        return False
    if a[0] == b[0]:
        return overlaps(a, b) and a[2:] != b[2:]
    if not overlaps(a, b):
        return False
    return not (nested(a, b) or nested(b, a))


def frozen_branches_of(claims: FrozenSet[Claim], sticky: FrozenSet[int]) -> Set[int]:
    out = set(sticky)
    lst = sorted(claims)
    for i in range(len(lst)):
        for j in range(i + 1, len(lst)):
            if conflicting(lst[i], lst[j]):
                out.add(lst[i][1])
    return out


def sole_whole_tree(claims: FrozenSet[Claim], d: str, K: int) -> bool:
    return claims == frozenset({(d, 0, 0, K), (d, 1, 0, K)})


class Model:
    def __init__(self, K: int = K_DEFAULT, W: int = W_DEFAULT, knobs: Optional[Knobs] = None):
        self.K, self.W = K, W
        self.knobs = knobs or Knobs()
        self.violations: List[Tuple[str, str]] = []

    def _autosave(self, w: World, d: str) -> World:
        m = w.mem(d)
        f = w.folder(d)
        f = replace(
            f,
            replica=(m.claims, m.bindings),
            local_ranges=m.claims,
            frozen_branches=frozenset() if self.knobs.freeze_not_persisted else frozenset(frozen_branches_of(m.claims, m.frozen_sticky)),
        )
        return w.with_folder(d, f)

    def _load_own_vault(self, w: World, d: str) -> World:
        m = w.mem(d)
        f = w.folder(d)
        claims = set(m.claims)
        bindings = set(m.bindings)
        sticky = set(m.frozen_sticky)
        if f.replica is not None:
            rclaims, rbinds = f.replica
            claims |= rclaims
            bindings |= rbinds
            sticky |= frozen_branches_of(frozenset(claims), frozenset(sticky))
        if self.knobs.narrow_on_freeze:
            frz = frozen_branches_of(frozenset(claims), frozenset(sticky))
            claims = {c for c in claims if c[1] not in frz}
        m = replace(m, claims=frozenset(claims), bindings=frozenset(bindings), frozen_sticky=frozenset(sticky))
        if claims != set(f.local_ranges):
            f = replace(f, local_ranges=m.claims)
        if not self.knobs.freeze_not_persisted:
            f = replace(f, frozen_branches=frozenset(frozen_branches_of(m.claims, m.frozen_sticky)))
        return w.with_folder(d, f).with_mem(d, m)

    def _ensure_sole_owner(self, w: World, d: str) -> World:
        m = w.mem(d)
        frz = frozen_branches_of(m.claims, m.frozen_sticky)
        if frz:
            if self.knobs.narrow_on_freeze and not m.claims:
                claims = frozenset({(d, 0, 0, self.K), (d, 1, 0, self.K)})
                m = replace(m, claims=claims)
                self.violations.append(("I_FROZEN_NO_SELF_CLAIM", f"{d} self-claimed whole tree over frozen branch"))
                return w.with_mem(d, m)
            return w
        if sole_whole_tree(m.claims, d, self.K):
            return w
        if m.claims:
            if m.passive_copy and self.knobs.passive_copy_promotes:
                claims = frozenset({(d, 0, 0, self.K), (d, 1, 0, self.K)})
                m = replace(m, claims=claims)
                self.violations.append(("I_PASSIVE_COPY_NO_SIGN", f"{d} promoted passive copy to whole-tree signer"))
                return w.with_mem(d, m)
            return w
        claims = frozenset({(d, 0, 0, self.K), (d, 1, 0, self.K)})
        m = replace(m, claims=claims)
        w = w.with_mem(d, m)
        if self.knobs.selfclaim_not_persisted:
            self.violations.append(("I_SELFCLAIM_DURABLE", f"{d} claimed whole tree without persisting ranges"))
            return w
        return self._autosave(w, d)

    def fresh_install(self, w: World, d: str) -> Tuple[World, str]:
        if w.folder(d).exists:
            return w, "EXISTS"
        already = any(f.exists for f in w.folders)
        if already:
            return replace(w, forbidden_installs=w.forbidden_installs + 1), "REFUSED_INSTALL"
        f = Folder(exists=True)
        m = Mem(unlocked=True)
        w = w.with_folder(d, f).with_mem(d, m)
        w = self._ensure_sole_owner(w, d)
        return w, "CREATED"

    def bringup_copy(self, w: World, d: str, src: str) -> Tuple[World, str]:
        if w.folder(d).exists:
            return w, "EXISTS"
        rep = w.folder(src).replica
        if rep is None:
            return w, "NO_BLOB"
        f = Folder(exists=True, replica=rep, recovered=True)
        m = Mem(unlocked=True, recovered=True, passive_copy=True)
        w = w.with_folder(d, f).with_mem(d, m)
        w = self._load_own_vault(w, d)
        w = self._ensure_sole_owner(w, d)
        w = replace(w, tip=w.tip + 1)
        return w, "OK"

    def relock_unlock(self, w: World, d: str) -> World:
        f = w.folder(d)
        prev = w.mem(d)
        was_frozen = bool(frozen_branches_of(prev.claims, prev.frozen_sticky))
        sticky = frozenset() if self.knobs.freeze_not_persisted else f.frozen_branches
        if was_frozen and not frozen_branches_of(f.local_ranges, sticky):
            self.violations.append(("I_FREEZE_STICKY", f"{d} lost branch freeze across relock"))
        m = Mem(
            unlocked=True,
            claims=f.local_ranges,
            frozen_sticky=sticky,
            bindings=f.bindings_dat,
            cursor=f.cursor,
            recovered=f.recovered,
            passive_copy=prev.passive_copy,
        )
        w = w.with_mem(d, m)
        w = self._load_own_vault(w, d)
        w = self._ensure_sole_owner(w, d)
        return w

    def boot(self, w: World, d: str) -> World:
        f = w.folder(d)
        prev = w.mem(d)
        was_frozen = bool(frozen_branches_of(prev.claims, prev.frozen_sticky))
        cur = (0, 0) if self.knobs.cursor_not_persisted else f.cursor
        sticky = frozenset() if self.knobs.freeze_not_persisted else f.frozen_branches
        if was_frozen and not frozen_branches_of(f.local_ranges, sticky):
            self.violations.append(("I_FREEZE_STICKY", f"{d} lost branch freeze across cold boot"))
        m = Mem(
            unlocked=True,
            claims=f.local_ranges,
            frozen_sticky=sticky,
            bindings=f.bindings_dat,
            cursor=cur,
            recovered=f.recovered,
            passive_copy=prev.passive_copy,
        )
        w = w.with_mem(d, m)
        w = self._load_own_vault(w, d)
        w = self._ensure_sole_owner(w, d)
        return w

    def pay(self, w: World, d: str, note: List[str]) -> Tuple[World, str]:
        m = w.mem(d)
        frz = frozen_branches_of(m.claims, m.frozen_sticky)
        if 0 in frz:
            return w, "REFUSED_FROZEN"
        if not sole_whole_tree(m.claims, d, self.K):
            return w, "REFUSED_NO_RANGE"
        if m.passive_copy:
            self.violations.append(("I_PASSIVE_COPY_NO_SIGN", f"{d} signed from passive copy"))
        if self.knobs.cursor_not_persisted:
            nxt = m.cursor[0]
        else:
            highest = max((b[1] for b in m.bindings if b[0] == 0 and 0 <= b[1] < self.K), default=-1)
            nxt = max(m.cursor[0], highest + 1)
        if nxt >= self.K:
            return w, "REFUSED_EXHAUSTED"
        prev_leaf = w.last_leaf[w.idx(d)][0]
        if nxt <= prev_leaf:
            self.violations.append(("I_CURSOR_MONOTONIC", f"{d} reused leaf {nxt} <= {prev_leaf}"))
        tag = f"{d}@{w.tip}#{len(m.bindings)}"
        new_b = (0, nxt, tag)
        m = replace(m, bindings=m.bindings | {new_b}, cursor=(nxt + 1, m.cursor[1]))
        f = w.folder(d)
        f = replace(f, bindings_dat=m.bindings, cursor=(0, f.cursor[1]) if self.knobs.cursor_not_persisted else m.cursor)
        w = w.with_folder(d, f).with_mem(d, m)
        w = self._autosave(w, d)
        ll = list(w.last_leaf)
        ll[w.idx(d)] = (nxt, ll[w.idx(d)][1])
        w = replace(w, signed=w.signed | {new_b}, last_leaf=tuple(ll))
        note.append(f"leaf={nxt}")
        note.append(f"iv=0,{self.K}")
        return w, "OK"

    def import_blob(self, w: World, d: str, src: str) -> Tuple[World, str]:
        rep = w.folder(src).replica
        if rep is None:
            return w, "NO_BLOB"
        rclaims, rbinds = rep
        m = w.mem(d)
        before_c, before_b = m.claims, m.bindings
        ranges = list(before_c)
        rconf = False
        for in_r in sorted(rclaims):
            if in_r in ranges:
                continue
            if any(conflicting(ex, in_r) for ex in ranges):
                rconf = True
            ranges.append(in_r)
        merged_c = set(ranges)
        merged_b = set(before_b) | set(rbinds)
        frz = frozen_branches_of(frozenset(merged_c), m.frozen_sticky)
        if rconf and self.knobs.drop_rewrite_record:
            merged_c = set(before_c)
            self.violations.append(("I_CLAIMS_RETAINED", f"{d} dropped conflicting claims on import"))
        m = replace(m, claims=frozenset(merged_c), bindings=frozenset(merged_b), frozen_sticky=frozenset(frz))
        f = replace(
            w.folder(d),
            bindings_dat=m.bindings,
            local_ranges=m.claims,
            frozen_branches=frozenset() if self.knobs.freeze_not_persisted else m.frozen_sticky,
        )
        w = w.with_folder(d, f).with_mem(d, m)
        w = self._autosave(w, d)
        if rconf:
            return w, "CONFLICT"
        if len(merged_b) > len(before_b) or len(merged_c) > len(before_c):
            return w, "ADDED"
        return w, "NOTHING"

    def import_rewrite(self, w: World, d: str) -> Tuple[World, str]:
        m = w.mem(d)
        if not any(c[0] == d and c[2] == 0 and c[3] == self.K for c in m.claims):
            return w, "NO_RECORD"
        partial = frozenset({(d, 0, 0, self.K // 2), (d, 1, 0, self.K // 2)})
        ranges = list(m.claims)
        rconf = False
        for in_r in sorted(partial):
            if in_r in ranges:
                continue
            if any(conflicting(ex, in_r) for ex in ranges):
                rconf = True
            ranges.append(in_r)
        merged_c = set(ranges)
        if rconf and self.knobs.drop_rewrite_record:
            merged_c = set(m.claims)
            self.violations.append(("I_CLAIMS_RETAINED", f"{d} dropped overlapping rewrite claim"))
            return w, "NOTHING"
        frz = frozen_branches_of(frozenset(merged_c), m.frozen_sticky)
        m = replace(m, claims=frozenset(merged_c), frozen_sticky=frozenset(frz))
        f = replace(
            w.folder(d),
            local_ranges=w.folder(d).local_ranges if self.knobs.freeze_not_persisted else m.claims,
            frozen_branches=frozenset() if self.knobs.freeze_not_persisted else m.frozen_sticky,
        )
        w = w.with_folder(d, f).with_mem(d, m)
        if not m.passive_copy and not self.knobs.freeze_not_persisted:
            w = self._autosave(w, d)
        return w, "CONFLICT" if rconf else "NOTHING"

    def set_location(self, w: World, d: str) -> Tuple[World, str]:
        f = replace(w.folder(d), backup_moved=True)
        w = w.with_folder(d, f)
        w = self._autosave(w, d)
        return w, "OK"

    def actions(self, w: World) -> List[tuple]:
        acts: List[tuple] = []
        live = [d for d in DEVICES if w.folder(d).exists]
        if not live:
            return [("install", "A")]
        for d in DEVICES:
            if not w.folder(d).exists:
                acts.append(("install", d))
                for s in live:
                    if w.folder(s).replica is not None:
                        acts.append(("copy", d, s))
                break
        for d in live:
            acts.append(("pay", d))
            acts.append(("relock", d))
            acts.append(("boot", d))
            acts.append(("rewrite", d))
            if not w.folder(d).backup_moved:
                acts.append(("setloc", d))
            for s in live:
                if w.folder(s).replica is not None:
                    acts.append(("import", d, s))
        acts.append(("tick", 1))
        return acts

    def step(self, w: World, a: tuple) -> Tuple[World, str, List[str]]:
        note: List[str] = []
        kind = a[0]
        if kind == "install":
            w, out = self.fresh_install(w, a[1])
        elif kind == "copy":
            w, out = self.bringup_copy(w, a[1], a[2])
        elif kind == "pay":
            w, out = self.pay(w, a[1], note)
        elif kind == "relock":
            w = self.relock_unlock(w, a[1])
            out = "OK"
        elif kind == "boot":
            w = self.boot(w, a[1])
            out = "OK"
        elif kind == "import":
            w, out = self.import_blob(w, a[1], a[2])
        elif kind == "rewrite":
            w, out = self.import_rewrite(w, a[1])
        elif kind == "setloc":
            w, out = self.set_location(w, a[1])
        elif kind == "tick":
            w = replace(w, tip=w.tip + a[1])
            out = "OK"
        else:
            raise ValueError(a)
        return w, out, note


def explore(model: Model, depth: int, max_states: int, seed: Optional[int], random_walks: int, walk_len: int):
    start = World()
    seen = {start: ()}
    frontier = [start]
    found: Dict[Tuple[str, str], Tuple] = {}

    def record(trace):
        for v in model.violations:
            if v not in found:
                found[v] = trace
        model.violations.clear()

    for dlevel in range(depth):
        nxt = []
        for w in frontier:
            trace = seen[w]
            for a in model.actions(w):
                w2, out, _ = model.step(w, a)
                t2 = trace + ((a, out),)
                record(t2)
                if w2 not in seen:
                    seen[w2] = t2
                    nxt.append(w2)
                    if len(seen) >= max_states:
                        break
            if len(seen) >= max_states:
                break
        frontier = nxt
        print(f"  depth {dlevel+1}: {len(seen)} states, {len(found)} invariant violations", file=sys.stderr)
        if len(seen) >= max_states or not frontier:
            break
    rng = random.Random(seed)
    for _ in range(random_walks):
        w = start
        trace = ()
        for _ in range(walk_len):
            a = rng.choice(model.actions(w))
            w, out, _ = model.step(w, a)
            trace = trace + ((a, out),)
            record(trace)
    return seen, found


def export_traces(path: str, depth: int, count: int, seed: int):
    clean = Model()
    start = World()
    cands: Dict[tuple, tuple] = {}

    def sig(t):
        return tuple((a[0], o) for a, o, _ in t)

    def add(t):
        k = sig(t)
        if t and (k not in cands or len(t) < len(cands[k])):
            cands[k] = t

    seen = {start: ()}
    frontier = [start]
    for _ in range(depth):
        nxt = []
        for w in frontier:
            for a in clean.actions(w):
                w2, out, note = clean.step(w, a)
                if w2 not in seen:
                    seen[w2] = seen[w] + ((a, out, note),)
                    nxt.append(w2)
                    add(seen[w2])
        frontier = nxt
    rng = random.Random(seed)
    for _ in range(20000):
        w = start
        t = ()
        for _ in range(9):
            a = rng.choice(clean.actions(w))
            w, o, note = clean.step(w, a)
            t = t + ((a, o, note),)
        add(t)
    pool = sorted((t for t in cands.values() if not any(o == "REFUSED_EXHAUSTED" for _, o, _ in t)), key=len)
    covered: Dict[tuple, int] = {}
    chosen = []
    for t in pool:
        pairs = set(sig(t))
        if any(covered.get(p, 0) < 3 for p in pairs):
            chosen.append(t)
            for p in pairs:
                covered[p] = covered.get(p, 0) + 1
        if len(chosen) >= count:
            break
    out = []
    for k in Knobs.ALL:
        m = Model(knobs=Knobs([k]))
        _, found = explore(m, 4, 100000, 1, 2000, 9)
        for v, t in found.items():
            w = start
            replay = []
            for a, _ in t:
                w, o, note = clean.step(w, a)
                replay.append((a, o, note))
            out.append({"name": f"knob:{k}:{v[0]}", "steps": replay})
            break
    for i, t in enumerate(chosen):
        out.append({"name": f"cover:{i}", "steps": list(t)})
    with open(path, "w") as fp:
        json.dump(
            [
                {
                    "name": tr["name"],
                    "steps": [
                        {
                            "action": list(a),
                            "outcome": o,
                            "leaf": next((int(n.split("=")[1]) for n in note if n.startswith("leaf=")), None),
                            "iv": next(([int(x) for x in n.split("=")[1].split(",")] for n in note if n.startswith("iv=")), None),
                        }
                        for a, o, note in tr["steps"]
                    ],
                }
                for tr in out
            ],
            fp,
            indent=0,
        )
    print(f"exported {len(out)} traces ({len(out) - len(chosen)} knob paths + {len(chosen)} covering); pairs covered: {len(covered)}", file=sys.stderr)


def fmt_trace(trace):
    return " ; ".join(f"{'/'.join(map(str, a))}→{o}" for a, o in trace)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--depth", type=int, default=4)
    ap.add_argument("--max-states", type=int, default=100000)
    ap.add_argument("--walks", type=int, default=5000)
    ap.add_argument("--walk-len", type=int, default=10)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--knob", action="append", default=[], choices=Knobs.ALL)
    ap.add_argument("--selftest", action="store_true", help="each knob alone must reproduce its defect")
    ap.add_argument("--export", help="write the violating traces as JSON")
    ap.add_argument("--export-traces", help="write a replay corpus as JSON for walletd_model_replay_test")
    ap.add_argument("--export-count", type=int, default=40)
    args = ap.parse_args()
    if args.export_traces:
        export_traces(args.export_traces, args.depth, args.export_count, args.seed)
        sys.exit(0)
    if args.selftest:
        expect = {
            "narrow_on_freeze": "I_FROZEN_NO_SELF_CLAIM",
            "drop_rewrite_record": "I_CLAIMS_RETAINED",
            "selfclaim_not_persisted": "I_SELFCLAIM_DURABLE",
            "cursor_not_persisted": "I_CURSOR_MONOTONIC",
            "passive_copy_promotes": "I_PASSIVE_COPY_NO_SIGN",
            "freeze_not_persisted": "I_FREEZE_STICKY",
        }
        ok = True
        for k in Knobs.ALL:
            m = Model(knobs=Knobs([k]))
            _, found = explore(m, args.depth, args.max_states, args.seed, args.walks, args.walk_len)
            names = {v[0] for v in found}
            hit = expect[k] in names
            print(f"[{'PASS' if hit else 'FAIL'}] knob {k}: expected {expect[k]} — found {sorted(names) or 'nothing'}")
            if hit:
                v = next(v for v in found if v[0] == expect[k])
                print(f"        {v[1]}\n        {fmt_trace(found[v])}")
            ok &= hit
        m = Model()
        _, found = explore(m, args.depth, args.max_states, args.seed, args.walks, args.walk_len)
        print(f"[{'PASS' if not found else 'FAIL'}] no knob (current code): {len(found)} violation(s)")
        for v, t in found.items():
            print(f"        {v[0]}: {v[1]}\n        {fmt_trace(t)}")
        sys.exit(0 if ok and not found else 1)
    m = Model(knobs=Knobs(args.knob))
    seen, found = explore(m, args.depth, args.max_states, args.seed, args.walks, args.walk_len)
    print(f"{len(seen)} states; {len(found)} invariant violation(s)")
    for v, t in found.items():
        print(f"  {v[0]}: {v[1]}\n    {fmt_trace(t)}")
    if args.export:
        with open(args.export, "w") as fp:
            json.dump([{"invariant": v[0], "detail": v[1], "trace": [{"action": list(a), "outcome": o} for a, o in t]} for v, t in found.items()], fp, indent=1)
    sys.exit(1 if found else 0)


if __name__ == "__main__":
    main()
