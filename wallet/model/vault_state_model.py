#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""vault_state_model.py: an executable model of walletd's multi-device vault state machine
(spec §vault, wr:multidevice) and a bounded model checker over it.

The risky states come from two variables inferred from absence (an empty claim set and a -1 clock).
A scenario test visits the states its author thought of; this checker visits every state reachable
within a bound, from every production action, and checks the spec's invariants (I_*) in each.
Modelled: boot, lock/unlock, send, vaultimport, enroldevice, vaultsetlocation, copy-the-replica
bring-up, a fresh install of the same seed (the forbidden second-device path), and time.
Knobs re-enable known defects; --selftest checks each knob alone trips its invariant.
Usage: vault_state_model.py [--depth N] [--max-states N] [--walks N] [--walk-len N] [--seed N]
       [--knob NAME] [--selftest] [--export FILE] [--export-traces FILE] [--export-count N]
Exported traces feed walletd_model_replay_test, which replays them through the real entry points.
"""
import argparse, itertools, json, random, sys
from dataclasses import dataclass, field, replace
from typing import Dict, FrozenSet, List, Optional, Set, Tuple

K_DEFAULT = 4
W_DEFAULT = 2
SETTLE = 1
UNIT_LEAVES = 64
NORMAL_LEAF_COUNT_REAL = 48128
W_REAL = 2016
def real_leaf(u: int, K: int) -> int: return NORMAL_LEAF_COUNT_REAL if u >= K else UNIT_LEAVES * u
def real_blocks(units: int) -> int: return units * (W_REAL // W_DEFAULT)
BRANCHES = (0, 1)
DEVICES = ("A", "B", "C")

Claim = Tuple[str, int, int, int]
Binding = Tuple[int, int, str]

class Knobs:
    def __init__(self, names=()):
        self.narrow_on_freeze = "narrow_on_freeze" in names
        self.autoload_stamps_tip = "autoload_stamps_tip" in names
        self.grace_not_persisted = "grace_not_persisted" in names
        self.fresh_not_loaded = "fresh_not_loaded" in names
        self.enrol_before_autoload = "enrol_before_autoload" in names
        self.mutable_granter_record = "mutable_granter_record" in names
        self.drop_rewrite_record = "drop_rewrite_record" in names
        self.lowest_record_selection = "lowest_record_selection" in names
        self.selfclaim_not_persisted = "selfclaim_not_persisted" in names
        self.cursor_not_persisted = "cursor_not_persisted" in names
    ALL = ("narrow_on_freeze", "autoload_stamps_tip", "grace_not_persisted", "fresh_not_loaded", "enrol_before_autoload",
           "mutable_granter_record", "drop_rewrite_record", "lowest_record_selection", "selfclaim_not_persisted", "cursor_not_persisted")

@dataclass(frozen=True)
class Folder:
    replica: Optional[Tuple[FrozenSet[Claim], FrozenSet[Binding]]] = None
    synced_marker: Optional[str] = None
    fresh_marker: Optional[int] = None
    bindings_dat: FrozenSet[Binding] = frozenset()
    frozen_branches: FrozenSet[int] = frozenset()
    frozen_owners: FrozenSet[int] = frozenset()
    local_ranges: FrozenSet[Claim] = frozenset()
    recovered: bool = False
    own_ids: FrozenSet[Tuple[FrozenSet[Claim], FrozenSet[Binding]]] = frozenset()
    exists: bool = False
    cursor: Tuple[int, int] = (0, 0)

@dataclass(frozen=True)
class Mem:
    unlocked: bool = False
    claims: FrozenSet[Claim] = frozenset()
    frozen_sticky: FrozenSet[int] = frozenset()
    frozen_owners: FrozenSet[int] = frozenset()  # one address per branch in this model
    bindings: FrozenSet[Binding] = frozenset()
    cursor: Tuple[int, int] = (0, 0)
    vault_synced: bool = False
    height: int = -1
    recovered: bool = False
    vault_folder: str = ""
    evidence_height: int = -1
    grace_used: bool = False

@dataclass(frozen=True)
class World:
    tip: int = 10
    folders: Tuple[Folder, ...] = tuple(Folder() for _ in DEVICES)
    mems: Tuple[Mem, ...] = tuple(Mem() for _ in DEVICES)
    forbidden_installs: int = 0
    signed: FrozenSet[Binding] = frozenset()
    last_leaf: Tuple[Tuple[int, int], ...] = tuple((-1, -1) for _ in DEVICES)

    def idx(self, d): return DEVICES.index(d)
    def folder(self, d): return self.folders[self.idx(d)]
    def mem(self, d): return self.mems[self.idx(d)]
    def with_folder(self, d, f): fs = list(self.folders); fs[self.idx(d)] = f; return replace(self, folders=tuple(fs))
    def with_mem(self, d, m): ms = list(self.mems); ms[self.idx(d)] = m; return replace(self, mems=tuple(ms))

def overlaps(a: Claim, b: Claim) -> bool:
    return a[1] == b[1] and a[2] < b[3] and b[2] < a[3]

def nested(inner: Claim, outer: Claim) -> bool:
    return inner[1] == outer[1] and outer[2] <= inner[2] and inner[3] <= outer[3] and (inner[2], inner[3]) != (outer[2], outer[3])

def conflicting(a: Claim, b: Claim, knobs) -> bool:
    if a[1] != b[1]: return False
    if a[0] == b[0]: return overlaps(a, b) and a[2:] != b[2:]
    if not overlaps(a, b): return False
    if knobs.mutable_granter_record: return True
    return not (nested(a, b) or nested(b, a))

def effective_all(claims, d: str, br: int, knobs) -> List[Tuple[int, int]]:
    out = []
    for rec in sorted(c for c in claims if c[0] == d and c[1] == br):
        lo, hi = rec[2], rec[3]
        if not knobs.mutable_granter_record:
            for c in claims:
                if c[0] != d and nested(c, rec): hi = min(hi, c[2])
        if hi > lo: out.append((lo, hi))
    return out

def effective(claims, d: str, br: int, knobs, cursor: int = 0) -> Optional[Tuple[int, int]]:
    ivs = effective_all(claims, d, br, knobs)
    if not ivs: return None
    if knobs.lowest_record_selection: return ivs[0]
    for lo, hi in ivs:
        if max(lo, cursor) < hi: return (lo, hi)
    return ivs[0]

def merge_claims(into: FrozenSet[Claim], incoming: FrozenSet[Claim], knobs=None) -> Tuple[FrozenSet[Claim], Set[int]]:
    """Merges incoming leaf claims into a claim set and returns it with the branches that conflict."""
    knobs = knobs or Knobs()
    out = set(into); rconf: Set[int] = set()
    for c in sorted(incoming):
        same = [x for x in out if x[0] == c[0] and x[1] == c[1]]
        if any(x[2:] == c[2:] for x in same): continue
        if any(overlaps(x, c) for x in same):
            rconf.add(c[1])
            if knobs.drop_rewrite_record: continue
        for x in out:
            if conflicting(x, c, knobs): rconf.add(c[1])
        out.add(c)
    return frozenset(out), rconf

def merge_bindings(into: FrozenSet[Binding], incoming: FrozenSet[Binding]) -> Tuple[FrozenSet[Binding], int, Set[int]]:
    paths = {(b[0], b[1]): b for b in into}
    added = 0; conflict = set()
    for b in incoming:
        p = (b[0], b[1])
        if p not in paths: paths[p] = b; added += 1
        elif paths[p][2] != b[2]: conflict.add(b[0])
    return frozenset(paths.values()), added, conflict

def frozen_branches_of(m: Mem, knobs: Knobs) -> Set[int]:
    out = set(m.frozen_sticky)
    if knobs.narrow_on_freeze: return out
    cl = sorted(m.claims)
    for i in range(len(cl)):
        for j in range(i + 1, len(cl)):
            if conflicting(cl[i], cl[j], knobs): out.add(cl[i][1])
    return out

def usable_claims(m: Mem, knobs: Knobs) -> FrozenSet[Claim]:
    fr = frozen_branches_of(m, knobs)
    return frozenset(c for c in m.claims if c[1] not in fr)

def own_range(m: Mem, d: str, br: int, knobs: Knobs) -> Optional[Tuple[int, int]]:
    return effective(usable_claims(m, knobs), d, br, knobs, m.cursor[br])

def has_room(m: Mem, d: str, br: int, knobs: Knobs) -> bool:
    for lo, hi in effective_all(usable_claims(m, knobs), d, br, knobs):
        hb = max([b[1] for b in m.bindings if b[0] == br and lo <= b[1] < hi], default=-1)
        if max(lo, hb + 1, m.cursor[br]) < hi: return True
    return False

def alone(m: Mem, d: str, K: int) -> bool:
    if m.recovered and not m.vault_synced: return False
    if not m.claims: return True
    held = set()
    for c in m.claims:
        if c[0] != d or c[2] != 0 or c[3] != K: return False
        held.add(c[1])
    return held == set(BRANCHES)

def freeze_on_conflicts(m: Mem, rconf: Set[int], knobs: Knobs) -> Mem:
    if not rconf: return m
    if knobs.narrow_on_freeze:
        return replace(m, claims=frozenset(c for c in m.claims if c[1] not in rconf))
    return replace(m, frozen_sticky=m.frozen_sticky | frozenset(rconf))

class Model:
    def __init__(self, K=K_DEFAULT, W=W_DEFAULT, knobs: Knobs = Knobs()):
        self.K, self.W, self.knobs = K, W, knobs
        self.violations: List[Tuple[str, str]] = []

    def record_conflicts(self, w: World, d: str, branches: Set[int], owners: Set[int]) -> World:
        m = freeze_on_conflicts(w.mem(d), branches, self.knobs)
        m = replace(m, frozen_owners=m.frozen_owners | owners)
        f = replace(w.folder(d), frozen_branches=m.frozen_sticky, frozen_owners=m.frozen_owners)
        return w.with_mem(d, m).with_folder(d, f)

    def merge_visible_replica(self, w: World, d: str, folder: Folder) -> World:
        if folder.replica is None: return w
        m = w.mem(d)
        claims, ranges = merge_claims(m.claims, folder.replica[0], self.knobs)
        bindings, _, owners = merge_bindings(m.bindings, folder.replica[1])
        w = self.record_conflicts(w, d, ranges, owners)
        w = w.with_folder(d, replace(w.folder(d), local_ranges=claims, bindings_dat=bindings))
        return w.with_mem(d, replace(w.mem(d), claims=claims, bindings=bindings))

    def save_replica(self, w: World, d: str, target: str) -> World:
        w = self.merge_visible_replica(w, d, w.folder(target))
        m = w.mem(d); f = w.folder(target)
        blob = (m.claims, m.bindings)
        w = w.with_folder(target, replace(f, replica=blob, own_ids=f.own_ids | {blob}))
        return w.with_folder(d, replace(w.folder(d), local_ranges=m.claims))

    def autosave(self, w: World, d: str, checkpoint: bool = True) -> World:
        m = w.mem(d); target = m.vault_folder or d
        w = self.save_replica(w, d, target)
        m = w.mem(d)
        if checkpoint and alone(m, d, self.K):
            m = replace(m, height=w.tip, evidence_height=w.tip)
            w = w.with_folder(d, replace(w.folder(d), fresh_marker=w.tip))
            w = w.with_mem(d, m)
        return w

    def persist_synced(self, w: World, d: str, advance: bool) -> World:
        m = w.mem(d)
        if advance: m = replace(m, height=w.tip)
        w = w.with_mem(d, m)
        return w.with_folder(d, replace(w.folder(d), synced_marker=("u" if m.height < 0 else str(m.height))))

    def ensure_enrolled(self, w: World, d: str, trace_note: List[str]) -> World:
        m = w.mem(d)
        if frozen_branches_of(m, self.knobs):
            trace_note.append("BRANCH FROZEN: no self-enrol")
            return w
        if any(c[0] == d and c[1] == 0 for c in m.claims) and any(c[0] == d and c[1] == 1 for c in m.claims): return w
        if m.claims: trace_note.append("NOT ENROLLED"); return w
        m = replace(m, claims=frozenset((d, br, 0, self.K) for br in BRANCHES)); trace_note.append("SELF-ENROL whole tree")
        w = w.with_mem(d, m)
        if not self.knobs.selfclaim_not_persisted: w = self.autosave(w, d, checkpoint=False)   # spec: a self-assigned range is durably recorded at once
        replica = w.folder(m.vault_folder or d).replica
        if replica is None or not m.claims <= replica[0] or not m.claims <= w.folder(d).local_ranges:
            self.violations.append(("I_SELFCLAIM_DURABLE", f"{d} enrolled without persisting its claims"))
        return w

    def autoload(self, w: World, d: str, trace_note: List[str]) -> World:
        m = w.mem(d); f = w.folder(m.vault_folder or d)
        if f.replica is None: return w
        claims, rconf = merge_claims(m.claims, f.replica[0], self.knobs)
        bindings, _, bconf = merge_bindings(m.bindings, f.replica[1])
        if bconf: trace_note.append("DOUBLE-SIGN ALARM on autoload")
        m = replace(m, claims=claims, bindings=bindings)
        w = self.record_conflicts(w.with_mem(d, m), d, rconf, bconf)
        m = w.mem(d)
        if rconf: trace_note.append("LEAF-RANGE CONFLICT (autoload)")
        w = w.with_mem(d, m)
        own = w.folder(d)
        w = w.with_folder(d, replace(own, bindings_dat=bindings, local_ranges=m.claims))
        if m.claims - f.replica[0]:
            w = self.autosave(w, d, checkpoint=False)
        if not m.vault_synced and not m.recovered:
            w = w.with_mem(d, replace(w.mem(d), vault_synced=True))
            if self.knobs.autoload_stamps_tip: w = self.persist_synced(w, d, advance=True)
            else: w = self.persist_synced(w, d, advance=False)
        return w

    def load_durable(self, w: World, d: str) -> World:
        m = w.mem(d); f = w.folder(d)
        m = replace(m, vault_synced=False, height=-1, recovered=f.recovered)
        if f.synced_marker is not None:
            m = replace(m, vault_synced=True, height=(-1 if f.synced_marker == "u" else int(f.synced_marker)))
        if f.fresh_marker is not None and not self.knobs.fresh_not_loaded and f.fresh_marker > m.height:
            m = replace(m, height=f.fresh_marker)
        return w.with_mem(d, m)

    def unlock(self, w: World, d: str, trace_note: List[str]) -> World:
        m = w.mem(d); f = w.folder(d)
        if w.folder(m.vault_folder or d).replica is None and (f.local_ranges or m.vault_folder):
            return w.with_mem(d, replace(m, unlocked=False, claims=frozenset()))
        m = replace(m, unlocked=True, claims=f.local_ranges, bindings=f.bindings_dat | m.bindings,
                    frozen_sticky=m.frozen_sticky | f.frozen_branches, frozen_owners=f.frozen_owners)
        w = w.with_mem(d, m)
        rep_before = (w.folder(m.vault_folder or d).replica or (frozenset(), frozenset()))[0]
        if self.knobs.enrol_before_autoload:
            w = self.ensure_enrolled(w, d, trace_note); w = self.autoload(w, d, trace_note)
        else:
            w = self.autoload(w, d, trace_note); w = self.ensure_enrolled(w, d, trace_note)
        conflicted = bool(frozen_branches_of(w.mem(d), self.knobs)) or any(n.startswith("LEAF-RANGE CONFLICT") for n in trace_note)
        if conflicted and "SELF-ENROL whole tree" in trace_note:
            self.violations.append(("I_FROZEN_NO_SELF_ENROL", f"{d} self-enrolled the whole tree over a range conflict"))
        if "SELF-ENROL whole tree" in trace_note and rep_before:
            self.violations.append(("I_SELF_ENROL_EMPTY", f"{d} self-enrolled although its replica carried {len(rep_before)} claim(s)"))
        w = self.load_durable(w, d)
        return w

    def boot(self, w: World, d: str, trace_note: List[str]) -> World:
        f = w.folder(d)
        prev = w.mem(d)
        frozen_before = frozen_branches_of(prev, self.knobs) if prev.unlocked else set()
        m = Mem(recovered=f.recovered, vault_synced=f.synced_marker is not None,
                height=(-1 if f.synced_marker in (None, "u") else int(f.synced_marker)),
                cursor=((0, 0) if self.knobs.cursor_not_persisted else f.cursor),
                grace_used=prev.grace_used, evidence_height=prev.evidence_height,
                vault_folder=prev.vault_folder)
        w = w.with_mem(d, m)
        w = self.unlock(w, d, trace_note)
        if not frozen_before <= frozen_branches_of(w.mem(d), self.knobs):
            self.violations.append(("I_FREEZE_DURABLE", f"{d} cold start lost the freeze on {sorted(frozen_before)}"))
        return w

    def relock_unlock(self, w: World, d: str, trace_note: List[str]) -> World:
        return self.unlock(w, d, trace_note)

    def pay(self, w: World, d: str, trace_note: List[str]) -> Tuple[World, str]:
        m = w.mem(d)
        if not m.unlocked: return w, "LOCKED"
        w = self.merge_visible_replica(w, d, w.folder(m.vault_folder or d))
        m = w.mem(d)
        peer_visible = not alone(m, d, self.K)
        if 0 in frozen_branches_of(m, self.knobs) or 0 in m.frozen_owners:
            return w, "REFUSED_FROZEN"
        if m.height < 0:
            if peer_visible and m.grace_used:
                self.violations.append(("I_WINDOW", f"{d} got a SECOND boot grace at tip {w.tip}"))
            m = replace(m, height=w.tip, grace_used=True, evidence_height=w.tip)
            if not self.knobs.grace_not_persisted:
                w = w.with_folder(d, replace(w.folder(d), fresh_marker=w.tip))
            w = w.with_mem(d, m)
        elif alone(m, d, self.K):
            m = replace(m, height=w.tip, evidence_height=w.tip); w = w.with_mem(d, m)
        elif w.tip > m.height + self.W:
            return w, "REFUSED_STALE"
        if peer_visible and w.tip > m.evidence_height + self.W:
            self.violations.append(("I_WINDOW", f"{d} paid at {w.tip}: clock {m.height} but last evidence at {m.evidence_height}"))
        if not peer_visible and False: pass
        r = own_range(m, d, 0, self.knobs)
        room = has_room(m, d, 0, self.knobs)
        if r is None:
            if room: self.violations.append(("I_LIVENESS", f"{d} refused NO_RANGE with room"))
            return w, "REFUSED_NO_RANGE"
        lo, hi = r
        hb = max([b[1] for b in m.bindings if b[0] == 0 and lo <= b[1] < hi], default=-1)
        leaf = max(lo, hb + 1, m.cursor[0])
        if leaf >= hi:
            if room: self.violations.append(("I_LIVENESS", f"{d} refused EXHAUSTED at cursor {m.cursor[0]} with an unused leaf in another grant"))
            return w, "REFUSED_EXHAUSTED"
        if not (lo <= leaf < hi): self.violations.append(("I_SIGN_IN_RANGE", f"{d} leaf {leaf} outside [{lo},{hi})"))
        b: Binding = (0, leaf, d)
        for s in w.signed:
            if s[0] == 0 and s[1] == leaf and s[2] != d and w.forbidden_installs == 0:
                self.violations.append(("I_NO_DOUBLE_SIGN", f"leaf {leaf} signed by {s[2]} and {d}"))
        di = w.idx(d)
        if leaf <= w.last_leaf[di][0]:
            self.violations.append(("I_CURSOR_MONOTONIC", f"{d} signed leaf {leaf} after having signed leaf {w.last_leaf[di][0]}"))
        ll = list(w.last_leaf); ll[di] = (max(ll[di][0], leaf), ll[di][1])
        m = replace(m, bindings=m.bindings | {b}, cursor=(leaf + 1, m.cursor[1]))
        w = w.with_mem(d, m)
        w = replace(w, signed=w.signed | {b}, last_leaf=tuple(ll))
        w = w.with_folder(d, replace(w.folder(d), bindings_dat=w.folder(d).bindings_dat | {b}, cursor=m.cursor))
        trace_note.append(f"leaf={leaf}"); trace_note.append(f"iv={lo},{hi}")
        w = self.autosave(w, d)
        return w, "OK"

    def import_blob(self, w: World, d: str, src_folder: str, trace_note: List[str]) -> Tuple[World, str]:
        m = w.mem(d)
        if not m.unlocked: return w, "LOCKED"
        f = w.folder(src_folder)
        if f.replica is None: return w, "NO_BLOB"
        claims, rconf = merge_claims(m.claims, f.replica[0], self.knobs)
        bindings, added, bconf = merge_bindings(m.bindings, f.replica[1])
        grew = len(claims) != len(m.claims)
        m = replace(m, claims=claims, bindings=bindings)
        w = self.record_conflicts(w.with_mem(d, m), d, rconf, bconf)
        m = w.mem(d)
        w = w.with_mem(d, m)
        w = w.with_folder(d, replace(w.folder(d), bindings_dat=bindings))
        own = f.replica in w.folder(d).own_ids
        evidence = added > 0 or grew
        if not m.recovered:
            w = w.with_mem(d, replace(w.mem(d), vault_synced=True))
            if evidence: w = w.with_mem(d, replace(w.mem(d), evidence_height=w.tip))
            w = self.persist_synced(w, d, advance=evidence)
        elif not own and evidence:
            # Peer evidence refreshes eligible coins without clearing the restore hold.
            w = w.with_mem(d, replace(m, height=w.tip, evidence_height=w.tip))
            w = w.with_folder(d, replace(w.folder(d), fresh_marker=w.tip))
        w = self.autosave(w, d)
        if bconf: trace_note.append("DOUBLE-SIGN ALARM on import")
        return w, ("CONFLICT" if rconf else ("ADDED" if evidence else "NOTHING"))

    def enrol(self, w: World, d: str, peer: str, leaves: int, trace_note: List[str]) -> Tuple[World, str]:
        m = w.mem(d)
        if not m.unlocked: return w, "LOCKED"
        if frozen_branches_of(m, self.knobs) or m.frozen_owners: return w, "REFUSED_FROZEN"
        usable = usable_claims(m, self.knobs)
        grants = []
        for br in BRANCHES:
            eff = effective(usable, d, br, self.knobs, m.cursor[br])
            if eff is None: return w, "REFUSED_NO_RANGE"
            if any(c[0] == peer and c[1] == br for c in usable): return w, "REFUSED_HOLDS"
            lo, hi = eff
            if leaves >= hi - lo: return w, "REFUSED_WHOLE"
            split = hi - leaves
            hb = max([b[1] for b in m.bindings if b[0] == br and lo <= b[1] < hi], default=-1)
            cursor = max(lo, hb + 1, m.cursor[br])
            if cursor >= hi or split <= cursor: return w, "REFUSED_CURSOR"
            gift = (peer, br, split, hi)
            for c in usable:
                if c[0] != d and (conflicting(gift, c, self.knobs) or nested(c, gift)): return w, "REFUSED_OVERLAP"
            grants.append((br, lo, split, hi))
        claims = set(m.claims)
        for br, lo, split, hi in grants:
            if self.knobs.mutable_granter_record:
                rec = next(c for c in claims if c[0] == d and c[1] == br)
                claims.discard(rec); claims.add((d, br, rec[2], split))
            claims.add((peer, br, split, hi))
        w = w.with_mem(d, replace(m, claims=frozenset(claims)))
        w = self.autosave(w, d)
        return w, "REFUSED_FROZEN" if frozen_branches_of(w.mem(d), self.knobs) else "OK"

    def set_location(self, w: World, d: str, target: str) -> Tuple[World, str]:
        m = w.mem(d)
        if not m.unlocked: return w, "LOCKED"
        w = self.save_replica(w, d, target)
        m = w.mem(d)
        w = w.with_mem(d, replace(m, vault_folder=target))
        return w, "OK"

    def fresh_install(self, w: World, d: str, trace_note: List[str]) -> Tuple[World, str]:
        if w.folder(d).exists: return w, "EXISTS"
        forbidden = any(f.exists for f in w.folders)
        w = w.with_folder(d, Folder(exists=True))
        if forbidden: w = replace(w, forbidden_installs=w.forbidden_installs + 1)
        w = self.boot(w, d, trace_note)
        return w, ("FORBIDDEN_INSTALL" if forbidden else "CREATED")

    def bringup_copy(self, w: World, d: str, src: str, trace_note: List[str]) -> Tuple[World, str]:
        if w.folder(d).exists: return w, "EXISTS"
        rep = w.folder(src).replica
        if rep is None: return w, "NO_BLOB"
        w = w.with_folder(d, Folder(exists=True, replica=rep))
        granted = {c[1] for c in rep[0] if c[0] == d}
        clean = not any(conflicting(x, y, self.knobs) for x in rep[0] for y in rep[0] if x < y)
        w = self.boot(w, d, trace_note)
        if granted == set(BRANCHES) and clean:
            m = w.mem(d)
            if frozen_branches_of(m, self.knobs) or any(own_range(m, d, br, self.knobs) is None for br in BRANCHES):
                self.violations.append(("I_COPY_BRINGUP", f"{d} copied a replica granting it both branches but came up frozen/unenrolled"))
        w = w.with_folder(d, replace(w.folder(d), recovered=True))
        w = w.with_mem(d, replace(w.mem(d), recovered=True))
        w = replace(w, tip=w.tip + SETTLE)
        return w, "OK"

    def import_rewrite(self, w: World, d: str, trace_note: List[str]) -> Tuple[World, str]:
        m = w.mem(d)
        if not m.unlocked: return w, "LOCKED"
        mine = [c for c in m.claims if c[0] == d]
        if not mine: return w, "NO_RECORD"
        incoming = frozenset((d, c[1], 0, self.K) for c in mine if (c[2], c[3]) != (0, self.K))
        if not incoming: return w, "NO_RECORD"
        claims, rconf = merge_claims(m.claims, incoming, self.knobs)
        if not incoming <= claims:
            self.violations.append(("I_CLAIMS_RETAINED", f"{d} lost a conflicting claim during the merge"))
        w = self.record_conflicts(w.with_mem(d, replace(m, claims=claims)), d, rconf, set())
        w = replace(w, forbidden_installs=w.forbidden_installs + 1)
        w = self.autosave(w, d)
        return w, ("CONFLICT" if rconf else "NOTHING")

    def actions(self, w: World):
        acts = []
        for d in DEVICES:
            f = w.folder(d); m = w.mem(d)
            if not f.exists:
                acts.append(("install", d))
                for s in DEVICES:
                    if s != d and w.folder(s).replica is not None: acts.append(("copy", d, s))
                continue
            acts.append(("pay", d))
            acts.append(("rewrite", d))
            acts.append(("relock", d))
            acts.append(("boot", d))
            for s in DEVICES:
                if w.folder(s).replica is not None: acts.append(("import", d, s))
                if s != d and w.folder(s).exists: acts.append(("setloc", d, s))
            for p in DEVICES:
                if p != d:
                    for n in (1, self.K // 2, self.K - 1): acts.append(("enrol", d, p, n))
        acts.append(("tick", 1)); acts.append(("tick", self.W + 1))
        return acts

    def step(self, w: World, a) -> Tuple[World, str, List[str]]:
        note: List[str] = []
        kind = a[0]
        if kind == "enrol":
            eff = effective(usable_claims(w.mem(a[1]), self.knobs), a[1], 0, self.knobs, w.mem(a[1]).cursor[0]) if w.mem(a[1]).unlocked else None
            if eff is not None:
                lo_u = max(eff[0], eff[1] - a[3])
                note.append(f"real_leaves={real_leaf(eff[1], self.K) - real_leaf(lo_u, self.K)}")
            else:
                note.append(f"real_leaves={UNIT_LEAVES * a[3]}")
        if kind == "install": w, out = self.fresh_install(w, a[1], note)
        elif kind == "copy": w, out = self.bringup_copy(w, a[1], a[2], note)
        elif kind == "pay": w, out = self.pay(w, a[1], note)
        elif kind in ("relock", "boot"):
            w = self.relock_unlock(w, a[1], note) if kind == "relock" else self.boot(w, a[1], note)
            out = "OK" if w.mem(a[1]).unlocked else "REFUSED_VAULT"
        elif kind == "import": w, out = self.import_blob(w, a[1], a[2], note)
        elif kind == "rewrite": w, out = self.import_rewrite(w, a[1], note)
        elif kind == "setloc": w, out = self.set_location(w, a[1], a[2])
        elif kind == "enrol": w, out = self.enrol(w, a[1], a[2], a[3], note)
        elif kind == "tick": w = replace(w, tip=w.tip + a[1]); out = "OK"
        else: raise ValueError(a)
        if w.forbidden_installs == 0:
            for d in DEVICES:
                m = w.mem(d)
                if m.unlocked and frozen_branches_of(m, self.knobs):
                    self.violations.append(("I_NO_SPURIOUS_FREEZE", f"{d} frozen on {sorted(frozen_branches_of(m, self.knobs))} with no forbidden install"))
        return w, out, note

def canon(w: World):
    return w

def explore(model: Model, depth: int, max_states: int, seed: Optional[int], random_walks: int, walk_len: int):
    """Explores reachable states by bounded search plus random walks, collecting invariant violations."""
    start = World()
    seen = {start: ()}
    frontier = [start]
    found: Dict[Tuple[str, str], Tuple] = {}
    def record(trace):
        for v in model.violations:
            if v not in found: found[v] = trace
        model.violations.clear()
    for dlevel in range(depth):
        nxt = []
        for w in frontier:
            trace = seen[w]
            for a in model.actions(w):
                w2, out, note = model.step(w, a)
                t2 = trace + ((a, out),)
                record(t2)
                if w2 not in seen:
                    seen[w2] = t2; nxt.append(w2)
                    if len(seen) >= max_states: break
            if len(seen) >= max_states: break
        frontier = nxt
        print(f"  depth {dlevel+1}: {len(seen)} states, {len(found)} invariant violations", file=sys.stderr)
        if len(seen) >= max_states or not frontier: break
    rng = random.Random(seed)
    for _ in range(random_walks):
        w = start; trace = ()
        for _ in range(walk_len):
            acts = model.actions(w); a = rng.choice(acts)
            w, out, note = model.step(w, a); trace = trace + ((a, out),)
            record(trace)
    return seen, found

def export_traces(path: str, depth: int, count: int, seed: int):
    """Writes a replay corpus of clean-model traces and every knob's path as JSON."""
    clean = Model()
    start = World()
    cands: Dict[tuple, tuple] = {}
    def sig(t): return tuple((a[0], o) for a, o, _ in t)
    def add(t):
        k = sig(t)
        if t and (k not in cands or len(t) < len(cands[k])): cands[k] = t
    seen = {start: ()}; frontier = [start]
    for _ in range(depth):
        nxt = []
        for w in frontier:
            for a in clean.actions(w):
                w2, out, note = clean.step(w, a)
                if w2 not in seen: seen[w2] = seen[w] + ((a, out, note),); nxt.append(w2); add(seen[w2])
        frontier = nxt
    rng = random.Random(seed)
    for _ in range(30000):
        w = start; t = ()
        for _ in range(10):
            a = rng.choice(clean.actions(w)); w, o, note = clean.step(w, a); t = t + ((a, o, note),)
        add(t)
    pool = sorted((t for t in cands.values() if not any(o in ("REFUSED_EXHAUSTED", "REFUSED_CURSOR") for _, o, _ in t)), key=len)
    covered: Dict[tuple, int] = {}
    chosen = []
    for t in pool:
        pairs = set(sig(t))
        if any(covered.get(p, 0) < 3 for p in pairs):
            chosen.append(t)
            for p in pairs: covered[p] = covered.get(p, 0) + 1
        if len(chosen) >= count: break
    out = []
    for k in Knobs.ALL:
        m = Model(knobs=Knobs([k]))
        _, found = explore(m, 4, 200000, 1, 3000, 10)
        for v, t in found.items():
            w = start; replay = []
            for a, _ in t:
                w, o, note = clean.step(w, a); replay.append((a, o, note))
            out.append({"name": f"knob:{k}:{v[0]}", "steps": replay}); break
    for i, t in enumerate(chosen): out.append({"name": f"cover:{i}", "steps": list(t)})
    json.dump([{"name": tr["name"], "steps": [{"action": list(a), "outcome": o,
                                               "real_leaves": next((int(n.split("=")[1]) for n in note if n.startswith("real_leaves=")), None),
                                               "leaf": next((int(n.split("=")[1]) for n in note if n.startswith("leaf=")), None),
                                               "iv": next(([int(x) for x in n.split("=")[1].split(",")] for n in note if n.startswith("iv=")), None)}
                                              for a, o, note in tr["steps"]]} for tr in out], open(path, "w"), indent=0)
    print(f"exported {len(out)} traces ({len(out) - len(chosen)} knob paths + {len(chosen)} covering); pairs covered: {len(covered)}", file=sys.stderr)

def fmt_trace(trace):
    """Formats a trace as a one-line string of actions and outcomes."""
    return " ; ".join(f"{'/'.join(map(str, a))}→{o}" for a, o in trace)

def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--depth", type=int, default=5)
    ap.add_argument("--max-states", type=int, default=400000)
    ap.add_argument("--walks", type=int, default=20000); ap.add_argument("--walk-len", type=int, default=12)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--knob", action="append", default=[], choices=Knobs.ALL)
    ap.add_argument("--selftest", action="store_true", help="each knob alone must reproduce its defect")
    ap.add_argument("--export", help="write the violating traces as JSON")
    ap.add_argument("--export-traces", help="write a replay corpus (clean-model traces + every knob's path) as JSON for walletd_model_replay_test")
    ap.add_argument("--export-count", type=int, default=60)
    args = ap.parse_args()
    if args.export_traces:
        export_traces(args.export_traces, args.depth, args.export_count, args.seed); sys.exit(0)
    if args.selftest:
        expect = {"narrow_on_freeze": "I_FROZEN_NO_SELF_ENROL", "autoload_stamps_tip": "I_WINDOW",
                  "grace_not_persisted": "I_WINDOW", "fresh_not_loaded": "I_WINDOW", "enrol_before_autoload": "I_COPY_BRINGUP",
                  "mutable_granter_record": "I_NO_SPURIOUS_FREEZE", "drop_rewrite_record": "I_CLAIMS_RETAINED",
                  "lowest_record_selection": "I_LIVENESS", "selfclaim_not_persisted": "I_SELFCLAIM_DURABLE",
                  "cursor_not_persisted": "I_CURSOR_MONOTONIC"}
        DIRECTED = {
            "lowest_record_selection": (8, [("install", "A"), ("enrol", "A", "B", 4), ("copy", "B", "A"), ("enrol", "B", "C", 2),
                                            ("copy", "C", "B"), ("pay", "C"), ("enrol", "A", "C", 2), ("import", "C", "A"), ("pay", "C")]),
            "cursor_not_persisted": (8, [("install", "A"), ("enrol", "A", "B", 4), ("copy", "B", "A"), ("enrol", "B", "C", 2),
                                         ("copy", "C", "B"), ("pay", "C"), ("enrol", "A", "C", 2), ("import", "C", "A"), ("boot", "C"), ("pay", "C")]),
        }
        ok = True
        for k in Knobs.ALL:
            deep = k == "lowest_record_selection"
            m = Model(K=8 if deep else K_DEFAULT, knobs=Knobs([k]))
            _, found = explore(m, args.depth, args.max_states, args.seed, args.walks * (6 if deep else 1), 14 if deep else args.walk_len)
            names = {v[0] for v in found}
            if expect[k] not in names and k in DIRECTED:
                Kd, path = DIRECTED[k]
                md = Model(K=Kd, knobs=Knobs([k])); w = World(); t = ()
                for a in path: w, o, _ = md.step(w, a); t = t + ((a, o),)
                for v in md.violations: found.setdefault(v, t)
                names = {v[0] for v in found}
                mc = Model(K=Kd); w = World(); clean_ok = True
                for a in path: w, o, _ = mc.step(w, a)
                clean_ok = not mc.violations and o == "OK"
                print(f"        (directed path: knob {'reproduces' if expect[k] in names else 'DOES NOT reproduce'}; clean model {'passes' if clean_ok else 'FAILS'} it)")
                if not clean_ok: ok = False
            hit = expect[k] in names
            print(f"[{'PASS' if hit else 'FAIL'}] knob {k}: expected {expect[k]} — found {sorted(names) or 'nothing'}")
            if hit:
                v = next(v for v in found if v[0] == expect[k]); print(f"        {v[1]}\n        {fmt_trace(found[v])}")
            ok &= hit
        m = Model()
        _, found = explore(m, args.depth, args.max_states, args.seed, args.walks, args.walk_len)
        print(f"[{'PASS' if not found else 'FAIL'}] no knob (current code): {len(found)} violation(s)")
        for v, t in found.items(): print(f"        {v[0]}: {v[1]}\n        {fmt_trace(t)}")
        sys.exit(0 if ok and not found else 1)
    m = Model(knobs=Knobs(args.knob))
    seen, found = explore(m, args.depth, args.max_states, args.seed, args.walks, args.walk_len)
    print(f"{len(seen)} states; {len(found)} invariant violation(s)")
    for v, t in found.items(): print(f"  {v[0]}: {v[1]}\n    {fmt_trace(t)}")
    if args.export:
        json.dump([{"invariant": v[0], "detail": v[1], "trace": [{"action": list(a), "outcome": o} for a, o in t]} for v, t in found.items()],
                  open(args.export, "w"), indent=1)
    sys.exit(1 if found else 0)

if __name__ == "__main__":
    main()
