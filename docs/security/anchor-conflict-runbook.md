# Operator runbook — Bitcoin-anchor CONFLICT alert

**When you see this:** `getfinalityinfo` reports `finality_contested: true` (with an `anchor_conflict` object),
`getblockchaininfo` / `getmininginfo` / `getnetworkinfo` (and `specie-cli -getinfo`) carry an `ANCHOR CONFLICT …`
warning, and `debug.log` has an `ANCHOR CONFLICT at Specie height H …` line.

## What it means

A **Bitcoin-confirmed** anchor (real PoW behind it, buried ≥6 Bitcoin confirmations on your node's own
PoW-verified Bitcoin chain) committed a Specie block at height `H` whose id (`hashPow`) **disagrees** with the
block *your* node validated at `H`. Two different blocks at one height — a fork — and someone spent real
Bitcoin to anchor the *other* one. It is one of exactly two situations, and **your node cannot tell which from
local data**:

1. **Attacker / competing chain** — an adversary anchored a block from a fork you are *not* on, trying to get
   nodes to treat it as final. Your branch is the honest one.
2. **You are on the minority / dead fork** — the network actually continued on the anchored branch (e.g. after
   a partition that outlasted the 6-block depth gate), and *you* are stranded.

## What the node has already done (and what it has NOT)

- It **did not reorg** to the anchored block, and it **did not halt**. It keeps running and serving its own
  valid local chain. (Auto-halting on this would be a cheap network-wide DoS, since case 1 is attacker-triggerable
  for the price of one Bitcoin transaction — so the node deliberately does not.)
- It **latched a durable alert** (survives restart) and exposes `finality_contested` so cautious downstream
  consumers can pause by their own policy. Nothing clears it except your explicit ack.
- If `anchor_conflict_unpersisted` is `true`, a latched conflict could not be written to disk and would be
  lost on restart. Fix storage before restarting; resubmitting the anchor retries the write. `submitanchor`
  then reports `storage-error`.
- If the stored conflict record is unreadable at startup, the node stops and preserves the record.
  Keep the affected data directory for investigation.
- At most 256 conflicts stay latched. Past that, `submitanchor` reports `conflict-cap-reached` and the new
  conflict is not latched; no latched alert is ever dropped without your ack.

**Your job: decide which case you are in using evidence the node cannot see, then act.**

## Step 1 — Diagnose (the node can't)

The `anchor_conflict` payload gives you `height`, `our_id`, `anchored_id`, `btc_txid`. Use it to gather the
wider view:

- **Poll many independent peers / other operators:** is the rest of the honest network on your block
  (`our_id`) at `H`, or the anchored block (`anchored_id`)? Weigh the honest majority, not a single peer.
- **Look at the Bitcoin anchor history, not just this one.** A *single* conflicting anchor is weak evidence.
  A *sustained series* of anchors for the other branch (each costing real Bitcoin fees) is strong evidence it is
  the surviving majority chain and you are adrift.
- **Out-of-band consensus:** other operators, explorers, the project channel — which branch is considered
  canonical? Anchoring deliberately leaves this tie-break to the social layer.

## Step 2a — Your branch is the real one (attacker / nuisance anchor)

The system did its job: the floor held, the attacker merely burned Bitcoin fees without achieving a reorg.

1. Confirm via Step 1 that the honest network is on your branch.
2. Do **nothing** to fork choice. Optionally note the `btc_txid` / source for the network.
3. **Acknowledge the alert:** `clearanchoralert <H>` (pass the conflict height to confirm you are clearing the
   one you investigated, not a newer one). If more than one latched conflict matches, the call refuses; add
   `btc_txid` and, if needed, `anchored_id` (both as shown by `getfinalityinfo`) to name exactly one. This does
   not touch fork choice or the floor — it only dismisses the alert.

## Step 2b — You are on the dead / minority fork (the serious case)

The anchored branch is real and your node is stranded. The finality floor is **deliberately irreversible**
(that is what stops an attacker from undoing finality), so **there is no "lower the floor" command and the node
cannot auto-recover.** This is a network-wide incident — if a deep partition split finality, many nodes see
conflicts — so it is resolved by **coordination, then recovery**:

1. Coordinate with other operators / the project to confirm the canonical branch.
2. Stop the node.
3. Re-establish it on the canonical branch from a trusted starting point the network agrees on — in practice,
   wipe the diverged local state and resync (or start from a known-good checkpoint for the canonical branch).
   The finality floor then rebuilds correctly on the right history.
4. Once back on the canonical chain, the stale alert is gone with the reset state (or `clearanchoralert` it).

## Why there is no automatic fix

A conflict is the symptom that anchoring's **convergence assumption was violated** (a partition outlasted the
depth gate). Its resolution is **operational/social, not algorithmic** — an automated rule might "resolve" it
onto the attacker's chain. That is the whole reason it is an alert, not an auto-action.

## Why recovery uses wipe-and-resync

There is deliberately **no** RPC or configuration flag to lower the finality floor. Floor
irreversibility is the property that prevents an attacker or compromised anchoring sidecar from
undoing finality; recovering a stranded node after a minority finality split requires wiping the
diverged local state and resyncing on the canonical chain.

Refs: `rule:btcfinality` (`docs/spec/specie-data-structures-spec.tex`), `node/src/rpc/node_rpc.cpp`
(`submitanchor`, `getfinalityinfo`, `clearanchoralert`).
