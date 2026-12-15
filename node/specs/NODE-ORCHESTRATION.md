# Node orchestration

This document specifies the node's lifecycle contracts: the order in which subsystems are built and
recovered at startup, the handoff from crash recovery to a live chain, the single entry point for accepting
a block, and the ownership and locking rules that connect the subsystems. It covers behaviour between the
subsystems specified elsewhere, not inside them.

The subsystem internals are referenced, not restated: durable state, crash recovery, and the commit
protocol are in [ChainstateManager](CSM-STATE-MACHINE.md) §6–§7, supported by the
[durable-write ordering](DURABLE-WRITE-ORDERING.md) and
[restart recovery inventory](RESTART-RECOVERY.md). Pool acceptance, the membership oracle, and reorg re-add are
the Specie mempool (`src/mempool/`, exercised by `peer_2proc_txreorg`); body decoding and the consensus-root
bindings are the code (`src/tx`, `src/chainstate`) pinned by the conformance vectors. This document
specifies the sequencing and the invariants between subsystems; a violation can corrupt state or serve a
wrong root even when every subsystem is individually correct.

## 1. Components and ownership

The node holds, and owns the lifetime of, these components:

- **Body store** — the block bodies on disk (`CSM-STATE-MACHINE.md` §7).
- **Block DB** — the block index, committed-tip pointer, and mutation records (`CSM-STATE-MACHINE.md` §7).
- **State engine** — the durable SMT (`CSM-STATE-MACHINE.md` §6). A live node runs exactly one engine
  instance.
- **Commit path + commit sink** — drive the per-block durable commit/disconnect (`CSM-STATE-MACHINE.md` §7).
- **Chainstate manager (CSM)** — the in-memory block index, fork choice, and connect/disconnect
  orchestration. The CSM owns engine access.
- **Mempool** — the Specie mempool (`src/mempool/`; reorg re-add exercised by `peer_2proc_txreorg`).

Ownership and locking invariants (normative):

- **O1 — one engine, CSM-owned.** All state-engine access is serialized behind the single chain lock
  (`::cs_main`). No component reads the engine except through the CSM under that lock.
- **O2 — the mempool never touches the engine.** The mempool (`src/mempool/`) reads confirmed-state
  membership only through an injected oracle that the CSM backs; the engine stays private to the CSM and the
  read is serialized against the connect path.
- **O3 — single-threaded lifecycle.** Startup and every connect run under `::cs_main`; one node per
  process.

## 2. Startup sequence

`Startup` runs the steps below in order, under `::cs_main`. The ordering constraints noted in steps 2, 4, 6
and 10 are correctness dependencies.

1. Open the body store and block DB.
2. Build the state engine — its constructor crash-recovers to its last checkpoint (`CSM-STATE-MACHINE.md` §6, the recovered root = the persisted root). The engine MUST exist before the
   commit path, which captures it by reference.
3. Build the commit path and commit sink; install the connect-payload reconstructor (§5).
4. Repair the body store: drop a torn or surplus trailing body record from a crash mid-append.
   This MUST run before any new body is appended and before recovery reads bodies.
5. Reconcile the engine to the committed-tip pointer (`CSM-STATE-MACHINE.md` §6, the ±1 roll to `P`). An
   unrecoverable result (last resort) MUST abort startup.
6. Torn-state detection (`CSM-STATE-MACHINE.md` §6a). This MUST run after step 5, because it inspects the
   recovered state. The deep check runs when recovery performed a ±1 repair or on operator demand. A
   non-`Ok` verdict MUST abort startup, so the node never serves a possibly torn root. The check is skipped
   when recovery reports a fresh datadir (no committed checkpoint exists).
7. Build the CSM and the mempool (the mempool's membership oracle is the CSM's confirmed-state lookup).
8. Select the proof-of-work mode (verify real PoW, or skip on a no-PoW regtest) before any block is
   connected or served.
9. Bring up the chain (§3): rebuild from the substrate, or bootstrap genesis on a fresh datadir.
10. Wire the commit sink into the CSM and route the CSM's fatal conditions to the halt path (§7).
    The sink MUST be wired only after recovery or bootstrap completes, so the first connect it sees is a
    live one.

If any step fails irrecoverably (last-resort recovery, torn state, genesis init failure), `Startup` MUST
return failure and the node MUST NOT begin serving.

## 3. Recovery-to-live handoff

Crash recovery restores the durable state — the engine to its checkpoint and the committed-tip pointer
(`CSM-STATE-MACHINE.md` §6). Bringing up a live chain then requires reconstructing the in-memory chain
state, which recovery does not do:

- **Rebuild path** (existing datadir): reconstruct the in-memory block index and active chain from the
  substrate, then seed the fork-choice state (tip candidates and best-header). Without the seed, a
  restarted node has a height but no best-header, and the next competing header violates the block-index
  invariant and breaks fork choice.
- **Genesis bootstrap** (fresh datadir): initialize the genesis block, then checkpoint the engine in
  lockstep with the genesis tip pointer; the engine checkpoint precedes the pointer commit
  (`CSM-STATE-MACHINE.md` §7, checkpoint-before-pointer). Genesis carries no state, but its engine
  checkpoint MUST be written so the committed tip has a well-formed durable state; otherwise a restart
  recovers in sync at genesis over a store that the torn-state check reads as damaged.

After this step the in-memory chain agrees with the durable tip, and the node is ready to connect blocks.

## 4. Block submission

`SubmitBlock` is the single entry for accepting a block, from both the P2P layer and the submit RPC. It
holds `::cs_main` across the whole connect. The contract:

1. Parse the header; reject an over-large block (above the relayable transport bound) and a malformed
   header or body.
2. Look up the block's parent. If it is unknown, the outcome is `ORPHAN` (the network layer holds the block
   until the parent arrives); this is not a fault.
3. Derive the block's height as parent height + 1. Height MUST be taken from the block's own parent, never
   from the active tip: a competing-fork block arriving during a reorg does not extend the tip, and a
   tip-relative height would mis-derive its effects and wrongly reject the heavier chain.
4. Recompute the header↔body/state bindings from the block's own parent and height, before acceptance, and
   reject a mismatch as consensus-invalid (the sender's fault): `payloadRoot` from the body
   (`src/tx` body codec; conformance `producer_body_kats.json`); and the state transition — `stateRoot`,
   `ringRoot`, `executionRoot`, and `bridgeRoot` — from the decoded body over (parent, height). These are
   the node's CheckBlock-equivalent gate, recomputed at the one point where both the parsed header and the
   full body are in hand.
5. Register the block's `(body, effects)` as the pending payload keyed by block hash, so the commit that
   follows persists exactly the bytes whose roots were just verified.
6. Drive header acceptance and best-chain activation; the connect/disconnect of each affected block flows
   through the commit sink to the durable commit (`CSM-STATE-MACHINE.md` §7).
7. Classify the outcome by the resulting state, not by a boolean:
   - `SYSTEM_ERROR` — a local node fault (engine poison / I/O). Never a peer penalty.
   - `INVALID` — consensus-invalid (header rejected, or the block marked failed by a bad
     signature/value/state mismatch). The sender's fault.
   - `ORPHAN` — parent unknown (step 2).
   - `CONNECTED` — accepted; if it moved the tip, the reorg choreography (§6) runs.

A valid block that does not become the active tip is still a valid acceptance — it simply did not move the
tip.

## 5. Connect-payload reconstruction

The commit sink connects a block from a pending payload registered at submission (§4.5). On a reorg that
re-connects an already-known block whose pending entry was consumed on its first connect, the cache
misses. The node MUST then reconstruct the payload from the durable body, not default to an empty
block:

- read the block's body from the body store (it is retained across a disconnect to the prune depth);
- decode it and re-derive the state transition from the block's own parent and height, as in §4.3/§4.4.

**Invariant R1:** the reconstructed effects MUST reproduce the block's committed `stateRoot` — it is the
same derivation that validated the block at submission, so re-execution from the durable body is exact.
A block with no durable body re-executes to the empty default (a genuinely empty block). The durable body,
never the consumed cache, is the source of truth for re-execution.

## 6. Reorg choreography

When a submission moves the tip, the node updates the mempool and the session index across the (possibly
multi-block) tip change, in three ordered phases: collect the disconnected branch's transactions and
unindex its blocks; `RemoveForBlock` and index each connected block; then re-accept the collected
transactions. The phase order ensures that a transaction the new branch also mined fails re-acceptance and
is dropped, while an orphaned one returns to the pool. The pool primitives (`src/mempool/`) are individually
reorg-safe; this sequencing is the orchestration's responsibility (`peer_2proc_txreorg`).

## 7. Fatal-error halt

The CSM's unrecoverable conditions (engine poison, I/O failure, commit failure) are routed to a fatal-error
notification that trips the same shutdown path as an external terminate signal. The node halts rather than
continue on damaged state. A `SYSTEM_ERROR` block outcome (§4.7) is one such node fault and MUST NOT
penalize the peer that relayed the block.

## 8. Conformance

| Gate | Checks |
|---|---|
| `node_context/assemble_init_genesis_then_restart_rebuild` | §2/§3 genesis bootstrap then restart-and-rebuild to the same tip. |
| `node_context/restart_recovery_seeds_best_header` | §3 the rebuild path seeds fork-choice state (best-header present after restart). |
| `node_context/connected_block_reaches_scripts_validity` | §4 a submitted block drives acceptance through to a connected, validated tip. |
| `sink_reconnect/reorg_flap_reconnect_without_restage` | §5 R1: a reorg re-connecting a known block reconstructs from the durable body (no re-stage), reproducing the committed root. |
| `crash_matrix_test` | §2/§3 startup recovery + commit atomicity at every kill point (`CSM-STATE-MACHINE.md` §6–§7). |
| `peer_reorg`, `peer_2proc_txreorg` | §6 reorg choreography over the wire (tip switch + mempool re-add). |
