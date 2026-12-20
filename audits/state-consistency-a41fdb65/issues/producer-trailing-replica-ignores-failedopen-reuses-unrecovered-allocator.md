# Producer trailing replica ignores `FailedOpen()` and reuses a store whose allocator did not recover, then builds fold witnesses from that allocator

**Severity**: Info
**Impact**: After a torn or corrupted `producerstate/` store, the fold producer keeps using a coin-state replica that its own open path flagged as unrecoverable, as long as the tree root matches the header. The replica's allocator (high-water mark, free set, holes) feeds `PeekCreates`, which chooses witness placeholder slots. Fold production can stall or fail for reasons that look like prover faults, and a poisoned store aborts node start instead of being rebuilt. No divergence of consensus state was found, because tree roots are checked against headers and aggregates are verified.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp` `NodeContext::BuildProducerEnv()` lines 4018-4050; `node/src/ledger/coin_state.cpp` `CoinState::OpenDurableInto()` lines 436-476; `node/src/node/frontier_follower.cpp` lines 104-110 and 146-150 (the sibling that checks); `node/src/consensus/fold/witness_emitter.cpp` `BuildStateWitnesses()` lines 99-120; `node/src/node/node_producer_env.hpp` `Assemble()` lines 83-158
**Found by agent:** sub-property-auditor, batch = `security-properties.md#isolation-of-auxiliary-and-scratch-state-instances/trailing-followers-stay-bound-to-the-active-chain` (with scratch copies, exclusive store ownership, single-acquisition consistent reads)
**Violates security property:** `security-properties.md#isolation-of-auxiliary-and-scratch-state-instances/trailing-followers-stay-bound-to-the-active-chain` (also `#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed/per-store-reconciliation-at-startup/trailing-state-instances-reopen`)
**In scope of audit?** Yes. The environment (crash, torn write, corruption) is in the adversary model, and the fold producer's trailing state is one of the trailing instances the property names. The finding is a verification gap and a sibling divergence. It does not demonstrate silent divergence of consensus state.

## Description

The node has two durable trailing coin-state replicas, and they handle a failed open differently.

`CoinState::OpenDurableInto` sets `recovery_failed` (exposed as `FailedOpen()`) in two cases:
- open or reopen threw, so the engine is poisoned;
- `reopen()` returned false on a tree whose root is not the empty genesis root. `IncImpl::reopen()` (`consensus/indexed_engine_inc.hpp` lines 438-454) returns false when the meta root does not match, when `H` or the free and hole sets fail the cheap consistency check, or when aux parsing fails. In that case the tree is loaded but the allocator did not recover.

```
// node/src/ledger/coin_state.cpp:457-470
  impl.persisted_root = W12ToWord(impl.engine->root());
  if (!had_meta) {
    const auto rgen = specie::consensus::RGenesisStateRootBytes();
    const bool empty_tree = std::memcmp(impl.persisted_root.data(), rgen.data(), 48) == 0;
    impl.recovery_failed = !empty_tree;
    if (!empty_tree)
      std::fprintf(stderr,
                   "CoinState: reopen() FAILED on a NONEMPTY tree (torn/malformed durable metadata) — "
                   "the allocator could not be recovered; refusing to expose. Rebuild: resync.\n");
```

The main engine refuses startup on `FailedOpen()` (`node_context.cpp:509`). The membership follower marks itself unavailable, and after a rebuild it checks again:

```
// node/src/node/frontier_follower.cpp:104-110
  if (m_trailing->FailedOpen()) {
    std::fprintf(stderr, "FrontierFollower: trailing engine FAILED TO OPEN ... follower unavailable ...");
    m_unavailable = true;
  }
```

The producer's replica checks only the root:

```
// node/src/node/node_context.cpp:4018-4043
void NodeContext::BuildProducerEnv() {
  ...
  ReadProducerPointer(pdir, start_height, start_hash);
  m_producer_trailing = std::make_unique<specie::ledger::CoinState>(pdir);

  specie::ledger::Word header_root{};
  const bool consistent =
      GetConfirmedStateRoot(start_height, header_root) && m_producer_trailing->Root() == header_root;
  if (!consistent) {
    ... remove_all(pdir) ... rebuild from genesis
  }
  m_producer_env = std::make_unique<NodeProducerEnv>(*this, *m_producer_trailing, start_height, start_hash, ...);
```

`FailedOpen()` is never consulted, either here or anywhere in `ProducerTrailing` or `NodeProducerEnv` (the only callers are `node_context.cpp:509` and `frontier_follower.cpp:104,149`). Two outcomes follow:

1. **Unrecovered allocator reused.** If the tree root matches the header at the pointer height but `reopen()` failed the cheap consistency check (for example a malformed or missing `H`, or a free index out of range), the replica is adopted. Its allocator then feeds witness building. `BuildStateWitnesses` asks the trailing view for `PeekCreates(n_inserts + 1)` and takes the coinbase placeholder index `i_first` and the padding index `i_last` from it (`witness_emitter.cpp` lines 99-120, 135-140, 172-190). `ApplyPlaced` on the replica also calls `alloc.place_at` for every create. A prior run (`startup-reconcile-recovery-discipline-fault-poisoning-verdicts.md`, lines 60, 133, 158) recorded this divergence as an observation, on the assumption that the producer reads only `Root()`. That assumption does not hold: `PeekCreates` reads the allocator.
2. **Poisoned store blocks start.** If open threw, `m_producer_trailing->Root()` calls `store.guard()` and throws `EnginePoisoned` out of `BuildProducerEnv` and `AppInitMain`. The node then refuses to start because of a rebuildable auxiliary store, where the follower in the same position would mark itself unavailable or rebuild.

## Attack Scenario and Steps

1. A node runs with `-prove`. Its `producerstate/` LevelDB suffers a partial device fault or torn write that damages the `H` key or one free-set or hole record. The tree nodes and `m/meta` are intact.
2. On restart, `OpenDurableInto` reports "reopen() FAILED on a NONEMPTY tree" and sets `recovery_failed = true`.
3. `BuildProducerEnv` compares `Root()` with the header root at the pointer height. They match, so the replica is kept.
4. The producer thread calls `Assemble(H)`. `CatchUpTo` applies blocks, and each tree root is checked against the header. `BuildStateWitnesses` then uses `PeekCreates` from the damaged allocator:
   - if the chosen placeholder slot is occupied, `empty_slot` fails, `ProofUnavailable` is returned, and production stalls;
   - otherwise the witness uses placeholder indices an honest replica would not choose, and the fold either fails or produces an aggregate whose padding segments differ from an honest producer's.
   `ApplyPlaced` may also raise a `SPECIE_ENSURE` inside `place_at`. That path poisons the engine and marks the replica `Stalled`.

**Attack Requirements and Assumptions:**
- An environmental fault (torn write or corruption) in `producerstate/`. A remote party cannot cause it.
- `-prove` is enabled.
- This is realistic only as a fault-handling gap. Aggregates are verified, and the replica's tree root is checked against headers, so no consensus-state divergence follows.

## Impact on Users

Operators who run the fold producer can see stalled or failing aggregate production with no clear diagnosis, because the store was flagged as unrecoverable at open and then used anyway. Because coverage gating depends on aggregates, a stalled producer can contribute to `-aggproof` halts on a network with few producers. A poisoned `producerstate/` aborts node start instead of being rebuilt. The sibling follower already handles both cases.

## Technical Details / Code Analysis

- The positive argument for "trailing followers stay bound to the active chain" relies on each trailing instance reconciling to the recovered chain or rebuilding. `BuildProducerEnv` reconciles by root, which binds the tree. It does not establish that the replica's off-root allocator, which the producer reads through `PeekCreates` and `place_at`, is the replay allocator.
- No later check re-establishes the allocator. Per-block `applied_root == header_root` checks bind only the tree (`producer_trailing.hpp` lines 157-164). `validate_placed_undo` checks allocator exactness only on revert.
- Witness building reads the allocator:

```
// node/src/consensus/fold/witness_emitter.cpp:100-104
  std::vector<uint64_t> ids;
  if (!view.PeekCreates(n_inserts + 1, ids) || ids.size() != n_inserts + 1)
    return EmitStatus::AllocExhausted;
  const uint64_t i_first = ids.front();
  uint64_t i_last = ids.back();
```

## Reproduction

None (no compilers in this environment). A test would:
1. build a regtest chain with `-provemock`, stop the node, and in `producerstate/` delete the `H` kv key (or write an out-of-range free index) while leaving `m/meta` intact;
2. restart and observe that `CoinState::FailedOpen()` is true on the producer replica, yet `BuildProducerEnv` keeps it (no "rebuilding the trailing replica" log line);
3. compare `PeekCreates` on that replica with an honest replica at the same height.
A second test: make `producerstate/` unopenable (for example a held LevelDB `LOCK` or a corrupt `CURRENT`) and observe that `AppInitMain` throws instead of rebuilding the store.

## Recommendations

In `BuildProducerEnv`, treat `m_producer_trailing->FailedOpen()` as inconsistent: wipe `producerstate/` and rebuild from genesis, as the root-mismatch branch already does. Guard the `Root()` call against `StorageError` and take the same rebuild branch. Optionally run `CheckConsistency(false)` on the adopted replica before use.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
