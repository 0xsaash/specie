# The coin-state store records no tip identity, so a restored older store whose root recurs at the tip is adopted IN_SYNC with a stale allocator

**Severity**: Info
**Impact**: A `coinstate/` directory restored from an older backup is adopted at startup as the committed tip's state whenever its tree root happens to equal the tip's `stateRoot`. Its off-root allocator state (high-water, free list, hole set) can still differ from a replay of the active chain, and that difference is never detected. The match rests on an undocumented invariant, that state roots never recur along a chain. A miner holding the keys can break that invariant, because the ledger allows a spent commitment to be re-created at its old slot.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/state_recovery.cpp` (`RecoverCoinState` lines 65-84); `node/src/node/node_context.cpp` (`Startup` lines 473, 516-547); `node/src/ledger/coin_state.cpp` (`OpenDurableInto` lines 436-470, `Checkpoint` 639-662); `node/consensus/ledger.hpp` (`validate_placement` lines 619-672, `Output::commit` 299-303); same pattern in `node/src/node/node_context.cpp` `BuildProducerEnv` 4018-4050 and `node/src/node/frontier_state.hpp` `Reconcile` probe
**Found by agent:** sub-property-auditor, batch = `security-properties.md#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed/recovery-procedure-discipline/operator-repair-procedures/partial-or-mixed-datadirs-detected`
**Violates security property:** `security-properties.md#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed/recovery-procedure-discipline/operator-repair-procedures/partial-or-mixed-datadirs-detected` (also `#per-block-transition-exactness/off-root-state-exactness`)
**In scope of audit?** Yes. The property lists "allocator high-water, free, hole and pending sets" as derived state that must equal a replay, and the leaf requires that a datadir with a store "restored from backup" be reconciled or refused. This is a hint-quality finding. It needs a restored backup taken at exactly a height whose root recurs at the current tip. Severity is Info.

## Description

Every other chain-derived store in the datadir is tied to a block identity:
- `blockdb`: the tip pointer holds `(height, hash, root)`, and `RebuildBlockTreeFromSubstrate` requires this network's genesis hash and checks that every row hashes to its key.
- `bridge.dat`: the header binds `(height, block_hash, root)`, and `Startup` compares the hash with the tip hash.
- `frontierstate`: `frontier_height` stores `(height, hash)`, and `Reconcile` compares the hash.
- `history`: rebuilt from the header ancestry.
- `aggregates`: keyed by block hash.

The main coin state (`<datadir>/coinstate`) is the exception. Its durable form is the tree plus allocator metadata. `CoinState::Checkpoint` (`coin_state.cpp:639-662`) records no height, no block hash and no network. The only thing that ties it to the block index at startup is root equality in `RecoverCoinState`:

```cpp
// node/src/chainstate/state_recovery.cpp:65-84
RecoveryResult RecoverCoinState(specie::ledger::ICoinState& eng, specie::storage::BlockDB& db) {
  const Word Re = eng.Root();
  specie::storage::TipPointer P;
  if (!db.ReadTip(P)) { ... }
  if (Eq48(Re, P.root.data())) {
    db.ClearPendingConnect();
    return RecoveryResult::IN_SYNC;
  }
```

On IN_SYNC, `Startup` runs only the cheap consistency check. The deep check runs only after a ±1 repair or under the opt-in `-checkstatedb` / `SPECIE_CHECKSTATEDB` (`node_context.cpp:526`). Neither check could see this case anyway. A backup is an internally consistent coin state, just one from another height.

Root equality pins down the tree (by collision resistance) but not the allocator. Two heights X < T on the same chain can have identical trees and different allocators:
- `validate_placement` (`ledger.hpp:619-672`) accepts a create at any slot that is empty in the parent tree. It has no record of commitments spent earlier.
- A commitment is `commitment_12(amount, owner, salt)` (`ledger.hpp:299-303`), and its creator chooses all three inputs.

So a key holder can spend coin `a` at slot `i` and later re-create the identical commitment at slot `i`. A miner can also spend each newly matured coinbase it owns (it chooses coinbase owner and salt), which returns the tree to an earlier value. Meanwhile the allocator's high-water mark has advanced and the free and hole sets have changed. This also answers the open question in `coin-state-recovery-classifies-behind-by-root-before-consulting-marker`: the ledger does accept re-creating a previously spent commitment.

If the operator restores `coinstate/` from a backup taken at X and keeps `blockdb/` at T, `RecoverCoinState` returns IN_SYNC and the node runs with the allocator from X. Peer blocks carry explicit slot indices, and their validity depends only on the tree. They therefore still connect, and the state roots still match. However, the allocator, which is off-root derived state, and the allocator journals written for every later block differ from what a replay produces. Nothing ever compares them with a replay. The node's own templates then place coins by a policy that reads the stale allocator.

The same root-only pattern appears in the two trailing replicas:
- `BuildProducerEnv` accepts `producerstate/` when `GetConfirmedStateRoot(pointer_height) == trailing.Root()`. It does not compare the pointer's hash at that point. The hash is consulted later, in `CatchUpTo`.
- `FrontierState::Reconcile` probes `(m_height, m_height+16]` by root alone when the stored root does not match.

Both replicas serve only tree data that is root-checked per block, so the stale allocator there is inert. They are noted for completeness.

## Attack Scenario and Steps

1. At height X the coin tree is `S`. Over blocks X+1..T, a miner (or any key holder whose transactions get mined) creates coins and then spends them, re-creating commitments that existed at X at their original slots. Every block is valid. At T, `tree(T) == tree(X)`, so `stateRoot(T) == stateRoot(X)`, but the allocator at T has a higher high-water mark and different free and hole sets.
2. The victim operator previously took a filesystem backup of `<datadir>/coinstate` while the node was at X. Later, after an unrelated coin-state fault, they restore that directory and keep `blockdb/`, `blocks/` and the rest. This is a "restored from backup" datadir that the leaf names.
3. `Startup`: `RecoverCoinState` finds `Re == P.root`, so the result is IN_SYNC. The cheap check passes, and the node serves and mines on a coin state whose allocator does not match a replay of the active chain.
4. No later check compares the allocator with a replay. The deep check validates internal consistency only.

**Attack Requirements and Assumptions:**
- Root recurrence needs deliberate construction by key holders, and post-maturity a miner, because each block inserts at least one matured coinbase (`ledger.hpp:516`, coinbase size ≥ 1). It does not happen on an honest chain by accident.
- The victim must restore a backup taken at exactly the earlier height X. The adversary cannot control that, so the combination is unlikely.
- If the backup is from any height whose root does not recur at the tip, startup correctly reconciles (one block behind) or refuses (LAST_RESORT).

## Impact on Users

Consensus roots stay correct, because peer blocks carry explicit indices and the root is checked per block. What diverges is off-root derived state: the allocator and the per-block allocator journals. The node's own block templates would choose different slots than a replaying node, and the property says off-root state must equal a replay. The deeper problem is the binding itself. The coin state is the only main-chain store with no identity record, so "this store describes the committed tip" is established only by an equality the chain can be made to satisfy at other heights.

## Technical Details / Code Analysis

Coin state opens with no identity check. `node/src/ledger/coin_state.cpp:436-470` (`OpenDurableInto`) reads the tree and allocator metadata (`reopen()`) and records `persisted_root`. It reads no height, block hash or network tag, so none exists to check.

`node/src/node/node_context.cpp:516-547`:
```cpp
  const auto rec = specie::chainstate::RecoverCoinState(*m_state, *m_db);
  ...
  if (rec != specie::chainstate::RecoveryResult::FRESH) {
    const bool unclean = (rec == specie::chainstate::RecoveryResult::REPAIRED_AHEAD ||
                          rec == specie::chainstate::RecoveryResult::REPAIRED_BEHIND);
    const bool deep = unclean || m_check_statedb || (std::getenv("SPECIE_CHECKSTATEDB") != nullptr);
    const auto cons = m_state->CheckConsistency(deep);
```

Recurrence is permitted by the ledger. `node/consensus/ledger.hpp:644-656` (create): the only conditions are a non-zero commitment, an in-range index, not consumed or created earlier in the same block, and `prev.tree.get(i) == W12ZERO`. There is no global spent-commitment set for transfers. `Output::commit` (`ledger.hpp:299-303`) is `commitment_12(amount, owner, salt)`, and the creator chooses all three.

Compare `bridge.dat`, which binds the block hash (`node_context.cpp:802-823`: `b.height == tip->nHeight && memcmp(b.block_hash, tip_hash) == 0 && BridgeRoot(bd_tip) == tip->bridgeRoot`).

## Reproduction

None run (no toolchain in this container). Suggested regtest functional test:
1. With `-provemock`, mine past maturity to a key you hold. At height X, stop the node and copy `<datadir>/regtest/coinstate` aside, then restart.
2. Mine blocks that spend every coin created after X and re-create, at the original slots with the same `(amount, owner, salt)`, any coin from X that was spent. Spend each matured coinbase before the next check. Confirm `getblockheader(T).stateroot == getblockheader(X).stateroot`.
3. Stop the node, replace `coinstate/` with the copy, and restart. Expect a clean start (IN_SYNC). Compare `CoinState::TestAllocatorSnapshot` (test seam), or the next self-mined block's output slots, with a node that synced the same chain from genesis.

## Recommendations

- Record the block identity the coin state describes, `(height, block_hash)`, in the same durable commit as the tree and allocator, as `bridge.dat` and `frontier_height` already do. `RecoverCoinState` should then classify IN_SYNC, behind and ahead by that identity, with root equality as a second check rather than the only one.
- Apply the same rule to the producer pointer at load: require `ActiveChain()[pointer_height]->GetBlockHash() == pointer_hash` in `BuildProducerEnv`, not only root equality.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
