# Consensus spend legality at connect is decided by the off-root commitment-to-index map, never by the tree leaf, and a mismatched leaf is removed or skipped silently

**Severity**: Info
**Impact**: If the coin-state `K` map ever holds an entry `(c, i)` that the tree leaf at slot `i` does not match (a stale entry left by a storage fault or a future revert bug), a node accepts a block that spends `c` at `i`, a P2 violation every honest node rejects. The header `stateRoot` check does not catch this, because the block's own header commits to the divergent post-state. The node then follows an invalid block instead of halting.
**Validation Status**: Plausible
**Location**: `node/consensus/indexed_engine_inc.hpp:263-284` (`IncIndexedState::spend_at_placed`), `:209-224` (`set_at` / `clear_at`), `:286-308` (`create_at_placed`, the sibling that consults the tree); `node/consensus/state_engine.hpp:824-843` (`tree_remove` returns silently when the leaf key at the path differs); `node/src/ledger/coin_state.cpp:153-157,287-290` (`IncImpl::contains` → `lookup` → `set_load`, the membership oracle the value gate uses); `node/src/chainstate/block_commit.cpp:126-135,242-254` (value gate, then `ApplyPlaced` and the root comparison)
**Found by agent:** sub-property-auditor, batch = security-properties.md#per-block-transition-exactness (off-root-state-exactness)
**Violates security property:** `security-properties.md#per-block-transition-exactness/off-root-state-exactness` (also bears on `#per-block-transition-exactness/coin-state-tree-and-auxiliary-maps`)
**In scope of audit?** Yes. The environment (storage faults) is an in-scope adversary, and the sub-property requires off-root state to be verified by means other than root equality.

## Description

The coin state has two representations of "which commitment lives at which slot":
- the committed tree, whose leaf at key `idx_w8(i)` holds the commitment. The header's `stateRoot` commits to it, and the block circuit checks P2 against it with a Merkle path.
- the off-root `K` map (`mapkey(c)` → sorted list of live indices). No header commits to it. It is written in the same LevelDB batch as the tree.

At connect, spec P2 requires `S_prev[i] = c` for every input `(c, i)`. The production applicator decides this with the map alone:

```cpp
// node/consensus/indexed_engine_inc.hpp:263-284
  LedgerReject spend_at_placed(const W12& c, uint64_t i, std::set<uint64_t>& consumed,
                               const std::set<uint64_t>& created, std::vector<PlacedJournal>& journal,
                               AllocJournal& aj) {
    tree.store.guard();
    if (i >= LEDGER_CAPACITY)
      return LedgerReject::IndexOutOfRange;
    if (consumed.count(i))
      return LedgerReject::InputSlotConsumed;
    if (created.count(i))
      return LedgerReject::InputSlotMismatch;
    auto v = set_load(c);
    if (std::find(v.begin(), v.end(), i) == v.end())
      return LedgerReject::InputSlotMismatch;
    clear_at(i, c);
    ...
```

`clear_at` then calls `tree.tree_remove(idx_w8(i), d)`. That function removes the leaf at index `i` whatever commitment it holds. If no leaf with that key exists, it returns without doing anything:

```cpp
// node/consensus/state_engine.hpp:840-843
    NodeRec curn = g(cur);
    if (curn.key != prefix_of(k, 0))
      return;
    store.del(cur);
```

The membership oracle the value gate uses (`LedgerIsLive` → `CoinState::Contains` → `IncImpl::contains` → `st.lookup(c)` → `set_load(c)`) also reads only the map.

The sibling `create_at_placed` (line 301) does consult the tree (`tree.key_present(idx_w8(i))`), so P3 is decided by committed state. Only P2 relies on the off-root map.

The prior per-block run noted this dependency ("Under the map↔tree invariant this equals `S_run[i]=c`"). This run asks what checks that invariant in the default configuration before connect relies on it:
- The cheap startup check (`check_consistency`) does not compare the map with the leaves.
- `check_consistency_full` (`MapTreeMismatch`, `TreeLeafMismatch`, `LiveSlotMarkedEmpty`) runs only after a repaired recovery, under `-checkstatedb`, or (memoized) just before condemning a block. Both limits are filed already: `coin-state-deep-audit-opt-in-on-clean-start-self-mined-blocks-commit-torn-root.md` and `coin-state-deep-self-check-memoized-for-process-lifetime-before-condemn.md`.
- The root comparison after `ApplyPlaced` does not help in this case. The comparison target is the incoming header's `stateRoot`, and a block author who builds on the divergent view commits to the root that view produces.

So the off-root state P2 depends on is verified neither per block nor at a default start. A map/tree disagreement becomes acceptance of a block, not a detected fault.

## Attack Scenario and Steps

1. Precondition (environment): on node V, the `K` map lists `(c, i)` but the tree leaf at `i` is empty or holds `c' ≠ c`. Ways this can arise:
   - a write-reordering device loses power after a block that spent `c` at `i`, leaving a stale `K` entry that passes LevelDB's checksum (the same precondition as the deep-audit issue);
   - a future bug in a revert or roll-forward path that updates the tree and map asymmetrically.

   The startup cheap check passes, because the stored root equals the committed tip.
2. A miner with real proof of work who can spend `c` (for example, its former owner, so the spend signature verifies) builds block B with an input `(c, i)`. It sets B's `stateRoot` to the root of `S_prev` with the spend applied as V will apply it: leaf `i` removed if it holds `c'`, or unchanged if it is empty. Outputs are placed at empty slots as usual.
3. Honest nodes reject B (P2 fails against the tree). V runs the value gate (map says `c` is live), then `spend_at_placed` (map lists `i`), then `clear_at` (removes `c'`, or does nothing). `computed == expected_state_root`, so V commits B. If the leaf was empty, V has credited the outputs of a spend of a nonexistent coin.
4. V's coin state, tip and anything it serves now reflect a block no replay accepts. The coverage gate does not stop the connect: `AggproofVerdict` requires coverage only at height `N − AGG_LAG`. V leaves B only when a heavier honest branch triggers a reorg, or when its own branch stalls for lack of an aggregate covering B.

**Attack Requirements and Assumptions:**
- A pre-existing map/tree disagreement on the victim. No remote party can cause this on its own. This is the main reason for Info severity.
- For a targeted exploit, the attacker must know which `(c, i)` is stale and be able to sign for `c`. Without that knowledge the defect stays latent, and the first honest block touching the slot exposes it only through the condemnation path.
- Real PoW for B.

## Impact on Users

None today without a storage fault. With one, a node accepts and serves a block every honest node rejects, which the property forbids ("no ... environmental fault can make any of these diverge silently"). The defect also weakens defense in depth: P2, a consensus rule, rests on an unauthenticated secondary index. The sibling P3 check and the block circuit both use the authenticated tree.

## Technical Details / Code Analysis

- `node/consensus/indexed_engine_inc.hpp:209-224`: `set_at` / `clear_at` update the tree and the map together. `clear_at` erases `i` from `c`'s list only if it is present, and removes the tree leaf by index only.
- `:263-284` (`spend_at_placed`): quoted above. No tree read.
- `:286-308` (`create_at_placed`): `if (tree.key_present(idx_w8(i))) return LedgerReject::OutputSlotOccupied;`. P3 reads the tree.
- `node/consensus/state_engine.hpp:810-822` (`key_present`) and `:824-843` (`tree_remove`): leaf lookup by key. Removal ignores the leaf's value and no-ops on a key mismatch.
- `node/src/ledger/coin_state.cpp:157`: `contains(c)` is `st.lookup(c).has_value()`, which reads the map (`indexed_engine_inc.hpp:514-518`).
- `node/src/chainstate/block_commit.cpp:126-135`: the value gate's membership oracle is `LedgerIsLive` → `Contains`. `:242-254`: `ApplyPlaced`, then `RootEq(computed, expected_state_root32)`. This compares against the incoming header and cannot detect a divergence the header itself encodes.

## Reproduction

None. No compilers are available in this container. A unit test against `IncIndexedState` would confirm it:
1. Build a state with `c` at slot 5 and commit.
2. Inject a stale map entry with `backend.kv_put(mapkey(c2), <u64 5>)` for a second commitment `c2` (or delete the leaf only via `tree.tree_remove(idx_w8(5), d)`), then commit.
3. Call `apply_block_placed` with input `(c2, 5)`. Expected result on the current code: `LedgerReject::Ok`, and the root equals "slot 5 removed". With a leaf-value check: `InputSlotMismatch` or a fail-stop.

## Recommendations

In `spend_at_placed`, read the tree leaf at `idx_w8(i)` and require it to equal `c` before clearing. A disagreement between the map and the leaf should be a fail-stop (`SPECIE_ENSURE` / poison), not a consensus reject, because it proves local corruption. This is one O(depth) lookup per input and makes P2 depend only on committed state, matching `create_at_placed` and the circuit. Optionally make `tree_remove` report whether it removed a leaf, and `SPECIE_ENSURE` that it did in `clear_at`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]
