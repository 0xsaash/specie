# getmembershipproof labels a frontier proof with a block hash read later from the active chain, so a reorg pairs one branch's proof with another branch's block

**Severity**: Low
**Impact**: During or around a reorg deeper than AGG_LAG, a light client gets a membership answer computed against one branch's state but labelled with the block hash of a different branch. An absence answer is then wrong for the block it names, and a presence proof fails to verify against the aggregate the client is told to use.
**Validation Status**: Plausible
**Location**: `node/src/rpc/node_rpc.cpp` `getmembershipproof()` lines 3478-3487; `node/src/node/frontier_follower.cpp` `FrontierFollower::ServeMembership()` lines 191-209; `node/src/node/node_context.cpp` `NodeContext::BlockHashAtHeightHex()` lines 5187-5195; reached through `/light/membership` (`node/src/rpc/light_serve.cpp` lines 183-186)
**Found by agent:** sub-property-auditor, batch = security-properties.md#commit-path-serialization-and-consistent-snapshots (with #light-client-served-state-matches-the-active-chain)
**Violates security property:** `security-properties.md#commit-path-serialization-and-consistent-snapshots/single-acquisition-consistent-reads` (also `#light-client-served-state-matches-the-active-chain/membership-and-confirmation-data`)
**In scope of audit?** Yes

## Description

`getmembershipproof` builds one answer (proof, height, block hash) from two separate lock acquisitions:

1. `FrontierFollower::ServeMembership` runs under the follower's own mutex `m_mtx`. It does not take `cs_main`. It returns the proof and the follower's height `h`.
2. `NodeContext::BlockHashAtHeightHex(h)` then takes `cs_main` and returns whichever block is on the active chain at height `h` at that later moment.

The follower knows exactly which block its state belongs to (`FrontierState::m_cur_hash`), but `ServeMembership` does not return it. The RPC fills that gap by looking up the active chain by height. If the active block at `h` changes between the two calls, the response pairs a proof computed on block X's state with the hash of block Y. The RPC help text calls this field "the active-chain block hash at `height`" and tells clients to "verify the aggregate for this block before trusting the proof".

This is the multi-part-answer pattern the sub-property forbids ("proof with block hash"). By contrast, the sibling path `gethistoryproof` keys every step to one tip hash (`ServeProofAtTip`, `AncestorHashHex(tip_hex, …)`, `VerifyHistoryReceiptForTip(tip_hex, …)`), so a reorg cannot mix branches there.

## Attack Scenario and Steps

1. A node runs with `-servemembership`. Its tip is at height `T`. The follower sits at `h = T - AGG_LAG = T - 6` on block `X_h`.
2. A miner with real PoW publishes a heavier branch that forks below `h` (a reorg of depth at least 7) and contains a different block `Y_h` at height `h`.
3. The P2P thread runs `SubmitBlock` → `ActivateBestChain` under `cs_main`. This disconnects and reconnects many blocks, so `cs_main` is held for the whole reorg. `DriveFrontier` (which moves the follower to `Y_h`) runs only at the end, inside `UpdateForReorg`.
4. While that reorg is running, a light client calls `GET /light/membership?commitment=C`. On the RPC thread:
   - `ServeMembership` needs only `m_mtx`, which nobody holds, so it succeeds at once. It returns `height = h` and a proof against `R(X_h)`: present with a path, or `present=false`.
   - `BlockHashAtHeightHex(h)` blocks on `cs_main` until the reorg (including the follower's revert and re-apply) has finished. It then returns `Y_h`.
5. The response is `{present, height: h, blockhash: Y_h, …}` with a path from `R(X_h)`.

The window is not a narrow interleaving. Any membership request that arrives while a deep reorg holds `cs_main` produces the mismatched pair.

**Attack Requirements and Assumptions:**
- A miner with real PoW able to cause a reorg deeper than AGG_LAG (6 blocks). This adversary is in the threat model. No special access is needed beyond that, and a light client simply has to query during the reorg.
- If the new active chain is shorter than `h`, `BlockHashAtHeightHex` returns nothing and the response carries a proof with no block hash at all.

## Impact on Users

- `present=true`: the client folds the path to the aggregate-attested state root of `Y_h`. The fold fails, so the node appears to serve a bad proof. This is a liveness and reputation problem; soundness holds because the client authenticates the proof.
- `present=false`: the RPC documents absence as "the node's word, not a proof". The node tells the client that `C` is not live at `Y_h` when the answer was computed at `X_h`. For example, `C` may have been created on the new branch at or below `h`. A wallet or bridge watcher relying on the node's word gets a wrong answer about a block on the active chain.

No consensus state is affected. The divergence is in data served to light clients.

## Technical Details / Code Analysis

`node/src/rpc/node_rpc.cpp` lines 3478-3487 (the RPC body):
```cpp
        auto& node = EnsureNodeContext(req.context);
        auto* f = node.Frontier();
        ...
        specie::ledger::MembershipProof p;
        int64_t height = 0;
        const auto outcome = f->ServeMembership(c.data(), p, height);          // follower mutex only
        const auto bh = node.BlockHashAtHeightHex(static_cast<int>(height));   // separate cs_main acquisition, by height
        return BuildMembershipResponse(outcome, p, height, bh.value_or(std::string{}));
```

`node/src/node/frontier_follower.cpp` lines 191-209: `ServeMembership` locks only `m_mtx` and returns `m_state->Height()` and the proof. It does not return `m_state`'s current hash.

`node/src/node/node_context.cpp` lines 5187-5195:
```cpp
std::optional<std::string> NodeContext::BlockHashAtHeightHex(int height) const {
  ...
  LOCK(::cs_main);
  const ::CBlockIndex* bi = m_chainstate->GetBlockAtHeight(height);   // active chain *now*
```

`node/src/node/node_context.cpp` lines 4780-4788 and 5147-5148: the follower is driven (`DriveFrontier`) only from `UpdateForReorg`, after `ActivateBestChain` returns, inside the same `cs_main` section. Throughout the reorg the follower still holds `X_h` and serves it without `cs_main`.

`node/src/node/frontier_state.hpp`: `m_cur_hash` is maintained exactly (set in `ApplyOne`, walked back in `RevertOne`). The correct label is therefore available, just not exported.

## Reproduction

None yet (no compiler in this container). Confirming test (node unit test, real code path):
1. Build a `NodeContext` on regtest with membership serving enabled, mine about 20 blocks, and let the follower settle at `tip-6`.
2. Call `Frontier()->ServeMembership(c, p, h)` for a commitment created at height ≤ `h`.
3. Run `InvalidateBlock(hash at height h-2)`, then mine an alternative branch past the old tip so the active block at `h` changes. `UpdateForReorg` drives the follower.
4. Call `BlockHashAtHeightHex(h)`. Assert it differs from the block whose state produced `p` (save `ActiveBlockId(h)` before step 3). The test fails today, showing that the RPC's two-step assembly labels the proof with the wrong block.
Functional variant: a test that holds `cs_main` across a deep reorg through `invalidateblock` + `generatetoaddress` while issuing `getmembershipproof` from a second RPC client.

## Recommendations

Return the follower's own `m_cur_hash` from `ServeMembership`, read under the same `m_mtx` acquisition as the height and proof, and serve that hash. Optionally, also report whether that hash is still on the active chain, taking `cs_main` first and then `m_mtx`, which is the documented lock order. Alternatively, take `cs_main` around both calls in the RPC.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
