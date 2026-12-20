# Sub-property Audit Run: Per-block transition exactness — header MMR / cumulative work, parent-derived bindings, root comparison at connect, off-root state

**Batch**: `security-properties.md#per-block-transition-exactness` (four children; each argued on its own, the parent's verdict was not used)

**Items audited**:
- A (Header MMR and cumulative work): **argument closes for cumulative work. The "header MMR" no longer exists in this rules version** (see A.0). `nChainWork` is set only in `BlockManager::AddToBlockIndex` (`block_manager.cpp:33-57`) as `pprev->nChainWork + GetBitsProof(nBits)`. It is recomputed from ancestry on every insert, including the restart rebuild (`chain_persistence_graft.cpp:105,165`), and is never persisted or taken from a peer. It reaches the fold verifier as `A.nChainWork − genesis.nChainWork` (`node_context.cpp:4359-4399`), which equals spec `cumWork` (§ fork choice, genesis zero). The 2^256 wrap difference (C++/Rust wrap, circuit asserts no carry) is unreachable under real PoW. No issue filed.
- B (Header-derived bindings recomputed from the parent): **argument closes.** Height comes from `pprev->nHeight+1` (`AddToBlockIndex`; `SubmitBlock` 2840). The parent coin-state root is compared live (`OnConnect`, `coin_state_commit_sink_graft.cpp:282-303`). `ringRoot`, `executionRoot`, `payloadRoot` and `baseFee` are re-derived from `index.pprev` on both payload paths (`DeriveCheckedEffects` 3843-3879). Staged effects are discarded and re-derived (`GetPayload` 46-94). The bridge-op digest is re-derived from the payload-bound body. Registration words are bound by `chain_id = H(params)`. No issue filed.
- C (Root comparison at connect): **argument closes for every root the header carries** (state, bridge, ring, execution, payload, baseFee). Each is compared before the journal, marker, checkpoint and `CommitConnect` (`block_commit.cpp:68-289`), and a non-OK result unwinds the bridge (`BridgeUnwindGuard`) and the coin state (`RevertPlaced`). The "history root" clause has no header counterpart: the header has no history/MMR field (`block.hpp` static_assert "legacy 32-B mmrRoot removed"). See ambiguities. No issue filed.
- D (Off-root state exactness): **argument closes for IMT next indices, the nullifier key index, registration words and the coin allocator (h/free/holes/pending). It has a gap for one off-root structure the item's parenthetical omits: the coin-state commitment→index `K` map.** Consensus P2 at connect is decided by that map alone, and no default-configuration check ties it to the tree first. Filed `placed-spend-legality-decided-by-off-root-commitment-map-not-tree-leaf.md` (Info).

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Work defined only over spec-valid targets` (the existing unlabeled child; argued, not ticked). **Closes for every accepted header.**
  - C++ `CheckProofOfWork` (`pow.cpp:131-180`) rejects negative, zero and overflow targets and targets above `powLimit` before `AddToBlockIndex` computes work (`chainstate_manager.cpp:108-155`).
  - The exact-`nBits` ASERT match (`ContextualCheckBlockHeader`; `SubmitBlock` 2831) admits only `CompactEncode` outputs. That excludes the exponent-33/34 encodings C++ `SetCompact` accepts and Rust/circuit reject.
  - Rust `target_from_nbits` returns `Some(0)` for zero-mantissa encodings (spec `CompactDecode` does too; `def:nbits` separately requires `0<T`). This is unreachable because the node rejects first. The fold precheck then fails `meets_target`.
- Inside A: `Cumulative work handed to the aggregate verifier excludes genesis` — **closes** (`mined_work -= g->nChainWork`, both `DeriveAggVerifyInputs` and `VerifyAggregateForAncestor`). The byte order is checked by `CumWorkBE`.
- Inside A: `Per-index work is recomputed, never loaded` — **closes** (no `nChainWork` field in `EncodeDiskIndex` consumers; `RebuildBlockTreeFromSubstrate`/`ReloadFailedBlocks` go through `AddToBlockIndex`).
- Inside B: `Ancestor bodies used for the ring/matured set at connect are bound to the header` — **closes, by park rather than condemn.** `DeriveCheckedEffects` does not re-bind ancestor bodies to `payloadRoot` (unlike `VerifyBlockRootsForAdmission`). But a wrong ancestor body changes either `ringRoot` (slots h−N+1..h−1) or `executionRoot` (the matured commitments h−N are bound by `op_leaf = h2(op_word, commitment)`, `exec_root.hpp:61-66`). Either way the result is `PayloadOutcome::Mismatch` → `BODY_MISMATCH` → park. I checked whether matured commitments could escape both roots and reach the `stateRoot` comparison, which would condemn; they cannot. The receipt-path sibling is already filed (`receipt-time-root-check-condemns-on-unauthenticated-ancestor-bodies.md`).
- Inside D: `Commitment→index (K) map agrees with the tree before connect relies on it for P2` — **gap → issue filed.**
- Inside D: `IMT next index H is a function of the committed leaf set` — **closes** (D.2).
- Inside D: `Nullifier key index is advisory (never consulted by consensus) and rebuilt on every rollback/load` — **closes** (D.3).
- Inside D: `Registration words are authenticated through chain_id` — **closes** (D.4).

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE, `context/specie/TARGET.md`, and the property paragraph, scope and tree of `security-properties.md`. I read the prior runs `per-block-exactness-coinstate-maturity-bridge-history.md` and the plausible issues on coin-state deep audit, memoized self-check, unversioned aux and receipt-time condemnation, so as not to re-file them.
- Code-locations: `node/consensus/mmr.hpp`, `node/consensus/registry_tree.hpp`, `nullifier_tree.hpp`, `bridge_release.hpp`, `exec_root.hpp`, `indexed_engine_inc.hpp`, `state_engine.hpp` (`key_present`/`tree_remove`); `chainstate/{block_manager,chain,pow,chainstate_manager (AcceptBlockHeader, ConnectTip, PassesCoverageGate), block_commit, coin_state_commit_sink_graft, chain_persistence_graft, bridge_state, block_transition}.cpp`; `node/node_context.cpp` (`RequiredBaseFee`, `SubmitBlock`, `GetBlockBody`, `ComputeRingTransition`, `DeriveV9Transition`, `DeriveCheckedEffects`, `VerifyBlockRootsForAdmission`, `ReconstructConnectPayload`, `DeriveAggVerifyInputs`, `VerifyAggregateForAncestor`, `IndexConfirmedBlock`, `AggproofVerdict`, sink wiring 486-499); `consensus/fold/cum_work.hpp`; `ledger/coin_state.cpp` (`IncImpl`, `ApplyPlaced`, `Contains`); Rust `prover/validity/src/{mmr.rs,header.rs}`, `prover/fold/specie-fold/src/fold_core.rs` (precheck, `set_work_witness`), `abi.rs` (cum_work binding).
- Spec-statements: `#ds-nbits-decoded-target`, `#ds-compact-decode`, `#ds-compact-encode`, `#ds-pow-predicate`, `#ds-header-validity`, the fork-choice/cumWork statement (line 1023, "genesis cumulative work zero ... MUST NOT wrap"), aggregate verifier binding (1063), PI layout (1125), the explicit-placement / no-consensus-allocator / `i_next` statement (1231), `#code-cpp-cum-work-be-encoding`, `#code-cpp-consensus-mmr-work`, `#rust-work-from-target`, `#rust-compact-decode-superset`.
- Failure-modes: the per-block transition divergence section, "History frontier, archive and header MMR diverge", "Coin state tree and allocator divergence", "Bridge registry, nullifier set and reserves diverge", "Integer and boundary errors" (used as the checklist below).

## Argument summary

### A. Header MMR and cumulative work

**A.0 What exists.** The header has no accumulator field. `CBlockHeader` (`chainstate/block.hpp:33-107`) carries payload, state, ring, execution and bridge roots plus `baseFee`, and `static_assert(HEADER_SIZE == 292, "... legacy 32-B mmrRoot removed")`. `node/consensus/mmr.hpp` still describes itself as "work arithmetic for the header Merkle mountain range", but nothing in `node/src` calls its `work_from_target`/`add_work`. The only nearby helper, `TargetBeFromBits` (`node_context.cpp:142`), is unused. The header-ancestry accumulator in the node today is (i) per-index `nChainWork` and (ii) the history MMR over block ids (argued in the prior run, item D). The claim is therefore argued for (i).

**Claim (strongest reading).** Against a miner or peer supplying headers, and across restart: for every `CBlockIndex` X, `X.nChainWork = Σ_{Y ∈ ancestry(X) incl. genesis} work(nBits_Y)`, with `work(T) = ⌊2^256/(T+1)⌋`. No other source sets it. Every consumer that needs spec `cumWork` (genesis excluded) gets exactly that value.

1. *Sole writer.* `grep nChainWork\s*=` finds exactly `block_manager.cpp:49` (`pprev->nChainWork + GetBlockProof(*pindex)`) and `:52` (genesis: `GetBlockProof(genesis)`). `GetBlockProof(idx) = GetBitsProof(idx.nBits)` (`chain.h:253`), and `GetBitsProof` = `(~T/(T+1))+1`, or 0 for an invalid encoding (`chain.cpp:112-121`).
2. *Insertion only after validation.* `AcceptBlockHeader` (`chainstate_manager.cpp:108-155`) runs `CheckProofOfWork` (invalid/zero/overflow/`>powLimit` rejected, `pow.cpp:131-180`), then requires a known non-failed parent, then `ContextualCheckBlockHeader` (exact ASERT `nBits`, MTP, future time), then `CheckBlockHeader`, and only then `AddToBlockIndex`. The skip flags (`TestSetSkipPoWChecks`/`TestSetSkipContextualChecks`, `chainstate_manager.cpp:1226-1243`) throw outside regtest. P2P headers go through `ProcessNewBlockHeaders` → `AcceptBlockHeader` (`validation_shim.cpp:127,224`).
3. *Restart.* Index entries carry no work. `RebuildBlockTreeFromSubstrate` re-adds every entry, parent before child, via `AddToBlockIndex`, after checking that each entry hashes to its key. `ReloadFailedBlocks` does the same. So work is re-derived from the header bytes, which were validated before they were first indexed.
4. *Fold hand-off.* `DeriveAggVerifyInputs` / `VerifyAggregateForAncestor` (`node_context.cpp:4359-4399`) pass `A.nChainWork − genesis.nChainWork` through `CumWorkBE`. That is `Σ_{h=1..n} work(T_h)`, which is spec `cumWork` ("genesis cumulative work zero"), and the same quantity the circuit accumulates (`cum_latest = inner + work24.PI_WORK`). Rust `work_from_target` and C++ `GetBitsProof` use the same formula on the same decoded target for every accepted header (A.sub).
5. *Wrap.* `arith_uint256 +` and Rust/C++ `add_work` wrap at 2^256, the circuit asserts zero carry, and the spec says "MUST NOT wrap". The divergence needs cumulative real work ≥ 2^256. Per-block credited work is fixed by the ASERT-prescribed target, and finding `hash ≤ T` takes expected `2^256/(T+1)` hashes. So reaching the wrap takes ~2^256 hashes, which is infeasible. Recorded, not filed.
6. *Selection consumers* (`m_best_header`, `FindMostWorkChain` comparator `chain.h:240`, floor-refusal `chainstate_manager.cpp:453-488`) read `nChainWork` only. The genesis offset is common to all chains, so comparisons equal comparisons of spec `cumWork`.

The argument closes. The only "cache" is the in-RAM field itself, and it is written once per index object, at construction.

### B. Header-derived bindings recomputed from the parent

**Claim.** At connect of X, every value the transition takes from "the parent" (height, parent state root, ring contents, matured set, base fee, bridge-op digest) is computed from `X.pprev` and its stored, payload-bound data. None comes from staged payload effects, a peer-supplied effects vector, or a memoized result.

1. *Parent identity.* `ConnectTip` asserts `pindexNew->pprev == GetTip()` (assertions stay on in Release). `X.nHeight` is set once in `AddToBlockIndex` from `pprev`.
2. *Parent coin-state root.* `OnConnect` compares `m_state.Root()` to `index.pprev->stateRoot`. On mismatch it returns ENGINE_POISONED (FATAL), never REJECT.
3. *Payload.* `GetPayload` (`coin_state_commit_sink_graft.cpp:46-94`) moves the staged entry out, then calls `m_verify_pending` = `VerifyPendingPayload` → `DeriveCheckedEffects`. Staged effects are discarded and the derived ones used. If verification fails it falls back to `ReconstructConnectPayload` (durable body → `DeriveCheckedEffects`). The verifiers are wired unconditionally at startup (`node_context.cpp:486-499`). Without a verifier it fails closed.
4. *`DeriveCheckedEffects`* (`node_context.cpp:3843-3879`):
   - `payloadRoot(body) == X.payloadRoot`.
   - `DeriveV9Transition(X.pprev, X.nHeight, …)`. Its ring/matured part comes from `ComputeRingTransition`, which walks `pprev` for N ancestors and reads bodies via `GetBlockBody`.
   - `ringRoot`/`executionRoot` are compared to the header.
   - `RequiredBaseFee(X.pprev)` re-reads the parent body and binds it to `parent->payloadRoot` (`node_context.cpp:152-195`).
5. *Ancestor bodies.* `GetBlockBody` consults the hash-keyed `m_blockindex` cache first. That cache is filled only by `IndexConfirmedBlock` with the body that just connected (or with a `GetBlockBody` read), keyed by its own hash, and evicted on disconnect. It then reads the durable body, then the staged body. At connect every ancestor is connected, so the durable body exists. None of these reads is re-bound to `payloadRoot` here. A wrong body is still caught by `ringRoot` (window slots) or `executionRoot` (matured commitments are inside `op_leaf`), giving Mismatch → park (sub-leaf above).
6. *Bridge.* The op digest is `BridgeOpDigestFromBody(body, height)`, using the same `AppendBodyOps` builder as the effects (`block_transition.cpp:41-106,271-281`) over the payload-bound body. `fee_burned` uses `index.baseFee`, which is already checked. Registration words used by release verification are keyed by `chain_id`. `Decode` requires `RegParamsChainId(p) == key`, and `chain_id` is committed in the registry leaf, so the words are bound to the committed root (D.4).
7. *Receipt path.* `SubmitBlock` derives `height = parent->nHeight+1` under `cs_main`, checks `nBits == GetNextWorkRequired(parent)`, MTP and `payloadRoot`, and re-derives ring/exec/baseFee from `parent`. Its staged effects are only a hint (B.3).

The argument closes. No issue filed.

### C. Root comparison at connect

**Claim.** For every header commitment, the node compares its own computed value before any durable write that makes X's effects authoritative (journal, pending marker, coin checkpoint, `CommitConnect`, `bridge.dat`). Every failure leaves RAM state at the parent.

Order inside one connect (`OnConnect` → `BlockCommit::Connect`):
1. Payload/ring/exec/baseFee (B.4). Mismatch → BODY_MISMATCH, before any mutation.
2. Parent root check (B.2).
3. Parse, signatures, prescreen, value gate (read-only).
4. `bridge_mark = Checkpoint()`, then `ApplyBlock`, then `BridgeRoot(bd) == expected_bridge_root48`. Any failure returns, and `BridgeUnwindGuard` runs `RevertTo(mark)`, which also rebuilds the nullifier key index.
5. Effects framing checks.
6. `WriteBody` (only if not pre-written) and `make_index_entry` (RAM only).
7. `ApplyPlaced` → `RootEq(computed, X.stateRoot)`. On mismatch, `RevertPlaced` (failure → STATE_MISMATCH_POISONED).
8. Only then `WriteJournal`, `WritePendingConnect`, `Checkpoint`, `CommitConnect`, and `bridge_guard.committed = true`.
9. Bridge `Persist` after COMMITTED, best-effort. It is stale-behind only, and startup re-checks it against the tip `bridgeRoot`.

Every commitment the header carries is therefore compared before step 8. The history root is not header-committed in this rules version. Its authoritative cross-check is the aggregate PI frontier at receipt verification (`abi.rs:verify_history_receipt_against_pis`), and its per-block exactness was argued in the prior run (item D). The argument closes for the header roots.

### D. Off-root state exactness

**Claim.** Each piece of state no header root commits to is (a) a deterministic function of the replay, and (b) either bound to a committed value by construction, or verified before consensus relies on it. If neither holds, it must not influence consensus.

- **D.1 Coin allocator (h, free, holes, pending).** The spec says `S` "carries no consensus allocator state; consensus accepts any placement satisfying P1–P9" (spec-statements line 1231). Per-block determinism and order independence were argued in the prior run (A.4).
  - Within a block, `pending` is checked empty at entry (`SPECIE_ENSURE`) and promoted at `finish_block`.
  - The allocator is persisted in the same synced batch as the tree.
  - On reopen, the cheap check runs.
  - At connect, `place_at` `SPECIE_ENSURE`s agreement (fail-stop).
  - At disconnect, `validate_placed_undo` re-derives and compares the allocator journal.
  - Divergence can therefore only (i) abort, or (ii) change local mining placement, which is still consensus-validated. The weak default-start verification is already filed (`coin-state-deep-audit-opt-in…`, `coin-state-store-unversioned-aux-blob…`). Closes.
- **D.2 IMT next indices (`RegistryTree::H`, `NullifierTree::H`).**
  - In RAM: `register_chain`/`insert` use `j = H++` and write `leaves[j]`, and `revert_last` erases `new_index` and sets `H = new_index`, so the leaves stay dense on `[0, H)`.
  - On load (`BridgeState::Decode`, `bridge_state.cpp:440-535`): requires `n == H`, every `idx < H`, every `next_index < H`, no duplicates, and `leaves.size() == H`. Density is enforced.
  - Under density, `H` = number of occupied leaves. The root commits to every occupied position, and `next_index` is inside `leaf_hash`. So `H` is fixed by the committed root, which `LoadBound`, the snapshot `RestoreTo` + `m_verify_bridge_root`, and per-block `BridgeRoot` all check. Closes.
- **D.3 Nullifier key index (`m_nullifier_keys`).** Consensus never reads it: `apply_releases` uses `NullifierTree::insert` → `contains_key` over the leaves (`bridge_release.hpp:68-72`). It is rebuilt from leaves on `Decode` and on any `RevertTo` that touched the nullifier tree, and incrementally extended only after a fully successful `apply_releases`. It is cleared on `Reset`. Its readers (mempool, release admission, the RPC `nullifiers_spent`, projection scratch copies) therefore see exactly the leaf set. Closes.
- **D.4 Registration words (`m_reg_words`).** Written only as `m_reg_words[RegParamsChainId(p)] = p` (`ApplyBlock`). `RevertTo` erases words of chains no longer registered. `Decode` requires `RegParamsChainId(p) == key` and that the chain is registered. `chain_id` hashes all six parameter fields (`transaction.cpp:147-160`), so a word set that disagrees with the committed registry is rejected on load. A missing word yields `LocalStateMissing` → `RELEASE_VERIFY_UNAVAILABLE` → ENGINE_POISONED (fail closed, not condemn). Closes.
- **D.5 Commitment→index `K` map: gap.**
  - `spend_at_placed` decides P2 by `set_load(c)` containing `i`, and never reads the tree leaf. `clear_at` removes the leaf by index regardless of value, and `tree_remove` no-ops on a key mismatch.
  - The value gate's membership oracle is also the map.
  - The sibling `create_at_placed` reads the tree (`key_present`).
  - No default-config check compares map and tree before connect: the deep check runs only when unclean, under opt-in, or memoized before condemn.
  - The `stateRoot` comparison cannot catch the case, because the incoming header commits to the divergent post-state.

  So a stale `(c,i)` entry makes the node accept a P2-violating block that honest nodes reject. Filed at Info (it needs a local storage fault or a future revert bug).

### Failure-mode cross-check (loaded sections)

- Per-block divergence: parent-relative value read from wrong state. Covered by B.1-B.6.
- Effects taken from a staged or peer-supplied source. Re-derived (B.3).
- Root check after durable write. Not the case (C, steps 1-8).
- Partial mutation on reject. Bridge guard, `RevertPlaced`, `apply_block_placed` local rollback.
- Header MMR / work: wrap, cross-language decode, genesis offset. A.4, A.5 and the A sub-leaf.
- Off-root counters drifting from the root. D.2.
- Auxiliary map drifting from the tree. D.5 is the one gap.

## Issues filed
- `/workspace/audits/state-consistency/issues/plausible/placed-spend-legality-decided-by-off-root-commitment-map-not-tree-leaf.md` (Info)

## Unanchored findings
- None.

## Out-of-scope observations (not filed)
- `BlockCommit::Connect` calls `make_index_entry(body_pos)` (`block_commit.cpp:238`) before the state-root comparison. It mutates the RAM `CBlockIndex` (`nFile`, `nDataPos`, `BLOCK_HAVE_DATA`) for a block that may then be rejected. The position points at a durably written body, so this is probably harmless. It belongs to the validity-flag / per-store write-protocol subtree, not this batch.
- `getblockheader`'s `chainwork` (`node_context.cpp:1879`) reports `nChainWork` including genesis work (the Bitcoin convention), while spec `cumWork(genesis)=0` and the aggregate PI use the genesis-excluded value. This is a deterministic constant offset, not a replay divergence. A light client comparing the RPC field with an aggregate's PI would see a mismatch.
- The `mmr.hpp` header comment and the "header MMR" wording in the property tree describe a structure that rules version removed. This is documentation drift.
- The fork-choice wrap (A.5) is unreachable and recorded only.

## Items to add to enumeration lists (not applied this run)
- **To `security-properties.md`**: under Off-root state exactness, `Commitment→index map agrees with the tree before connect relies on it — P2 spend legality and the value-gate membership oracle read the K map, so map/tree agreement must be checked per spend or at every start, not only by root equality`.
- **To `security-properties.md`**: reword "Header MMR and cumulative work" to "Per-index cumulative work (no header MMR in this rules version)", and drop "history root" from "Root comparison at connect", or redirect it to "history root bound via aggregate PI frontier".
- **To `failure-modes.md`**: `Consensus check reads a secondary (off-root) index instead of the committed structure, and the mutation it guards removes by position without checking the value — a stale index entry turns into acceptance, and the root check cannot catch it because the header commits to the divergent result`.
- **To `failure-modes.md`**: `Work/height exposed to clients under a convention (genesis-inclusive) different from the spec/aggregate convention (genesis-exclusive)`.
- **To `code-locations.md`**: `node/consensus/state_engine.hpp` `PersistTree::key_present()` lines 810-822 / `tree_remove()` lines 824-843 — leaf lookup by key, and removal that ignores the leaf value and silently no-ops on a key mismatch (load-bearing for `spend_at_placed`); `node/src/chainstate/block_manager.cpp` `AddToBlockIndex()` lines 33-57 — the sole writer of `nChainWork`/`nHeight`; `node/src/node/node_context.cpp` `GetBlockBody()` lines 3153-3190 — the `m_blockindex` cache, durable and pending fallback order used by ring derivation.
- **To `spec-statements.md`**: the fork-choice cumWork statement (line 1023) is already present. Add the `CBlockHeader` static_assert note "legacy 32-B mmrRoot removed" (`chainstate/block.hpp:66`) as a code-level contract that the header carries no accumulator.

## Missing from targets
- None.

## Ambiguities / uncertainties
- Item A names "the header accumulator (header MMR)" and item C names "history root compared to the header". In this rules version the header has no such field. I argued A for per-index cumulative work and C for the header's actual commitments. The user may want those tree wordings corrected.
- The known pending fold VK/profile mismatch (23/59/62) is recorded once as known and was not pursued.
- No code was run (no toolchain). The D.5 unit test sketched in the issue would confirm it on the real `IncIndexedState`. A fault-injection variant would delete one tree leaf without touching `K`, then submit a block spending it.
