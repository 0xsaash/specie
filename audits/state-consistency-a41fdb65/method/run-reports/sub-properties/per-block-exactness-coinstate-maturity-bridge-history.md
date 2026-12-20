# Sub-property Audit Run: Per-block transition exactness — coin state, maturity ring, bridge, history

**Batch**: `security-properties.md#per-block-transition-exactness` (its four direct children; the parent's verdict was not relied on)

## Items audited

Coordinator readback:
- A (Coin state tree and auxiliary maps — connect places, creates and spends in the canonical order the spec fixes, so the tree root, allocator high-water, free-index/hole set and leaf maps equal a replay): **argument closes.** The node's single op list (`BuildBlockOps` → `BuildPlacedBlock`) and the durable applicator (`IncIndexedState::apply_block_placed`) follow P5 order: matured inserts, then each transaction's deletes followed by its inserts, then releases. P2/P3 are enforced against the parent and running state. The root is compared to `stateRoot` before any durable write. The off-root allocator and the K map are deterministic functions of (parent allocator, placed block). They are also order-independent within a block, so the different orders used by the reference engines (C++ `ledger.hpp::apply_block`, Rust policy `apply_block`) cannot cause divergence.
- B (Coinbase maturity ring — the ring advances, matures and retires entries per block exactly as a replay would, and the matured section of a body is bound to the parent ring): **argument closes.** The ring has no store. `ComputeRingTransition` re-derives it from the block's own `pprev` ancestry. It pops the body at h−N, keeps h−N+1..h−1 and pushes h. Its result is compared to `ringRoot` and folded into `executionRoot` on every path that feeds connect (`DeriveCheckedEffects`). By induction on the per-block `ringRoot` check, the popped list equals the parent ring's slot `h mod N`. The genesis and early-height conventions match spec `def:ring` and the Lean `RingModel`.
- C (Bridge registry, nullifier set and reserves — bridge ops in a block apply sequentially against the running state (same-block registrations visible to later ops), and the resulting registry, nullifier IMTs, reserve balances and registration words match a replay): **argument closes.** `BridgeState::ApplyBlock` applies registrations and locks in transaction order against the running registry. It then applies releases in release-section order against the running registry and nullifier trees. The value gate (`validate_block`) sees same-block registrations through `block_registered`, keyed by the same derived chain id. This closes the item the prior lifecycle run left open. The post-block `bridgeRoot` is compared to the header before the coin state is touched. `i_next`/`H` advances once per splice, in op order.
- D (History frontier and MMR append — each connected block appends exactly one leaf at the correct count and the frontier/archive root equals the replay root for that height): **argument closes.** The archive is driven from a captured `CBlockIndex` ancestry of the active tip: leaf h = `hist_leaf(id_h)` for h in [0, tip height], so count = tip height + 1. `HistoryArchive::Append`/`FrontierAt`/`HistFrontier::root` implement spec `def:histappend` (node orientation, count-seeded bagging, capacity at `HIST_MAX_HEIGHT`). A partial or failed drive drops readiness and forces `Recover` (a rebuild from headers), so served roots are always replay roots for the archive's own tip.

## Items deferred
- None.

## Items skipped
- None.

## Sub-leaves identified
- Inside A: `Placement legality is decided by the tree, not the allocator; allocator disagreement is fail-stop` — **argument closes.** `create_at_placed` admits a slot when the tree key is absent and the slot was not consumed in this block. `place_at` then `SPECIE_ENSURE`s that the allocator agrees (free, hole or ≥h). A divergent allocator therefore aborts the node; it cannot silently accept or reject a block differently from a replay.
- Inside A: `Within-block op order does not affect post-block allocator/map state` — **argument closes** (proof below, A.4). This is why the reference engines that apply "spends first" (C++ commitment-keyed `apply_block`, Rust policy `apply_block`) cannot diverge from P5 order in final state.
- Inside B: `Ring derived for connect and ring derived for the fold witness use the same ancestry and conventions` — **argument closes.** `GetConfirmedRingWitnessByHash` walks the same `pprev` chain, uses the same body source and genesis convention, and produces the parent ring plus the h−N preimages.
- Inside C: `Aggregate per-chain release-cover check is equivalent to the spec's per-step check` — **argument closes.** Releases only debit, and every lock and registration precedes them, so "balance ≥ Σ releases of chain c" is equivalent to "every intermediate step has balance_cur ≥ a". Only the reject code can differ (ReserveUnderflow vs ReplayedNullifier), and both map to `BRIDGE_MISMATCH`.
- Inside D: `Last-leaf extension check suffices only because the archive is always a chain prefix` — **argument closes,** under the invariant described in D.3.

## Context loaded
- Docs: `docs/AUDIT-PROCESS.md`, `AUDIT-GUIDE.md`, `AVOIDING-FALSE-POSITIVES.md`, `SECURITY-ISSUE-TEMPLATE.md`, `context/specie/TARGET.md`. `security-properties.md`: the property paragraph, scope and the full tree.
- Code-locations: the `node/consensus/` entries for indexed_ledger, indexed_engine_inc, ring, registry_tree, nullifier_tree, bridge_release, history_w24 and ledger.hpp; the `node/src/ledger/` coin_state entries; the chainstate block_commit, block_transition, coinbase_ring, bridge_state and commit sink graft entries; the storage history_store entries; the node history accumulator, archive, service and worker entries.
- Spec-statements: `#ds-block-transition`, `#ds-transition-roots-equal-header`, `#ds-placement-p2-p3`, `#ds-placement-p5-order`, `#ds-ops-parent-root-checks`, `#ds-state-tree-definition`, `#ds-coinbase-ring`, `#ds-ring-genesis`, `#ds-header-roots`, `#ds-bridgeroot-commitment`, `#ds-bridge-imt-definition`, `#ds-nullifier-set`, `#ds-registry-reserve-updates`, `#ds-registration-insert-initial`, `#ds-release-no-replay`, `#ds-release-reserve-decrement`, `#ds-bridge-position`, `#ds-hist-frontier-append`, `#ds-hist-append-rule`, `#ds-hist-leaf-node-bag`, `#ds-payload-commitment-items`, and the code contracts `#code-history-*`, `#code-bridge-*`, `#rust-ring-w24-oracle`, `#rust-history-w24-normative-reference`.
- Failure-modes: "Per-block transition divergence" (all children), "Coin state tree and allocator divergence", "Coinbase maturity ring divergence", "Bridge registry, nullifier set and reserves diverge", "History frontier, archive and header MMR diverge", "Integer and boundary errors".
- Parallel implementations read: Rust `prover/validity/src/indexed_tree_w24.rs` (Allocator, `apply_block`, `apply_block_placed`, `revert_block_placed`); Lean `formal/Specie/Machines/CoinbaseLink.lean` (`RingModel`), `instances/RefChainRegtestBlock9.lean` (depth-3 ring).

## Argument summary

### A. Coin state tree and auxiliary maps

**Claim (strongest reading).** For every block B at height h with parent P, against a miner or peer supplying B: after connect, (i) the state tree equals spec S′, obtained from S_prev by P5-ordered placement; (ii) the allocator (h, free, holes, pending = ∅) and the K map equal what a fresh forward replay of the active chain through B yields; (iii) any B that violates P1–P9 is rejected without mutation.

**A.1 The op list is canonical and derived, not supplied.**
- `GetPayload` (`coin_state_commit_sink_graft.cpp:46-94`) uses a pending payload only if `m_verify_pending` (that is, `DeriveCheckedEffects`) re-derives the effects; otherwise it reconstructs from the durable body.
- `DeriveCheckedEffects` (`node_context.cpp:3843`) checks `payloadRoot` over the decoded body, then runs `DeriveV9Transition(index.pprev, index.nHeight, …)`, which calls `BuildBlockOps`.
- `BuildBlockOps` (`block_transition.cpp:89-101`) emits matured inserts at `bb.matured_slots[j]` with tx_index 0. `AppendBodyOps` (`:41-86`) then emits, per tx in body order, input deletes, output inserts and the tx's own lock/register op. Releases follow only when `height > AGG_LAG`, each with tx_index = n_tx.
- This is spec P5 (`#ds-placement-p5-order`) verbatim.

**A.2 Connect applies that order.**
- `BlockCommit::Connect` (`block_commit.cpp:199-232`) takes the matured commitments from the first `n_matured` entries of the re-derived effects and checks `bb.matured_slots.size() == n_matured`. It rebuilds the same op list with `BuildBlockOps` and regroups it with `BuildPlacedBlock` (`block_transition.cpp:154-183`): matured, per-tx (inputs, outputs), and releases as a trailing synthetic tx. Lock and register ops touch no state.
- `IncIndexedState::apply_block_placed` (`indexed_engine_inc.hpp:311`) iterates exactly that structure, then `finish_block`. The Rust oracle `apply_block_placed` (`indexed_tree_w24.rs:660`) uses the identical order.

**A.3 P2/P3 enforced against the right state.**
- `spend_at_placed` (`:263`) rejects i ≥ CAPACITY, i ∈ consumed (`InputSlotConsumed`) and i ∈ created. It requires the K map to list i under c. Under the map↔tree invariant this equals `S_run[i]=c`, and since i ∉ consumed ∪ created, `S_run[i]=S_prev[i]`. That is spec P2.
- `create_at_placed` (`:286`) rejects an empty commitment, i ∈ consumed and a present tree key. Present-key rejection covers created-in-block slots. Since only spends clear slots and consumed slots are excluded, this equals `S_prev[i]=EMPTY ∧ S_run[i]=EMPTY` (spec P3).
- A reject rolls the partial block back via `revert_placed_unchecked`.

**A.4 Off-root state is a deterministic, order-independent function of (parent, B).**
- Spends only `defer_free` (pending), so no slot freed in B is allocatable or placeable in B. `place_at` additionally `SPECIE_ENSURE`s non-pending.
- Creates call `place_at(i)`:
  - i ≥ h: add the hole [h, i) if i > h, then set h = i+1.
  - i in free: erase it.
  - otherwise: split the containing hole.
- Final state:
  - h = max(h_prev, max created + 1);
  - free = free_prev − created + consumed (promoted by `commit_frees` at `finish_block`);
  - holes = maximal runs of (holes_prev ∪ [h_prev, h′)) − created. Runs are maximal because a new hole always starts at h_prev, while every earlier hole ends at most at h_prev − 1, the slot that set h_prev.
- None of these depends on the order of creates or spends within B. K-map lists are kept sorted (`lower_bound` insert).
- Hence the "spends first" orders in `ledger.hpp::apply_block` (commitment-keyed; no production caller) and in Rust policy `apply_block` (oracle / conformance generator) cannot produce a different post-block state from P5 order. They can differ only in which reject code a bad block gets.

**A.5 Root anchored to the header.**
- `Connect` compares `computed` to `expected_state_root32` = `index.stateRoot` (`block_commit.cpp:248`) before journal, marker, checkpoint and `CommitConnect`.
- The sink also checks that the live root equals `pprev->stateRoot` before applying (`coin_state_commit_sink_graft.cpp`, OnConnect precondition). The transition therefore starts from the parent's committed root.

**A.6 Off-root state ties to a replay.** By induction:
- Genesis is empty (h = 0).
- Each connect is the deterministic step in A.4.
- Restart reloads H, F and O from the same atomic batch as the tree (`commit`/`reopen`, `:431-454`). Pending is always empty at a checkpoint because `finish_block` runs inside apply.
- Disconnect and recovery use the exact allocator journal (`validate_placed_undo` regenerates it). Those paths are a different subtree and were only checked here for consistency with A.4.

**Failure-mode cross-check:**
- *Canonical order not followed*: no; all three node consumers (effects, executionRoot, placed block) share one op list.
- *Validation vs application on different states*: the value gate seeds a commitment tree from the parent coin state (`ValidateAssembled`), and placement uses parent plus running state. Both refuse chained spends (`ChainedSpendNotAllowed` / `InputSlotMismatch`).
- *Silent no-op mutation*: creates check key presence, and spends check the map.
- *Canonicity*: body decode rejects non-canonical owner/salt (`transaction.cpp:300,316`), and `create_at_placed` `SPECIE_ENSURE`s it.
- *Deferred frees at the wrong boundary*: see the sub-leaf below.

Grandchild "Deferred slot reuse at the block boundary" (not labelled) also closes. Promotion happens in `finish_block` within `apply_block_placed`, before the root check. On reject, `fail` undoes the PendIns primitives. On root mismatch, `RevertPlaced` undoes the FreeIns and PendErase emitted by `commit_frees`.

**Confirming test.** A differential that applies the same random placed blocks with permuted within-block order (matured, spends, creates, while P2/P3 still hold) to `IncIndexedState`, and compares `TestAllocatorSnapshot` and the K-map bytes, should show identical results. Injecting a tree/allocator mismatch (a slot below h, empty in the tree, in neither free nor holes) should hit the `place_at` `SPECIE_ENSURE` abort rather than a divergent accept.

### B. Coinbase maturity ring

**Claim.** For each block h:
- the node's post-block ring equals spec Q′ = push(pop(Q_prev, h mod N), cb(h));
- the matured coins inserted into S are exactly pop(Q_prev, h mod N), in lane order;
- the popped list is empty for h ≤ N;
- no persisted ring state can drift.

**B.1 Re-derivation.** `ComputeRingTransition` (`node_context.cpp:3192`) walks `a = parent` for k = h−1 down to h−N:
- it reads each body through `GetBlockBody`, keyed by hash: the RAM map of connected bodies, then the disk position of `BLOCK_HAVE_DATA`, then a pending body, then an empty body for genesis;
- it computes `CoinbaseCommitment(a->nHeight, j, …)` (height-salted);
- it pushes slots for k > h−N, takes the k = h−N body as `matured_out`, and finally pushes this block's coinbase at `slot_of(h)`.

`N = nCoinbaseMaturity`, which `chainparams.cpp:118` asserts equals `1 << nRingDepth`, and `CoinbaseMaturityRing` asserts that N is a power of two. Leaves are `h2(c0, c1)` with zero padding and the root is a balanced fold: byte-identical to `specie_core::CoinbaseRing` and the spec.

**B.2 Header anchoring.** `DeriveCheckedEffects` returns `Mismatch` unless the derived ringRoot equals `index.ringRoot` and the derived executionRoot equals `index.executionRoot`. Matured inserts are ops in the exec fold, so the matured commitments are bound by both. A connect cannot proceed without `PayloadOutcome::Ok` from that function (A.1).

**B.3 Binding to the parent ring (induction).**
- Assume `ringRoot(h−1)` was checked equal to the ring holding cb(h−N..h−1) from the same ancestry. Genesis: `ringRoot(0)` = the empty ring, pinned in chainparams.
- Spec pops slot h mod N of Q(h−1), which holds cb(h−N), the same body read here because the `pprev` walk is the same chain.
- The node's `matured_out` = cb(h−N), and its Q′ = Q(h−1) with that slot replaced by cb(h).
- The `ringRoot(h)` check therefore anchors both the matured set and the retained entries to the spec ring. The matured slot count is bound by `payloadRoot` (`MaturedLeaf`) and by `bb.matured_slots.size() == n_matured` in Connect.

**B.4 Boundaries.**
- h < N: the walk stops at null `pprev` past genesis, and unreached slots stay empty.
- h = N: k = 0 is genesis. Genesis has no stored body (it is added via `Initialize(genesis_header)` only), so `GetBlockBody` yields an empty body and the popped list is empty. This matches "empty for h ≤ 2^d" and the Lean `ringPopM` with an empty genesis ring (`RingModel` in `CoinbaseLink.lean`; the regtest instance uses depth 3).
- h = N+1: matured = cb(1).
- The witness path `GetConfirmedRingWitnessByHash` (`:3493`) uses the same conventions.
- Retirement is implicit, since popped entries are not in Q′. Disconnect needs no rewind primitive because the ring is re-derived.

**Failure-mode cross-check:**
- *Ring not durable and re-derived*: bodies are hash/pprev-bound, and at connect every ancestor is connected. Receipt-time reads of unauthenticated ancestor bodies are already filed (`receipt-time-root-check-condemns-on-unauthenticated-ancestor-bodies`).
- *Slot arithmetic*: `height % N` everywhere, and the empty threshold is consistent.
- *Two ring implementations*: equivalent.
- *Matured binding*: enforced.

**Confirming test.** Regtest (N = 8) refchain: connect blocks 1..10 and assert that the matured section is empty at h = 8 and equals cb(1) at h = 9. Corrupting one coinbase amount in a retained ancestor body should flip connect to `Mismatch`.

### C. Bridge registry, nullifier set and reserves

**Claim.** For each block:
- starting from the parent's registry and nullifier trees, every v2 lock credit and v3 registration applies in tx order, then every release (nullifier insert plus debit) in release-section order, each op reading the state left by the previous one;
- the resulting registry and nullifier roots, `i_next`/`H` of both IMTs, balances and registration words equal a replay;
- `bridgeRoot` is checked before any effect persists.

**C.1 Gate visibility.** `validate_block` (`ledger.hpp:481`) passes `block_registered` to `validate_bridge_lock` (`:428`) and inserts each v3 tx's `chain_id` after it validates (`:599`). `BuildLedgerBlockView` sets a v3 tx's `chain_id` to `RegParamsChainId(reg_params)` (`ledger_block_view.cpp:51`), the same key `ApplyBlock` registers. So a lock after a same-block registration passes the gate, and a lock before it fails, which matches spec "registered now or earlier in the block". This closes the item the lifecycle run deferred.

**C.2 Sequential apply.** `BridgeState::ApplyBlock` (`bridge_state.cpp:576-760`):
- The loop over `bb.txs` (`:585`) runs `CheckRegistration` against `IsRegistered` on the running registry (catching same-block duplicates), then `RegisterChain` (splice at `H++`, journalled) and records the registration words; or it runs `CreditReserve` on the running registry.
- Releases follow, only at heights above `AGG_LAG`. Witness slices are consumed in body order, with one `chain_id` per slice and `IsRegistered` checked on running state, so a same-block registration counts.
- `apply_releases` (`bridge_release.hpp`) then checks per-chain cover (equivalent to the per-step rule; see the sub-leaf) and inserts nullifiers and debits in release order. Each `NullifierTree::insert` splices at `H++` with the spec predecessor rule (`low_leaf`: u < v and, for the successor value, `is_inf` or v < next), rejecting duplicates and full trees.
- Any error triggers `RevertTo(mark)` inside `ApplyBlock`, plus the RAII guard in `Connect`.
- Spec `rule:transition` step 3, `def:bridgeimt`, `rule:bridgein`(3)(4) and `rule:bridgeregister` are matched.

**C.3 Header anchoring.** `Connect` computes `BridgeRoot(bd)` with `bd` re-derived from the body (`BridgeOpDigestFromBody` in OnConnect) and compares it to `index.bridgeRoot` before the coin-state apply (`block_commit.cpp:187-196`). Every header commits `bridgeRoot`, including blocks without bridge ops, so registry/nullifier drift is caught at the next block.
- Off-root state is tied as follows. `H` equals the leaf count because inserts are append-only, and decode checks it. Registration words are bound by the `RegParamsChainId` hash into the committed `chain_id`. The nullifier key index is rebuilt on every revert or decode.
- The node's digest order (`ComputeBridgeOpDigest` over `AppendBodyOps` order) is P5 order, as `#ds-bridgeroot-commitment` requires.

**C.4 Node-config independence.** Release verification is mandatory off regtest (`node_context.cpp:477`). Projection and rebuild omit the verifier, which only gates and does not change effects. Non-canonical release words are rejected at decode (`transaction.cpp:710`) before any `SPECIE_ENSURE` in `apply_releases` could fire.

**Failure-mode cross-check:**
- *Same-block visibility*: holds in the gate and in apply.
- *Mark/revert incomplete*: `RevertTo` covers both journals, registration words and the key index (`bridge_state.cpp:200-216`).
- *IMT next index*: restored via `Undo::new_index`.
- *Registration-word drift*: bound by hash.
- *No bridge state installed*: returns `RELEASE_VERIFY_UNAVAILABLE`, a local fault.

**Confirming test.** In one block, put register(c), then lock(c, a), then release(c, a′ ≤ a). Expect accept, `balance = a − a′` and nullifier `H` + 1. Swapping lock before register should yield `BridgeLockUnregisteredChain` from the gate. A duplicate register in the same block should yield `Duplicate` from `ApplyBlock`.

### D. History frontier and MMR append

**Claim.** After each successful drive toward target tip T (the active tip at notification):
- the archive holds exactly count = height(T) + 1 leaves, with leaf h = `hist_leaf(id_h)` for the ancestor of T at height h (genesis included);
- its root equals `root(F_count)` from spec `def:histappend` replayed over those ids;
- nothing is served from a state that is not such a replay.

**D.1 Ancestry.** `CBlockIndexAncestry` (`node_context.cpp:4735`) gives `Count = nHeight + 1` and `IdAt(h) = tip->GetAncestor(h)->GetBlockHash()`. `CBlockIndex` ancestry pointers are immutable, so a drive resolves one branch. `NotifyHistory(ActiveTip())` runs on every tip-change path via `DriveFrontier`, which is called from `UpdateForReorg`, block submission and minting.

**D.2 Append.** `HistoryArchive::Append` pushes `hist_leaf(id)` at level 0 and carry-merges with `hist_node(left = older, right = newer)`. It refuses when `m_count > HIST_MAX_HEIGHT`, so the maximum count is 2^24−1. `FrontierAt(count)` picks peak k at index `start >> k` for each set bit, high to low, which equals the spec frontier: occupancy comes from count bits, never from values. `HistFrontier::root` seeds `[DOM_HIST_BAG, count, 0…]` and bags in descending order. C++/Rust line equivalence was confirmed in a prior run (A.6.5).

**D.3 Drive correctness.**
- `HistoryService::Drive` either:
  - recovers: rebuilds from headers and authenticates the store with `StoredPrefixMatches` (root at stored count, every node, the level shape);
  - extends: when the archive's leaf C−1 equals the target's id at C−1, `OnConnect` appends ids [C, T);
  - reorgs: `FindForkLocked` finds the highest matching leaf, then `TruncateTo(fork)` and re-append.
- Invariant: the archive is always a chain prefix. It is built only by appending one captured ancestry's ids, possibly after truncating at a matched leaf. Block ids commit `hashPrevBlock`, so a matching last leaf implies a matching prefix (up to a `hist_leaf` collision).
- Every failure path (Append refusal, persist failure, cancel, exception) leaves `m_ready = false`. `RunDriveLocked` then sets `m_degraded`, and the next drive is `Recover`. A partially mutated RAM archive is never extended or served.

**D.4 Consumers.** `ServeProof`, `ServeProofAtTip` and `RootAtCount` require readiness, that the archive is not degraded, and (for the latter two) that leaf count−1 equals the requested tip id. `FrontierRootOfAncestry` (anchoring) falls back to a full replay from headers when the service is busy or the tip does not match. Its cache is keyed by block hash, which fixes the ancestry.

**Failure-mode cross-check:**
- *Off-by-one*: count = height + 1, and genesis is leaf 0, per `#ds-hist-frontier-append`.
- *Double append on retry*: retry goes through `Recover` (degraded) or re-reads [C, T) from the current count.
- *No truncate*: the archive has `TruncateTo`; `HistFrontier` is not used for rewind.
- *Last-leaf-only extension*: sound under the D.3 invariant.
- *Partial RAM mutation*: forces `Recover`.

**Confirming test.** `history_service` unit test: drive to tip A (height 10), reorg to B forking at 6, inject `SetThrowNextAppend` during `OnReorg`, then drive again. Assert that the drive went through `Recover` and that `RootAtCount(11, B10)` equals the `HistFrontier` replay over B's ids.

## Issues filed
- None. Every step in A–D was closed by static reading. The cross-implementation order differences I found (A.4) are provably state-equivalent, so they are not divergences.

## Unanchored findings
- None.

## Out-of-batch findings
Observations outside the four labelled items; none violates the main property, and none was filed:
- `ledger.hpp::apply_block` (commitment-keyed reference apply) removes inputs, then inserts outputs, then inserts matured coins, which is not P5 order. It has no production caller (`validate_placement` has none either), and set semantics make the final tree identical. It is a documentation and consistency hazard only.
- `ComputeRingTransition` and `GetConfirmedRingWitnessByHash` silently skip an ancestor coinbase whose `CoinbaseCommitment` fails, instead of failing closed. This is safe today only because body decode rejects non-canonical coinbase owners (`transaction.cpp:634`), and an ancestor could not have connected otherwise. It is a hint-quality fragility. I did not file it because no input reaches it, but a variant sweep could make both paths return false.
- `RegistryTree::register_chain` returning `UINT64_MAX` at capacity (2^30 registrations) maps to `ApplyError::Internal`, then `RELEASE_VERIFY_UNAVAILABLE`, which is a local-fault halt. The spec says to reject at capacity. This is a liveness and verdict-polarity concern that is unreachable in practice (2^30 paid registrations), so it is out of this property.
- The grandchild "Archive RAM-store coherence" says incremental extension "re-checks the whole prefix … rather than only the last leaf". The code checks only the last leaf (`ExtendsCompletedLocked`) and relies on the chain-prefix invariant (D.3). The argument closes, but the grandchild's wording overstates what the code does. A future dispatch should argue it as "last-leaf check plus chain-prefix invariant".

## Items to add to enumeration lists
Proposals only; the coordinator will not apply them in this run.
- **To `security-properties.md`** (under Per-block transition exactness → Coin state):
  - `Within-block op order does not change post-block off-root state — allocator and K-map results are order-independent given deferred frees, so reference engines with other orders cannot diverge.`
  - `Placement legality is decided by the tree; allocator disagreement is fail-stop (place_at SPECIE_ENSURE), never a silent verdict difference.`
- **To `failure-modes.md`** (under Canonical operation order not followed): `Order-equivalence assumption: two applicators with different within-block orders are treated as equivalent because spends are deferred, so a change that makes frees immediate (or lets a create land on a pending slot) silently makes order observable.`
- **To `failure-modes.md`** (ring): `Ancestor coinbase entries whose commitment derivation fails are silently dropped from the derived ring instead of failing closed.`
- **To `code-locations.md`**:
  - `node/src/node/node_context.cpp::ComputeRingTransition` (3192), `::DeriveV9Transition` (3267), `::DeriveCheckedEffects` (3843), `::GetBlockBody` (3152; source order RAM map → disk → pending → genesis-empty), `::CBlockIndexAncestry` / `::DriveHistoryOnce` (4735-4778), `::FrontierRootOfAncestry` (1138);
  - `prover/validity/src/indexed_tree_w24.rs::apply_block` (570, spends-first policy order) and `::revert_block_placed` (703, allocator rebuilt rather than exact).
- **To `spec-statements.md`**: `#ds-coinbase-ring` already covers the ring. Add the `def:histappend` sentence "Determine occupancy from n, never from an entry's value" as its own item if it is not split out, because `FrontierAt` relies on it.

## Missing from targets
- None needed. Static reading was sufficient. Building and testing are impossible in this container (no compilers), so the confirming tests named above were not run.

## Notes
- Known and pending (operator): fold VK/profile drift (23/59/62). Not encountered on these paths.
- Related, unlabelled: the grandchildren "Deferred slot reuse at the block boundary" (closes, A.6) and "Archive RAM-store coherence" (closes with the wording caveat above) were argued as part of their parents and should get their own labelled dispatch if the coordinator wants them ticked.
