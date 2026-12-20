# Sub-property Audit Run: uncommitted bridge data, snapshot generation shortcut, store-derived coverage, verified aggregates

**Batch**: `security-properties.md` › Bridge state as a chain-derived cache › {Uncommitted bridge data (A), Snapshot generation shortcut soundness (B)}; › Coverage cursors and aggregate storage › {Store-derived, branch-current coverage (C), Only verified aggregates stored and adopted (D)}

Items audited:
- A (Uncommitted bridge data): the argument closes. Registration words are the hash preimage of the root-committed `chain_id` (`RegParamsChainId` folds all six fields). Every restore path checks this per entry (`Decode`), checks membership in the registry (`Decode`) and checks completeness (`LoadBound`, Startup), or reaches the state by a root-checked replay (`RebuildBridgeTo`). The nullifier key index is rebuilt from the tree. No issue.
- B (Snapshot generation shortcut soundness): the argument closes. Every content mutation of the registry, nullifier tree, registration words or nullifier key index is followed by `m_state_gen = ++m_gen_counter` before any snapshot, encode or restore can observe the generation. Wholesale replacements (`Decode`, `Reset`, `LoadBound`, `RebuildBridgeTo`, `restore_pre_bridge`) all bump. The counter is a monotonic uint64 that `Reset` never rewinds. `m_bridge` is never reassigned. No issue.
- C (Store-derived, branch-current coverage): there is a gap, filed as `adopted-aggregate-above-tip-or-on-side-branch-loses-coverage-on-restart` (Low). All gate reads are branch-checked, so no read can name an abandoned block. But descendant coverage comes only from RAM pointers (`m_agg_active`/`m_agg_acquiring`), which startup re-derives only from at-or-below-tip ancestors, so the gate's coverage is not a function of store plus chain across a restart.
- D (Only verified aggregates stored and adopted): the argument closes for the peer path, the gate store scan and the startup restore (verified against `DeriveAggVerifyInputs`, which uses only the node's own header view: header bytes, height, nChainWork minus genesis work, genesis root, genesis id). The producer path is the known gap already filed in `producer-commit-stores-unverified-aggregate-counted-as-coverage`, and my analysis confirms it and adds one sub-case (below). The restore part shares the new C issue.
Items deferred:
- (none)
Items skipped with reason:
- (none)

**Sub-leaves identified**:
- Inside A: `registration words are uniquely determined by the committed registry (all RegParams fields are hashed into chain_id; canonical words enforced at tx decode and at Decode)`. Holds.
- Inside A: `the completeness of registration words (one per non-sentinel registry leaf) is an invariant of live state, not only checked at load`. Holds by construction: `ApplyBlock` writes the registry leaf and the words together, and `RevertTo` erases orphans. However, `RestoreTo`/`LoadSnapshotBlob` do not re-check completeness; only `LoadBound` and Startup do (fragility, not filed).
- Inside A: `the nullifier key index (m_nullifier_keys) equals the set of tree leaf keys`. Holds: it is rebuilt on `Decode`/`RevertTo` and inserted only on successful `apply_releases`.
- Inside B: `the generation-to-state map is a function (no two distinct states ever share a generation)`. Holds.
- Inside B: `cross-instance generation aliasing (scratch or copied BridgeState objects) cannot reach the live object's snapshot ring`. Holds: there is no assignment to `*m_bridge`, and scratch objects have empty rings.
- Inside C: `gate coverage from a descendant aggregate survives restart`. **Gap (filed).**
- Inside C: `no coverage-height scalar feeds the gate`. Holds for the gate. `m_producer_cursor_height` is a mutable int scalar, contrary to FOLD-PRODUCER §1b, but only mining waits and logs consume it (see Notes).
- Inside D: `peer re-adopt of an already-held file verifies the held bytes, not the offered bytes, and adopts only if they still match`. Holds, with a liveness side effect (see Notes).

**Context loaded**:
- Code: `node/src/chainstate/bridge_state.{hpp,cpp}` (full); `node/consensus/registry_tree.hpp`, `nullifier_tree.hpp`, `bridge_release.hpp` (full); `node/src/chainstate/block_commit.cpp` 60-200 (BridgeUnwindGuard, ApplyBlock call); `node/src/chainstate/coin_state_commit_sink_graft.cpp` 296-470 (OnConnect snapshot, OnDisconnect restore, verify, rebuild, restore_pre_bridge); `node/src/tx/transaction.cpp` (`RegParamsChainId`, reg_params decode); `node/src/consensus/bridge_register_gate.hpp`.
- Code in `node/src/node/node_context.cpp`: sink wiring 470-500, Startup aggregate restore 782-797 and bridge binding check 800-835, release-admission env 860-870, `RebuildBridgeTo` 940-1031, `MineTo` 1050-1120, `GetAggproofStatus`, `GetConfirmedBridgeWitnessByHash` 3631-3776, `SetAggregateVerifier` 3979, mock enablers, `OnSameBranch`/`NoteAggregateAdopted`/`CoverageForBranch`/`BranchCoverage`/`RefreshAggEpisode` 4081-4175, `AggproofVerdict` 4217-4290, `DeriveAggVerifyInputs`/`VerifyAggregateForAncestor` 4360-4400, `ActiveAggregate`/`CoverageHeight`/`CoverageForAnnouncement` 4415-4478, `VerifyStoreAggImpl` 4507-4607, `EraseProvablyBadAggregateAt`/`CommitAggregate` 4622-4662, `ProduceBundleUpTo` 4884-4945, `NoteProducerCoveredIfActive` 5030, `UpdateForReorg` 5065-5125, `LatestAggregateTip` 5196-5222.
- Other code: `node/src/node/node_producer_env.hpp` (`Cov`, `Assemble`, `Commit`); `node/src/chainstate/aggregate_store.cpp` (full); `p2p/net_processing.cpp` MSG_AGGPROOF inv handling; test `aggproof_retain_tests.cpp:932` (I16).
- Spec: REORG-EFFECTS `#reorg-effect-reg-words` and `#reorg-effect-agg-cursor`; RESTART-RECOVERY `#rr-bridge-snapshot` and `#rr-aggregate-store`; PROOF-HANDLING §1 (coverage(X), gate, Persistence, restored cursor verified, monotonicity, branch-currency, R4, I16, I20); FOLD-PRODUCER §1b ("MUST NOT keep a mutable coverage-height scalar", cov(B), verified-only), I1, I5, I7, I8; BRIDGE-IN-RELAYER ApplyBlock order; consensus `rule:aggproof` (same-branch definition) and the exact-inversion paragraph.
- Failure modes: lines 15, 17, 32, 34, 53, 60, 76-77, 84-85, 102-103, 198-215, 291, 319 of `failure-modes.md`.

## Argument summary

### A. Uncommitted bridge data

**Claim (strongest reading).**
- Every bridge datum that `bridgeRoot` does not commit, and that a consumer reads, must equal its replay value after any connect, disconnect, reorg, restart or rebuild sequence.
- The consumers are `RegWordsFor` (`ApplyBlock` release verification, release mempool, admission) and `IsNullifierSpent`.
- This must be guaranteed by checks other than root equality, or by construction.
- The adversary is a miner, a peer, or the environment (crash, IO error).

**Inventory of uncommitted bridge data.** I found these by reading `BridgeState` members and `Encode`:
- (i) `m_reg_words`: the full `RegParams` per chain, with fields burn_contract, anchor_genesis, recovery_rule, release_vk_commit, envelope_version and staleness_window.
- (ii) `m_nullifier_keys`, a hash index.
- (iii) The `bridge.dat` binding (height, hash). This is covered by the sibling "Snapshot binding" item, which is already ticked.
- (iv) The tree journals. These are transient and used only within a block.
- Everything else in the registry and nullifier leaves is committed. `RegistryTree::leaf_hash` covers chain_id, anchor_state, mono, balance, next_value and next_index. `NullifierTree::leaf_hash` covers v, next_value and next_index. `H` is implied: `Decode` forces the leaves to be exactly {0..H-1}, and a non-empty leaf hash never equals the empty value.

**Step 1: registration words are a function of committed data.**
- `RegParamsChainId` (`tx/transaction.cpp:147-160`) Poseidon-folds all four words plus a config word carrying envelope_version and staleness_window under `DOM_CHAIN_ID`.
- `register_chain` inserts that `chain_id` into the registry IMT, whose root `bridgeRoot` commits.
- So, assuming collision resistance, the words for a registered chain are the unique preimage of a committed leaf key.
- Canonicity: `Deserialize` rejects non-canonical words and an out-of-field envelope_version or staleness_window (`transaction.cpp:282-289`). So two byte strings cannot reduce to the same field preimage.

**Step 2: forward path.**
- `ApplyBlock` (`bridge_state.cpp:586-599`) runs `RegisterChain(cid, anchor_genesis)`, then `m_reg_words[cid] = t.reg_params`, with `cid = RegParamsChainId(t.reg_params)`. This matches BRIDGE-IN-RELAYER §ApplyBlock step 1.
- If the block fails, `RevertTo(mark)` reverts the registry journal and erases every word whose chain is no longer registered (200-216).
- An exception between the two steps is handled the same way by `BridgeUnwindGuard` (`block_commit.cpp:88-98`).
- So the live words stay exactly {preimage(cid) : cid ∈ registry \ sentinel}.

**Step 3: every restore path.**
- `LoadBound` (`bridge.dat`, 388-438):
  - `Decode` checks each entry: `RegParamsChainId(p) == key` (516), canonical limbs (`GetW`), `envelope_version`/`staleness_window < p` (513), no duplicates (520), and that the key is a non-sentinel registry member (524-528).
  - `LoadBound` then requires `BridgeStateRoot() == stored root` and `HasCompleteRegWords()`, and resets otherwise.
  - Startup (800-835) further requires the binding to equal the active tip's (height, hash), `BridgeRoot(bd_tip) == tip->bridgeRoot`, and `HasCompleteRegWords()`. Otherwise it runs `RebuildBridgeFromChain`, and a rebuild failure is FATAL.
  - Together, root equality and per-entry preimage checks plus completeness pin the words exactly.
- `RestoreTo` decode path (314-332): `Decode` makes the same per-entry checks. `OnDisconnect` then checks the root against `parent->bridgeRoot` (`coin_state_commit_sink_graft.cpp:440-446`). Completeness is not re-checked here, but the blob is `Encode` of a live state that is complete by Step 2, so it holds by construction (fragility noted).
- `RestoreTo` shortcut path: argued under B.
- `RebuildBridgeTo` (940-1031): `Reset` followed by `ApplyBlock` replay, so the words come from the chain's own register transactions (Step 2). The root is checked at every bridge-touching block (registrations are bridge-touching) and at the target.
- `restore_pre_bridge` / `LoadSnapshotBlob`: `Decode` of the encoded live state.
- Scratch states (`ProjectionScratch` copies the words; `GetConfirmedBridgeWitnessByHash` decodes the snapshot and checks the root against the parent) never write back into `m_bridge`.

**Step 4: the nullifier key index.**
- `RebuildNullifierKeyIndex` runs on `Decode` and whenever `RevertTo` changes the nullifier tree.
- Keys are inserted only after `apply_releases` succeeds (747-752).
- An exception after a partial insert is undone by the guard's `RevertTo`, which rebuilds the index.
- Readers (release admission via `with_tip_lock`) hold `cs_main` (`node_context.cpp:862-870`).

**Failure-mode cross-check.**
- FM 34 (registration words drift: stale snapshot, lost on revert, kept for an unregistered chain, missing for a registered one): each case is excluded, by Step 3 (stale snapshot), Step 2 (revert and orphan erase), and the completeness check (missing words).
- FM 17 (root equality treated as full equality): the code does not rely on root equality for the words. It checks the preimage per entry.
- FM 76 (words restored for the wrong branch): the words follow the registry, which is root-checked against the parent of the adopted branch.

**Result.** The argument closes.

**Confirm or rule out.**
- A unit test that hand-edits a reg-word field in `bridge.dat` (recomputing nothing) and expects `LoadBound` to refuse and Startup to rebuild.
- A test that deletes one word from an encoded snapshot blob and calls `ReplaceSnapshotForTest` plus a disconnect. The expected result is that the root still matches while `HasCompleteRegWords()` is false after restore. This would demonstrate the completeness fragility; production cannot reach it.

### B. Snapshot generation shortcut soundness

**Claim.** In `RestoreTo(h)` (314-332), when `entry.state_gen == m_state_gen` and non-zero, the live state (registry, nullifier, words and key index) equals the decoded snapshot blob. This must hold for every reachable interleaving of mutation, snapshot, restore and wholesale replacement.

**Invariant.** For every generation value g ever assigned to `m_state_gen`, there is exactly one state S_g, and whenever `m_state_gen == g` the live content equals S_g. Every snapshot entry with generation g has `blob = Encode(S_g)`.

**Proof sketch.**
- (1) Fresh values come only from `++m_gen_counter`. The counter is a uint64 starting at 1, is never decremented, and is not reset by `Reset()`, because `InvalidateAll` increments it. No realistic wrap is possible.
- (2) Mutators and their bumps:
  - `RegisterChain` bumps via `InvalidateRegistry`. The words write at 599 follows immediately with no intervening observer.
  - `CreditReserve` bumps.
  - `apply_releases` bumps on success via `InvalidateAll` at 752. On failure it self-reverts to the exact prior content (journal inverse), so the content is unchanged and keeping the old generation is correct.
  - `RevertTo` bumps iff a journal position moved. The words change only together with a registry `Register` journal entry, and the key index changes only together with the nullifier journal.
  - `Decode` bumps via `InvalidateAll` at 536.
  - `Reset` bumps.
  - The test seams (`SeedRegWordsForTest`, `SeedRegParamsForTest`) bump.
  - `ApplyBlock` with no bridge operations changes nothing and does not bump, which is correct.
- (3) The tree primitives (`register_chain`, `credit`, `debit`, `insert`) journal every leaf and `H` change before or as they mutate. `revert_last` is an exact inverse, and `SPECIE_ENSURE` checks fire before mutation. So "journal position unchanged" implies "content unchanged" within a block.
- (4) Restore re-entering an old generation:
  - `RestoreTo` decode path: `Decode(blob_g)` gives content `S_g`, then it sets `m_state_gen = g` and the encoded cache to `blob_g`.
  - Shortcut path: the invariant gives live content equal to `S_g`.
  - Either way the invariant is re-established, and later bumps still take fresh values greater than every previously issued one.
- (5) `SnapshotFor` records `(hash, m_state_gen, EncodedCurrent())`, and the encoded cache is valid iff `m_encoded_gen == m_state_gen` (121). An in-place update of an existing hash entry replaces generation and blob together. `ReplaceSnapshotForTest` sets generation 0, which forces a decode.
- (6) Wholesale replacement:
  - `LoadBound` uses `Decode`, or `Reset`.
  - `RebuildBridgeTo` calls `Reset()`, which also clears the ring, and then replays.
  - `restore_pre_bridge` uses `LoadSnapshotBlob`, which is `Decode`.
  - No code assigns `*m_bridge` or replaces the `unique_ptr` after construction (grep over `node/src`).
  - Scratch `BridgeState` objects start at generation 1 but have empty rings and never flow back.
- (7) Concurrency: all mutators and `RestoreTo` run under `cs_main` (sink, `RebuildBridgeTo` with `AssertLockHeld`, release admission inside `LOCK(cs_main)`).

**Result.** By (1) through (7), an equal generation means equal content, so the shortcut is sound. After the restore, `OnDisconnect` additionally verifies the root against the parent.

**Failure-mode cross-check.**
- FM 15 and FM 199 (a generation counter lets a restore skip decoding when the state only appears equal): excluded by (2) through (6).
- FM 319 (counter wrap): excluded.
- FM 53 (a snapshot kept after a failed connect): `OnConnect` calls `RemoveSnapshot` on non-OK. Even if a stale entry stayed, it would describe the parent state of its own hash, which is correct content.

**Result.** The argument closes.

**Confirm.** A unit test that connects a registration block, disconnects it (decode path), reconnects, disconnects again (shortcut path), and asserts `DecodeCountForTest` deltas and `RegWordsFor` equality against a fresh replay.

### C. Store-derived, branch-current coverage

**Claim.** The coverage the gate, fork choice, pull trigger and serving consume is a function of (aggregate store, block index, active branch), recomputed fresh. No mutable value naming a possibly abandoned block can grant coverage to a block it does not attest, and the result is identical across restart.

**Branch-currency.**
- `CoverageForBranch(B)` (4116-4124) consults `m_agg_active`/`m_agg_acquiring` only through `OnSameBranch` (4081-4086). That function implements consensus `rule:aggproof` "same branch": A equals B, or one is an ancestor of the other, checked via `GetAncestor` at the lower height. So a pointer naming an abandoned block contributes nothing to a block on another branch.
- The `AggproofVerdict` store scan (4243-4288) probes `B->GetAncestor(h)` for h in [N-AGG_LAG, N-1], which are B's own ancestors, and verifies the bytes.
- `CoverageHeight` (4448-4471) and `ActiveAggregate` walk down from `ActiveTip()` with a memo keyed on (tip hash, store epoch). The epoch is bumped by every store writer and eraser (4582, 4628, 4658).
- `UpdateForReorg` (5113-5125) re-derives `m_agg_active` after any disconnect. A stale pointer left after a non-disconnecting branch change is harmless, because every read branch-checks it.
- PROOF-HANDLING "Branch-currency" allows the cursor as a fast path "only where it is separately branch-checked". This is satisfied.

**Gap: store-derivation across restart (filed).**
- Coverage from a **descendant** aggregate (allowed by `rule:aggproof`: "B is an ancestor of A") is available only through the RAM pointers. The store scan probes ancestors only.
- `NoteAggregateAdopted` sets `m_agg_active` to an A above the active tip whenever the tip is an ancestor of A, and sets `m_agg_acquiring` for side branches.
- `Startup` (782-797) re-derives `m_agg_active` by walking **down** from the tip, and never restores `m_agg_acquiring`.
- So with identical durable state, coverage of blocks below A differs before and after a restart. This contradicts PROOF-HANDLING §1 Persistence ("cannot report coverage from an aggregate above the queried block") and test I16. The existing I16 test only covers an aggregate at the tip.
- Filed as `adopted-aggregate-above-tip-or-on-side-branch-loses-coverage-on-restart` (Low).

**Mutable scalar.**
- `m_producer_cursor_height` (`std::atomic<int>`) is a mutable coverage-height scalar. FOLD-PRODUCER §1b says "MUST NOT keep a mutable coverage-height scalar".
- `NoteProducerCoveredIfActive` sets it, and it is not reset on reorg until the next `ProduceBundleUpTo` stores `Cov()`.
- Its consumers are only `MineTo` / the generate RPC wait (`WaitForProducerHeight`) and log lines. The subsequent `GenerateBlock` goes through the real gate, which returns AggPending.
- So it never feeds the gate or fork choice. Not filed (see Notes).
- `Cov()` itself is store-derived along `ActiveBlockId`, which is branch-current. It counts presence via `Has`, which is the filed producer issue.

**Failure-mode cross-check.**
- FM 207 (a mutable pointer names an abandoned block, or reorg coverage computed arithmetically): pointers are branch-checked and there is no `min(cov, f)` arithmetic. Holds.
- FM 208 (wrong same-branch test): `OnSameBranch` is correct.
- FM 206 (bounded walk): the gate's store scan is bounded by AGG_LAG, so it is exact. `CoverageHeight` is capped at 256, which does not affect the gate.
- FM 77 (cursor names an abandoned block): harmless because of the branch checks.
- FM 131 (RAM state assumed to survive restart): **this is the filed gap**.

**Confirm.** Use the test outlined in the filed issue: an I16 variant with the aggregate above the tip, and a side-branch ACQUIRING variant.

### D. Only verified aggregates stored and adopted

**Claim.**
- No path writes an aggregate into the store, or inserts it into `m_agg_verified_ancestors`, or makes it `m_agg_active`/`m_agg_acquiring`, unless the exact bytes stored or adopted were verified against inputs the node derived from its own block index for that exact block.
- A cursor restored at startup is re-verified before it is trusted.

**Verifier statement.**
- `DeriveAggVerifyInputs` (4360-4378) and `VerifyAggregateForAncestor` (4384-4400) take these inputs:
  - header bytes from `A->GetBlockHeader()`;
  - `rulesVersion` and height from the index;
  - cumulative work = `A->nChainWork − genesis->nChainWork`;
  - the genesis state root as a constant (`RGenesisStateRootBytes`);
  - the genesis id from `A->GetAncestor(0)`.
- None of these comes from the proof or the peer (PROOF-HANDLING R4, "own view of the header tree").

**Paths.**
- Peer path, `VerifyStoreAggImpl` (4507-4607):
  - The inputs are derived under `cs_main` for the block the hash names, and verified off-lock.
  - It writes only if no file exists, and adopts only after a successful write.
  - If a file appeared meanwhile, it adopts only if the held bytes equal the verified bytes (4592-4595).
  - The "already held" re-adopt verifies the **held** bytes (not the offered bytes) and re-checks, under the lock, that they are unchanged (4545-4556).
- Gate scan, `AggproofVerdict`: reads the stored bytes and verifies them under `cs_main` before inserting into the verified set. Its fast path requires verified-set membership and presence. Every writer that changes the bytes for a block first erases that block from the verified set (`CommitAggregate` 4643; `EraseProvablyBadAggregateAt` 4627), so the verified set never refers to bytes that were not verified.
- Startup restore (782-797): walks down at most 256 steps, verifies each candidate with node-derived inputs, and adopts the first that verifies (PROOF-HANDLING "restored cursor MUST be verified"). Holds. It is incomplete in coverage (see C), but sound.
- `SetAggregateVerifier` clears the verified set (3979-3984) but not `m_agg_active`. It is called only before Startup, in init and in regtest-only mock enablers (prior run; I confirmed the mock gates check `REGTEST`).
- Producer path:
  - `ProducerEnv::Commit` calls `CommitAggregate`, which writes **unverified** bytes, possibly over verified ones.
  - `ProduceBundleUpTo` verifies only the top folded aggregate before `NoteAggregateAdopted`, and relays all of them.
  - This is the **existing** issue `producer-commit-stores-unverified-aggregate-counted-as-coverage`. My reading agrees and adds one sub-case: when an unverified producer file exists and does not verify, the peer re-adopt branch (4515-4530) verifies the held bytes, fails, and returns `AGG_ALREADY_HELD` **without** considering the peer's valid offered bytes. So a valid relayed aggregate cannot replace a bad local one until the gate's scan erases it. This is a liveness consequence of the same root cause, so I did not file it separately.
  - A second minor point: `ProduceBundleUpTo` inserts `top_folded_id` into the verified set after re-locking, without re-checking that the bytes are unchanged (unlike the peer path). With a deterministic verifier no writer can change those bytes in the window (`CommitAggregate` runs on the same producer thread, and the peer path writes only when no file exists), so I record it as a note only.

**Result.** The argument closes except for the producer path (already filed) and the restore-completeness gap shared with C (filed).

**Confirm.**
- The producer stub test proposed in the existing issue, extended to the re-adopt sub-case: a bad producer file, then a peer `VerifyAndStoreAggregate` with valid bytes. Assert the valid bytes are stored, which is expected to fail today.

## Issues filed
- `adopted-aggregate-above-tip-or-on-side-branch-loses-coverage-on-restart` (Low): C, plus the restore half of D.

Existing issues consulted and unchanged in substance:
- `producer-commit-stores-unverified-aggregate-counted-as-coverage`: confirmed by independent reading. The re-adopt sub-case described under D could be appended by the validator.
- `store-scan-coverage-without-cursor-advance-not-reconsidered`: unrelated mechanism (re-offer), not changed.
- `commit-sink-unwired-admission-and-bridge-root-verifiers-default-permissive`: relevant to A and B only when `m_verify_bridge_root` is unwired, which is not the production case. Not changed.

## Unanchored findings
- None.

## Out-of-batch findings
- `NodeProducerEnv::Assemble` (`node_producer_env.hpp`, around line 107) reads `prev_agg` from the store with a bare `store->Read(parent_hash, prev_agg)`. It does not check that the bytes are verified, and they may be the producer's own unverified `CommitAggregate` output. FOLD-PRODUCER §1b says "MUST treat only stored, verified aggregates as ... a fold input". This belongs to the sibling "Fold producer inputs" item, so it was not filed here. The fold's recursive verification presumably rejects a bad `prev_agg`, so the effect is a failed fold, not a wrong aggregate.
- `m_producer_cursor_height` is a mutable coverage-height scalar that can name an abandoned-branch height after a reorg. It contradicts FOLD-PRODUCER §1b, but its only consumers are `MineTo` / generate RPC waits and logs, so it is a spec deviation without a consensus effect.
- `BridgeState::Persist` and `AggregateStore::Write` ignore the result of `DirectoryCommit` (void). This was noted by an earlier run under durability. Restart re-derivation heals both.

## Missing from targets
- None new.

## Items to add to enumeration lists
- **To `security-properties.md`**:
  - Under Coverage cursors and aggregate storage: "Descendant coverage survives restart: coverage a block derives from a verified stored aggregate above it (on the active branch or an acquisition branch) is re-derived from the store at startup, not held only in RAM pointers."
  - Under Uncommitted bridge data: "Registration-word completeness is checked (or invariant) on every restore path, not only at `bridge.dat` load."
- **To `failure-modes.md`**:
  - "Restart re-derivation covers only part of the cursor's domain: a cursor restored by walking down from the active tip cannot recover a value that named a block above the tip or on another branch."
  - "Re-adopt path that verifies the held copy and ignores the offered copy, so a bad local file blocks a valid relayed replacement."
- **To `code-locations.md`**:
  - `node/src/node/node_context.cpp::NoteProducerCoveredIfActive`, `WaitForProducerHeight`, `MineTo` (the `m_producer_cursor_height` consumers);
  - `node/src/node/node_producer_env.hpp::Assemble` (`prev_agg` read);
  - `node/consensus/bridge_release.hpp::apply_releases`;
  - `node/src/tx/transaction.cpp::RegParamsChainId`.
- **To `spec-statements.md`**:
  - PROOF-HANDLING-SPEC.md I16 row ("Coverage survives a restart ... MUST be unchanged") as its own statement;
  - FOLD-PRODUCER §1b "The node MUST NOT keep a mutable coverage-height scalar" (if not already separate).

## Notes
- A and B rely on Poseidon2 collision resistance for the chain_id preimage binding. That is within the proof-soundness assumption the audit takes as given.
- Parent "Bridge state as a chain-derived cache" and its ticked child "Snapshot binding and invalidation" were not re-argued beyond what A and B needed. I found nothing contradicting them.
- Sibling "Cursor durability and monotonicity" is closely related to the filed C gap (the cursor is not persisted; it is re-derived only partially). A future dispatch of that item should take the filed issue into account.

## Ambiguities / uncertainties
- PROOF-HANDLING calls `ACQUIRING` "transient", with "on abandonment it is dropped". Losing it at restart may be intended. The `m_agg_active`-above-tip case is not covered by that language and contradicts the Persistence paragraph directly. The filed issue leads with that case.
- Whether a restarted node gets the aggregate re-supplied promptly depends on peers' `ActiveAggregate` serving. I did not trace net_processing's pull scheduling in detail, and the severity (Low) assumes it normally heals.
