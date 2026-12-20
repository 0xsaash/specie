# Sub-property Audit Run: coverage-verified / history leaf+append / signing-domain pair (children)

**Batch**: `security-properties.md` children: `#aggregate-public-input-binding-agreement/only-verified-aggregates-count-as-coverage`, `#history-accumulator-agreement/history-leaf-node-bag-agreement`, `#history-accumulator-agreement/history-append-occupancy-agreement`, `#network-and-fork-domain-separation-agreement/signing-domain-pair-agreement`

The batch has two disjoint mechanisms: A (node coverage bookkeeping) and B/C/D (hash and domain agreement). I read and argued each one on its own against the code. None was settled by pointing at a parent verdict.

## Authoritative readback

```
Items audited:
- A (Only verified aggregates count as coverage): argument closes. Every path that grants coverage (cursor, cached-verified ancestor, fresh verify, relay ingest, producer adopt, startup restore, reorg re-seat) depends on a successful Verify of the exact stored bytes against node-derived inputs (DeriveAggVerifyInputs / VerifyAggregateForAncestor). Locally produced aggregates enter unverified through CommitAggregate, which clears the flag and cursors under cs_main. Presence-only CoverageHeight feeds only status, episode accounting and serving. One Info fragility filed: SetAggregateVerifier clears the verified set but not the cursors or latches.
- B (History leaf, node and bag agreement): argument closes. Leaf = P24([DOM_HIST_LEAF, 16 LE 16-bit id groups, 0..])[0..12], node = P24(P24(l||r)[0..12] || [DOM_HIST_NODE,0..])[0..12], bag = same with DOM_HIST_BAG. These are identical in node/consensus/history_w24.hpp, prover/validity/src/history_w24.rs and fold gadgets.rs c_hist_leaf/c_hist_node/c_hist_bag_step. The limb split is anchored per verify by abi.rs (id PIs == id_groups_kb of node genesis id and of the Rust pow_hash of the tip). Depends on the separate recursion-field Poseidon2 item for P24 constants.
- C (History append and occupancy agreement): argument closes. The carry recurrence (merge = node(existing peak, carry), land, zero on merge) is identical in all three. Count-derived occupancy and bagging run high to low from [BAG, count]. The bound agrees: native refuses count > HIST_MAX_HEIGHT and the circuit gates height < 2^24 with carry-out = 0, so max appended height = 2^24-2 on both sides. Genesis leaf 0 = genesis id on both sides. The F_1 anchor is checked natively per verify. The missing native consensus cap is already filed (node-has-no-native-cap-at-hist-max-height-aggregate-does.md).
- D (Signing-domain pair agreement): argument closes for testnet and regtest. Native uses (SigningNetworkId(chain), fork_id_at(net, index.nHeight / parent+1)) for the digest and the release screen. The circuit pins block AIR digest limbs 8..11 and bridge AIR batch seed limbs 2..5 to (PI_NETWORK, schedule pair at PI_HEIGHT). The fold ties PI_NETWORK to network_of_genesis(id_initial) and PI_HEIGHT to the canonical fold height, and the node checks both. The node and fold genesis pins agree byte-for-byte. Mainnet fails closed (already filed: mainnet-genesis-pinned-natively-but-absent-from-fold-network-table.md).
Items deferred:
- (none)
Items skipped:
- (none)
```

**Items audited** (coordinator ticks these):
- A (Only verified aggregates count as coverage): argument closes. Info fragility filed as `issues/plausible/agg-verifier-swap-keeps-coverage-cursors-and-latches.md`.
- B (History leaf, node and bag agreement): argument closes, cited history_w24.hpp `hist_leaf`/`hist_tagged2`, history_w24.rs `leaf`/`node`/`bag_step`, and gadgets.rs `c_hist_leaf`/`c_hist_node`/`c_hist_bag_step`, plus the abi.rs id-group bindings.
- C (History append and occupancy agreement): argument closes, cited `HistFrontier::append`/`root`, `Frontier::append`/`root`, `c_hist_append`/`c_hist_root`/`c_hist_height_gate_bits`, and canonicity.rs:1086-1105 (the F_1 base and anchor). The cap gap is already filed.
- D (Signing-domain pair agreement): argument closes, cited signing_domain.hpp/.rs, transaction.cpp `Txid`/`VerifyTxSignatures`, block_commit.cpp:85, bridge_state.cpp:683, screen.rs:161, block_tx24.rs:4105-4176, bridge_block24.rs:1421-1440/2075-2134, canonicity.rs:56-94/1061-1071/1143-1156 and gadgets.rs `c_bind_bridge_domain`. Mainnet is already filed.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Coverage cursors are only ever seated on verified indices`. Closes: seated only at :791 (restore, after verify), :4097/:4109 (NoteAggregateAdopted, every caller verifies first) and :5115/:5121 (reorg re-seat onto acquiring or verified). Gap: a verifier swap does not reset them (filed Info).
- Inside A: `A cached "verified" flag always describes the bytes currently stored`. Closes: CommitAggregate and EraseProvablyBadAggregateAt clear the flag under cs_main before mutating. Relay ingest writes only when absent, or re-reads and compares. The producer adopt reads and verifies off-lock and inserts without re-reading, which is safe because the only other writers are the producer itself and an erase that follows a positive reject of those same bytes.
- Inside A: `Presence-only coverage never gates connection`. Closes: CoverageHeight/BranchCoverage/ActiveAggregate are consumed only by status RPC (:1689-1714), RefreshAggEpisode (liveness accounting), the miner wait log (:1100), ActiveAggregateBytes and P2P serving (net_processing.cpp:3349). The gate uses CoverageForBranch (cursors) and AggproofVerdict (verify).
- Inside C: `Unoccupied entering peak slots cannot influence the root`. Closes by induction: F_1 has zeros above slot 0. In c_hist_append, the land step overwrites, the merge step zeroes, and pass-through preserves. c_hist_root and native root select only occupied slots, so peaks in unoccupied slots never reach a root even if the PIs carried garbage.
- Inside D: `The domain fork is chosen at the inclusion height, not the tip`. Closes: commit uses `index.nHeight` (coin_state_commit_sink_graft.cpp:297). DeriveCheckedEffects uses parent+1 (node_context.cpp:2846/2876). The release screen gets the same `height` from ApplyBlock. The tip+1 paths (mempool, release relay screen at :2716) are admission-only.

## Context loaded

- Code (node): `node_context.cpp` (Startup restore 783-800, coverage gate lambda 553-561, FrontierRootOfAncestry 1137-1187, SetAggregateVerifier 3979, NoteAggregateAdopted/CoverageForBranch/BranchCoverage 4080-4145, ClassifyAggCoverage/AggproofVerdict 4202-4291, DeriveAggVerifyInputs/VerifyAggregateForAncestor 4360-4400, CoverageHeight 4448, VerifyStoreAggImpl 4507-4610, EraseProvablyBad/CommitAggregate/AggproofAccept 4623-4683, ProduceBundleUpTo 4885-4935, reorg cursor 5113-5125); `chainstate_manager.cpp` (latch 699-744, ReconsiderCoverage 858-883, Initialize 956); `node_producer_env.hpp` (Assemble/Commit); `init.cpp` 446-538; `history_w24.hpp`, `history_archive.hpp`, `history_accumulator.hpp`, `history_service.hpp` RootAtCount; `poseidon2_w24.hpp` permute24/hash_two_n12; `signing_domain.hpp`; `chainparams.hpp/.cpp` (SigningNetworkId, genesis pins); `transaction.cpp` Txid/VerifyTxSignatures/word layout; `block_commit.cpp`; `bridge_state.cpp` ApplyBlock release verify; `release_verifier_fold.cpp`; `block.cpp` GetHash.
- Code (prover): `history_w24.rs`; `poseidon2_w24.rs` perm_block/hash_two_n12; `hash.rs` DOM_HIST_*; `signing_domain.rs` (incl. trace_ctx); `bridge_verify.rs` batch_seed/batch_statement_digest/burn_domain; `block_tx24.rs` fork_pair_table, fork_id_for_trace and the FD/digest-domain constraints 4095-4176; `bridge_block24.rs` domain trace 1207-1240 and constraints 1421-1440/2075-2134; fold `gadgets.rs` (c_perm24, c_hist_*, height gate, c_bind_height_limbs, c_bind_bridge_domain); `canonicity.rs` (c_pin_network_from_genesis, classed PI layout, id linkage, history block 1086-1105, bridge-domain call 1143-1156); `abi.rs` verify_aggregate_impl, specie_verify_history_receipt, specie_accept_batch_release_stateless; `screen.rs`; `network_pins.rs`; `fold_core.rs` network check 540-566, TraceDomainGuard use 683-685, entering_height, hist_frontier_of_pis; `prove.rs` TraceDomainGuard; `pipeline.rs` id_groups_kb, compressed bridge wrap PI layout 840-915.
- Spec statements: `#rule-aggproof-coverage`, `#rule-aggproof-external-verifier`, `#rule-aggproof-deferral`, `#def-histleaf`, `#def-histappend`, `#rule-histappend`, `#rule-forkchoice-max-height-work`, `#def-digest-initial-word`, `#def-release-batch-domain` (and the release-domain statement at line 385), `#signingdomain-ids-schedule`, `#verus-domain-and-order-properties`.
- Failure modes: "Aggregate counted as coverage without a valid verification" (and "Locally produced aggregate stored or served without verification"), "Coverage granted before native validity", "History accumulator disagreement", "Digest computed under a default or thread-local signing domain", "Thread-local or process-global trace context ... / crosses a thread boundary", "Verdict chain defaults to accept when ... unwired", "consensus check gated on a default-on Cargo feature".

## Argument summary

### A: Only verified aggregates count as coverage

**Claim (strongest reading).** On a value-bearing node with `-aggproof` enforced, the coverage predicate for any block at height N > AGG_LAG returns true only if some aggregate A on N's branch with height(A) >= N - AGG_LAG has passed `AggregateVerifier::Verify` under the installed (pinned) verifier, with inputs the node derives from A's own index (header, rulesVersion, nHeight, nChainWork - genesis work, R_genesis constant, genesis hash). The adversary is a relay peer, a local prover bug, or corrupted disk.

**Steps.**
1. *Single gate.* Connection requires `PassesCoverageGate` (chainstate_manager.cpp:739-744, used by ConnectTip :773, TryAddBlockIndexCandidate :879 and FindMostWork :1302). It returns true if (i) no gate is installed, (ii) the block is latched, or (iii) `coverage_gate_` returns true. (i): the gate is installed unconditionally at node_context.cpp:553 before activation, and on value-bearing networks `-aggproof` cannot be disabled (init.cpp:346-372). (iii): the lambda returns `AggCovered(AggproofVerdict(&index, true))`. GenerateBlock (:2344), ConnectAssembledBlock (:2098) and SubmitBlock (:3001) use the same AggproofVerdict/AggproofAccept.
2. *Verdict sources.* AggproofVerdict (:4217-4291) returns Covered (rc 0) only via (a) the `CoverageForBranch` cursor shortcut, (b) an ancestor that is in `m_agg_verified_ancestors` and still `Has()` in the store, or (c) a fresh `VerifyAggregateForAncestor(cand, bytes)` == 0 on the bytes just read under cs_main. NullVerifier gives -1, which is TransientUnavailable and withheld. VK_UNAVAILABLE is ConfigUnavailable and withheld (ClassifyAggCoverage :4202).
3. *Inputs are anchored.* VerifyAggregateForAncestor/DeriveAggVerifyInputs (:4360-4400) take every input from A's own `CBlockIndex` and the node constants. Nothing comes from the peer except the aggregate bytes. The binding of those inputs to PIs (abi.rs:135-192) belongs to the ticked External-verifier-bindings item.
4. *Cursors are only seated after verification.* Writers of `m_agg_active`/`m_agg_acquiring`: Startup restore :791 (after `rc == 0`); NoteAggregateAdopted :4097/:4109, called from AggproofVerdict (b)/(c), VerifyStoreAggImpl (:4559 after a verified or still-matching held copy, :4599 after a verified write or identical held copy) and ProduceBundleUpTo :4923 (after `VerifyAggregateWithInputs(top) == 0`); reorg :5115/:5121 (onto acquiring or a member of the verified set); CommitAggregate :4645-4654 (reset only).
5. *The verified flag tracks the stored bytes.* Mutators of the store: VerifyStoreAggImpl writes only when `!HasAggregate`, and adopts an existing copy only if the bytes are equal. CommitAggregate (the only unverified writer, from NodeProducerEnv::Commit) erases the flag and cursor first, under the same cs_main hold as the write. EraseProvablyBadAggregateAt erases the flag. The producer adopt reads the bytes under the lock, verifies off-lock, and inserts after re-locking without re-reading (:4905-4924). This is safe because the only concurrent writers are this same producer thread (not running) and an erase that requires a positive reject of identical bytes.
6. *Restore.* Startup (:783-800) walks the active tip's ancestors, verifies each stored aggregate with the already-installed verifier (installed pre-Startup, init.cpp:499-538), and adopts only on rc 0.
7. *Local production.* Producer aggregates are stored unverified, with the flag cleared, and count only after (5)'s top verify or a later AggproofVerdict verify.
8. *Presence-only helpers do not gate.* `CoverageHeight` (has-any) feeds `BranchCoverage` → `RefreshAggEpisode` (round accounting), status RPC, `ActiveAggregateBytes` (RPC), `ActiveAggregate` (serving to peers) and the miner wait log. None of these feed `coverage_gate_`. `CoverageForAnnouncement` (used for P2P fetch decisions and round outcome) uses the verified cursors.
9. *Coverage is not native validity.* After the gate, ConnectTip still runs OnConnect (full native validation), so verified coverage never replaces native checks.

**Gaps.**
- `SetAggregateVerifier` (:3979) clears only `m_agg_verified_ancestors`. The cursors and `m_coverage_latched` survive a verifier change. This is safe only because every call precedes Startup. Filed Info: `issues/plausible/agg-verifier-swap-keeps-coverage-cursors-and-latches.md`.
- `SeedCandidatesAfterRecovery` (chainstate_manager.cpp:699-706) latches the whole on-disk active chain as covered without re-verifying any aggregate. This is restored coverage, not a restored aggregate, and relies on the previous session's gate. It is a restart-consistency question (scope: `state-consistency`). Recorded, not filed.
- Already filed and not re-filed: `daemon-aggregate-verifier-ignores-rules-version-and-remaps-abi-rcs.md` (the `-prove` verifier ignores rulesVersion).

**Confirming tests (no toolchain here).** In `node_context_tests`: (1) CommitAggregate over a verified ancestor, then check that AggproofVerdict re-verifies (stub verifier call count). (2) Relay ingest of bytes differing from a held copy does not adopt. (3) Corrupt the stored bytes on disk, restart, and check that the restore loop skips them. (4) The verifier swap after adoption described in the filed issue.

### B: History leaf, node and bag agreement

**Claim.** For all 32-byte ids and 12-limb words, the native C++ (`specie_core::hist_leaf/hist_node/hist_bag_step`), the Rust reference (`history_w24::leaf/node/bag_step`) and the fold gadgets (`c_hist_leaf/c_hist_node/c_hist_bag_step`) compute identical outputs. The fold's leaf input groups for block h are the 16-bit little-endian groups of the same 32-byte id the node uses.

**Steps.**
1. Tags: C++ `DOM_HIST_LEAF/NODE/BAG = 0x484C4546/0x484E4F44/0x48424147` (history_w24.hpp:15-17) equal Rust hash.rs:117-119. The fold uses `specie_prover::hash::DOM_HIST_*` directly (gadgets.rs:632/639/645).
2. Leaf: a 24-lane state `[tag, g0..g15, 0×7]`, permuted, first 12 lanes output. C++ hist_leaf_of_groups :29-38; Rust `perm_block(...).1` = `state[..12]` (poseidon2_w24.rs:142-145); fold `c_perm24(input)` returning `st[0..12]` with the same input layout (gadgets.rs:630-635).
3. Node and bag: `H2(H2(a,b), [tag,0×11])` where H2 = first 12 lanes of P24(a||b). C++ hist_tagged2 :43-51; Rust :46-49; fold :637-647. The argument order is the same everywhere: (left, right) for node, (peak, acc) for bag.
4. Permutation shape: 4 full + 23 partial + 4 full rounds with an initial external layer on all three sides (C++ :102-121, Rust HF2=4/PR2=23, fold c_perm24 :91-114). Equality of round constants and of the linear layers is the separate `Recursion-field Poseidon2 agreement` item and is assumed here.
5. Limb split: C++ `hist_id_groups` g = id[2g] | id[2g+1]<<8; Rust `id_groups` and `id_groups_kb` identical. Fold `id_groups[g]` = bits [16(g%2), +16) of BLAKE3 output word g/2 (canonicity.rs:937-940), which is the same LE split when id bytes are the LE serialization of the words. This is anchored per verify: abi.rs:146-153 requires PI id_initial == id_groups_kb(node genesis hash bytes) and PI id_latest == id_groups_kb(Rust pow_hash(tip header)). The step linkage (canonicity.rs:1053-1059) requires each step's entering id groups to equal the next header's hashPrevBlock bytes, which the C++ node writes from `GetHash()` internal bytes. So the in-circuit leaf input for each block equals the groups of the C++ block id that HistoryArchive hashes.
6. Anchor tie: abi.rs:178-192 checks PI anchor == Rust `Frontier::genesis(gid).root()` on every verify. This pins the in-circuit leaf and one bag step to the Rust reference on live data. A divergence there would fail every aggregate (detectable), not slip through.

**Gaps.** None in this item. The node-tag gadget `c_hist_node` gets no per-verify check, only KATs (`tests/history_gadget.rs`, `history_accumulator_kats.json` consumed by `node/test/unit/consensus/history_accumulator_kat_tests.cpp`). A divergence would make the aggregate's peaks differ from native frontiers. Running `history_gadget.rs` plus the C++ KAT test would confirm or rule this out.

### C: History append and occupancy agreement

**Claim.** For every entering count n in [0, HIST_MAX_HEIGHT], appending a leaf gives identical peaks on all sides. Occupancy is bit i of the count. The root is bagged from the highest occupied slot down, seeded with `[BAG, count]`. Leaf 0 is the genesis id. The aggregate for block h exposes the frontier of count h+1. No side admits an append at n = 2^24-1.

**Steps.**
1. Append recurrence: C++ `HistFrontier::append` (history_w24.hpp:68-89), Rust `Frontier::append` (:69-84) and fold `c_hist_append` (gadgets.rs:649-669) all compute `merged = node(peak[i], carry)`, `do_merge = carry ∧ bit_i`, `do_land = carry ∧ ¬bit_i`, `peak'[i] = merge ? 0 : land ? carry : peak[i]`, and `carry_val' = merge ? merged : carry_val`. The C++ node's live archive (`HistoryArchive::Append`, the levels-based binary MMR) gives the same peaks through `FrontierAt` (peak k = level k index start>>k, high to low). This is the same MMR, and the Rust `MemStore::frontier` test proves the equivalence for counts 1..40.
2. Count source in-circuit: `new_height = condition·inner_height + 1` (canonicity.rs:1083). The entering frontier is the inner peaks (count inner_height+1 = new_height) or F_1 (count 1 = new_height at the base step). `hbits = c_hist_height_bits(new_height)` are therefore the bits of the entering count. The exposed frontier has count height+1, which matches `hist_frontier_of_pis` (`from_authenticated(peaks, height+1)`) and native `FrontierRootOfAncestry(top, H)` → `RootAtCount(H+1)` / `FrontierAt(H+1)`.
3. Bounds: `c_hist_height_gate_bits` forces canonical bits with bits 24..30 = 0, and `c_hist_append` asserts carry-out = 0, so n = 2^24-1 is unsatisfiable. The maximum appended height is 2^24-2 = HIST_MAX_HEIGHT. Native append refuses `count > HIST_MAX_HEIGHT` (C++ and Rust), so it permits count to reach HIST_MAX_COUNT. RebuildFromHeaders refuses header_count > HIST_MAX_HEIGHT+1. The two sides agree on the append domain. The node's missing block-validity cap is already filed: `node-has-no-native-cap-at-hist-max-height-aggregate-does.md`.
4. Root: C++ `root()` :91-101, Rust :87-92, fold `c_hist_root` :671-684 (select per count bit, high to low, acc[1] = count). The count is below 2^24, so the u32 and field encodings agree.
5. Genesis and F_1: native leaf 0 = `GetAncestor(0)` id (FrontierRootOfAncestry h=0, RebuildFromHeaders index 0). The fold builds F_1 = [leaf(id_initial), 0…] with id_initial pinned to the genesis table (c_pin_network_from_genesis) and checked against the node's genesis id (abi.rs:150). The anchor PI = c_hist_root(F_1, count 1) is checked against Rust `Frontier::genesis(gid).root()`.
6. Unoccupied-slot invariant (sub-leaf above): garbage cannot reach a root.

**Gaps.** None new. The direct test lane (canonicity.rs ~570) has its own history block. It is not the production VK lane and was not audited.

### D: Signing-domain pair agreement

**Claim.** For each block at authenticated height h on network N: the native tx-digest domain, the native release-batch domain, the in-circuit digest domain, the in-circuit release-batch domain and the aggregate's network PI all name the same pair (network_id(N), fork_id_at(N, h)).

**Steps.**
1. Native network: `SigningNetworkId(ChainType)` = 1/2/3 (chainparams.hpp:31-40). The Specie `ChainType` has only MAIN/TESTNET/REGTEST. The result goes to BlockCommit (:479) and to the release verifier calls.
2. Native fork and height: `Txid`/`VerifyTxSignatures` reject undesignated ids, then call `domain_limbs(net, height)` (transaction.cpp:440-490) and place limbs at digest Word limbs 8..11 (:99-102). Height = `index.nHeight` (commit graft :297) or parent+1 (DeriveCheckedEffects :2846). The release screen gets `network.domain_limbs(height)` (screen.rs:161) with the same `height` from `ApplyBlock`, and `Network::from_id` rejects unknown ids (abi.rs:688). The batch digest seed is `[DOM_BURN_BATCH, count, N0, N1, D0, D1]` (bridge_verify.rs:36-45, 67-75).
3. Block AIR: digest initial-word limbs 8,9 = `PI_NETWORK`, 10,11 = `FD_D` (block_tx24.rs:4105-4116). The FD block (4123-4176) forces a one-hot pair, `hb = PI_HEIGHT_lo + 2^16·PI_HEIGHT_hi` with 29-bit `e = hb − h_i` and `g = next − 1 − hb`. That makes the selected pair the unique row with h_i ≤ height < next, with `FD_D` = its fork limbs and `PI_NETWORK` = its network limbs. The trace-time thread-local domain only fills the witness, so a wrong ambient domain makes the proof fail (completeness), never accept.
4. Bridge AIR: batch accumulator seed limbs 2..5 = `PI_NETWORK`, `FD_D` (bridge_block24.rs:1421-1440), with the same FD constraints against its own `PI_HEIGHT` (2075-2134).
5. Fold: the block `PI_NETWORK` is equated with the fold `network` PIs (canonicity.rs:1061-1071). Those are pinned by `c_pin_network_from_genesis(id_initial)` (56-94). The block height limbs are bound to the canonical fold height (`c_bind_height_limbs`). The compressed bridge wrap exposes `[core, network, height]` (pipeline.rs:904-912), and `c_bind_bridge_domain` equates these with the block network and height whenever the block op digest is nonzero (gadgets.rs:209-233; canonicity.rs:1143-1156).
6. Node check: `verify_aggregate_impl` requires the network PIs == `network_of_genesis(node genesis id)` (abi.rs:164-177), with the fold height == node height and id_initial == node genesis.
7. Consistency of the two network sources: `network_of_genesis(node genesis)` must equal `SigningNetworkId(chain)`. Testnet `acde583e…d0b6` reversed = `TESTNET_GENESIS_ID_HEX` → Testnet(2). Regtest `7768b290…e46c` reversed = `REGTEST_GENESIS_ID_HEX` → Regtest(3). Both match `SigningNetworkId`. Mainnet is unpinned in the fold, so it fails closed. That is already filed.
8. Trace-context failure mode: no rayon or thread fan-out reads `trace_signing_domain()` in validity or fold trace generation (grep: the only spawns are in server.rs connection threads, each of which enters `FoldCore::fold`, which sets `TraceDomainGuard` from `(network_id, entering_height(prev))`). Even a wrong ambient value only costs completeness, because of step 3.

**Gaps.** None new. Observation (not filed): C++ `fork_schedule_of` maps any unknown network id to the regtest schedule (`default:` branch), while Rust `Network::from_id` returns None. Both C++ callers (`Txid`, `VerifyTxSignatures`) pre-reject unknown ids, so this is unreachable, but a future caller of `domain_limbs` without that guard would silently sign or verify under regtest's schedule.

## Issues filed

- `/workspace/audits/native-circuit/issues/plausible/agg-verifier-swap-keeps-coverage-cursors-and-latches.md` (Info, item A)

Cited, not re-filed: `node-has-no-native-cap-at-hist-max-height-aggregate-does.md` (C), `mainnet-genesis-pinned-natively-but-absent-from-fold-network-table.md` (D), `daemon-aggregate-verifier-ignores-rules-version-and-remaps-abi-rcs.md` (A, verifier selection).

## Unanchored findings

- None.

## Out-of-batch findings / out-of-scope observations

- `SeedCandidatesAfterRecovery` latches the full on-disk active chain as covered on every restart with no aggregate re-check (chainstate_manager.cpp:699-706). This is restart/state consistency (`state-consistency` audit), not native-circuit agreement.
- `ActiveAggregate` / `ActiveAggregateBytes` serve the newest held aggregate by presence, which may be an unverified local fold, to peers and RPC. Peers verify, so there is no coverage effect here. At most a peer-scoring or liveness concern (`node-liveness`).
- C++ `fork_schedule_of` default-to-regtest versus Rust `from_id` → None (see D). Unreachable today.
- Known pending rebake (fold VKs, verifier profile and fixtures predate 23/59/62) was not encountered as a blocker. Noted once as known.

## Items to add to enumeration lists

- **To `security-properties.md`**: under "Only verified aggregates count as coverage": `Verifier-change invalidation — installing a different aggregate verifier invalidates every coverage cursor, cached verification and coverage latch derived under the previous one.`
- **To `failure-modes.md`**: under "Aggregate counted as coverage without a valid verification": `Verification cache invalidated on verifier/VK change but derived coverage state (cursors, latches) is not.`; and `Verified flag inserted after an off-lock verify without re-reading the stored bytes (TOCTOU between verify and adopt).`
- **To `failure-modes.md`**: under signing domain: `Native domain helper silently maps an undesignated network id to a default schedule instead of rejecting.`
- **To `code-locations.md`**: `node/src/chainstate/chainstate_manager.cpp SeedCandidatesAfterRecovery() (lines 699-716) — latches the whole on-disk active chain into m_coverage_latched on recovery`; `prover/fold/specie-fold/src/pipeline.rs bridge_block_uniform_circuit() lines 904-912 — compressed bridge wrap PI layout [core, network, height] that c_bind_bridge_domain indexes`; `prover/fold/specie-fold/src/prove.rs TraceDomainGuard (lines 101-116)`; `prover/fold/specie-fold/src/fold_core.rs entering_height() (179-185)`.
- **To `spec-statements.md`**: none beyond those already present (`#def-histleaf`, `#def-histappend`, `#rule-histappend`, `#rule-aggproof-*`, `#def-release-batch-domain`, `#signingdomain-ids-schedule`).

## Missing from targets

- Nothing missing. A toolchain (cargo/cmake) would let the cited tests run: `prover/fold/specie-fold/tests/history_gadget.rs`, `history_height_gate.rs`, `node/test/unit/consensus/history_accumulator_kat_tests.cpp`, `node_context_tests`.

## Ambiguities / uncertainties

- Item B relies on the separate `Recursion-field Poseidon2 agreement` item for the constants and linear layers of P24. Only the structure (round counts, input layout, truncation, tags) was compared here.
- "Restored" in item A is read as restored *aggregates* (the startup restore loop), which do verify. Restored *coverage latches* on recovery do not re-verify. I treated that as restart consistency and out of scope. The coordinator may want a separate item if it should count.
