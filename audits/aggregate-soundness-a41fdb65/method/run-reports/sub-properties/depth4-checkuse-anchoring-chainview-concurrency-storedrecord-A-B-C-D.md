# Sub-property Audit Run: check-use identity, children A-D (authoritative anchoring, chain-view identity, concurrent-access consistency, stored-record authentication)

**Batch**: `security-properties.md` → Verifier input handling and node acceptance → Check-use identity across copies → l.151 (A), l.152 (B), l.153 (C, with grandchildren l.154 Verify-to-commit re-check and l.155 Verifier-state publication ordering, argued inside C and not labelled), l.156 (D).

This run used static reading only. There are no compilers, cargo, CMake, Lean or network in this container. Each open risk below names the test or fault injection that would settle it. I read the earlier runs and the issues under `issues/plausible/` as research input. Where a gap was already filed I cite it and do not re-file it. The parent "Check-use identity across copies" is ticked, but I did not rely on its composition verdict: I argued each child here against the code it names.

Known and pending (operator), recorded once and not worked on: the checked-in fold VKs, `docs/spec/verifier-profile.json` and the derived fixtures predate the 23/59/62 recursion-profile raise. Nothing below depends on which bytes end up pinned.

## Authoritative report

```
Items audited:
- A (Authoritative anchoring of equalities): argument closes. Every equality set I traced, in-circuit and native, contains one of: a circuit constant, a verified predecessor PI, the canonical fold height, a header pow-word compared externally with node-derived values, or registry state anchored to header bridgeRoot. The only floating member is the base-step initial_root, which is already filed (genesis-state-root-not-pinned-in-fold-circuit) and not re-filed.
- B (Chain-view identity): argument closes. Every aggregate verification input is a pure function of one CBlockIndex* and its immutable ancestry. Every coverage or adoption decision applies the branch relation (OnSameBranch / GetAncestor) at decision time, under cs_main, against the then-current tip or evaluated block. The serving and producer copies that select by store presence are already filed and not re-filed.
- C (Concurrent-access consistency): argument closes for aggregates (peer worker, producer top-verify, gate, receipts, light-serve) and for verifier-state publication. It does not close for the release-verify worker's verify-to-commit re-check: an rc==0 verdict computed at the snapshot height is committed at a moved tip without comparing the signing domain. That is safe only because every fork schedule has one entry. Filed as Info: release-admission-commits-snapshot-height-verdict-on-stale-tip. The producer's commit-before-verify is already filed (producer-stores-and-folds-on-unverified-aggregates).
- D (Stored-record authentication): argument closes for every acceptance-relevant read: block bodies on connect, reconstruct and admission (payloadRoot), block-index entries (self-hash, genesis hash, tip stateRoot), history nodes (rebuilt from headers), bridge state (tip bridgeRoot), producer replica (header stateRoot), gate aggregate reads (full re-verify). The aggregate store has no framing by design and relies on "every reader verifies". The readers that break that assumption (fold input, Cov, serving) are already filed and not re-filed.
Items deferred:
- none
Items skipped:
- none
```

**Items audited** (readback):
- A (Authoritative anchoring of equalities): closes. Equality census in A.2 below. Known floating member: `initial_root` (filed).
- B (Chain-view identity): closes. Inputs come from `DeriveAggVerifyInputs(A)` / `VerifyAggregateForAncestor(A)`. Decisions come from `CoverageForBranch` / `NoteAggregateAdopted` / `UpdateForReorg` under `cs_main`.
- C (Concurrent-access consistency): aggregate side closes; release-worker verify-to-commit has a gap (filed, Info).
- D (Stored-record authentication): closes apart from already-filed aggregate-store readers.

**Items deferred**: none.

**Items skipped with reason**: none.

## Sub-leaves identified

- Inside A: `In-circuit carried-value anchoring` (each carried PI is connected to the verified inner proof's PI under a `condition` mux whose base branch is a constant or genesis-table value). **Closes**, except `initial_root` (filed).
- Inside A: `Class-copy anchoring` (one proof target `p` verified under a mux of baked constant class VDs; preprocessed commitment equal to the selected baked constant; `Σ sel = 1`). **Closes.**
- Inside A: `Cyclic verifier-data anchoring` (inner VD equal to the current VD in-circuit, anchored only by the native `check_cyclic_proof_verifier_data` against the pinned key). **Closes at the external verifier.** Fragility already filed as `native-cyclic-vd-pin-check-has-no-negative-evidence`.
- Inside A: `Native equality anchoring` (re-adopt `now_held == held_agg`, release worker `cur_rw == job.reg_words` / `cur_anc == job.live_anchor`, release screen param/registry equalities, producer `anchor_after == anchor`, trailing-replica root == header stateRoot). **Closes.** Each set contains a verified object, live bridge state anchored to header bridgeRoot, or a header field.
- Inside B: `Verification-input immutability` (header, nHeight, nChainWork, genesis ancestor of a `CBlockIndex*` are set once in `AddToBlockIndex` and never freed or mutated). **Closes.**
- Inside B: `Decision-time branch evaluation` (verdicts keyed by block pointer; branch relevance evaluated at read time). **Closes.**
- Inside C: `Aggregate verify-to-commit` (off-lock verify, then adopt under `cs_main` only on a fresh write or a byte-equality / flag re-check; the inputs are immutable per A, so no tip re-check is needed). **Closes.**
- Inside C: `Release-batch verify-to-commit` (Phase B at the snapshot height, Phase C at the live tip). **Fails** on the signing-domain input; safe by accident (filed, Info).
- Inside C: `Single-writer serialisation of the aggregate store` (`Write` uses a fixed `<id>.agg.tmp`; both writers hold `cs_main`). **Closes.**
- Inside C: `Verifier-state publication ordering` (grandchild). **Closes.** See C.4.
- Inside D: `Aggregate-store reader discipline` (the store comment declares that every reader verifies). **Fails** for three readers, all already filed.
- Inside D: `Block-body read authentication` (frame SHA-256 only in `ReadBody`; payloadRoot on connect, reconstruct and admission; witness reads authenticated transitively in-circuit or by bridgeRoot). **Closes** for acceptance.

## Context loaded

- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE; `context/specie/TARGET.md`; `missing.md`; `security-properties.md` (header and l.120-166).
- failure-modes: l.395-468 (verdict reuse; external verifiers; "Binding and anchoring gaps across copies"; coverage evidence; "Concurrent execution …" block; crash/restart block); l.196-199, l.228-231, l.297-298.
- spec-statements: `#phs-*` (l.543-600), `#fpsm-*` (l.633-677: cov derivation, verified-only, I1, I5, I7, I8, 7b pinned snapshot, stale bundle), `#orch-o1`, `#orch-o3`, `#orch-submit-*`, `#orch-r1`, `#rr-stored-aggregates-reverify`, `#rr-history-archive-authenticated`, `#rr-body-read-no-payload-check`, `#reorg-effects-agg-cursor`, `#dwo-*`, `#body-wire-*`.
- Prior runs read as research: `depth3-proofonly-verifiedbytes-keyinstance-commitenc`, `depth1-forkint-extbind-checkuse-gating`, `depth2-advisory-histencoding-archivebranch-keypin` (archive branch consistency), `depth3-advisory-blockpi-wrapper-equalities` (equality census D), `depth4-advisory-height-carryforward-keypin`, `depth4-advisory-classsel-weld-dummy`, `depth2-advisory-witnessauth-pow-cumwork`. Issues: `genesis-state-root-not-pinned-in-fold-circuit`, `producer-stores-and-folds-on-unverified-aggregates`, `aggregate-serving-selects-by-store-presence-not-verification`, `native-cyclic-vd-pin-check-has-no-negative-evidence`, `specied-links-two-cblockindex-and-cblockheader-definitions`, `release-screen-abi-runs-under-process-fri-mode-defaulting-to-dev`.
- Code read in this run:
  - `node/src/node/node_context.cpp`: Startup gate and restore (545-575, 770-830), body reads (3153-3190), confirmed-chain reads (3318-3836), payload checks (3843-3977), verifier setters (3979-4080), coverage and verdict machinery (4081-4480), `VerifyStoreAggImpl` (4481-4610), erase/commit/accept (4612-4683), producer (4686-5004), `UpdateForReorg` (5066-5177), receipts (5197-5332).
  - `node/src/node/node_producer_env.hpp` (all); `node/src/consensus/fold/producer_driver.cpp` (all); `node/src/consensus/fold/prover_client.cpp` (585-640, 735-830); `node/src/node/init.cpp` (415-640).
  - `node/src/chainstate/{aggregate_store.hpp, aggregate_store.cpp, block_manager.cpp 25-60, chain_persistence_graft.cpp 60-200, body_store.cpp 138-185}`; `node/src/node/history_accumulator.hpp` (30-80).
  - `node/src/mempool/release_admission.cpp` (1-20, 270-440, 730-975); `node/src/mempool/release_mempool.cpp` (140-200); `node/src/consensus/bridge_release_gate.hpp` (63-84).
  - `node/src/p2p/net_processing.cpp` (3225-3250, 3336-3440); `node/src/rpc/light_serve.cpp` (survey).
  - `prover/fold/specie-fold/src/{config.rs 165-235, pipeline.rs 1125-1155, native.rs 295-330, screen.rs 85-170, canonicity.rs 640-715, 830-850, 990-1060, server.rs grep}`; `prover/validity/src/signing_domain.rs` 1-53.

## Argument summary

### A. Authoritative anchoring of equalities (l.151)

**Claim (strongest reading).** For every check that some values are equal to one another, at least one member of the set must be tied to an authoritative value: a circuit constant, a pinned key or genesis value, the node's header-derived value, or a verified predecessor's PI that is itself anchored inductively. This covers in-circuit equalities (class copies, carried values, witness copies) and native ones (re-adopt byte equality, release worker re-checks, release screen param equalities). Otherwise the whole set floats and the prover picks it (AUDIT-GUIDE §8). Adversary: a prover choosing every witness and PI, and a peer choosing proof bytes.

**A.1 The external anchors.** `verify_aggregate_impl` (abi.rs ~104-195, re-read in prior runs and spot-checked here through its callers) compares the following against values derived by `DeriveAggVerifyInputs` (node_context.cpp:4360-4378) or the pins:
- PI[0..12) with the node constant `RGenesisStateRootBytes()`;
- PI[12..24) with the stateRoot of the index header;
- PI[24..40) with the genesis id from `A->GetAncestor(0)`;
- PI[40..56) with `pow_hash` of the 292 index-header bytes;
- PI[56..72) with `nChainWork(A) − nChainWork(genesis)`;
- PI[72] with `A->nHeight`;
- the network with `network_of_genesis(gid)`;
- the history anchor with `Frontier::genesis(gid).root`;
- the cyclic VD with the pinned key (`check_cyclic_proof_verifier_data`).

These anchor every PI equality class that leaves the circuit.

**A.2 In-circuit equality census.** For each set: the members, then the authoritative member.
1. *Class copies* (canonicity.rs:688-710, 837-847).
   - Members: one proof target `p`, replicated as `class_blocks` (`resize(.., p)`), and `Σ sel·p.public_inputs[j]`.
   - With `Σ class_sel = 1` (l.706-711, connected to `one`) and every sel safe-bool, the mux is the identity, so there is no second copy to diverge.
   - `p` is verified under `lab_selected_block_key`, a select-tree over `constant_verifier_data` of the baked class VDs (l.649-668).
   - Its last 8 PIs (the preprocessed commitment) are connected to `Σ sel·canonical_preproc[i]`, constants (l.837-847).
   - **Anchor:** the baked constants, which the pinned fold VK fixes.
2. *Carried values* (l.1036-1060).
   - The state root follows `initial_root ≡ inner_initial` and `r_in = condition ? inner_latest : initial_root`, then `r_in == old_root` (the block AIR's entering root).
   - Q follows the same shape with `q_initial` and `ring_q`.
   - The id follows the same shape with `id_initial` and the header hashPrev pow-word.
   - In the recursive branch the anchor is the verified predecessor's PI, verified by `conditionally_verify_cyclic_proof_or_dummy` under the shared cyclic VD.
   - In the base branch:
     - `q_initial` is asserted equal to the constant `q_genesis_at(ring_depth)`;
     - `reg_initial` and `null_initial` equal genesis constants;
     - `id_initial` is pinned by `c_pin_network_from_genesis` to a pinned genesis id, and externally to the node's genesis;
     - base fee, payload and load are constants.
   - **Gap (known):** `initial_root` is only `register_public_inputs`'d. Its anchor is the external PI[0..12) check alone. Already filed as `genesis-state-root-not-pinned-in-fold-circuit` (Info) and not re-filed. Every in-tree verifier performs the external check (`verify_aggregate_impl` is the single core, reached by the in-process, daemon and receipt verifiers).
3. *Cyclic verifier data.*
   - `add_verifier_data_public_inputs` makes the VD a PI. The inner proof's VD is connected to it inside `conditionally_verify_cyclic_proof_or_dummy`. Within the circuit, then, the two VD copies are only equal to each other.
   - **Anchor:** the native `check_cyclic_proof_verifier_data(&proof, &vk.verifier_only, &vk.common)` against the pinned `FOLD_VK`, which is digest-checked at startup (`CheckFoldVkDigest`) and on every daemon verify-socket (re)connect (`CheckVerifyVk`, prover_client.cpp:617-619, 805-818).
   - This is the plonky2 cyclic-recursion design. The lack of negative evidence is already filed (`native-cyclic-vd-pin-check-has-no-negative-evidence`).
4. *Witness copies*: bundle paths, ring slot opening, matured preimages, registry and nullifier splices.
   - Each is opened in-circuit against `r_in`, `q_in` or the bridge aggregate's entering roots, and those are set 2 above.
   - The earlier run (`depth2-advisory-witnessauth`) closed this. I re-checked the `q_in == ring_q` and `r_in == old_root` connections above.
   - **Anchor:** carried roots, hence set 2.
5. *Header-word copies.*
   - The pow-words (stateRoot, ringRoot, executionRoot, bridgeRoot, baseFee, rulesVersion, hashPrev) are welded to block-AIR outputs, carried values or constants.
   - The id they hash to is compared externally with `pow_hash(index header)`. **Anchor:** the node's header.
6. *Height.*
   - `new_height = condition·inner_height + 1`, canonically decomposed, then used for ring slot, salts, emission and the history append (prior runs).
   - **Anchor:** the external PI[72] == `A->nHeight`, plus induction from the constant 1.

**A.3 Native equality census.**
- `VerifyStoreAggImpl` re-adopt (node_context.cpp:4546-4556).
  - `now_held == held_agg`: `held_agg` was just verified against `DeriveAggVerifyInputs(A)`.
  - Flag re-check: the flag is set only after verification against the same inputs.
  - **Anchored.**
- Peer write (4593-4595): `held == agg`, where `agg` was just verified. **Anchored.**
- Release worker (release_admission.cpp:840-860): `cur_rw == job.reg_words` and `cur_anc == job.live_anchor`.
  - The live side is the node's bridge state. At startup `BridgeRoot(bd_tip) == tip->bridgeRoot` (node_context.cpp ~808-816); if it disagrees the state is rebuilt from the chain.
  - The release screen also requires `chain_id == chain_id_12(params)` and `params.vk_commit == reg.vk_commit` / `params.burn == reg.burn`. The registry key is therefore tied to the witness parameters, which are committed under bridgeRoot.
  - **Anchored.**
- Producer `anchor_after == anchor` (node_producer_env.hpp:139-141). This is a consistency guard between two reads of the active chain. It is not a soundness anchor and does not need one, because the fold re-binds everything in-circuit.
- Trailing replica.
  - `m_producer_trailing->Root() == header stateRoot` at restart (node_context.cpp:4028-4041).
  - `trailing_view.Root() != parent_state_root` → BundleStale (witness_emitter.cpp:385).
  - The revert and catch-up compare against `StateRootByHash` (producer_trailing l.93-94, 149-161).
  - **Anchored to the header.**

**Failure-mode cross-check.** l.415 ("checked equal to each other but never to the authoritative value"): passes for every set except `initial_root` (known). l.196 (witness taken as given): passes. l.183 (component key choosable): class keys are constants; release keys are witnessed but commitment-equated to the registry (prior run). AUDIT-GUIDE §9 neighbour: "anchored, but only outside the proof". `initial_root` and the cyclic VD are both of this kind. That matters to proof-only consumers and is proposed as a failure-mode addition below.

**Confirming tests (none exist).**
- Fold a height-1 block with `r_genesis = R* ≠ R_genesis`. The fold must prove (today) and `verify_aggregate_impl` must return rc 5. This confirms that the anchor is external only.
- Fold with `class_sel` two-hot. The build must fail at `sel_sum == one`.

### B. Chain-view identity (l.152)

**Claim.** For every aggregate verification, the inputs (tip header bytes, height, cumulative work, genesis id and root, rules version and key) and the coverage, adoption or serving decision the verdict supports must refer to the same block and the same branch. A reorg between deriving the inputs and using the decision must not combine a verdict for block A on branch X with a decision about branch Y, unless A is on Y. Adversary: a peer timing AGGPROOF delivery against blocks and headers that trigger reorgs, including a miner with real PoW.

**Positive argument.**
1. *The inputs are a function of a block pointer only.*
   - `DeriveAggVerifyInputs(A)` and `VerifyAggregateForAncestor(A)` (node_context.cpp:4360-4400) read `A->GetBlockHeader()`, `A->rulesVersion`, `A->nHeight`, `A->nChainWork` and `A->GetAncestor(0)`.
   - In `BlockManager::AddToBlockIndex` (block_manager.cpp:33-57) these are set once at insertion: nHeight and nChainWork from `pprev`, header fields from the header. The entry lives in a node-stable map and is never erased (no `m_block_index.erase` in the tree).
   - On load, `chain_persistence_graft.cpp:65-75` recomputes the hash of every disk entry and drops mismatches. `AddToBlockIndex` then recomputes nChainWork from the parent.
   - The inputs therefore do not depend on the active chain at all. They are the same whenever, and under whatever view, they are derived.
2. *The verdict is keyed by the same pointer and bytes.*
   - `m_agg_verified_ancestors` is a set of `const CBlockIndex*`, `GUARDED_BY(cs_main)`.
   - The store is keyed by `A->GetBlockHash()`.
   - A verdict says "these bytes are a valid aggregate for A". That is a fact about A's own ancestry, valid on any view.
3. *Every decision evaluates the branch at decision time, under `cs_main`.*
   - Gate: `AggproofVerdict(block)` (4217-4294) uses `CoverageForBranch(block)`, which applies `OnSameBranch(m_agg_active, block)` and `OnSameBranch(m_agg_acquiring, block)` at read time. The slow path walks `block->GetAncestor(h)`, so candidate aggregates are by construction on the evaluated block's branch.
   - Adoption: `NoteAggregateAdopted(A)` (4088-4114) compares A with the current `ActiveTip()` and `BlockingBranchRef()` under the lock held by the caller. The callers are `VerifyStoreAggImpl` second lock (4557-4559, 4597-4599), producer second lock (4919-4924), and gate (4254, 4265).
   - Reorg: `UpdateForReorg` (5113-5127) keeps `m_agg_active` only if it is `OnSameBranch` with `new_tip`. It promotes `m_agg_acquiring` only if that is `OnSameBranch` with `new_tip`. Otherwise it re-selects from flagged (verified) ancestors of `new_tip`.
4. *Off-lock interleavings.* `VerifyStoreAggImpl`, the producer top-verify and `LatestAggregateTip` all derive inputs under one lock acquisition and decide under a later one. By (1) and (2) the verdict is still exactly the verdict for A at the second acquisition, and by (3) the decision then applies it to the then-current branch. Spec `#phs-r4-verify-own-header-tree` and `#fpsm-cov-derivation` / `#fpsm-restart-and-reorg-rederive` ask for this behaviour (branch-relative, re-derived on reorg).
5. *Receipts.*
   - `VerifyServedHistoryReceipt` (5283-5332) names one tip hash. The count is that tip's height + 1. The archive check is `leaf(count−1) == leaf(tip)` (prior run). The claim header is `tip->GetAncestor(h)`. `VerifyHistoryReceiptForTip` derives inputs from the same tip and re-verifies the aggregate stored under that hash.
   - Every component refers to the one tip.

**Gaps (already filed, not re-filed).**
- Serving (`ActiveAggregateBytes`, `ActiveAggregate`, `HeldAggregateForBlockHex`) selects by store presence along the tip ancestry, so the served object can be unverified. That is `aggregate-serving-selects-by-store-presence-not-verification`. It is not a view mismatch: hash, height and bytes are mutually consistent.
- Producer `Cov()` and relay are presence-based (`producer-stores-and-folds-on-unverified-aggregates`).

**Failure-mode cross-check.**
- l.441 (inputs from one view, decision on a reorged view): excluded by (1)+(3).
- l.442 (acquiring promoted to the wrong branch): excluded by the `OnSameBranch(m_agg_acquiring, new_tip)` guard.
- l.443 (store keyed by a non-unique value): the key is the block hash, which commits to the whole header. Network and ruleset are bound through the id and `FoldVkFor(rulesVersion)`.
- l.444 (in-flight fold committed across a reorg): the commit is keyed by the block wire's header hash and is never counted without a later verify (gate or flag), apart from the filed `Cov()` presence.
- l.445 (adoption vs active cursor): `NoteAggregateAdopted` is branch-relative.

**Residual (not filed).** `LatestAggregateTip` may pick a tip that is reorged out between selection and serving. The receipt is then true relative to that tip and verified against its aggregate. Invariant I20 (branch-current serving) belongs to the ticked sibling l.143 and is noted there.

**Confirming tests (none exist).**
- `VerifyStoreAggImpl` with a hook after the off-lock verify that reorgs A off the active chain. Expect A to be flagged and stored, `m_agg_active` unchanged, and `m_agg_acquiring` set only if A is on the best-header branch.
- Reorg back. Expect `UpdateForReorg` to re-select A from the flagged set.

### C. Concurrent-access consistency (l.153) and grandchildren (l.154, l.155)

**Claim.** For each background or parallel worker, the inputs, verdict, store entries and archive state it uses must be read under the same lock or snapshot as the chain view they are checked against and the decision they feed. The workers are: P2P message handler (aggregate admission), release-verify worker, producer thread and prover-daemon client, history worker, light-serve and RPC HTTP workers. Each asynchronous verification must be committed only after re-checking every input it depended on (l.154). Every flag and lazily initialised verifier state must be published only after what it guards, and initialised under the designated parameters (l.155). Adversary: concurrent peers and RPC callers timing requests against connect, disconnect, reorg and restart.

**C.1 Aggregate workers.**
- *Writers.* Exactly two production writers exist: `VerifyStoreAggImpl` (msghand thread) and `CommitAggregate` (producer thread). The erase path is `EraseProvablyBadAggregateAt` (gate, under `cs_main`). All three hold `cs_main` (4579-4590, 4637-4660, 4623-4634). A grep finds no other `->Write`/`->Erase` caller. `AggregateStore::Write` uses a fixed `<id>.agg.tmp` and renames atomically (aggregate_store.cpp:36-80), so serialising writers under `cs_main` is what prevents tmp-file collisions. Readers off the lock (light-serve via `HeldAggregateForBlockHex`, receipts, `LatestAggregateTip`) see an old or new whole file, never a torn one.
- *Verified flag.* `m_agg_verified_ancestors` is `GUARDED_BY(cs_main)`.
  - It is set only right after a verification of the bytes then present: by the gate (same lock hold); by `VerifyStoreAggImpl` after `Write`, or after `held == agg` / `now_held == held_agg`; by the producer top-verify; at the startup restore.
  - It is cleared by `CommitAggregate` and `EraseProvablyBadAggregateAt` under the same lock as their write, and by `SetAggregateVerifier`.
  - The producer top-verify (4908-4924) flags `idx` without re-reading. Between its off-lock verify and its re-lock, the only possible mutations are:
    - `EraseProvablyBad`, after which `Has` is false and the fast path needs `Has`;
    - a peer `Write`, which needs `!Has` plus its own successful verify;
    - `CommitAggregate`, which only the producer thread itself calls.
    
    The flag therefore never covers unverified bytes. **Closes.**
- *Gate.* `AggproofVerdict` reads, verifies and flags under one `cs_main` hold (4248-4271). With `-prove`, verification goes over the daemon verify socket under `m_verify_mu` while `cs_main` is held. That is liveness-relevant only.
- *P2P.* Aggregate messages are handled on the single msghand thread (net_processing.cpp:3359-3396). The only cross-thread race is with the producer, covered above.
- *History worker.* The archive is mutated only inside `HistoryService::Drive` under `m_mtx`, against a captured `CBlockIndex*` ancestry (node_context.cpp:4752-4778). Serving uses `try_to_lock` on the same mutex (prior run, re-read `NotifyHistory`/`DriveHistoryOnce` here). **Closes.**
- *Light-serve.* `light_serve.cpp` keeps only a rate-limit mutex and forwards to RPC handlers, each of which takes `cs_main` inside `NodeContext`. It does not verify, and selection is presence-based (filed).

**C.2 Verify-to-commit re-check (l.154).**
- *Aggregates.*
  - In `VerifyStoreAggImpl`, every verification input is a pure function of A (B.1). The verifier instance cannot change after init (C.4).
  - At commit under the second lock it re-checks the byte identity of the store entry (`!Has → Write` or `held == agg`; readopt `now_held == held_agg` or flag still present). The tip is not an input. The adoption decision reads the live tip (B.3).
  - A rejected or unavailable verdict caches nothing: `AGG_ALREADY_HELD` is returned without a flag, and rc≠0 writes nothing.
  - **Closes.**
- *Producer.* `DriveToTarget` → `NodeProducerEnv::Commit` → `CommitAggregate` stores daemon output before any node-side verification (node_producer_env.hpp:158-166; producer_driver.cpp:66-79). This violates `#fpsm-verified-only`. **Already filed** (`producer-stores-and-folds-on-unverified-aggregates`, Info). I re-checked it here, and it is not re-filed. Soundness of the next fold rests on the in-circuit predecessor check.
- *Release batches.*
  - Phase A (release_admission.cpp:281-396) snapshots tip, registration words and anchor.
  - Phase B verifies off-lock at `snap_tip_height + 1` (756-757).
  - Phase C (783-927) checks `stale_tip` only when `rc > 0` (791-799). When `rc == 0` it re-checks ramp, registration, registration words, anchor (re-verifying once on a change), nullifiers, `CheckRelease(tmp, next_h)` and balance at the live tip. It then inserts the batch with `admission_tip_hash = cur_tip_hash`.
  - The proof verdict depends on height through two inputs: `check_release_amount(height)` (re-checked natively by `CheckRelease`, bridge_release_gate.hpp:63-84) and `network.domain_limbs(height)` (screen.rs:161). **The second is not re-checked.**
  - `ReleaseMempool::RevalidateAgainstTip` (release_mempool.cpp:146-200) has the same shape across tip changes.
  - The gap is safe by accident: every network's `fork_schedule()` is `[(0, 0)]` (signing_domain.rs:33-39), and connect re-verifies (bridge_state.cpp ~683).
  - **Gap filed:** `release-admission-commits-snapshot-height-verdict-on-stale-tip` (Info). This matches failure mode l.457 verbatim.
- *Receipts and `LatestAggregateTip`.* These re-verify on every use, with inputs derived under the lock and bytes read off-lock by the same hash. Nothing is cached. **Closes.**

**C.3 Restart interleavings.**
- `m_agg_verified_ancestors`, `m_agg_active` and `m_agg_acquiring` start empty. The restore re-verifies (node_context.cpp:783-800).
- The release admission reject caches are in memory only.
- The history archive is rebuilt from headers (`Recover`, history_accumulator.hpp:42-75).
- The producer replica is checked against the header stateRoot at `BuildProducerEnv` (4028-4041), which runs after `Startup` (init.cpp:556-560).
- P2P, RPC and light-serve start after `Startup` and after `BuildProducerEnv` (init.cpp:565-620).
- No verdict crosses a restart. **Closes.**

**C.4 Verifier-state publication ordering (l.155).**
- *C++ side.*
  - `m_agg_verifier` (plain pointer), `m_release_verifier`, `m_history_verifier`, `m_aggproof_enforce` (plain bool) and `m_require_release_verify` are written only in `init.cpp` (363, 499-536) before `Startup()` and before any worker thread is created.
  - The producer starts at `KickProducerToTip` after Startup. P2P and RPC start later still.
  - Thread creation is a happens-before edge, so every worker observes the final values. No runtime setter is reachable: `SetAggregateVerifier` and `EnableMockVerifier` are called only from `init.cpp`, and the mocks are refused off regtest.
  - `SetAggregateVerifier` clears the verified set under `cs_main` and then swaps the pointer outside it. That ordering would be the l.459 failure mode if the function were ever called at runtime. Today it is init-only (fragility, noted below).
  - `m_agg_store_epoch` and `m_agg_gap_epoch` are relaxed atomics, but every write (4582, 4628-4629, 4658) and every memo read (4422, 4455) happens under `cs_main`. The gap epoch is read off-lock by `Cov()`, which is presence-based anyway (filed).
  - `m_coverage_retry_armed` is only a retry hint.
- *Rust side.*
  - `FOLD_FRI_OVERRIDE` is a SeqCst `AtomicU8` set by CAS (config.rs:173-191). `SelectAndAssertReleaseFriMode` runs in `init.cpp:428-431` before any verifier is installed.
  - `fri_params()` freezes the mode on first use (211-226).
  - `canonical_batch_burn_common()` re-reads `active_fri_mode()` on every call and memoizes per mode branch (pipeline.rs:1130-1151).
  - `OnceLock` gives the cached circuit data acquire/release publication.
  - `verify_aggregate_impl` reads no global (prior run).
  - In the daemon, the prover, and with it `set_fri_mode` (fold_core.rs:242), is built before the `vk_cached` Arc and before the verify threads are spawned (server.rs:343-383).
  - The release-screen ABI used without the FRI setter is already filed (`release-screen-abi-runs-under-process-fri-mode-defaulting-to-dev`).
  - **Closes.**

**Failure-mode cross-check** (l.455-462):
- l.455 (inputs under one acquisition, verdict under another): passes for aggregates by input immutability. Fails for release batches on the domain input (filed).
- l.456 (workers read the store mid-mutation): rename is atomic and writers are serialised.
- l.458 (relaxed flags): passes, as all flags are set at init.
- l.459 (verifier replaced non-atomically): passes today because the swap is init-only. Noted as fragility.
- l.457: filed.
- l.460 (several commit paths): the release worker is a single thread draining RPC then P2P. Reorg resubmission goes through the same queue (`SubmitFromReorg`). Aggregates have two writers, both under `cs_main`.
- l.461 (pooled entries retained without proof re-run): this is the same root as the filed issue, and is included in it.
- l.462 (engine read outside the lock): producer reads go through `cs_main`-taking accessors and are re-validated by `anchor_after == anchor` and root checks.

**Confirming tests (none exist).**
- Release worker: a mock `ReleaseVerifier` that blocks in Phase B while the tip advances, under a test schedule with a second `fork_id`. Expect admission today (see the issue).
- Aggregates: a hook in `VerifyStoreAggImpl` between verify and re-lock that runs `CommitAggregate(ancestor, other)`. Expect no flag (re-adopt) or `adopt == false` (peer path).
- A TSan run of `node_context_tests` with concurrent `gethistoryproof` / `/light/aggregate` against a producer and a reorg driver.

### D. Stored-record authentication (l.156)

**Claim.** Every record read back from a store and then relied on must be authenticated against the header (or the aggregate's verified statement) on every path where it can affect activation, coverage, fold input or served attestation. A frame hash, store marker or key stored alongside the record does not count. Records in scope: block bodies, witness inputs, aggregates, index entries, history nodes and side stores. Adversary: whatever a peer can cause to be written, plus crashes. Hostile local disk writers are out of model.

**Positive argument, by store.**
1. *Block bodies.*
   - `BodyStore::ReadBody` checks magic, length and the trailing SHA-256 only (body_store.cpp:138-163). The spec says so explicitly (`#rr-body-read-no-payload-check`).
   - Relied-on paths:
     - connect with a pending body: `VerifyPendingPayload` → `DeriveCheckedEffects` checks payloadRoot, ringRoot, executionRoot and baseFee against the index (3843-3879).
     - reorg reconnect: `ReconstructConnectPayload` reads the durable body and applies the same `DeriveCheckedEffects` (3949-3977). This satisfies `#orch-r1-reconstruct-from-durable-body`.
     - admission verdict: `VerifyBlockRootsForAdmission` checks payloadRoot of the block and of every maturity-window ancestor (3881-3937).
   - Ancestor bodies read inside `DeriveV9Transition` and `RequiredBaseFee` are authenticated transitively by the ringRoot and baseFee comparison with the header.
   - Producer witness reads (`BlockWireByHash`, `GetConfirmedPlacedEffectsByHash`, `GetConfirmedRingWitnessByHash`: 3368-3546, 3818-3836) are not payloadRoot-checked. They are fold witnesses, and the circuit authenticates them against carried roots and header pow-words (A.2 sets 4-5). A wrong body therefore yields a failed fold, never a false statement (spec: the aggregate does not attest the body).
   - Bridge witness: the retained snapshot or the replay is compared with the parent header's bridgeRoot (3714-3762).
   - **Closes for acceptance.**
2. *Block-index entries* (chain_persistence_graft.cpp:65-130).
   - Each entry must hash to its key.
   - The tree is rebuilt from the pinned `expected_genesis_hash`.
   - The tip pointer must match the tip header's height and stateRoot.
   - The `nStatus`/`nFile`/`nDataPos` sidecar fields are not authenticated. A wrong position would only make a correctly framed foreign body readable, and every acceptance path above re-checks payloadRoot.
   - **Closes.**
3. *History nodes.* `HistoryAccumulator::Recover` always rebuilds the archive from header ids. It compares the stored prefix only to decide whether to rewrite, and never installs stored nodes (history_accumulator.hpp:42-75). This satisfies `#rr-history-archive-authenticated`. **Closes.**
4. *Bridge state* (node_context.cpp:803-830). The durable binding must match the tip hash, the tip height, and `BridgeRoot(bd_tip) == tip->bridgeRoot`, recomputed from the stored registry and nullifier roots. Otherwise the state is rebuilt from the chain. **Closes.**
5. *Producer replica.* Root == header stateRoot at restart (4028-4041), before every bundle (witness_emitter.cpp:385), and after revert and catch-up (producer_trailing). **Closes.**
6. *Aggregates.*
   - The store has no framing by design. Its header comment says "a corrupt read fails specie_verify_aggregate and is re-sourced" (aggregate_store.hpp:7-8). That is a load-bearing assumption that every reader verifies (AUDIT-GUIDE §11).
   - Readers that do verify:
     - the gate (`AggproofVerdict` 4260-4262);
     - restore (783-800);
     - re-adopt (4538);
     - producer top-verify (4917);
     - `LatestAggregateTip` (5217-5219);
     - receipts (5260-5277).
   - The gate's fast path (flag ∧ `Has`) relies on the flag invariant from C.1.
   - Readers that do not verify, all **already filed**:
     - fold input `prev_agg` (node_producer_env.hpp:109-113) and `Cov()` presence (55-77): `producer-stores-and-folds-on-unverified-aggregates`;
     - serving (`ActiveAggregate`, `ActiveAggregateBytes`, `HeldAggregateForBlockHex`) and `CoverageHeight` presence: `aggregate-serving-selects-by-store-presence-not-verification`.
7. *Production-compiled test writers.*
   - `BodyStore::TestOverwriteBody` (body_store.cpp:165-182) writes a correctly framed record. It is not gated by `SPECIE_TEST_SEAMS` and has no production caller; its only caller is `reorg_sim_tests.cpp:1420`.
   - `ReplaceBridgeSnapshotForTest` is gated by `SPECIE_TEST_SEAMS`.
   - Neither can be reached by an adversary (fragility, below).

**Failure-mode cross-check.**
- l.416 (integrity checked against a co-stored digest while a hook or writer can replace a record): bodies pass on every relied-on path; the hook is unreachable.
- l.229 (fold block wire from a frame-checked body): present, but authenticated in-circuit, so it does not violate the aggregate property.
- l.297 (persisted history used without re-authentication): passes.
- l.467-469 (recovery trusting the store's own tip record, index entries not hashed to the key, side stores accepted on a stored binding): passes. The tip record is checked against the index header's stateRoot, entries are hashed to their keys, and bridge state is recomputed against bridgeRoot.

**Confirming tests (none exist).**
- Use `TestOverwriteBody` to replace an active block's body with another correctly framed body, then force a reorg-back reconnect. Expect `ReconstructConnectPayload` → `Mismatch`. Then drive the producer at that height and expect `BundleStale` or a fold failure, never a committed aggregate that verifies.
- Corrupt one `<id>.agg` (one byte) and restart. Expect the restore to skip it. Then call `/light/aggregate`: it serves the corrupt bytes (known issue).

## Issues filed

- `/workspace/audits/aggregate-soundness/issues/plausible/release-admission-commits-snapshot-height-verdict-on-stale-tip.md` (Info; C, grandchild Verify-to-commit re-check)

Cited, not re-filed: `genesis-state-root-not-pinned-in-fold-circuit` (A), `native-cyclic-vd-pin-check-has-no-negative-evidence` (A), `producer-stores-and-folds-on-unverified-aggregates` (B, C, D), `aggregate-serving-selects-by-store-presence-not-verification` (B, D), `release-screen-abi-runs-under-process-fri-mode-defaulting-to-dev` (C.4), `specied-links-two-cblockindex-and-cblockheader-definitions` (B.1: the immutability argument assumes one `CBlockIndex` layout).

## Unanchored findings

None.

## Out-of-scope observations (not filed)

- `SetAggregateVerifier` (node_context.cpp:3979-3985) clears the verified set under `cs_main` and then swaps `m_agg_verifier` outside the lock. `m_agg_verifier` is a plain pointer read off-lock by the msghand and producer threads. Today it is called only from `init.cpp` before any thread starts, so it is safe. A future runtime key or verifier reload through this setter would reproduce failure mode l.459. Fragility only.
- `BodyStore::TestOverwriteBody` is compiled into production without a seam guard. It is unreachable, and acceptance paths re-check payloadRoot.
- `ProverClient::Verify` dumps verify inputs to disk when `SPECIE_FOLD_DUMP3` is set (prover_client.cpp:747-775), in production code. This is a debug path, not a soundness issue.
- `VerifyStoreAggImpl`: when the held entry is an unverified producer output that fails re-verification, a peer's valid aggregate for that ancestor is dropped as `AGG_ALREADY_HELD`. This is liveness, and was already noted in a prior run.

## Items to add to enumeration lists (proposals only; not applied)

- **To `security-properties.md`**:
  - Under l.151: `External-only anchors are recorded and replicated — every aggregate PI whose authoritative tie exists only in the external verifier (base-step initial_root, cyclic verifier data) is listed in the profile and enforced identically by every entry point and proof-only consumer.`
  - Under l.153 / l.154: `Height-derived proof inputs re-checked at commit — every asynchronous verdict whose statement depends on the commit height (signing domain via fork_id, release amount schedule) is recomputed or compared at the commit height, including on pooled-entry revalidation.`
  - Under l.156: `Store reader discipline — every reader of a store declared "self-verifying" (aggregate store) verifies before relying, and the declaration is enforced by an API that returns only verified bytes.`
- **To `failure-modes.md`**:
  - Under l.415: `Equality anchored only outside the proof (external verifier check), so the aggregate as a standalone object floats on that value for any consumer that omits the check.`
  - Under l.457: `Asynchronous verdict committed after a tip change that crosses a fork_id activation, so the proof was checked under the previous signing domain; safe only while the fork schedule has a single entry.`
  - Under l.416: `Block-index sidecar fields (file position, status) not authenticated, so a misdirected position yields a different but correctly framed body on paths that do not re-check payloadRoot.`
- **To `code-locations.md`**:
  - `node/src/mempool/release_admission.cpp` `ReleaseAdmission::ProcessJob` (731-975): Phase C re-check set, and the `stale_tip` use limited to `rc > 0`.
  - `node/src/mempool/release_mempool.cpp` `ReleaseMempool::RevalidateAgainstTip` (146-200).
  - `prover/validity/src/signing_domain.rs` `Network::fork_schedule` / `domain_limbs` (33-52): the height dependence of the release statement.
  - `node/src/chainstate/body_store.cpp` `BodyStore::ReadBody` (138-163) and `TestOverwriteBody` (165-182).
  - `node/src/chainstate/block_manager.cpp` `AddToBlockIndex` (33-57): the immutability of verifier inputs.
- **To `spec-statements.md`**: none new. `#fpsm-verified-only`, `#rr-body-read-no-payload-check` and `#orch-r1-*` already carry the rules cited.

## Missing from targets

- The `nightly-2026-10-08` cargo toolchain and a CMake/GCC build (with TSan). These are needed for the confirming tests named in A-D: the stale-tip release-worker test with a two-entry test fork schedule, the `VerifyStoreAggImpl` interleaving hook, a TSan run over concurrent serving, producer and reorg, and the `TestOverwriteBody` reconnect test. This is an environment requirement, not a target dependency.
- The bridge-release audit's issue list, to check whether the release-worker stale-tip gap is already known. It is excluded by audit isolation, so the coordinator should check.

## Ambiguities / uncertainties

- **A scope.** I read "authoritative" to include the external verifier's node-derived values. Under that reading `initial_root` and the cyclic VD are anchored. Under a stricter reading ("anchored inside the proof"), both float, and A fails for proof-only consumers. `initial_root` is already filed. The cyclic VD cannot be pinned in-circuit by the plonky2 design; this is standard, and depends on every consumer running `check_cyclic_proof_verifier_data`.
- **C, release side.** The grandchild names release batches explicitly. The main property covers the release screen's soundness but excludes release authorization. The filed issue has no aggregate-acceptance impact (connect and the fold re-verify), so Info is the right severity. It may duplicate a bridge-release finding.
- **B.1** assumes a single `CBlockIndex` layout across translation units. If the filed duplicate-definition issue were confirmed, `nChainWork` read in one translation unit could differ from what was written. That would break input immutability in a different way, and it is outside this item.
