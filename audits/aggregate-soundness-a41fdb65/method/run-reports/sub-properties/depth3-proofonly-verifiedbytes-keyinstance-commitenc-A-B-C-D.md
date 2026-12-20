# Sub-property Audit Run: proof-only sufficiency, verified-bytes, key-instance and commitment-encoding identity

**Batch**: `security-properties.md` → Verifier input handling and node acceptance → External aggregate verifier binding → l.146 (Proof-only consumer sufficiency); → Check-use identity across copies → l.148 (Verified-bytes identity), l.149 (Key-instance identity), l.150 (Commitment-encoding identity).

This run used static reading only. The container has no compilers, cargo, CMake or network. Every risk left open names the test or fault injection that would settle it.

Known and pending (operator), recorded once and not worked on: `conformance/{mainnet,regtest}/fold_vk.json` still shows `fri.num_queries = 57` and `outer_fri.num_query_rounds = 54`. These predate the 23/59/62 recursion-profile raise, as do `verifier-profile.json` and the derived fixtures. The arguments below are about code paths and hold whichever bytes end up pinned.

## Authoritative report

```
Items audited:
- A (Proof-only consumer sufficiency): argument closes for what the served objects carry; one gap remains, already filed (aggregate-serving-selects-by-store-presence-not-verification), not re-filed
- B (Verified-bytes identity): argument closes for the peer-relay, gate, restart and receipt paths; the producer/fold-input and serving gaps are already filed (producer-stores-and-folds-on-unverified-aggregates, aggregate-serving-selects-by-store-presence-not-verification), not re-filed
- C (Key-instance identity): argument closes for the aggregate verifier (in-process, library and daemon) and the receipt verifier; the release screen's common data is the one instance gap, already filed (release-screen-startup-pin-hashes-a-different-common-than-the-screen-uses), not re-filed
- D (Commitment-encoding identity): argument closes for the release VK commitment, header identifier and fold VK digest; the release common-data digest is the one encoding/instance gap, already filed (same issue as C), not re-filed
Items deferred:
- none
Items skipped:
- none
```

**Items audited** (readback):
- A (Proof-only consumer sufficiency): the aggregate envelope carries every public input a pins-only verifier binds: genesis root, tip stateRoot, genesis id, tip id, cumulative work, height, network id and root(F_1). `/light/header` serves the exact 292-byte encoding the id is computed over. `/light/headers` supplies the hashPrev segment that binds a membership proof's block to a later aggregate. The remaining gap is that serving selects stored bytes by presence and labels `hash`/`height` as covered. That is already filed.
- B (Verified-bytes identity): on every path that sets the verified flag, the flag is set either on the exact buffer that was verified, or after a byte-equality re-check against the store under `cs_main`. The only overwriter, `CommitAggregate`, clears the flag first. The canonical decode makes bytes and proof a bijection. The residual gaps are already filed: the fold input and producer commit use unverified store bytes, and relay/serving selects by store presence.
- C (Key-instance identity): in-process verification uses the same `FOLD_VK` symbol that `CheckFoldVkDigest` hashes. The daemon's verify thread uses `vk_cached`, which is the same `Arc` it returns on `OP_VK`. The node hashes that against the pin on every verify-socket (re)connect. The release-screen common-data gap is already filed.
- D (Commitment-encoding identity): the native `verifier_only_commit_field` and the in-circuit `c_vk_commit_field` match term for term: same domain tag, cap-length limb, flat cap‖digest, 12-wide chunks, zero padding and perm24 truncation. The VK digest is SHA-256 over the same `to_bytes` the verifier deserializes. The header id is computed by byte-identical C++ and Rust routines over a lossless 292-byte encoding. The release-common digest gap is already filed.

**Items deferred**: none.

**Items skipped with reason**: none.

## Sub-leaves identified

- Inside A: `Aggregate envelope self-containment` (SAGG carries all bound PIs; there are no optional fields). **Closes.**
- Inside A: `Tip-header availability` (`/light/header?hash=` returns `idx->GetBlockHeader().Serialize()`, the consensus encoding that PowHash covers). **Closes.**
- Inside A: `Membership-proof binding route over /light`. Membership is served at `max(0, tip−AGG_LAG)`. Non-producing nodes hold aggregates sparsely, because `AggPullTarget` pulls only when blocked. The route that exists over /light is: the highest aggregate (`/light/aggregate`), plus the header segment (`/light/headers`) linked by hashPrevBlock down to `blockhash`, plus that header's stateRoot. **Closes.** The RPC help names only the "aggregate for blockhash" and "aggregate + gethistoryproof" routes, and gethistoryproof is not on /light. This is a documentation nit, not filed.
- Inside A: `Unbound-fact labelling` (`getaggregatebytes.hash/height`, `getaggproofstatus.blocking_coverage_height`). **Fails.** The node presents these as covered or valid on the basis of store presence. Already filed.
- Inside A: `Cumulative-work input for pins-only verifiers`. **Closes on the sub-property's wording.** See Ambiguities for the spec wording.
- Inside B: `Peer-relay verify→store identity`. **Closes.**
- Inside B: `Readopt identity`. **Closes.**
- Inside B: `Gate fast path (flag ∧ Has)`. **Closes.**
- Inside B: `Producer top-verify identity`. **Closes** for the flag. The fold input and relay are covered by known issues.
- Inside B: `Daemon verdict/request pairing`. **Closes.** Any request failure closes the fd, so a stale response cannot be paired with a later request.
- Inside C: `In-process aggregate key`. **Closes.**
- Inside C: `Daemon verify key`. **Closes.**
- Inside C: `Receipt verifier key`. **Closes.** On regtest without `-aggproof`, the self-check does not run; see Out-of-batch.
- Inside C: `Release screen common`. **Fails** transitively. Known.
- Inside D: `Release VK commitment native/in-circuit`. **Closes.**
- Inside D: `Registration chain_id over release_vk_commit` (C++ `RegParamsChainId` vs Rust `chain_id_12`). **Closes** for word order and cfg word.
- Inside D: `Header id C++/Rust`. **Closes.** `header_kats` is consumed by both sides.
- Inside D: `Fold VK digest`. **Closes.**
- Inside D: `Release common digest`. **Fails.** Known.

## Context loaded

- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE; `context/specie/TARGET.md`; the `security-properties.md` header and full tree; `missing.md`.
- spec-statements: `#aggproof-external-verifier-checks` (l.199-201), `#hist-receipt-verification` (l.383-385), `#comp-destination-receipt-aggregate` (l.937-939), `#secpaper-exact-transition-payloadroot`, `#rr-light-client-enforcement`, `#phs-acquiring-not-served`. Also `node/specs/PROOF-HANDLING-SPEC.md` §4.3 (Serving R2).
- failure-modes: l.378-416 (verifier inputs not tied to what was verified; external verifier check set; light-serve; "binding and anchoring gaps across copies").
- code-locations: the `node/src/consensus/fold` section; `aggregate_store`; node_context aggregate/receipt entries (l.485-560); light_serve/node_rpc (l.670-680); `vk.rs`/`fold_cache.rs`/`gen_fold_vk` entries (l.860-890, 985); cmake `gen_fold_vk.py` (l.2042-2046).
- Prior runs/issues used as research material (re-checked here, not taken on trust): `depth3-releasescreen-lightserve-verdictmap-expectedvalue`, `depth2-advisory-histanchor-receipt-persisted`, `depth1-forks-intarith-vkpin-prodbuild`. Issues: `aggregate-serving-selects-by-store-presence-not-verification`, `producer-stores-and-folds-on-unverified-aggregates`, `release-screen-startup-pin-hashes-a-different-common-than-the-screen-uses`, `linked-fold-verifier-not-bound-to-designated-profile`.
- Code read:
  - `prover/fold/specie-fold/src/{abi.rs 55-290, vk.rs 1-230 and 300-330, encoding.rs, server.rs 90-380, fold_cache.rs 1-120, gate_serializer.rs, gadgets.rs 90-140, pipeline.rs 555-576 and 855-900}`
  - `prover/validity/src/{header.rs 90-215, poseidon2_w24.rs 119-154, bridge_register.rs 36-45}`
  - `prover/fold/vendor/plonky2_goldibear/plonky2/src/util/serialization/mod.rs 700-1010`
  - `node/src/consensus/fold/{fold_vk.hpp, fold_vk.gen.h header, aggregate_verifier_fold.cpp, prover_client.cpp 380-870}`
  - `node/src/node/init.cpp 415-520`
  - `node/src/node/node_context.cpp`: 770-805, 1846-1900, 4147-4158, 4225-4410, 4480-4670, 4884-4935, 5190-5300, 5350-5370
  - `node/src/chainstate/{blake3_pow.cpp 1-110, chain.h 139-163}`
  - `node/src/rpc/{light_serve.cpp, node_rpc.cpp 364-470, 2085-2135, 3275-3480}`
  - `node/src/p2p/net_processing.cpp 3336-3465`
  - `node/src/mempool/release_admission.cpp 395-445, 600-640`
  - `node/src/tx/transaction.cpp 135-160`
  - `node/src/node/frontier_follower.{hpp 1-15, cpp 189-206}`
  - `node/test/functional/feature_frontier_membership.py 1-70`
  - `conformance/{mainnet/fold_vk.json, KAT-CONSUMERS.md}`
  - `docs/spec/verifier-profile.json` (pins)

## Argument summary

### A. Proof-only consumer sufficiency (l.146)

**Claim (strongest reading).** The consumer holds only the pins: the fold VK (or its digest), the genesis id, R_genesis and the network. For every object the node serves or relays to such a consumer, that consumer can obtain, from the object itself or from something it names on the same surface, every input the designated verifier needs to bind it: tip header bytes, height, cumulative work, genesis id and key. No response labels as proven or covered a value the consumer cannot bind. Adversary: a malicious or faulty serving node, or a prover whose bytes the node stored.

**Positive argument.**
1. *What the designated verifier needs.* `specie_verify_aggregate(vk, header[292], height, cum_work_be, genesis_root48, genesis_id32, agg)` (`abi.rs:62-95`). `verify_aggregate_impl` (`abi.rs:104-195`) checks:
   - PI[0..12) = genesis_root;
   - PI[12..24) = `Header::deserialize(header).state_root`;
   - PI[24..40) = groups(genesis_id);
   - PI[40..56) = groups(`hdr.pow_hash`), the tip id recomputed from the supplied bytes;
   - PI[56..72) = groups(cum_work LE);
   - PI[72] = height;
   - network limbs = `network_of_genesis(gid)`;
   - the history anchor = `Frontier::genesis(gid).root`.

   It reads every pin-side value either from the pins themselves (vk, genesis id, root, and the network derived from the genesis id) or from header bytes the client supplies and the circuit binds through the recomputed id.
2. *What `/light/aggregate` → `getaggregatebytes` serves* (`node_rpc.cpp:391-437`): `hash`, `height`, the SAGG bytes and `size`. SAGG is `MAGIC‖VERSION‖ProofWithPublicInputs::to_bytes` with no optional fields (`encoding.rs:31-58`). Every bound PI listed in step 1 is inside the envelope, so the object carries height, cumulative work, genesis id and tip id. It names the tip by `hash`.
3. *Tip header bytes.* `/light/header?hash=` → `getblockheader(hash, false)` → `GetBlockHeaderInfo` → `idx->GetBlockHeader().Serialize()` (`node_context.cpp:1858-1861`). `CBlockIndex::GetBlockHeader` reconstructs all 13 fields, including bridgeRoot (`chain.h:139-157`). This is the same encoding as `DeriveAggVerifyInputs` (`node_context.cpp:4364`) and the input to `PowHash`. A server that substitutes different header bytes changes the recomputed id (PI[40..56)) and gets rc 5. The header is therefore bound, not trusted.
4. *Key.* The envelope does not name a VK digest. The consumer selects its pinned key by the tip header's `rulesVersion`, as the node does in `FoldVkFor(rules_version, ring_depth)` (`fold_vk.hpp:52-61`). The circuit pins rulesVersion = 1, so a header claiming another ruleset cannot verify under the only pinned key. "Names the key" therefore holds through the bound header, and a wrong key fails closed.
5. *Cumulative work and height.* The consumer cannot "independently derive" these with pins only. It must read them from PI[56..72) and PI[72] and pass them back. The equality check is then tautological, but these values are proven in-circuit: cumulative-work soundness and height canonicity are sibling items, ticked earlier. The node does not serve cumulative work on /light. Its `getblockheader` verbose `chainwork` is `nChainWork`, which includes genesis work, whereas the PI is `nChainWork(A) − nChainWork(genesis)` (`node_context.cpp:4367-4370`). A client that fed `chainwork` would fail closed (rc 5). See Ambiguities.
6. *History receipts* (`gethistoryproof`, RPC only, not on /light). A receipt carries `tip_id`, `count`, `height`, `header_h` (full 292 bytes) and `path`. A pins-only verifier calls `specie_verify_history_receipt` with: the aggregate fetched by `tip_id`, the tip header fetched by `tip_id`, height = count−1, cumulative work from the PIs, and the pins. The receipt verifier re-runs `verify_aggregate_impl` and derives peak, interval and orientation itself (`abi.rs:212-286`). `hist_root` is labelled "the accumulator root at count", not "attested". `agg_available` is documented as a metadata check, not a verdict. Nothing is presented as proven.
7. *Membership proofs* (`/light/membership`). The response carries the leaf, siblings, index, `height` and `blockhash`. `present=false` is explicitly "the node's word, not a proof" (`node_rpc.cpp:3437-3450`). Binding: take an aggregate at height ≥ `height` (`/light/aggregate`), fetch the headers from `height` up to that aggregate's tip (`/light/headers`), check the hashPrevBlock links up to the id the aggregate binds, then fold the proof to header(`height`).stateRoot. Every piece is available over /light, so the response is bindable. A reorg race between the follower state and `BlockHashAtHeightHex` produces a root mismatch, which fails closed.
8. *Unbound facts presented as proven.* `getaggregatebytes` labels `hash`/`height` as "the block hash this aggregate covers". With no argument it selects by `CoverageHeight()`, which is store presence. By hash it selects `HeldAggregateForBlockHex`, which is presence on any branch (`node_context.cpp:4309-4357`). Bytes that were never verified, or that failed verification, can therefore be labelled as covering a block. `getaggproofstatus.blocking_coverage_height` ("held+valid") is partly computed from store presence. **Gap. Already filed** as `aggregate-serving-selects-by-store-presence-not-verification` (Low). I re-read the selection code independently and agree. A client that verifies is not fooled, because steps 1-3 bind every value. Harm needs a consumer that takes the node's label as the verdict.

**Failure-mode cross-check** (l.416, "omits or substitutes a value a proof-only client needs"):
- Tip header: served, and bound by id.
- Height and cumulative work: carried in the PIs.
- Genesis id: carried, and compared to the pin.
- Key: selected by the bound rulesVersion.
- The only substitution path is the presence-based selection from step 8, which is known.

**Confirming test (none exists).** A functional test would:
1. Mine past AGG_LAG on a `-prove` node.
2. Fetch `/light/aggregate`, then `/light/header?hash=<hash>`.
3. Decode PI[56..72) and PI[72] from the SAGG.
4. Call `specie_verify_aggregate` with the pinned VK, R_genesis and genesis id. Expect rc 0.
5. Inject a corrupted daemon output (flip one proof byte in `NodeProducerEnv::Commit`), re-fetch `/light/aggregate`, and expect the node to serve it while the client gets rc 4. This confirms the known issue.

### B. Verified-bytes identity (l.148)

**Claim.** Aggregate and proof bytes are used in four ways: counted as coverage, used as a fold input, relayed, or served. In each case they are byte-identical to bytes that passed full verification under node-derived inputs. No step between check and use re-reads storage, re-decodes or re-encodes them, unless the result is re-checked for equality. Adversary: peers sending AGGPROOF concurrently over several connections, plus the node's own producer.

**Positive argument.**
1. *Encoding bijection.* `decode_aggregate` → `decode_proof_canonical` requires `proof.to_bytes() == bytes` (`encoding.rs:61-71`). Every byte string the ABI accepts therefore has exactly one parsed proof, and the parsed proof has one encoding. There are tests for trailing-byte, short-input and v+p aliasing negatives (`encoding.rs:126-170`).
2. *Peer path* (`net_processing.cpp:3359-3396` → `VerifyStoreAggImpl`, `node_context.cpp:4504-4615`).
   - The `agg` vector from the message, with trailing bytes refused, is verified outside `cs_main` against `DeriveAggVerifyInputs(A)`. Those inputs are per-block constants of A, so a reorg cannot change them.
   - Under `cs_main`, if the store has no entry it writes that same `agg` span and sets the flag.
   - If an entry appeared meanwhile, it sets the flag only if `Read(ancestor) == agg` (`:4594`).
   - The stored and flagged bytes are the verified bytes.
3. *Readopt path* (`:4518-4568`). `held_agg` is read under `cs_main`, verified outside it, then compared under `cs_main` against a fresh `Read` (`now_held == held_agg`). If the flag was already set, the flag is re-checked instead, and `CommitAggregate` clears it on overwrite.
4. *Gate path* (`AggproofVerdict`, `:4248-4265`). Under `cs_main`, `Read` → `VerifyAggregateForAncestor` → flag, all under one lock hold. The fast path (`flag ∧ Has`) counts a fact established on bytes that no in-process writer can have replaced without clearing the flag (step 6).
5. *Restart* (`:783-800`). Single-threaded `Read` → verify → flag.
6. *Writers.* There are exactly two `AggregateStore::Write` callers: `VerifyStoreAggImpl` (only when `!HasAggregate`) and `CommitAggregate` (`:4637-4662`). `CommitAggregate` erases the flag, fixes `m_agg_active`/`m_agg_acquiring` under `cs_main` and then writes. Writes are temp+fsync+rename (`aggregate_store.cpp:36-80`), so a reader never sees a torn file.
7. *Producer top-verify* (`:4902-4925`). `top_agg` is read under `cs_main`, verified outside it, and the flag is set under `cs_main` without a re-read. That is safe because the only other writer for an existing key is the producer thread itself (`CommitAggregate`), which is the thread running this code. Erase does not change bytes, and a later peer write requires `!Has` plus its own verification.
8. *Daemon transport.* `ProverClient::Verify` sends `agg` verbatim with a length prefix (`prover_client.cpp:760-790`). The daemon `take(agg_len)`s exactly those bytes (`server.rs:134-161`). The request/response pairing holds under `m_verify_mu`. Any failed `Request` closes the fd before reconnecting (`:590-628`), so a late reply cannot be read as the verdict for different bytes.
9. *Receipt path.* `LatestAggregateTip` re-verifies each candidate it reads (`:5214-5221`). `VerifyHistoryReceiptForTip` re-reads and fully re-verifies inside the receipt ABI (`:5258-5285`). Each use is checked on the bytes it reads.
10. *Release proofs.* `DeserializeUnplaced` is a strict inverse with no trailing bytes (`release_batch.hpp:52`). Phase B passes `batch.witness.proof`/`vk` raw. Connect re-verifies the body's bytes.

**Gaps (already filed, not re-filed).**
- *Fold input.* `NodeProducerEnv::Assemble` reads `prev_agg` raw from the store without checking the flag. `DriveToTarget` commits daemon output before any verification. `Cov()` counts presence. Filed as `producer-stores-and-folds-on-unverified-aggregates` (Info). I re-checked `producer_driver.cpp:62-77` and `node_producer_env.hpp:55-113` and agree. Soundness is preserved only by the in-circuit predecessor verification.
- *Relay and serving.* `RelayAgg` runs for every height `old_cov+1..new_cov`, and for each parent, whether or not `top_verified`. `GETAGGTIP` serves `ActiveAggregate`, which is store presence. Filed as `aggregate-serving-selects-by-store-presence-not-verification`.

**Failure-mode cross-check.** "Verify-then-reread from disk": the reads in steps 3 and 9 are re-checked, and the read in step 7 has no concurrent writer. "Decoded-then-reencoded bytes": excluded by the bijection in step 1.

**Confirming tests (none exist).**
- A unit test that hooks `AggregateStore::Write` to call `CommitAggregate(ancestor, other_bytes)` between the off-lock verify and the adopt in `VerifyStoreAggImpl`. Expect `adopt == false` and no flag.
- Crash-matrix injection between temp write and rename in `AggregateStore::Write`. Expect the old file or no file, never a partial one.
- The producer fault injection from A (known issue).

### C. Key-instance identity (l.149)

**Claim.** Each verifier that judges aggregates, receipts or release batches for the node uses, on every verification, the exact key instance (bytes, common data, verifier-only data) that a startup or load check compared to the pin. The verifiers are: the in-process library, the daemon, the receipt ABI and the release screen. Adversary: a peer choosing proof bytes. The key must be beyond the peer's influence, and also beyond drift between copies.

**Positive argument.**
1. *Pin and instance.* `FOLD_VK`/`FOLD_VK_REGTEST` and their digests are `inline constexpr` arrays in `fold_vk.gen.h`, one definition per program. `CheckFoldVkDigest` (`fold_vk.hpp:42-48`) hashes those arrays. `init.cpp:441-444` refuses to start when it fails, whenever `want_verify || prove`.
2. *In-process aggregate verifier.* `FoldVerifier::Verify` (`aggregate_verifier_fold.cpp:25-46`) passes `FoldVkFor(...)`, a span over the same arrays, to `specie_verify_aggregate`. `verify_aggregate_impl` builds `VerifierCircuitData` from exactly those bytes and uses that one `vk` for `decode_aggregate(&vk.common)`, `check_cyclic_proof_verifier_data(&vk.verifier_only, &vk.common)` and `vk.verify` (`abi.rs:115-131`). No process-global FRI mode, cache or default common data is consulted on this path: `active_fri_mode` is read only by `pipeline.rs:1131`, `sample_cache` and `config`. The plonky2 deserializer reads config, FRI params, gates, selectors, `num_public_inputs` and the cap from the stream (`serialization/mod.rs:774-847, 973-1000`). The instance used is therefore exactly the pinned bytes, read through compiled gate code. Gate semantics living in library code is the separate "Circuit-change key rotation" leaf.
3. *Daemon verifier* (`-prove`). `run()` captures `vk_cached = Arc(prover.vk_bytes())` (`server.rs:361`). The verify thread uses that `Arc` both for `specie_verify_aggregate` and for `OP_VK` (`server.rs:121-163`). The node calls `CheckVerifyVk` on the verify fd at initial connect (`prover_client.cpp:404`) and on every reconnect (`:618`). It hashes the `OP_VK` bytes and compares them with `FoldVkFor(RULES_VERSION, ring_depth)`. The self-reported `STATUS` digest (`PreflightVkDigest`) is only a preflight. The main-socket `OP_VERIFY` (live `vk_bytes()`) is never used by the node for verification: `Verify` sends only on `m_verify_sock`. The daemon ignores `rules_version`. That is harmless because only ruleset 1 is pinned and the circuit pins rulesVersion = 1.
4. *Receipt verifier.* `VerifyHistoryReceiptForTip` uses `FoldVkFor(in.rules_version, RingDepth())`, the same arrays (`node_context.cpp:5263`).
5. *Release screen.* The release VK is per-batch, and binding it to the registered commitment is D's subject. The frozen common data is the key part that must equal the pin. The screen uses `canonical_batch_burn_common()`, which in production mode deserializes the `include_bytes!` `release-common.bin` (`pipeline.rs:1130-1145`, `abi.rs:732`). The startup check `specie_fold_release_profile_pin` hashes `build_canonical_batch_burn_common()`, the circuit-built common (`abi.rs:771`). The two instances are tied only through the configure-time check on the tree's file. **Gap. Already filed** as `release-screen-startup-pin-hashes-a-different-common-than-the-screen-uses` (Info). I re-read both functions and agree. D_release: `batch_release_preproc_commitment()` is the same `OnceLock` in the pin check and the screen, so it is the same instance.

**Failure-mode cross-check** (l.411 "check on one copy while another copy is used"):
- Embedded key vs daemon key: the bytes are checked.
- Self-reported digest: preflight only.
- Generated header vs JSON: the runtime self-check covers it.
- Release common: known gap.

**Confirming tests (none exist).**
- Start `specie-proverd` with `SPECIE_FOLD_CACHE_DIR` pointing at a cache baked for another ring depth or circuit, with dev FRI so the cache anchor does not apply. Expect `ConnectVerifySocket` → `m_ok = false` and startup to refuse.
- Link a `SPECIE_FOLD_PREBUILT` library whose embedded `release-common.bin` differs from its circuit-built common. Expect startup to pass and the screen to verify under the embedded common. This confirms the known gap.

### D. Commitment-encoding identity (l.150)

**Claim.** Each commitment or digest the system relies on is computed over exactly the encoding its consumers later parse, hash or compare: the release VK commitment, the header identifier, the fold VK digest and (as found) the release common digest. No consumer relies on a representation the commitment does not cover, and no two producers of the same commitment encode differently.

**Positive argument.**
1. *Release VK commitment.*
   - Native `verifier_only_commit_field` (`vk.rs:31-48`):
     - acc[0] = `DOM_VK_COMMIT` (0x564B434D); acc[1] = cap length;
     - the input is `flat` = all cap-leaf elements followed by the circuit digest;
     - the input is absorbed in chunks of `N2` = 12, each zero-padded into the second half of a width-24 input;
     - each step is `hash_two_n12`, i.e. `perm_block(acc‖w).1`.
   - In-circuit `c_vk_commit_field` (`gadgets.rs:121-139`) is the same sequence, with `c_perm24` over `acc‖chunk‖0`.
   - The commitment covers all of `VerifierOnlyCircuitData`: the cap and the circuit digest (`read_verifier_only_circuit_data` reads exactly those).
   - Supplied VK bytes are accepted only when `decode_verifier_only_canonical(bytes)` re-encodes to the input and the cap height equals the canonical common's (`vk.rs:54-89`). The commitment therefore covers exactly the bytes the verifier uses.
   - `DOM_VK_COMMIT` equals the C++ `consensus_constants.h:85` and is tested against the exported constant (`vk.rs:358-370`).
   - Native/in-circuit agreement has a positive and a negative test (`tests/vk_commit_gadget.rs:24-58`).
   - The registration side folds the same `release_vk_commit` Word into chain_id. C++ `RegParamsChainId` (`transaction.cpp:146-160`) and Rust `chain_id_12` (`bridge_register.rs:36-45`) both fold [burn, anchor, recovery, vk_commit, cfg(env, staleness, 0…)] from a DOM_CHAIN_ID seed.
2. *Header identifier.*
   - C++ `PowWords`/`PowDigest`/`PowHash` (`blake3_pow.cpp:26-108`) and Rust `pow_words`/`pow_digest`/`pow_hash` (`header.rs:140-208`) match step for step:
     - DOM_POW;
     - 16-bit limbs of version, time, bits, nonce, rulesVersion, extraNonce and baseFee;
     - byte-pairs of hashPrev and payloadRoot;
     - u32 limbs of the four roots, with any limb ≥ p rejected;
     - a left fold with `hash_two_n12`;
     - Blake3 over DOM_POW_OUTER (BE) ‖ len (LE) ‖ 292 header bytes ‖ the 48-byte digest.
   - `PREFIX_LEN = HEADER_LEN = 292`, so the outer hash covers every header byte.
   - Rust re-serializes a parsed header. `deserialize`/`serialize` are a fixed-width bijection over 13 fields summing to 292 bytes, so the re-encoding is the input.
   - The node passes `GetBlockHeader().Serialize()`, the same bytes it hashes into its own id.
   - `header_kats.json` is consumed by both `node/test/unit/consensus/header_kat_tests.cpp` and `prover/validity/tests/conformance.rs` (`KAT-CONSUMERS.md:41`).
   - The id is passed in raw Blake3 byte order on both sides (`gh.begin()` / `blake3_256` output).
3. *Fold VK digest.*
   - `fold_vk_digest = SHA256(fold_verifier_bytes(cyc))`, with `fold_verifier_bytes = verifier_data().to_bytes(&SpecieGateSerializer)` (`vk.rs:312-323`).
   - `gen_fold_vk` writes both the bytes and the digest from that same function (`gen_fold_vk.rs:87-89`).
   - The node hashes the embedded bytes. The daemon's `OP_STATUS` digest and `OP_VK` bytes come from the same `cyc`.
   - The consumer (`from_bytes`) parses those same bytes. `sha256sum` of the checked-in `fold_vk.bin` equals the `fold_vk.json`, `fold_vk.gen.h` and `verifier-profile.json` pins for both networks (verified in this run).
4. *Release common digest.* `RELEASE_COMMON_SHA256` is SHA-256 over the serialized circuit-built common. The screen consumes the deserialized `release-common.bin`, a different instance or encoding. **Gap. Already filed** (see C.5).

**Failure-mode cross-check** (l.412):
- Release VK commit over parsed vs supplied bytes: the canonical re-encode closes this.
- Header id over canonicalised vs raw roots: both sides reject non-canonical roots instead of reducing them, and the Rust re-serialization is lossless.

**Confirming test (none exists, besides the KATs).** A fuzz test that feeds random 292-byte headers to C++ `PowHash` and Rust `Header::pow_hash`. Expect equal results, or `nullopt`/`None` together. The KATs cover only fixed vectors.

## Issues filed

None. Every gap in this batch's arguments is already filed:
- `/workspace/audits/aggregate-soundness/issues/plausible/aggregate-serving-selects-by-store-presence-not-verification.md` (A step 8, B relay/serving)
- `/workspace/audits/aggregate-soundness/issues/plausible/producer-stores-and-folds-on-unverified-aggregates.md` (B fold input)
- `/workspace/audits/aggregate-soundness/issues/plausible/release-screen-startup-pin-hashes-a-different-common-than-the-screen-uses.md` (C.5, D.4)

## Unanchored findings

None.

## Out-of-batch findings (not filed)

- **Receipt verifier without the VK self-check on regtest.** On regtest without `-aggproof`/`-prove`, `CheckFoldVkDigest` does not run (`init.cpp:441`), but the fold history-receipt verifier is still installed (`init.cpp:512-514`) and uses `FOLD_VK_REGTEST`. `gen_fold_vk.py` does not check SHA-256(bin) == JSON digest, so a drifted generated header would go undetected there. This is non-value-bearing only, and the check compares one constant with another, so it is not filed.
- **Help-text omission.** The `getmembershipproof` help names two binding routes, and one of them (gethistoryproof) is not exposed on /light. The working /light route (later aggregate + `/light/headers` hashPrev segment) is not mentioned. Documentation only.
- **Plain `specie_verify_aggregate` ABI.** The ABI takes caller VK bytes and does not compare them with the compiled-in pin (`fold_cache::pinned_vk_sha256_hex` exists but is unused there). Every node and daemon caller passes pinned bytes. External linkers carry the obligation. This belongs to "Key-pin enforcement at verification" / "Aggregate VK pin integrity" (l.84 area), not this batch.

## Ambiguities / uncertainties

- **Cumulative-work wording in the spec.** `#aggproof-external-verifier-checks` step (2) requires binding cumulative work to "native cumulative work at A". A pins-only consumer cannot derive that. It can only read it from the PIs, which reduces the comparison to the in-circuit guarantee. No node object serves the quantity in the form the ABI wants: verbose `chainwork` includes genesis work and so mismatches. I read A as satisfied because the envelope *carries* it. If the coordinator reads A as "the node serves an independently derived value", it fails by design. That would be a spec clarification ("for proof-only consumers, cumulative work and height are taken from the verified PIs"), not a code bug.
- No light-client or bridge-consumer code is in the tree, so A is argued about what is served, not about what consumers do with it. This is already in `missing.md`.

## Items to add to enumeration lists (proposals only; not applied)

- **To `security-properties.md`**:
  - Under l.146: `Proof-only binding routes are servable on the public surface — every served object that requires an aggregate at a specific block (membership proofs, receipts) can be bound using only objects the same public surface serves (aggregate, header range), without admin-only RPCs.`
  - Under l.148: `Flag-to-bytes coupling — every in-memory "verified" marker for stored bytes is cleared by every writer that can replace those bytes, under the same lock as the write.`
- **To `failure-modes.md`**:
  - Under l.416: `Served response names a binding route (receipt, aggregate at a specific block) that is not exposed on the same public surface, so a pins-only client cannot complete the binding and is pushed to trust the node.`
  - Under l.411: `Daemon exposes two verification sockets with different key sources (cached Arc vs live prover handle), and the node checks the key on one socket while a code path verifies on the other.`
- **To `code-locations.md`**:
  - `prover/fold/specie-fold/src/server.rs` `serve_verify()` (121-170) and `run()` `vk_cached` (361-380): the verify thread's key instance and the `OP_VK` reply it returns.
  - `node/src/node/frontier_follower.cpp` `ServeMembership()` (189-206): served height from follower state, and `blockhash` looked up separately on the active chain.
  - `node/src/node/node_context.cpp` `AggPullTarget()` (4147-4158): pulls only when blocked, so non-producing nodes hold aggregates sparsely.
- **To `spec-statements.md`**: `node/specs/PROOF-HANDLING-SPEC.md` §4.3 "Any other transport that serves the same object (e.g. an HTTP/REST light-client surface) must carry the same per-identity limit." (bears on /light serving parity).

## Missing from targets

- Light-client and bridge-consumer verifier code, and a normative light-serve spec. These are needed to confirm how pins-only consumers obtain cumulative work and height, and whether they treat `getaggregatebytes.hash/height` as verified. This is already in `missing.md`.
- The `nightly-2026-10-08` cargo toolchain and a CMake/GCC build, needed for the confirming tests named in A-D:
  - a /light end-to-end binding test;
  - an interleaving test of `CommitAggregate` inside `VerifyStoreAggImpl`;
  - a daemon with a mismatched cache;
  - a C++/Rust header-hash differential fuzz.

  This is an environment requirement, not a target dependency.
