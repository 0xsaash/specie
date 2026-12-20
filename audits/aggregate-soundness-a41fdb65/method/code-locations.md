# Code Locations

## node

### node/src/consensus/fold — C ABI, aggregate/release/receipt verifiers, pins, prover client and producer

- [ ] `specie/node/src/consensus/fold/specie_fold.h`
  - [ ] `specie_verify_aggregate()` declaration — C ABI the node calls to verify an aggregate under caller-supplied VK bytes, binding node-supplied header (292 bytes, no length), height, 32-byte big-endian cumulative work, 48-byte genesis root and 32-byte genesis id; return codes 0 ok, 1 null/empty, 2 VK decode, 3 aggregate decode, 4 proof rejected, 5 PI mismatch. Header/work/genesis pointers carry no lengths, so the caller must guarantee sizes.
  - [ ] `specie_verify_history_receipt()` declaration — verifies the aggregate and then a membership receipt for `claim_height` against its history frontier, writing the recomputed claim id to `out_id32`; adds codes 7 (claim height out of range), 8 (path shape), 9 (wrong header).
  - [ ] `specie_accept_batch_release_stateless()` declaration — stateless release screen for one batch proof of 1..=32 releases at (network_id, height), taking the untrusted proof and VK bytes plus registered vk_commit, burn_contract and anchor words and five param words; 0 accepts.
  - [ ] `specie_fold_set_fri_mode()` / `specie_fold_active_fri_mode()` declarations — freeze the accept screen's FRI mode once (0 production, 1 dev) and read back the active mode; the comment says the default when neither override nor env is set is dev, which matters for absent-pin/fail-closed behaviour.
  - [ ] `specie_fold_release_profile_pin()` declaration — returns the SHA-256 of the linked library's canonical batch-burn common data and the 8 D_release elements, for comparison with the compiled-in profile pin.
  - [ ] `specie_fold_prover_new*()` / `specie_fold_prove()` / `specie_fold_take_last_aggregate()` declarations — produce-half ABI (fri_mode, ring depth, load_class, r_genesis48, genesis_id32 inputs) that builds aggregates; fri_mode 1 builds a dev-FRI circuit with a different VK.

- [ ] `specie/node/src/consensus/fold/aggregate_verifier.hpp`
  - [ ] `VERIFIER_UNAVAILABLE` / `VK_UNAVAILABLE` / `MALFORMED_INPUT` constants — verdict codes; VERIFIER_UNAVAILABLE (-1) is documented as "callers log and skip, never reject" and VK_UNAVAILABLE (2) shares the positive range with ABI reject code 2 (VK decode), so callers must distinguish "no pin" from "bad proof" and must not treat either as acceptance.
  - [ ] `AggregateInputsWellSized()` — checks header is exactly HEADER_BYTES, cum_work 32, genesis root 48 and genesis id 32 bytes before the length-less ABI is called.
  - [ ] `AggregateVerifier` — injectable interface through which rule:aggproof verification flows (rules_version, header, height, cum_work_be, genesis root/id, agg); every acceptance decision depends on which implementation is installed.
  - [ ] `NullVerifier` — default implementation that always returns VERIFIER_UNAVAILABLE; installed when no fold is linked (default build / plain regtest), so whether callers treat it as skip vs. reject determines whether blocks activate without a verified aggregate.
  - [ ] `MakeFoldVerifier()` declaration — factory for the real verifier, defined only under SPECIE_HAVE_FOLD.

- [ ] `specie/node/src/consensus/fold/aggregate_verifier_fold.cpp`
  - [ ] `FoldVerifier::Verify()` — production verifier: size-checks inputs, selects the VK with `FoldVkFor(rules_version, m_ring_depth)`, returns VK_UNAVAILABLE (2) when no VK is pinned, else calls `specie_verify_aggregate` with the pinned VK and node-derived header/height/work/genesis; it does not itself check the VK digest (relies on startup `CheckFoldVkDigest`).
  - [ ] `MakeFoldVerifier()` — constructs FoldVerifier bound to the node's configured ring depth (mainnet 7, regtest 3), which is what ties ring depth to VK selection.

- [ ] `specie/node/src/consensus/fold/cum_work.hpp`
  - [ ] `CumWorkBE()` — converts the node's `arith_uint256` nChainWork (little-endian via ArithToUint256) into the 32-byte big-endian form the ABI binds against the aggregate's cumulative-work public inputs; an endianness or truncation error here breaks the cumulative-work binding.

- [ ] `specie/node/src/consensus/fold/fold_vk.hpp`
  - [ ] `RING_DEPTH_MAINNET` / `RING_DEPTH_REGTEST` — ring depths (7 / 3) baked into distinct VKs; selection key for the pinned VK.
  - [ ] `FoldVkDigestHex()` — SHA-256 hex of embedded VK bytes, used by the startup self-check and the prover-daemon VK comparison.
  - [ ] `CheckFoldVkDigest()` — verifies the embedded mainnet VK (and the regtest VK only if non-empty) hash to their pinned digests; a regtest VK of length 0 silently passes.
  - [ ] `FoldVkFor()` — returns the pinned VK only for rules_version 1 and ring depth 7 (mainnet VK) or 3 (regtest VK); any other ruleset/depth returns empty. There is no per-network key: testnet at depth 7 uses the mainnet VK, and the same VK is used regardless of genesis/network id, so chain identity must be bound by the genesis public inputs.

- [ ] `specie/node/src/consensus/fold/fold_vk.gen.h`
  - [ ] `FOLD_VK` / `FOLD_VK_SHA256` / `FOLD_VK_LEN` — generated mainnet fold VK bytes (1525 bytes) and pinned digest compiled into the node from `conformance/mainnet/fold_vk.{bin,json}`; per the operator note this checked-in pin predates the 23/59/62 recursion-profile raise (known, pending rebake).
  - [ ] `FOLD_VK_REGTEST` / `FOLD_VK_REGTEST_SHA256` / `FOLD_VK_REGTEST_LEN` — generated regtest fold VK and digest from `conformance/regtest/fold_vk.*`; same freshness caveat.

- [ ] `specie/node/src/consensus/fold/history_receipt_verifier.hpp`
  - [ ] `HISTORY_VERIFIER_UNAVAILABLE` / `HISTORY_RECEIPT_UNAVAILABLE` / `HISTORY_VK_UNAVAILABLE` / `HISTORY_ABI_VK_DECODE` — negative "cannot judge" verdicts and the remap of ABI rc 2 (VK decode) to VK-unavailable; callers must not treat any of these as success.
  - [ ] `HistoryReceiptVerifier` — interface over the receipt ABI; `out_id32` and `genesis_id32` are raw internal-order ids.
  - [ ] `NullHistoryReceiptVerifier` — fail-closed default returning VERIFIER_UNAVAILABLE when no fold is linked.
  - [ ] `HistWordCanonical()` — checks every 32-bit limb of a path word is below the KoalaBear modulus.
  - [ ] `CheckHistoryReceipt()` — precondition gate before the ABI: exact header/work/genesis sizes, non-empty vk and agg, path length at most HIST_PEAKS (24), every path limb canonical (rc 8), packs words little-endian, and copies `out_id32` only on rc 0. It does not check that path length equals the peak height k; that is left to the Rust side.
  - [ ] `MakeFoldHistoryReceiptVerifier()` declaration — real verifier factory, SPECIE_HAVE_FOLD only.

- [ ] `specie/node/src/consensus/fold/history_receipt_verifier_fold.cpp`
  - [ ] `RealHistoryReceiptVerifier::Verify()` — passthrough to `specie_verify_history_receipt`, passing a null path pointer when the path is empty; all input validation is in `CheckHistoryReceipt`, so any caller that bypasses that helper reaches the ABI unvalidated.
  - [ ] `MakeFoldHistoryReceiptVerifier()` — production factory.

- [ ] `specie/node/src/consensus/fold/release_verifier.hpp`
  - [ ] `RELEASE_VERIFIER_UNAVAILABLE` — sentinel (-100) meaning callers skip the tip verify rather than reject; soundness then rests entirely on in-circuit release verification in the fold.
  - [ ] `ReleaseVerifier` / `NullReleaseVerifier` — injectable release-batch verify seam and its default always-UNAVAILABLE implementation.
  - [ ] `SelectAndAssertReleaseFriMode()` declaration — runtime FRI-mode fixation for the release accept screen.
  - [ ] `CheckReleaseProfilePinValues()` — compares the library-derived release common-data SHA-256 and 8 D_release elements against the compiled-in `RELEASE_COMMON_SHA256_BYTES` / `RELEASE_D_RELEASE` pin, failing on any byte/element mismatch.
  - [ ] `CheckReleaseProfilePin()` declaration — queries the fold library and applies the pin comparison.

- [ ] `specie/node/src/consensus/fold/release_verifier_fold.cpp`
  - [ ] `FoldReleaseVerifier::VerifyBatch()` — size-gates releases (>=4 bytes), 5x48 param words and 48-byte registry words (returns -1 on mismatch), returns 1 on empty proof/vk, else calls `specie_accept_batch_release_stateless` with the untrusted proof and VK; the VK-commit, PI and D_release checks happen inside the Rust screen.
  - [ ] `SelectAndAssertReleaseFriMode()` — sets the FRI mode via `specie_fold_set_fri_mode` and reads it back with `specie_fold_active_fri_mode`, failing if either the set rc is nonzero or the active mode differs.
  - [ ] `CheckReleaseProfilePin()` — calls `specie_fold_release_profile_pin` and checks the result against the compiled-in pin generated from `docs/spec/verifier-profile.json` and `release-common.bin`.

- [ ] `specie/node/src/consensus/fold/release_profile_pin.gen.h`
  - [ ] `RELEASE_COMMON_SHA256` / `RELEASE_COMMON_SHA256_BYTES` / `RELEASE_COMMON_BYTES` — generated pin of the frozen release common data (765 bytes) the release verifier must use.
  - [ ] `RELEASE_D_RELEASE` — generated 8-element D_release suffix pin that release-batch public inputs must end with; generated from the verifier profile, subject to the profile-freshness caveat.

- [ ] `specie/node/src/consensus/fold/mock_aggregate.hpp`
  - [ ] `MockAggregateSentinel()` — BLAKE3 over a domain tag, header, genesis root and id; a 32-byte non-proof "aggregate" that binds neither height nor cumulative work.
  - [ ] `MockAggregateVerifier` — accepts any aggregate equal to the sentinel with rc 0; compiled into every build (header-only, no test gate) and installed by `NodeContext::EnableMockProof` (node_context.cpp ~4076), whose regtest-only restriction is the only thing keeping it out of value-bearing networks.
  - [ ] `MockFoldClient` — mock stateless fold that stamps the sentinel for a block header (used under -provemock), feeding the same store/relay path as real aggregates.

- [ ] `specie/node/src/consensus/fold/mock_release.hpp`
  - [ ] `MockReleaseVerifier` — scripted ReleaseVerifier returning a configurable `code` (default 0 = accept) and recording inputs; header-only with no compile-time test gate, so it is in production translation units if included; check that no production path installs it.

- [ ] `specie/node/src/consensus/fold/stateless_fold.hpp`
  - [ ] `IStatelessFold` — the FOLD(prev_agg, block_wire, witness_bundle) seam the producer folds against; the output aggregate becomes a stored/relayed aggregate.
  - [ ] `kFold*` rc constants and `ClassifyFold()` — maps fold return codes to Success / Transient / BundleDecode / Permanent; binding-failure codes (S-root mismatch, release PI gate, binding failed) are permanent halts.

- [ ] `specie/node/src/consensus/fold/prover_client.hpp`
  - [ ] `OP_PROVE_BUNDLE` / `OP_PROTO_VERSION` / `kFoldProtocolVersion` — daemon opcodes and the protocol version a daemon must report.
  - [ ] `BuildProveBundleRequest()` — little-endian request framing (prev_agg length+bytes, fixed-length header, body, bundle, load_class); header length is not encoded, relying on fixed HEADER_BYTES.
  - [ ] `ProverClient` — out-of-process daemon client; `owns_daemon()` distinguishes spawned daemons from operator-managed ones selected via environment.
  - [ ] `MakeVerifierClient()` declaration — AggregateVerifier that forwards verification to the daemon instead of linking the in-process verifier.

- [ ] `specie/node/src/consensus/fold/prover_client.cpp`
  - [ ] `daemon_path()` / `daemon_socket()` — the daemon binary comes from `SPECIE_PROVERD` / profile table and the socket from `SPECIE_PROVERD_SOCKET` env vars, so the verifying process can be any binary/socket the environment names; the only protection is the VK-digest check.
  - [ ] `ProverClient::ProverClient()` — connects to an external socket (non-owned) or spawns the daemon with network_id, fri_mode and ring_depth argv, then attaches the verify socket.
  - [ ] `ProverClient::ConnectVerifySocket()` — attaches `<sock>.verify` and runs `CheckVerifyVk`; on mismatch closes the socket and sets `m_ok = false`.
  - [ ] `ProverClient::CheckVerifyVk()` — fetches the daemon's VK via opcode 0x03 and compares its SHA-256 with `FoldVkFor(RULES_VERSION, ring_depth)`; fails closed when no VK is pinned. It trusts the daemon's self-reported VK bytes rather than the VK actually used to verify.
  - [ ] `ProverClient::Request()` — length-prefixed framing; enforces response length 8..1 MiB and data_len <= rlen-8; rc and data come straight from the daemon.
  - [ ] `ProverClient::RequestResilient()` — on failure reconnects and, for the verify socket, re-runs `CheckVerifyVk` before reuse.
  - [ ] `ProverClient::Verify()` — sends opcode 0x05 with rules_version, header, height, cum_work, genesis root/id and agg; maps transport failure, op rc != 0, a verdict not exactly 4 bytes, or a verdict outside 0..5 to VERIFIER_UNAVAILABLE and otherwise returns the daemon's verdict (0 = accept) unchanged. Also has an env-gated `SPECIE_FOLD_DUMP3` diagnostic dump at height 1.
  - [ ] `ProverClient::PreflightVkDigest()` — compares bytes 104..136 of the opcode 0x06 status reply against the pinned VK digest; true only if a pin exists and matches.
  - [ ] `ProverClient::PreflightProtoVersion()` / `ProtoVersion()` — refuse daemons not speaking protocol version 3.
  - [ ] `ProverClient::ProveBundle()` / `Prove()` — production prove call (bundle) and legacy stateful prove (no production caller per comment); returned aggregates are opaque bytes from the daemon.
  - [ ] `VerifierClient` / `MakeVerifierClient()` — AggregateVerifier forwarding every verify to the daemon, so the node's acceptance depends on the daemon's verdict and the VK check above.

- [ ] `specie/node/src/consensus/fold/proverd_profile.hpp`
  - [ ] `ChooseProfile()` / `PreferredProfile()` / `ParseProfileTable()` — select which specie-proverd build (baseline/avx2/avx512) runs; all are claimed to compute identical proofs, so a profile-specific divergence (e.g. SIMD Poseidon2 packing) would change verification behaviour per CPU.

- [ ] `specie/node/src/consensus/fold/producer_driver.hpp`
  - [ ] `ProducerEnv` — producer surface: `Cov()` is the contiguous covered verified height on the active branch, `Assemble` supplies block H, bundle and parent aggregate, `Commit` stores the aggregate keyed by the folded block's hash.
  - [ ] `DriveToTarget()` declaration — producer state machine contract.

- [ ] `specie/node/src/consensus/fold/producer_driver.cpp`
  - [ ] `DriveToTarget()` — folds H = Cov()+1 against the parent aggregate; skips (re-assembles) when H>1 and prev_agg is empty; commits the daemon's aggregate on rc 0 without itself verifying it, so whether committed aggregates count as coverage depends on Commit / Cov re-verification in NodeProducerEnv.

- [ ] `specie/node/src/consensus/fold/witness_bundle.hpp`
  - [ ] `kMaxBundleSize` and `detail::k*Term` — bundle size bound derived from TOP_SIG_CLASS segments, ring slots and MAX_BRIDGE_PROOFS bridge witnesses; must stay consistent with the prover's decoder.
  - [ ] `WitnessBundle` / `StateWitness` / `RingSlot` / `BridgeWitness` / `RegSplice` / `NullSplice` — node-to-daemon witness wire structures (state paths, ring slot, coinbase preimages, per-op registry/nullifier witnesses) consumed by the fold circuit.
  - [ ] `BundleDecodeStatus` — typed decode outcomes, all treated as retryable.

- [ ] `specie/node/src/consensus/fold/witness_bundle.cpp`
  - [ ] `EncodeWitnessBundle()` / `PutBridgeWitness()` — canonical bundle encoding; sibling counts are enforced only by `assert` (live in Release since -UNDEBUG).
  - [ ] `DecodeWitnessBundle()` — strict decoder: size bound, magic, version, state depth, ring depth against expected, per-count bounds, canonical words, flag 0/1/2 with count 2..MAX_BRIDGE_PROOFS for flag 2 (single encoding), and no trailing bytes.
  - [ ] `ReadCanonWord()` / `ReadBridgeWitness()` — reject non-canonical 12-limb words and unknown bridge op tags.

- [ ] `specie/node/src/consensus/fold/witness_emitter.hpp`
  - [ ] `AssembleWitnessBundle()` / `BuildBridgeWitnessSequence()` / `BuildStateWitnesses()` / `BuildRingSlotWitness()` declarations — producer-side witness construction against the folding parent's state.

- [ ] `specie/node/src/consensus/fold/witness_emitter.cpp`
  - [ ] `BuildBridgeWitnessSequence()` — builds one bridge witness per op against working copies of the registry/nullifier trees, applying register, lock credit and release nullifier insert then debit in block order; caps ops at MAX_BRIDGE_PROOFS. This is the node-side sequencing that must match the in-circuit sequential bridge transitions.
  - [ ] `AssembleWitnessBundle()` — returns BundleStale unless the view root equals the parent state root, rejects load_class 0 and more than MAX_BRIDGE_PROOFS bridge witnesses, and pads segments to 8*load_class-1.
  - [ ] `BuildStateWitnesses()` — builds class-padded per-segment state paths from apply-order effects against the parent view.
  - [ ] `BuildRingSlotWitness()` — ring slot opening at height % RING_SLOTS against the parent's ring.

### node/src/consensus — consensus constants, genesis roots, base fee, block shape and bridge gates

- [ ] `specie/node/src/consensus/consensus_constants.h`
  - [ ] `RULES_VERSION` / `HEADER_BYTES` / `OFF_*` header offsets — generated header layout (state root at 80, rulesVersion at 128, ring root at 140, execution root at 188, bridge root at 236, baseFee at 284) and the rules version that selects the fold VK.
  - [ ] `R_GENESIS_HEX` / `Q_GENESIS_HEX` — genesis state-root and ring-root pins that are base-case public inputs of the aggregate.
  - [ ] `MAX_BRIDGE_PROOFS` / `MAX_RELEASE_BATCHES` — per-block bridge op slot count (32) and release batch count (4) that circuit, producer, codec and native validation must share.
  - [ ] `ENV_RELEASE_TRACE_WIDTH` / `ENV_RELEASE_NUM_PIS` / `ENV_MIN_LOG_BLOWUP` / `ENV_MIN_NUM_QUERIES` / `ENV_MIN_POW_BITS` — release envelope verifier minimums (84 PIs, blowup>=1, queries>=216, pow>=16).
  - [ ] `AGG_LAG` / `MAX_AGG_SIZE` / `SIG_CLASSES` / `TOP_SIG_CLASS` — aggregate lag floor (6), aggregate byte cap, and capacity classes used for wrapper-key selection.
  - [ ] `DOM_HIST_LEAF` / `DOM_HIST_NODE` / `DOM_HIST_BAG` / `POW_DOM*` / `DOM_VK_COMMIT` / `DOM_BURN_BATCH` — domain-separation tags for history MMR, PoW digest, VK commitment and burn batch hashing.

- [ ] `specie/node/src/consensus/genesis_roots.h`
  - [ ] `RGenesisStateRootBytes()` — converts `R_GENESIS_HEX` into the 48-byte per-limb little-endian header encoding passed as `genesis_root48` to every aggregate verification; the static_assert pins the hex length but the hex parser maps any non-hex char without error.

- [ ] `specie/node/src/consensus/base_fee.h`
  - [ ] `BaseFeeNext()` — native base-fee update from parent baseFee, payload length and signature load (128-bit arithmetic, clamped to [F_FEE_UNITS, BASE_FEE_MAX]); the aggregate's base-fee chaining must equal this function.

- [ ] `specie/node/src/consensus/block_shape.hpp`
  - [ ] `BlockCapacityClass()` — native capacity-class computation (via ledger ABI) that selects which block-wrapper class/VK the fold must use; 0 means no class fits (block unprovable).
  - [ ] `BlockLoad()` / `TallyTxShape()` — signature-load tally feeding base fee and class selection, shared by connect, fold and fee paths.

- [ ] `specie/node/src/consensus/bridge_op_ceiling.hpp`
  - [ ] `CountBridgeOps()` / `BridgeOpsWithinCeiling()` — native check that locks+registers+releases <= MAX_BRIDGE_PROOFS, matching the fold's K uniform bridge op slots.
  - [ ] `NoTxAfterBridgeOp()` — rule:bridgeposition: bridge txs must be the body's tail so the order-sensitive execution root matches what the circuit proves.

- [ ] `specie/node/src/consensus/bridge_release_gate.hpp`
  - [ ] `CheckRelease()` — native gross range (<= A_MAX, <= MAX_RELEASE_AMOUNT) and net >= FLOOR checks; the header comment states the release proof is verified only in-circuit by the aggregate, so native connect accepts any burn until aggregate coverage.

- [ ] `specie/node/src/consensus/bridge_register_gate.hpp`
  - [ ] `IsSupportedEnvelopeVersion()` / `CheckRegistrationEnvelope()` — only envelope_version 1 (the single genesis-frozen release verifier profile) is accepted, which fixes the common data the release VK commitment is checked under.

### node/consensus — native field, Poseidon2, trees, history, ring, execution root, payload and signing-domain primitives

- [ ] `specie/node/consensus/history_w24.hpp`
  - [ ] `hist_id_groups()` / `hist_leaf()` — splits a 32-byte block id into 16 little-endian 16-bit groups and hashes with DOM_HIST_LEAF; must match the in-circuit leaf encoding.
  - [ ] `hist_node()` / `hist_bag_step()` / `hist_tagged2()` — domain-separated node and bag hashing.
  - [ ] `HistFrontier::append()` — native frontier append with capacity check (count > HIST_MAX_HEIGHT fails) and carry propagation over 24 peaks.
  - [ ] `HistFrontier::root()` — bags occupied peaks from highest to lowest with the count in the accumulator seed, binding the count.
  - [ ] `HistFrontier::covering_peak()` / `verify_leaf_at()` — derives the covering peak and in-peak position from h and count, requires path length exactly k, and recomputes the peak with orientation from position bits (native receipt check).
  - [ ] `HIST_PEAKS` / `HIST_MAX_COUNT` / `HIST_MAX_HEIGHT` — 24-peak capacity bounds that the aggregate's height must not exceed.

- [ ] `specie/node/consensus/mmr.hpp`
  - [ ] `work_from_target()` — native per-block work floor(2^256/(target+1)) computed as (~t)/(t+1)+1, returning zero for target 0; used by node_context.cpp to derive work values compared with the aggregate.
  - [ ] `add_work()` — big-endian 256-bit cumulative work addition that wraps at 2^256.
  - [ ] `u256d::divq()` / `add()` / `sub()` — 256-bit long-division and carry arithmetic underlying the work computation.

- [ ] `specie/node/consensus/poseidon2_w24.hpp`
  - [ ] `permute24()` — native width-24 Poseidon2 (4+23+4 rounds) that aborts on non-canonical limbs; the consensus hash under history leaves, coinbase salt and released-coin derivation, which the circuit must reproduce.
  - [ ] `hash_two_n12()` — two-to-one 12-limb compression used by the history MMR and Merkle roots.
  - [ ] `coinbase_salt_12()` — coinbase salt from height truncated to u32 and reduced mod p (mirrors the Rust prover); height truncation is relevant to height canonicity in the aggregate equality.
  - [ ] NDEBUG `#error` guard — refuses compilation with NDEBUG unless SPECIE_ALLOW_NDEBUG, keeping assert-based checks live in production.

- [ ] `specie/node/consensus/koalabear.hpp`
  - [ ] `KB` — canonical-residue KoalaBear arithmetic (P = 0x7F000001) whose `P` is the bound for every canonical-limb check (history path words, bundle words).

- [ ] `specie/node/consensus/signing_domain.hpp`
  - [ ] `fork_schedule_of()` — maps network_id to its fork schedule; any unknown network id falls through to the regtest schedule instead of failing.
  - [ ] `fork_id_at()` / `domain_limbs()` — (network_id, fork_id) signing-domain limbs at an authenticated height; the aggregate must bind the same network/fork pair as the genesis it is anchored to.
  - [ ] `fork_schedule_is_well_formed()` — compile-time schedule check (starts at 0, strictly increasing, distinct fork ids).

- [ ] `specie/node/consensus/bridge_release.hpp`
  - [ ] `apply_releases()` — native release state mutation; a defensive no-op returning Ok at height <= AGG_LAG (ramp), relying on admission, parsing and the fold to reject ramp releases, and explicitly not checking the release proof.

- [ ] `specie/node/consensus/payload.hpp`
  - [ ] `payload_root()` lines 21-42 — RFC-6962 Merkle tree hash (leaf 0x00, node 0x01, largest-power-of-two split, no odd duplication) over the body's leaves; the header payloadRoot that binds the body, which the aggregate does not prove.
  - [ ] `release_leaf()` lines 45-73 — 188-byte release leaf of chain_id, gross, dest, nf, index and the witness digest.
  - [ ] `batch_witness_digest()` lines 77-96 — SHA-256 over b_cnt, length-prefixed proof and vk and the param words, so a release's payloadRoot leaf commits to the exact batch proof bytes and VK.

- [ ] `specie/node/consensus/ledger.hpp`
  - [ ] `AGG_LAG` / `SIG_CLASSES` / `TOP_SIG_CLASS` / `SEG_PER_SIG_EQUIV` lines 33-44 — A second, hand-written copy of the aggregation lag and capacity classes inside the native ledger core, separate from the generated `consensus_constants.h`; `ci/constants_equivalence.sh` compares only the generated header with the export.
  - [ ] `block_segment_count()` / `block_load()` lines 47-70 — Raw state-tree segment count (coinbase outputs, inputs, outputs, lock and register txs, releases) and the signature-equivalent load (max of inputs and ceil(segments/8)) used for the base fee.
  - [ ] `block_capacity_segs()` / `block_capacity_load()` lines 71-102 — Capacity load adds matured coinbase inserts to the real segments and uses floor(s_real/8)+1, so a class c admits at most 8c-1 segments, matching the fold's padding of segments to 8*load_class-1.
  - [ ] `block_capacity_class()` lines 104-109 — Smallest class in {128, 256, 512} not below the load, or 0 (unprovable) above the top class; the native selector of the fold wrapper key and bundle padding.

- [ ] `specie/node/consensus/state_tree.hpp`
  - [ ] `h2()` lines 44-48 — Bare two-to-one `hash_two_n12` compression with no domain tag, used for every coin-state tree node and by the registry, nullifier, ring and execution-root code that includes this header.
  - [ ] `pkey()` / `get_bit()` lines 28-43 — Tree position derived from the low `depth` bits of the commitment's 31-bit limbs; non-canonical limbs would map to different paths than the Rust oracle.
  - [ ] `StateTree::insert()` lines 232-239 — Asserts canonical commitment limbs (an `assert`, so it depends on asserts staying enabled) before inserting at `pkey(c, depth)`.
  - [ ] `recompute()` lines 258-263 — Root from a leaf, direction bits and siblings, with no check that the path length equals the tree depth.

- [ ] `specie/node/consensus/nullifier_tree.hpp`
  - [ ] `NullifierTree()` lines 42 — Seeds the sentinel leaf (v, next_value, next_index) = (0, 0, 0) at index 0, which fixes the genesis nullifier root that the fold pins as `null_genesis` and `conformance/nullifier_kats.json` records.
  - [ ] `nf_key()` / `leaf_hash()` lines 50-51 — Nullifier key `h2(chain_id, h2(nf, [DOM_NULLIFIER,0..]))` and leaf `h2(v, h2(next_value, [next_index,0..]))`; the leaf preimage carries no domain tag of its own and has the same shape as the registry pointer word.

- [ ] `specie/node/consensus/registry_tree.hpp`
  - [ ] `RegistryTree()` lines 47 — Seeds the all-zero sentinel entry at index 0 whose leaf hash fixes the genesis registry root (`reg_genesis`).
  - [ ] `aux_word()` / `mutable_word()` / `leaf_hash()` lines 56-73 — Registry leaf `h2(h2(chain_id, h2(anchor_state, [DOM_REGISTRY, mono16x2, balance16x4])), h2(next_value, [next_index]))`; only the aux word carries a domain tag.
  - [ ] `chain_id_fold()` lines 75-80 — Chain id as a Merkle-Damgard chain of bare `h2` over the registration parameter words starting from `[DOM_CHAIN_ID]`, with no length or position encoding.
  - [ ] `bridge_root()` lines 237-245 — Header bridgeRoot `h2(h2(h2(registry_root, nullifier_root), [DOM_BRIDGE_ROOT]), bridge_op_digest)`, the native value compared with the header and the aggregate's bridge root.

- [ ] `specie/node/consensus/exec_root.hpp`
  - [ ] `op_word()` / `op_leaf()` lines 48-67 — Execution op word packs op type, tx index (both reduced mod p), the slot split into 16-bit halves and, for releases, the gross amount's low 32 bits in 16-bit limbs; bridge ops add `h2(commitment, mint_commitment)`.
  - [ ] `execution_digest()` lines 79-89 — The header executionRoot as a zero-IV chain `d = h2(d, op_leaf)` over all ops with no length or domain tag, skipping release ops at height <= AGG_LAG to match the fold witness builder.
  - [ ] `execution_digest_postramp()` lines 70-76 — Height-free variant that always folds releases, documented as test/post-ramp only and never used at block connect.

- [ ] `specie/node/consensus/ring.hpp`
  - [ ] `CoinbaseRing::require_ring_depth()` / constructor lines 26-31 — Aborts unless the ring depth is in [1, 32].
  - [ ] `CoinbaseRing::leaf_of()` lines 38-44 — Two-lane slot leaf `h2(c0, c1)` with absent lanes zero, failing closed above two commitments; an empty slot hashes the same as a slot holding two zero commitments.
  - [ ] `CoinbaseRing::root()` lines 54-64 — Full binary Merkle root over 2^depth slot leaves with bare `h2`.
  - [ ] `q_genesis()` / `q_genesis_at()` lines 85-91 — Native empty-ring root at the default or a per-network depth, the native counterpart of the fold's Q_genesis base-case pin.

### node/src/ledger, node/src/tx — payload root, ledger ABI, word codec, transactions and release batches

- [ ] `specie/node/src/ledger/payload_root.cpp`
  - [ ] `ComputePayloadRoot()` lines 59-98 — Assembles leaves as coinbase section, always-present matured leaf, each tx serialization and one release leaf per release, assigning releases to witnesses in order by `b_cnt`; releases beyond the witnesses' total count get a leaf over an empty witness rather than being rejected here.
  - [ ] `ReleaseLeaf()` / `MaturedLeaf()` lines 31-57 — Per-release leaf with its batch-witness digest, and the matured-slot leaf (count plus slots).

- [ ] `specie/node/src/ledger/ledger_abi.cpp`
  - [ ] `specie_block_capacity_class()` lines 180-195 — C-ABI wrapper the node's `BlockCapacityClass` calls: computes `block_capacity_load` including matured inserts and returns the class or 0.
  - [ ] `specie_block_load()` / `specie_block_segment_count()` lines 197-226 — C-ABI wrappers for the base-fee load and raw segment count.

- [ ] `specie/node/src/ledger/word_codec.h`
  - [ ] `WordFromBytes()` / `WordToBytes()` / `WordToBytesBE()` — Raw 48-byte to 12-limb conversions with no canonicality check; canonicality must be enforced by wire parsing, and the BE variant is a different encoding used only by `gethistoryproof`.

- [ ] `specie/node/src/tx/transaction.cpp`
  - [ ] `ReadBridgeInSections()` — release-batch wire parse: 1..MAX_BRIDGE_PROOFS releases with canonical words and gross <= MAX_RELEASE_AMOUNT, 1..MAX_RELEASE_BATCHES witnesses each with b_cnt 1..MAX_BRIDGE_PROOFS, proof <= MAX_RELEASE_PROOF_BYTES, vk <= MAX_RELEASE_VK_BYTES, 5 canonical param words, and sum(b_cnt) == nrel.
  - [ ] `DeserializeBlockBody()` — strict body decode with `r.done()` trailing-byte rejection; releases/witnesses are carried to the release verifier and fold.
  - [ ] `AppendBridgeInSections()` / serializer block (lines ~575-617) — canonical release/witness encoding; batch-count invariants enforced only by `assert`.

- [ ] `specie/node/src/tx/transaction.hpp`
  - [ ] `ReleaseWitness` / `pw::` param indices — one batch proof with its untrusted VK and 5 param words (BURN_CONTRACT, ANCHOR_GENESIS, RECOVERY_RULE, RELEASE_VK_COMMIT, CFG) passed to the release screen.
  - [ ] `MAX_RELEASE_PROOF_BYTES` / `MAX_RELEASE_VK_BYTES` — size caps documented to match `vk.rs` MAX_WRAP_PROOF_BYTES; a mismatch with the Rust side makes the codec and verifier disagree.

- [ ] `specie/node/src/tx/release_batch.cpp`
  - [ ] `DeserializeUnplaced()` lines 92-149 — Strict decode of a relayed/RPC release batch: size ceiling before parsing, 1..MAX_BRIDGE_PROOFS records, proof and VK length bounds, five param words, canonical Word limbs, no trailing bytes; the input to the release screen and verifier.
  - [ ] `ComputeBatchId()` — SHA-256 of the raw unplaced encoding used as the relay identifier.

### node/src/chainstate — aggregate store and relay, chainstate manager, validation, block commit and bridge state

- [ ] `specie/node/src/chainstate/aggregate_store.hpp`
  - [ ] `AggregateStore` — On-disk directory of `<ancestor>.agg` aggregate files keyed by attested ancestor block id; documents that stored bytes are untrusted until `specie_verify_aggregate` passes, so every reader must re-verify before use.
  - [ ] `AggregateStore::Has()` / `Size()` declarations — Metadata-only existence and size queries that do not validate content; any caller treating `Has()` as "verified coverage" would bypass re-verification.

- [ ] `specie/node/src/chainstate/aggregate_store.cpp`
  - [ ] `AggregateStore::Write()` — Refuses aggregates above `MAX_AGG_SIZE` and writes atomically (temp, fsync, rename, directory commit); notes producers store their own bytes unverified.
  - [ ] `AggregateStore::Read()` — Reads a stored aggregate with the `MAX_AGG_SIZE` cap; returns raw untrusted bytes with no integrity framing, relying on downstream verification.
  - [ ] `AggregateStore::Has()` — Existence check of the file path only; used by relay/coverage code and must not be taken as evidence of a verified aggregate.
  - [ ] `AggregateStore::Size()` — Returns size of a regular file within the cap for serving; no content validation.

- [ ] `specie/node/src/chainstate/aggregate_relay.h`
  - [ ] `AGG_STORAGE_ERROR` / `AGG_ALREADY_HELD` / `AGG_UNKNOWN_ANCESTOR` — Negative relay return codes distinct from verifier reject codes; `AGG_ALREADY_HELD` is a success code, so the mapping from these to "accepted" must not let an unverified aggregate count.
  - [ ] `IAggregateRelay` — Net-layer interface for aggregate coverage queries, serving (`ReadAggregate`, `ActiveAggregate`) and `VerifyAndStoreAggregate`/`VerifyStoreAndNoteAggRound`, the entry by which peer-supplied aggregate bytes are verified against local inputs before storage.
  - [ ] `IAggregateRelay::CoverageForAnnouncement()` / `AggPullTarget()` — Branch-scoped coverage queries that determine which aggregate the node pulls; define the same-branch scoping exposed to the net layer.

- [ ] `specie/node/src/chainstate/release_batch_relay.h`
  - [ ] `IReleaseBatchRelay` — P2P bridge for unplaced release batches; relay is enabled only when a `ReleaseVerifier` is installed and `SubmitRelayedReleaseBatch` screens solicited batches before pooling.

- [ ] `specie/node/src/chainstate/block_submit_outcome.h`
  - [ ] `BlockSubmitOutcome::AGG_PENDING` — Outcome for a block withheld because it is not yet covered by an aggregate (rule:aggproof), distinct from INVALID.
  - [ ] `DispositionOf()` — Exhaustive mapping of submit outcomes to punish/relay dispositions; AGG_PENDING maps to COVERAGE_PENDING (no relay as valid), with the fallback as the safe pole.

- [ ] `specie/node/src/chainstate/chainstate_manager.hpp`
  - [ ] `ChainstateManager::SetCoverageGate()` — Installs the node-supplied predicate (rule:aggproof) that decides whether a block is covered by a verified aggregate; if never installed, `PassesCoverageGate` returns true for every block.
  - [ ] `ChainstateManager::ReconsiderCoverage()` — Re-runs candidate admission of coverage-pending/stalled blocks after coverage advances.
  - [ ] `m_coverage_pending` / `m_coverage_stalled` / `m_coverage_latched` — Coverage bookkeeping sets; `m_coverage_latched` makes a block permanently pass the gate once it was connected (or seeded at recovery), independent of later aggregate state or reorg.
  - [ ] `ChainstateManager::TestSetSkipPoWChecks()` / `TestSetSkipContextualChecks()` / `TestJumpOutOfIbd()` — Test hooks compiled into production (not `SPECIE_TEST_SEAMS`-gated) that skip header PoW/contextual checks or force the IBD latch; guarded at runtime only by a regtest chain-type check.
  - [ ] `m_admission_matched` line 281 — Memo of blocks whose parent-relative roots once returned MATCH from the commit sink; nothing in the manager ever erases from it (not on disconnect, reorg, invalidate or reconsider), so a MATCH verdict is permanent for the lifetime of the index entry.
  - [ ] `m_reconstruct_failed` line 277 — Set of blocks parked because the stored body did not reproduce the header (BODY_MISMATCH); parked blocks are skipped by fork choice until `ReconsiderBlock` clears them, and the set is in memory only (empty after restart).
  - [ ] `AddTipCandidate()` declaration line 148 — Public entry that adds a block to the tip-candidate set without the body, work or coverage checks `TryAddBlockIndexCandidate` applies; any caller relying on it bypasses the candidate-admission coverage gate (fork choice still re-checks coverage in `FindMostWorkCandidate`).
  - [ ] `SetAnchorCheckpointGate()` line 125 — Installs the weak-subjectivity checkpoint predicate that `ConnectTip` evaluates after the coverage gate; absent gate means no checkpoint check.

- [ ] `specie/node/src/chainstate/chainstate_manager.cpp`
  - [ ] `ChainstateManager::AcceptBlockHeader()` lines 100-130 — Runs `CheckProofOfWork` on each header and requires the only parentless header to hash to the pinned `hashGenesisBlock`; this is the native chain identity anchor the aggregate's genesis id must match.
  - [ ] `ChainstateManager::PassesCoverageGate()` — Returns true if no gate is installed, if the block is in `m_coverage_latched`, or if `coverage_gate_` accepts it; the sole coverage check used by connect and candidate selection.
  - [ ] `ChainstateManager::ConnectTip()` lines 770-812 — Withholds connection (ABORT_UNCOVERED, not invalid) when the coverage gate fails, applies the weak-subjectivity checkpoint gate, then latches the block as covered after a successful commit.
  - [ ] `ChainstateManager::ConnectFromFork()` — On ABORT_UNCOVERED records the block and new tip as coverage-pending, and for reorgs marks them coverage-stalled and retries.
  - [ ] `ChainstateManager::DisconnectTip()` — Reverts state on disconnect but does not remove the block from `m_coverage_latched`, so a disconnected block retains its latched coverage on reconnection.
  - [ ] `ChainstateManager::ReconsiderCoverage()` — Moves all coverage-pending and stalled blocks back through `TryAddBlockIndexCandidate` after coverage advances.
  - [ ] `ChainstateManager::TryAddBlockIndexCandidate()` — Admits a block as a tip candidate only if it has a connectable body, at least tip work, and passes the coverage gate; otherwise parks it as coverage-pending.
  - [ ] `ChainstateManager::FindMostWorkCandidate()` — Walks each candidate's unconnected ancestry and drops/parks the branch if any ancestor is uncovered or coverage-stalled, so activation requires coverage for every block above the fork.
  - [ ] `ChainstateManager::SeedCandidatesAfterRecovery()` — After restart recovery latches every block on the restored active chain as covered without re-verifying any aggregate.
  - [ ] `ChainstateManager::Initialize()` lines 948-960 — Latches the genesis block as covered (base case for the coverage gate).
  - [ ] `ChainstateManager::UpdateIsInitialBlockDownload()` — Computes the IBD latch from tip age and `nMinimumChainWork` (zero on all networks); relevant to any IBD exemption from aggregate coverage.
  - [ ] `ChainstateManager::CheckBlockIndex()` lines 270-365 — Debug invariant sweep asserting `nChainWork == pprev->nChainWork + GetBlockProof` and that uncovered blocks are excluded from the candidate set; documents the native cumulative-work definition compared against the aggregate.
  - [ ] `ChainstateManager::TestSetSkipPoWChecks()` / `TestSetSkipContextualChecks()` / `TestJumpOutOfIbd()` / `TestResetIbd()` — Runtime test switches present in production builds, refused unless the chain type is REGTEST.
  - [ ] `ChainstateManager::AdmissionVerdictFor()` lines 1272-1280 — Returns MATCH when no commit sink is installed or the block is in `m_admission_matched`, otherwise asks the sink's `VerifyRootsForAdmission` and memoizes MATCH; the memo is never invalidated, and the no-sink default is fail-open.
  - [ ] `ChainstateManager::FindMostWorkCandidate()` lines 1296-1310 — For each not-yet-active ancestor that is not failed, bodyless, uncovered, parked or stalled, defers the whole branch (without dropping it) unless `AdmissionVerdictFor` returns MATCH, so payloadRoot/ring/exec/baseFee admission is the second gate after coverage in fork choice.
  - [ ] `ChainstateManager::FindMostWorkCandidate()` lines 1311-1330 — On an uncovered or stalled ancestor, records every block from the candidate down to it as coverage-pending, removes them from the candidate set and records bodyless strands; this is the connectable-prefix computation that must read the same coverage as `ConnectTip`.
  - [ ] `ChainstateManager::ConnectTip()` lines 769-803 — Asserts and then re-checks that a connectable body exists (halting FATAL rather than condemning), and maps the sink's `BODY_MISMATCH` (stored or pending body does not reproduce payloadRoot/ring/exec/baseFee) to `ABORT_BODY_MISMATCH`, parking the block in `m_reconstruct_failed` instead of marking it invalid.
  - [ ] `ChainstateManager::ActivateBestChain()` lines 394-420 — Re-admits every coverage-stalled block through `TryAddBlockIndexCandidate` on entry, and when completing an interrupted invalidate rolls back FAILED tips and re-adds the parent via `AddTipCandidate` (no coverage gate on the parent, which was already connected).
  - [ ] `ChainstateManager::TrySwitchToNewTip()` lines 633-672 — Requires strictly more chain work than the current tip, refuses reorgs below the finality floor via `ValidateReorg`, re-adds the old tip with the ungated `AddTipCandidate` on a reorg, then disconnects to the fork and connects forward (where each block meets the coverage gate in `ConnectTip`).
  - [ ] `ChainstateManager::AddTipCandidate()` lines 887-891 — Inserts into the candidate set with no body, work or coverage check; used for old tips, rollback parents, invalidation parents and recovery seeding.
  - [ ] `ChainstateManager::InvalidateBlock()` lines 1052-1110 — Marks the block failed durably, disconnects until it leaves the active chain and re-adds each disconnected tip's parent with the ungated `AddTipCandidate`; does not clear `m_coverage_latched` or `m_admission_matched` for the disconnected blocks.
  - [ ] `ChainstateManager::ReconsiderBlock()` lines 1161-1225 — Clears failed marks and BODY_MISMATCH parks for the block, its descendants and ancestors and routes each through the gated `TryAddBlockIndexCandidate`, so reconsidered blocks still need coverage to become candidates.
  - [ ] `ChainstateManager::PruneCandidates()` lines 1336-1350 — Drops candidates worse than the tip or failed, and erases coverage-pending entries that are failed or have less work than the tip.
  - [ ] `ChainstateManager::SeedCandidatesAfterRecovery()` lines 699-716 — Besides latching coverage for the whole restored active chain, adds every non-failed leaf of the restored index (including off-main forks) via the ungated `AddTipCandidate`; their unconnected ancestors are still gated in `FindMostWorkCandidate`.

- [ ] `specie/node/src/chainstate/validation.hpp`
  - [ ] `CheckBlockHeaderFields()` — Declared as the version/rulesVersion checks run even when the regtest skip-PoW seam is active.
  - [ ] `BLOCK_FORMAT_VERSION` / `MIN_BLOCK_VERSION` — Header format version constants that must agree with the version the fold binds.

- [ ] `specie/node/src/chainstate/validation.cpp`
  - [ ] `CheckBlockHeaderFields()` — Requires `nVersion == BLOCK_FORMAT_VERSION` and `rulesVersion == RULES_VERSION`, documented as the selector of the aggregate verifying key, so unknown rulesets are rejected before verification.
  - [ ] `CheckBlockHeader()` — Field checks plus `CheckProofOfWork` against the header's own nBits (context-free PoW, not nBits correctness).
  - [ ] `CalculateHeadersWork()` — Sums `(~target/(target+1))+1` per header, silently skipping invalid nBits; stated as not wired into production.
  - [ ] `CheckHeadersAreContinuous()` — Checks each header's `hashPrevBlock` equals the previous header's id in a headers batch (native parent-link check).

- [ ] `specie/node/src/chainstate/block_commit.hpp`
  - [ ] `CommitResult::RELEASE_VERIFY_UNAVAILABLE` — Distinguishes a missing/unavailable release verifier (halt) from a bad release proof (VALUE_FAIL).
  - [ ] `BlockCommit::SetReleaseVerifier()` / `SetRequireReleaseVerify()` — Install the release verifier used at connect and whether releases above the aggregation lag fail closed when they cannot be verified.
  - [ ] `BlockCommit::Connect()` declaration — Takes the header's expected state root, bridge root and bridge-op digest that the native connect path compares against.

- [ ] `specie/node/src/chainstate/block_commit.cpp`
  - [ ] `BlockCommit::Connect()` lines 137-198 — Refuses bridge ops when no bridge state is installed, calls `BridgeState::ApplyBlock` with the release verifier and `require_verify`, maps `BadReleaseProof` to VALUE_FAIL and verifier-unavailable to RELEASE_VERIFY_UNAVAILABLE, then checks `BridgeRoot(bridge_op_digest)` equals the header's bridgeRoot.
  - [ ] `BlockCommit::Connect()` lines 240-265 — Compares the coin-state root computed natively against the header's stateRoot (native check that the aggregate's state-root claim agrees with).

- [ ] `specie/node/src/chainstate/block_transition.cpp`
  - [ ] `AppendBodyOps()` / `BuildBlockOps()` lines 41-101 — Builds the canonical op list (matured coinbase, per-tx deletes/inserts and the tx's own bridge op, then releases above AGG_LAG after `CheckRelease`) whose fold must equal the block AIR's op order for the native executionRoot to match the proven one.
  - [ ] `ComputeExecutionRoot()` lines 212-231 — Native executionRoot as the height-dependent op-digest fold over the op list; compared with the header's executionRoot at submit, admission and connect.
  - [ ] `ComputeBridgeOpDigest()` lines 233-269 — Folds lock, release and register ops into bridgeOpDigest (release index kept, lock/register index zeroed, release gross carried in leaves); the value from which the native bridgeRoot is derived and which the fold's bridge-block proof must reproduce.
  - [ ] `BridgeOpDigestFromBody()` lines 271-281 — Strictly decodes a serialized body and derives its bridge-op digest; used by connect to obtain the expected bridge digest from the resolved body.

- [ ] `specie/node/src/chainstate/block_prescreen.hpp`
  - [ ] `PrescreenBody()` — Connect-time structural screen: bridge-op ceiling, no ordinary tx after a bridge tx, tx expiry, no releases at or below AGG_LAG and registration envelope; unlike `SubmitBlock` it does not check the capacity class.

- [ ] `specie/node/src/chainstate/bridge_state.hpp`
  - [ ] `BridgeState::RegWords` / `RegWordsFor()` — The registered `release_vk_commit` and burn contract per chain that release-batch verification must bind to.
  - [ ] `BridgeState::ApplyBlock()` declaration — Optional `ReleaseVerifier*` and `require_verify` flag; with a null verifier and `require_verify=false` release proofs are not checked.
  - [ ] `BridgeState::SeedRegWordsForTest()` (`#ifdef SPECIE_TEST_SEAMS`) — Test seam that overwrites a chain's registered release VK commitment in memory; compiled only with `SPECIE_TEST_SEAMS` (BUILD_TESTING).

- [ ] `specie/node/src/chainstate/bridge_state.cpp`
  - [ ] `BridgeState::ApplyBlock()` lines 608-625 — Only for `height > AGG_LAG` checks witness count in [1, MAX_RELEASE_BATCHES], per-witness `b_cnt` in [1, MAX_BRIDGE_PROOFS] and that the witnesses cover all releases; releases at or below AGG_LAG skip this and proof verification entirely.
  - [ ] `BridgeState::ApplyBlock()` lines 650-702 — Requires canonical Words in params and release fields, looks up the registered VK commitment and anchor, and calls `ReleaseVerifier::VerifyBatch`; a `RELEASE_VERIFIER_UNAVAILABLE` result is silently treated as success when `require_verify` is false.
  - [ ] `BridgeState::ApplyBlock()` lines 704-755 — Applies per-release gate checks and the sequential registry/nullifier release transition after this block's registrations and locks (native sequencing the aggregate must match).
  - [ ] `BridgeState::BridgeRoot()` — Derives the header bridgeRoot from the bridge state root and the block's bridge-op digest.
  - [ ] `BridgeState::LoadBound()` — On startup accepts persisted bridge state only if its recomputed root equals the bound root and registration words are complete.

### node/src/chainstate — chain params, proof of work and block index

- [ ] `specie/node/src/chainstate/chainparams.hpp`
  - [ ] `SigningNetworkId()` — Maps chain type to network id (main 1, test 2, regtest 3, default 3); the network id the aggregate's network binding must equal.
  - [ ] `ConsensusParams` — Per-network pinned values (powLimit, hashGenesisBlock, ring depth, coinbase maturity, anchor floor) used as verifier inputs and genesis pins.

- [ ] `specie/node/src/chainstate/chainparams.cpp`
  - [ ] `MAINNET_GENESIS_HASH` / `TESTNET_GENESIS_HASH` / `REGTEST_GENESIS_HASH` and POW_LIMIT constants — Pinned genesis identifiers and MAX_TARGET values per network.
  - [ ] `CreateGenesisBlock()` — Builds the genesis header from `RGenesisStateRootBytes`, the ring genesis root for the given ring depth, fixed payload/execution/bridge roots and baseFee 2; these are the genesis values the fold base case must reproduce.
  - [ ] `ConsensusInvariantsHold()` — Enforces ring depth in [1,63) and `nCoinbaseMaturity == 1 << nRingDepth`, tying chain params to the fold's baked ring depth.
  - [ ] `CMainParams()` / `CTestNetParams()` / `CRegTestParams()` — Construct each network's genesis and assert its hash equals the pinned id (assert stays on in Release); regtest uses ring depth 3 so needs its own VK.

- [ ] `specie/node/src/chainstate/pow.hpp`
  - [ ] `CheckProofOfWork()` / `GetTargetFromBits()` declarations — Native PoW and compact-decode interface that the in-circuit nBits decode must match.

- [ ] `specie/node/src/chainstate/pow.cpp`
  - [ ] `CheckProofOfWork()` — Rejects negative, overflowing or zero compact targets and targets above powLimit, recomputes `PowHash` (null for non-canonical roots) and requires hash <= target; the native definition of per-block PoW.
  - [ ] `GetTargetFromBits()` — Compact decode returning 0 on negative/overflow/zero.
  - [ ] `CalculateASERT()` — Native ASERT next-target computation; ASERT correctness is documented as not proven in-circuit, so this native check is the only enforcement.

- [ ] `specie/node/src/chainstate/arith_uint512.hpp`
  - [ ] `WidenTo512()` / `NarrowTo256()` — 512-bit intermediates used only by ASERT; not used for cumulative work.

- [ ] `specie/node/src/chainstate/blake3_pow.hpp`
  - [ ] `PowWords()` / `PowDigest()` / `PowHash()` declarations — Specify the canonical limb stream (domain tag, LE 16-bit limbs, 12-limb Word roots), its Poseidon2 fold, and the Blake3 combiner whose output is both PoW value and block id.

- [ ] `specie/node/src/chainstate/blake3_pow.cpp`
  - [ ] `PowWords()` — Encodes header fields into the PoW limb stream and returns nullopt if any Word-root limb is >= the KoalaBear prime; this encoding must match the fold's in-circuit header identifier derivation.
  - [ ] `PowDigest()` — Left-folds the 9 PoW Words with width-24 Poseidon2 `hash_two_n12` into the 12-limb pow_digest.
  - [ ] `PowHash()` — Blake3(POW_DOM_OUTER BE || len LE || 292-byte header || pow_digest) = hashPow/block id, the value the node passes to the aggregate verifier.
  - [ ] `HashWithExtraNonce()` — Mining midstate variant of PowHash; must equal PowHash for the substituted header.

- [ ] `specie/node/src/chainstate/pow_c_abi.cpp`
  - [ ] `specie_pow_hash()` / `specie_pow_digest()` — C-ABI over the header PoW hash taking a bare `header292` pointer with no length argument; the callee deserializes exactly 292 bytes from it, so the caller's buffer size is unchecked (exported in the shared PoW library used by the functional tests).

- [ ] `specie/node/src/chainstate/block.hpp`
  - [ ] `CBlockHeader` — The 292-byte header layout (offsets from generated consensus constants) including the stateRoot, ringRoot, executionRoot, bridgeRoot and baseFee fields the aggregate exposes.

- [ ] `specie/node/src/chainstate/block.cpp`
  - [ ] `CBlockHeader::GetHash()` — Block id = PowHash, mapping non-canonical headers to the null id.
  - [ ] `CBlockHeader::Serialize()` / `Deserialize()` — Fixed LE layout of the header bytes hashed into the id and passed to the aggregate/receipt verifiers; Deserialize requires exactly 292 bytes.

- [ ] `specie/node/src/chainstate/chain.cpp`
  - [ ] `GetBitsProof()` — native per-block work `(~target / (target+1)) + 1` from compact nBits, returning 0 (not rejecting) for negative, overflowing or zero targets; this is the native work the node sums into nChainWork and supplies as the aggregate's expected cumulative work, so it must equal the in-circuit work24/nBits decode for every accepted nBits.

- [ ] `specie/node/src/chainstate/block_manager.cpp`
  - [ ] `BlockManager::AddToBlockIndex()` lines 33-57 — sets `nHeight = pprev->nHeight + 1` and `nChainWork = pprev->nChainWork + GetBlockProof(*pindex)` (genesis: its own block proof); these index values are the native height and cumulative work later compared against the aggregate's public inputs (cumulative work as tip minus genesis work).

- [ ] `specie/node/src/chainstate/chain.h`
  - [ ] `CBlockIndex` — Specie's forked block-index type (`nHeight`, `nBits`, `nChainWork`, `pprev`); shares the include guard `BITCOIN_CHAIN_H` with `bitcoin_shell/chain.h`, whose `CBlockIndex` has a different layout (`uint64_t` vs `unsigned int` `nDataPos`/`nUndoPos`), so which definition a TU sees depends on include-path order.
  - [ ] `CBlockIndex::GetAncestor()` — ancestor lookup used to derive the covered block, its height and cumulative work for aggregate verification inputs; must stay on the evaluated branch.
  - [ ] `GetBlockProof()` inline overloads / `GetBitsProof()` declaration — native per-block work from nBits that feeds `nChainWork` and the expected cumulative work.
  - [ ] Fork-choice work comparator (lines ~236-245) — orders candidates by `nChainWork`, the same native value compared against the aggregate's cumulative work.

### node/src/chainstate, node/src/storage, node/src/ledger — admission sinks, body store, coin state and persistence

- [ ] `specie/node/src/chainstate/state_commit_sink.hpp`
  - [ ] `AdmissionVerdict` — Four-way admission verdict on a block's parent-relative roots (MATCH, TORN, LIE, DEFER) consumed by fork choice.
  - [ ] `IStateCommitSink::Result` — Connect/disconnect outcome; `BODY_MISMATCH` (body does not reproduce the PoW-valid header) parks without condemning, `REJECT_INVALID` condemns, `ENGINE_POISONED` halts.
  - [ ] `IStateCommitSink::VerifyRootsForAdmission()` default — The base-class default returns MATCH, so any sink that does not override it admits every block's roots.
  - [ ] `IStateCommitSink::HasConnectableBody()` / `ClassifyBody()` defaults — Defaults report every block as having a durable, connectable body (the test sink); the live sink overrides both.

- [ ] `specie/node/src/chainstate/coin_state_commit_sink_graft.hpp`
  - [ ] `SetPayloadReconstructor()` / `SetPendingVerifier()` / `SetAdmissionVerifier()` lines 81-96 — Hooks through which the node supplies the payloadRoot/ring/exec/baseFee re-derivation for durable and pending bodies and for admission; when a hook is unset the sink falls back (reconstruct: Unavailable; pending: fail closed; admission: MATCH).
  - [ ] `PeekPendingBody()` — Returns a staged (not yet durable) body without consuming it; used by `GetBlockBody` so producer and bridge-witness reads can see bodies that have not been re-checked at connect.

- [ ] `specie/node/src/chainstate/coin_state_commit_sink_graft.cpp`
  - [ ] `CoinStateCommitSink::GetPayload()` lines 46-94 — Resolves the connect payload: a staged pending body is used only if the pending verifier re-derives its effects and checks them against the header, otherwise it falls back to reconstructing from the durable body; with no pending verifier it fails closed rather than trusting caller-supplied effects.
  - [ ] `CoinStateCommitSink::OnConnect()` lines 257-335 — Maps payload Mismatch/Unavailable to BODY_MISMATCH and I/O faults to ENGINE_POISONED, halts if the live coin-state root differs from the parent's header stateRoot, derives the bridge-op digest from the resolved body and calls `BlockCommit::Connect` with the header's stateRoot and bridgeRoot.
  - [ ] `CoinStateCommitSink::OnConnect()` lines 336-391 — Maps `CommitResult` codes to REJECT_INVALID or ENGINE_POISONED (release-verifier unavailable halts rather than condemns), with condemnation of the block gated on first proving the node's own state and bridge sound.
  - [ ] `CoinStateCommitSink::VerifyRootsForAdmission()` lines 531-535 — Forwards to the node-installed admission verifier, returning MATCH when none is installed (fail-open forwarder in front of the admission classifier).
  - [ ] `CoinStateCommitSink::ClassifyBody()` / `HasConnectableBody()` lines 554-571 — Pending if staged, Durable if `BLOCK_HAVE_DATA`, CountedBodyless if counted without a body, else Absent.
  - [ ] `CoinStateCommitSink::PersistBridgeBestEffort()` lines 158-182 — Persists the bridge state after a committed connect/disconnect as a separate, best-effort write; a failure only logs, leaving `bridge.dat` stale-behind the tip pointer for startup to detect and rebuild.
  - [ ] `CoinStateCommitSink::RecoverCoinState()` / `OurStateProvenSoundBeforeCondemn()` lines 184-221 — Deep-check memo: before condemning on a state-root or slot rejection runs `CheckConsistency(true)` once per process and memoizes success in `m_state_self_checked`; only `RecoverCoinState()` (engine reopen after a poisoned commit) resets the memo, so later condemnations trust the earlier pass.
  - [ ] `CoinStateCommitSink::OurBridgeProvenSoundBeforeCondemn()` lines 223-255 — Before condemning a bridge mismatch, re-verifies the parent's bridge state via the installed hook; returns true (allow condemnation) when no bridge, no hook or no parent is present.

- [ ] `specie/node/src/chainstate/body_resolution.h`
  - [ ] `BodyResolution` / `IsConnectable()` — Classifies a block's body as Absent, CountedBodyless (local missing body, defer never condemn), Pending or Durable; only Pending and Durable are connectable, the input to the candidate door and `ConnectTip`'s body assertion.

- [ ] `specie/node/src/chainstate/body_store.hpp`
  - [ ] `BodyStore` — Framed `magic | size | payload | sha256(payload)` block-body records; the trailing hash detects torn writes but authenticates only against the stored digest, not against the header's payloadRoot.
  - [ ] `BodyStore::TestSetFailReads()` / `TestOverwriteBody()` — Test hooks compiled into the production class that fail reads or overwrite a stored record with a correctly re-framed body (which then passes `ReadBody`'s hash check).

- [ ] `specie/node/src/chainstate/body_store.cpp`
  - [ ] `BodyStore::ReadBody()` lines 138-163 — Checks frame magic, size <= MAX_PAYLOAD_BYTES and the trailing SHA-256 of the payload; it does not compare the body with the header's payloadRoot, which callers must do separately.
  - [ ] `BodyStore::TestOverwriteBody()` lines 165-183 — Rewrites a record in place with a fresh valid frame and hash, so a substituted body is indistinguishable from the original to `ReadBody`.

- [ ] `specie/node/src/chainstate/chain_persistence_graft.cpp`
  - [ ] `RebuildBlockTreeFromSubstrate()` — On restart decodes every persisted index entry, keeps only entries whose recomputed header hash equals their key, re-links them parent-before-child from the pinned genesis, restores the persisted validity status without re-running PoW or contextual checks, and requires the committed tip pointer's height and stateRoot to match.
  - [ ] `ReloadFailedBlocks()` — Reloads failed-marked entries missing after the rebuild, again only if their header hashes to the key and the parent is present.

- [ ] `specie/node/src/chainstate/disk_index_codec.hpp`
  - [ ] `DecodeDiskIndex()` / `HeaderFromDisk()` — Strict decode of a persisted index entry (trailing bytes rejected) and header reconstruction with the stored hashPrev; the restored header's hash is what restart compares against the entry key.

- [ ] `specie/node/src/chainstate/recovery.hpp`
  - [ ] `RecoveryResult` — FRESH / IN_SYNC / REPAIRED_BEHIND / REPAIRED_AHEAD / LAST_RESORT outcomes of reconciling the coin state to the committed tip; `Startup` treats only FRESH as permission to initialise genesis.

- [ ] `specie/node/src/chainstate/recovery.cpp`
  - [ ] `RepairBodyStore()` lines 23-55 — Enumerates every persisted index entry (refusing on an incomplete scan or a decode failure), collects the committed body positions in the active blk file, refuses if a committed body lies in a later file, and lets `BodyStore::RepairTail` drop only an uncommitted torn tail; committed bodies are identified from index entries, not authenticated against header payloadRoots.

- [ ] `specie/node/src/chainstate/state_recovery.cpp`
  - [ ] `RecoverCoinState()` lines 65-79 — With no tip pointer, returns FRESH only if no tip key and no index entries exist and the coin root equals `RGenesisStateRootBytes()`, else LAST_RESORT, so a committed store is never re-initialised as genesis.
  - [ ] `RecoverCoinState()` lines 81-95 — IN_SYNC when the coin root equals the tip pointer's stored root (clears the pending-connect marker); otherwise requires a deep `CheckConsistency(true)` before any replay.
  - [ ] `RecoverCoinState()` lines 97-127 — Rolls forward (coin root equals the tip's parent header stateRoot) by re-applying the tip's stored journal, or rolls back a pending connect at P.height+1 by reverting its journal; each replay must land exactly on the tip pointer's stored root `P.root`, which is checked against the stored tip record rather than the tip header's stateRoot.
  - [ ] `ApplyJournalIs()` lines 43-61 — Replays a stored placed-journal record forward or in reverse, compares the resulting root with the expected root and checkpoints; the journal record itself is read from BlockDB without other authentication.

- [ ] `specie/node/src/storage/block_db.hpp`
  - [ ] `TipPointer` — The committed-tip record (height, block hash, coin-state root) that is the single linearization point for the visible chain and the reference every other store is reconciled to at startup.
  - [ ] `BlockDB` durable-write API — `CommitConnect` (index entry + tip flip + pending-marker erase in one synced batch), `CommitTip`, `WriteJournal`, `WritePendingConnect`, `MarkFailedAtomic`, `WriteIndexSync` and unsynced tx-location writes; the store boundaries DURABLE-WRITE-ORDERING describes.
  - [ ] `BlockDB::TestSetFailWrites()` … `TestPlantMalformedIndexKey()` — Fault-injection setters compiled into the production class (not behind a test macro) that make writes, journal reads, index reads and iteration fail.

- [ ] `specie/node/src/storage/block_db.cpp`
  - [ ] `SerializeTip()` / `DeserializeTip()` lines 72-91 — 88-byte tip encoding (u64 LE height, 32-byte hash, 48-byte root); only the length is checked on read.
  - [ ] `BlockDB::CommitConnect()` lines 215-228 — Writes the block's index entry, the new tip pointer and the pending-connect erase in one synced LevelDB batch; coin state, bodies and bridge state are written outside this batch.
  - [ ] `BlockDB::CommitTip()` / `ReadTip()` lines 268-281 — Disconnect tip flip as a synced single-key batch, and the tip read used by recovery.
  - [ ] `BlockDB::ReadAllIndexEntries()` lines 293-324 — Iterates all `b`+hash index rows, marking the scan incomplete on unreadable keys/values or iterator error; entries are returned as stored, keyed by hash, without checking that the entry's header hashes to its key (callers must).

- [ ] `specie/node/src/ledger/i_coin_state.hpp`
  - [ ] `ICoinState::CheckConsistency()` default — The interface default returns `Consistency::Ok` without checking anything, so any implementation that does not override it passes both the startup consistency check and the deep check before condemnation.
  - [ ] `ICoinState::ApplyPlaced()` / `RevertPlaced()` / `ApplyPlacedRecordForward()` defaults — Default implementations return MALFORMED; `ApplyPlacedRecordForward` replays a recorded placement during recovery rather than re-deriving it.

- [ ] `specie/node/src/ledger/coin_state.cpp`
  - [ ] `CoinState::OpenDurableInto()` lines 436-475 — Marks the engine `recovery_failed` if open/reopen throws or if no durable metadata exists on a non-empty tree; an empty tree without metadata is accepted as the genesis root and left to startup recovery to classify fresh vs torn.
  - [ ] `CoinState::ApplyPlacedRecordForward()` lines 568-599 — Recovery roll-forward: decodes the stored record, rejects non-canonical commitment limbs, re-runs placement and requires the regenerated journals to equal the stored ones before returning the new root.
  - [ ] `CoinState::Checkpoint()` lines 639-662 — Commits the in-memory engine durably and only then updates `persisted_root`; exceptions map to IO_ERROR/CORRUPT.
  - [ ] `CoinState::CheckConsistency()` lines 664-668 — Returns MissingHighWater if the open failed, else the engine's cheap or deep check; the deep check is the only fsck that re-derives every node hash.

### node/src/node — startup, node context, coverage gate, locking and peer wiring

- [ ] `specie/node/src/node/init.cpp`
  - [ ] `AppInitParameterInteraction()` lines 254-257 — Refuses to start on mainnet (provisional genesis), so mainnet pins are not exercised by a running node yet.
  - [ ] `AppInitParameterInteraction()` lines 355-370 — `-aggproof` defaults on for mainnet/testnet and `-aggproof=0` is rejected off regtest; `-provefri!=0` (dev FRI, different VK) is rejected off regtest.
  - [ ] `AppInitParameterInteraction()` lines 424-444 — Under `SPECIE_HAVE_FOLD`, selects and asserts the release FRI mode via the fold ABI, checks the release verifier profile pin (only when `prove_fri == 0`), and runs `CheckFoldVkDigest()` so an embedded fold VK not matching its pinned digest aborts startup.
  - [ ] `AppInitParameterInteraction()` lines 445-501 — On a `-prove` node spawns specie-proverd, preflights its baked vk_digest against the node pin (production FRI only) and protocol version, then installs `MakeVerifierClient(daemon_client)` as the node's aggregate verifier, so every peer aggregate is verified out-of-process by the daemon.
  - [ ] `AppInitParameterInteraction()` lines 502-513 — Otherwise installs the in-process `MakeFoldVerifier(RingDepth())`, the fold release verifier, and (unless mock flags) the fold history-receipt verifier.
  - [ ] `AppInitParameterInteraction()` lines 514-536 — Without `SPECIE_HAVE_FOLD`, refuses value-bearing networks; `-provemock` / `-verifymock` install the mock aggregate verifier via `EnableMockVerifier()`, which refuses off regtest.

- [ ] `specie/node/src/node/node_context.hpp`
  - [ ] `AggproofHalted()` — Halt predicate: enforcement on, not in IBD, best header above connectable height; IBD affects only halt reporting, not gating.
  - [ ] `NodeContext::AggVerdict` / `AggCoverage` / `AggCovered()` — Verdict struct and classes; `AggCovered` accepts only Exempt or Covered (rc 0), the shared accept predicate of every gate.
  - [ ] `NodeContext::AggVerifyInputs` — Inputs the node passes to the aggregate verifier: serialized header of the attested ancestor, its rulesVersion, height, cumulative work (32 B), genesis state root (48 B) and genesis id (32 B); no network id or root(F_1) field.
  - [ ] `m_agg_verified_ancestors` / `m_agg_active` / `m_agg_acquiring` — In-memory set of ancestors whose stored aggregate verified, and the active/acquiring coverage cursors that `CoverageForBranch` trusts without re-verification.
  - [ ] `m_null_verifier` / `m_mock_verifier` / `EnableMockVerifier()` — Null and mock aggregate verifier members present in production builds; selection of the mock is runtime-gated to regtest.
  - [ ] `m_agg_verifier` / `m_release_verifier` / `m_history_verifier` / `m_aggproof_enforce` lines 838-847 — Process verifier pointers and the enforcement switch are plain members, neither atomic nor `GUARDED_BY(::cs_main)`, though they are read from the release worker, history/light-serve threads and the connect path; publication ordering against the verifier they designate is not enforced.

- [ ] `specie/node/src/node/node_context.cpp`
  - [ ] `NodeContext::Startup()` lines 430-435 — Creates the aggregate store and installs a `NullVerifier` as the default aggregate verifier when none has been set.
  - [ ] `NodeContext::Startup()` lines 474-485 — Requires release verification on non-regtest networks and refuses startup if no release verifier is installed.
  - [ ] `NodeContext::Startup()` lines 553-561 — Installs the chainstate coverage gate: returns true when `-aggproof` enforcement is off, else requires `AggCovered(AggproofVerdict(index, erase_bad=true))`.
  - [ ] `NodeContext::Startup()` lines 760-768 — Installs the weak-subjectivity checkpoint gate comparing the history frontier root at the checkpoint height to the shipped root.
  - [ ] `NodeContext::Startup()` lines 781-799 — On restart walks back from the active tip, re-verifies each stored aggregate with `VerifyAggregateForAncestor` and adopts the first that returns 0 as `m_agg_active` (persisted aggregates are re-verified).
  - [ ] `NodeContext::FrontierRootOfAncestry()` — Computes the history frontier root at height H from the history service or by replaying block ids into a `HistoryArchive`; this is the node-side root used by the checkpoint gate.
  - [ ] `NodeContext::RingDepth()` / `SigningNetworkId()` — Ring depth from chain params (selects the fold VK) and the network id derived from chain type.
  - [ ] `NodeContext::ConnectAssembledBlock()` lines 2096-2100 — Locally assembled blocks are rejected under enforcement unless `AggproofAccept` passes.
  - [ ] `NodeContext::GenerateBlock()` lines 2340-2348 — Mined blocks are gated by `AggproofAccept`, mapping Invalid/ConfigUnavailable to failure and others to AggPending.
  - [ ] `NodeContext::VerifyReleaseBundle()` — Dry-run release verification using the registered VK commitment, burn contract and anchor at next height; returns RELEASE_VERIFIER_UNAVAILABLE when no verifier or bridge is installed.
  - [ ] `NodeContext::SubmitBlock()` lines 2995-3008 — For a block that did not become tip, reports AGG_PENDING when enforcement is on and `AggproofVerdict` is not covered.
  - [ ] `NodeContext::UpdateForReorg()` lines 5113-5145 — On reorg moves `m_agg_active` to the acquiring cursor if on the new branch, otherwise to the nearest ancestor in `m_agg_verified_ancestors`, and re-observes aggregates for connected blocks.
  - [ ] `NodeContext::SetAggregateVerifier()` — Clears `m_agg_verified_ancestors` and selects the given verifier, falling back to the owned verifier and then the null verifier.
  - [ ] `NodeContext::SetReleaseVerifier()` / `SetOwnedReleaseVerifier()` — Propagate the release verifier into `BlockCommit`.
  - [ ] `NodeContext::SetHistoryReceiptVerifier()` — Installs the history-receipt verifier used by RPC/light serving.
  - [ ] `NodeContext::SetRequireReleaseVerifyForTest()` — Production-compiled test setter that can turn off fail-closed release verification at runtime.
  - [ ] `NodeContext::EnableMockProducer()` — Regtest-only installation of `MockFoldClient` keyed to the genesis id.
  - [ ] `NodeContext::EnableMockVerifier()` — Installs `MockAggregateVerifier` as the aggregate verifier; refuses unless chain type is REGTEST.
  - [ ] `NodeContext::OnSameBranch()` — True iff one block is the ancestor of the other at its height; the same-branch predicate for coverage.
  - [ ] `NodeContext::NoteAggregateAdopted()` — Advances `m_agg_active` for aggregates on the active branch and `m_agg_acquiring` for other branches, with rules preventing a different-branch aggregate from displacing one on the blocking branch.
  - [ ] `NodeContext::CoverageForBranch()` — Coverage height of a block's branch taken from the active/acquiring cursors if on the same branch; used as an unverified-shortcut in `AggproofVerdict`.
  - [ ] `NodeContext::BranchCoverage()` — Adds `CoverageHeight()` (store-presence-based, not verification-based) for branches containing the active tip; feeds pull/episode logic.
  - [ ] `NodeContext::AggPullTarget()` — Requests an aggregate for the best-header branch when its cursor coverage is more than AGG_LAG behind.
  - [ ] `NodeContext::ClassifyAggCoverage()` — Maps a verdict to Exempt/Pending/Covered (rc 0)/TransientUnavailable (rc<0)/ConfigUnavailable (VK_UNAVAILABLE)/Invalid (other positive).
  - [ ] `NodeContext::AggproofVerdict()` — Exempts N <= AGG_LAG; accepts if cursor coverage on the block's branch >= N-AGG_LAG; else scans ancestors from N-1 down to N-AGG_LAG, trusting cached-verified ancestors with a stored file, otherwise reading and verifying each stored aggregate and optionally erasing provably bad ones.
  - [ ] `NodeContext::HeldAggregateForBlockHex()` / `ActiveAggregateBytes()` — Return raw stored aggregate bytes for serving (light/RPC) without re-verification; `ActiveAggregateBytes` selects via store-presence `CoverageHeight()`.
  - [ ] `NodeContext::DeriveAggVerifyInputs()` — Derives verifier inputs from the node's own index: ancestor header bytes and rulesVersion, height, `nChainWork(A) - nChainWork(genesis)` as BE cumulative work, `RGenesisStateRootBytes()`, and the index genesis hash as gid.
  - [ ] `NodeContext::VerifyAggregateWithInputs()` — Calls the installed `AggregateVerifier::Verify` with the derived inputs and the untrusted aggregate bytes.
  - [ ] `NodeContext::VerifyAggregateForAncestor()` — Duplicate derivation of the same inputs (header, height, cumulative work minus genesis work, genesis root, genesis id) and verify call used by verdict and restart paths.
  - [ ] `NodeContext::AggregateRelayEnabled()` — Relay participation iff the installed verifier is not the null verifier (a mock verifier counts as enabled).
  - [ ] `NodeContext::ActiveAggregate()` — Answers GETAGGTIP with the first stored aggregate walking back from the active tip, without verification of the bytes.
  - [ ] `NodeContext::CoverageHeight()` — Height of the newest active-chain block with a stored aggregate file (`Has()` only), memoized by tip and store epoch.
  - [ ] `NodeContext::CoverageForAnnouncement()` — Branch coverage of an announced block from the cursors.
  - [ ] `NodeContext::VerifyStoreAndNoteAggRound()` — Verifies/stores a solicited reply and classifies the round outcome; `AGG_ALREADY_HELD` counts as success only if branch coverage advanced.
  - [ ] `NodeContext::VerifyStoreAggImpl()` — For an unknown ancestor returns AGG_UNKNOWN_ANCESTOR; for a held one re-verifies stored bytes before re-adoption and checks they did not change; otherwise verifies the peer bytes with node-derived inputs and only on rc 0 writes, marks verified, adopts and re-runs `ReconsiderCoverage`/`ActivateBestChain`.
  - [ ] `NodeContext::EraseProvablyBadAggregateAt()` — Removes a stored aggregate that verified with a positive non-VK_UNAVAILABLE code and clears its verified mark.
  - [ ] `NodeContext::CommitAggregate()` — Producer path that writes own (unverified) aggregate bytes, first removing the verified mark and resetting cursors pointing at that ancestor.
  - [ ] `NodeContext::AggproofAccept()` — Enforcing gate with `erase_bad=true`; accepts only Exempt/Covered.
  - [ ] `NodeContext::RetryWithheldCoverageIfArmed()` — After transient verifier unavailability, re-runs coverage reconsideration and activation.
  - [ ] `NodeContext::ProduceBundleUpTo()` lines 4890-4925 — After the producer folds new heights, re-verifies the top folded aggregate with node-derived inputs before marking it verified and adopting it.
  - [ ] `NodeContext::LatestAggregateTip()` — Selects the newest active-chain block whose stored aggregate re-verifies with node-derived inputs; used as the default tip for served history receipts.
  - [ ] `NodeContext::VerifyHistoryReceiptForTip()` — Looks up the tip by hash in the block index (any branch), derives aggregate inputs, reads the stored aggregate, selects the fold VK by `(rulesVersion, RingDepth())` and calls `CheckHistoryReceipt` with the claim header and path.
  - [ ] `NodeContext::VerifyServedHistoryReceipt()` — Builds the receipt path from the history service at the chosen tip (explicit tip or `LatestAggregateTip()`), takes the claim header from the tip's ancestry, and verifies it via `VerifyHistoryReceiptForTip`.
  - [ ] `NodeContext::SubmitRelayedReleaseBatch()` / `SubmitReleaseBatchRpc()` / `VerifyReleaseBatchRpc()` — Route P2P and RPC release batches into `ReleaseAdmission` (screen and verify), returning NodeNotReady when admission is absent.
  - [ ] `NodeContext::SubmitBlock()` lines 2803-2846 — Header gates before any body work: context-free header check, known-failed/pre-index reject caches, min-PoW, `nBits == GetNextWorkRequired(parent)` (skipped when the regtest skip-contextual seam is on), future-time and MTP checks; height is taken from the parent index, not the submitter.
  - [ ] `NodeContext::SubmitBlock()` lines 2848-2856 — Strictly decodes the relayed body and rejects it as INVALID unless `ComputePayloadRoot(body)` equals the header's payloadRoot; this native check is the only binding of the body (including release proofs) to the header.
  - [ ] `NodeContext::SubmitBlock()` lines 2858-2879 — Structural rejects: bridge-op ceiling and position, releases at or below AGG_LAG, capacity class 0 (unprovable block), and body signature verification under the node's signing network id and the parent-derived height.
  - [ ] `NodeContext::SubmitBlock()` lines 2903-2936 — When the parent's body is counted, recomputes the required baseFee and the ring and execution roots from the parent state and rejects any mismatch with the header; when it is not, these checks are deferred to admission/connect.
  - [ ] `NodeContext::SubmitBlock()` lines 2942-2966 — Accepts the header into the index, writes the body durably, stages it with its derived effects as a pending payload, and calls `ActivateBestChain`, where the coverage gate decides activation.
  - [ ] `NodeContext::Startup()` lines 486-501 — Wires the coin-state commit sink with the node's payload reconstructor (`ReconstructConnectPayload`), pending verifier (`VerifyPendingPayload`) and admission verifier (`VerifyBlockRootsForAdmission`), the three native body-to-header checks in front of connect.
  - [ ] `NodeContext::Startup()` lines 619-663 — On restart rebuilds the block index from the DB (refusing startup if the tip pointer exists but the index is unreadable), requires the committed tip's body to be readable, reloads failed marks and calls `SeedCandidatesAfterRecovery`, which latches coverage for the whole restored active chain without re-verifying aggregates.
  - [ ] `NodeContext::DeriveCheckedEffects()` lines 3843-3879 — Requires `ComputePayloadRoot(body) == index.payloadRoot`, re-derives ring and execution roots and the required baseFee from the parent and rejects any mismatch with the header (Mismatch, or LocalIoFault on unreadable ancestor bodies).
  - [ ] `NodeContext::VerifyBlockRootsForAdmission()` lines 3881-3937 — Admission classifier: TORN if the block's or any maturity-window ancestor's body does not hash to its payloadRoot, LIE if ring/exec roots or baseFee disagree with the parent-derived values, DEFER on missing/unreadable bodies, MATCH otherwise.
  - [ ] `NodeContext::VerifyPendingPayload()` lines 3939-3947 — Strictly decodes a staged pending body and runs `DeriveCheckedEffects` on it, so a pending body is never connected without the payloadRoot/roots/baseFee check.
  - [ ] `NodeContext::ReconstructConnectPayload()` lines 3949-3977 — Reads the durable body (frame-hash checked only), treats read or decode failure of its own body as a fatal local fault, and runs `DeriveCheckedEffects` before returning it for connect.
  - [ ] `NodeContext::GetBlockBody()` lines 3153-3190 — Returns a block body from the in-memory index cache, the durable store (frame hash only) or a staged pending body, without comparing it to the header's payloadRoot; feeds the producer's block wire and bridge witnesses.
  - [ ] `NodeContext::BlockWireByHash()` lines 3818-3836 — Builds the producer block wire as the index header plus `SerializeProducerBody(GetBlockBody(...))` for any block in the index (not only the active chain), re-encoding the body rather than passing the bytes the header's payloadRoot commits to.
  - [ ] `NodeContext::GetConfirmedBridgeWitnessByHash()` lines 3647-3775 — Derives the fold's bridge witness (bridge ops, parent bridgeRoot, bridge snapshot or replay ancestry) from `GetBlockBody` and the parent index, with the replay checked against the parent's committed bridgeRoot via `BridgeReplayMatchesParentCommit`.
  - [ ] `NodeContext::DriveHistoryOnce()` lines 4762-4778 — Drives the history accumulator toward the captured tip's ancestry, refusing heights above HIST_MAX_HEIGHT; the archive it maintains is the source of served history receipts.
  - [ ] `NodeContext::DriveFrontier()` lines 4780-4788 — On tip changes notifies the history worker and drives the membership frontier's reorg rewind and advance.
  - [ ] `NodeContext::Startup()` lines 502-546 — Startup reconciliation order: `RepairBodyStore` (refuse on partial index read), refuse on a failed coin-state open, `RecoverCoinState` against the committed tip pointer (LAST_RESORT refuses startup), then a coin-state consistency check that is deep only after a one-block repair or with `-checkstatedb`/`SPECIE_CHECKSTATEDB`, otherwise the cheap check.
  - [ ] `NodeContext::Startup()` lines 595-616 — Creates and starts the background history worker (which immediately drives the archive toward the active tip) before the block index is rebuilt, `m_agg_active` is restored, bridge state is reconciled and the startup re-activation runs, so archive driving and serving can begin against a not-yet-reconciled chain view.
  - [ ] `NodeContext::Startup()` lines 630-646 — Genesis initialisation path taken only when `RecoverCoinState` returned FRESH (no tip key, no index entries, genesis coin root): checkpoints the coin state and writes the genesis index entry and tip pointer in one `CommitConnect` batch.
  - [ ] `NodeContext::Startup()` lines 801-833 — Accepts the durable bridge state only if its binding names the active tip's height and hash, its `BridgeRoot(tip bridge-op digest)` equals the tip header's bridgeRoot and registration words are complete (absent binding at genesis); otherwise rebuilds from the chain or refuses startup.
  - [ ] `NodeContext::Startup()` lines 836-855 — After a recovered start, re-runs `ActivateBestChain` (refusing on a latched fatal error) and calls `UpdateForReorg` if the tip moved; this runs after `m_agg_active` was restored from the old tip's ancestry.
  - [ ] `NodeContext::Startup()` lines 862-873 — Release-admission tip lock: takes `cs_main`, reads the active tip hash/height, the bridge state and the release mempool, and runs the Phase C callback; `get_verifier` returns the raw `m_release_verifier` pointer to the worker thread without taking any lock.
  - [ ] `NodeContext::SetAggregateVerifier()` lines 3979-3984 — Clears `m_agg_verified_ancestors` under `cs_main`, then swaps `m_agg_verifier` after releasing the lock with a plain (non-atomic) store, so a verification in flight with the old verifier can repopulate the verified set between the clear and the swap.
  - [ ] `NodeContext::SetReleaseVerifier()` lines 3992-3996 — Replaces `m_release_verifier` and the commit path's release verifier with plain pointer stores and no lock, while the release-admission worker reads the same pointer concurrently.

- [ ] `specie/node/src/node/cs_main.cpp`
  - [ ] `cs_main` — Single definition of the global recursive chain lock that serializes the state engine, connect, startup and the release-admission Phase C commit (NODE-ORCHESTRATION O1/O3).

- [ ] `specie/node/src/node/peer_stack.cpp`
  - [ ] `PeerStack::Impl::Impl()` lines 76-95 — Wires `NodeContext` as the `IAggregateRelay`/`IReleaseBatchRelay` used by `PeerManager`, so peer aggregates flow into `VerifyAndStoreAggregate`.
  - [ ] `node.SetAggRelay()` hook line 194 — Relays an aggregate to peers after the node adopts it.

### node/src/node — producer environment, trailing state replica and prover-daemon client

- [ ] `specie/node/src/node/node_fold_client.hpp`
  - [ ] `DeriveLoadClassFromBlockWire()` — Derives the capacity (load) class from the block body and matured-coinbase count with `BlockCapacityClass`, the class the prover daemon folds under; class 0 means unprovable.
  - [ ] `NodeFoldClient::Fold()` — Decodes the witness bundle at the node's ring depth, derives the load class and forwards prev_agg, header, body and bundle to `ProverClient::ProveBundle`; the output aggregate is untrusted until re-verified.

- [ ] `specie/node/src/node/node_producer_env.hpp`
  - [ ] `NodeProducerEnv::Cov()` — Producer coverage = longest active-chain prefix whose blocks all have a stored aggregate file (`Has()` only, no verification).
  - [ ] `NodeProducerEnv::Assemble()` — Gathers block wire, parent state root, effects, ring witness, bridge witnesses and the stored parent aggregate (empty only at H == 1, the base step) for one block hash, rechecking the active block at H after gathering.
  - [ ] `NodeProducerEnv::Commit()` — Stores the daemon-produced aggregate via `CommitAggregate` keyed by the header id, without verifying it first.
  - [ ] `NodeProducerEnv::Assemble()` lines 86-88 and 139-141 — Moves the trailing replica to H-1 before capturing block H's hash, then re-checks only that the active id at H is unchanged after gathering; the view-root-equals-parent-root check inside `AssembleWitnessBundle` is what rejects a replica left on another branch (BundleStale).
  - [ ] `NodeProducerEnv::BlockSegParams()` lines 222-246 — Re-parses the producer body from the block wire and derives the load class with `BlockCapacityClass` over the tx shape, coinbase count, matured count and release count, failing on class 0; this class selects the fold's wrapper key and the bundle padding.

- [ ] `specie/node/src/node/producer_trailing.hpp`
  - [ ] `ProducerTrailing` — The producer's own trailing coin-state replica, the pinned R_{H-1} view (FPSM §7b) from which fold state witnesses are built; it latches Stalled on any replay or root mismatch.
  - [ ] `ProducerTrailing::CatchUpTo()` lines 61-100 — Reverts off-branch and above-target blocks, applies and checkpoints blocks up to the target, then compares the replica root with the header stateRoot of its current block; the final comparison is skipped when `StateRootByHash` fails, so the replica can report success without a header-root check at the target.
  - [ ] `ProducerTrailing::ApplyOne()` lines 137-168 — Applies the next active-chain block's placed effects only if its parent hash equals the replica's current hash, and stalls unless the applied root equals that block's header stateRoot.
  - [ ] `ProducerTrailing::RevertOne()` lines 170-189 — Reverts the current block from its durable revert journal and steps to the parent hash, without comparing the reverted root to the parent header's stateRoot.
  - [ ] `ProducerTrailing::OnReorg()` lines 103-120 — Reverts down to the reported LCA height and checkpoints; correctness relies on the journal replay, as the root is not compared to a header here.

- [ ] `specie/node/src/node/node_durable_blocks.hpp`
  - [ ] `NodeDurableBlocks` — Production `IDurableBlockSource` for the trailing replica and the frontier follower: active block id by height, placed block by hash, whole revert-journal record from BlockDB and parent hash from the decoded index entry; storage faults are reported as absent so the follower stalls.

- [ ] `specie/node/src/node/node_confirmed_chain.hpp`
  - [ ] `NodeConfirmedChain` — Supplies the trailing replica's per-height and per-hash expected state roots from `NodeContext::GetConfirmedStateRoot(ByHash)`, the header-side reference its root checks compare against.

- [ ] `specie/node/src/node/producer_pointer.hpp`
  - [ ] `ReadProducerPointer()` / `WriteProducerPointer()` — 40-byte restart pointer (height, hash) for the trailing replica, written atomically after a checkpoint so it can lag but not overstate; a stale pointer is meant to be caught by a state-root probe at load.

- [ ] `specie/node/src/node/producer_body.hpp`
  - [ ] `SerializeProducerBody()` — Producer wire for the fold: emission, coinbase amounts and owners without salts, matured slots, txs and the bridge-in sections; it is a re-encoding distinct from the relayed body, so the fold cannot recompute payloadRoot from it.
  - [ ] `DeserializeProducerBody()` — Strict parse of the producer wire (emission equals the coinbase sum, 1..MAXCB coinbase outputs with canonical owners, slot bounds, tx count cap, bridge-in sections, no trailing bytes), used by the producer environment and fold client before proving.

### node/src/node, node/src/storage — history frontier, archive, store and worker

- [ ] `specie/node/src/node/frontier_state.hpp`
  - [ ] File header contract lines 3-9 — States the membership frontier (tip - AGG_LAG) does not select or verify aggregates and that light clients must verify the aggregate for the returned blockhash and fold to its state-root public input.
  - [ ] `FrontierState::ApplyOne()` — Replays the frontier block and latches Stalled unless the replayed root equals the header stateRoot (native, not aggregate-attested).

- [ ] `specie/node/src/node/frontier_follower.hpp`
  - [ ] `FrontierFollower::ServeMembership()` — Serves membership proofs against the trailing state at tip - AGG_LAG; relies on the client verifying the aggregate rather than on node-side aggregate verification.

- [ ] `specie/node/src/node/frontier_follower.cpp`
  - [ ] `FrontierFollower::ServeMembership()` lines 189-206 — Serves membership proofs from the trailing coin state at tip - AGG_LAG, reporting Stalled or Corrupt rather than a proof when the follower cannot serve; no aggregate is consulted.
  - [ ] `FrontierFollower::OnReorg()` / `DriveGuarded()` lines 142-175 — Rewinds and re-advances the trailing state on reorg and rebuilds it from scratch when it reports `NeedsRebuild`, latching unavailable on storage faults.

- [ ] `specie/node/src/node/history_archive.hpp`
  - [ ] `HistoryArchive::Append()` — Appends `hist_leaf(id)` and merges equal-size peaks with `hist_node`; refuses when count exceeds `HIST_MAX_HEIGHT` (the native MMR the aggregate's history frontier must equal).
  - [ ] `HistoryArchive::FrontierAt()` — Builds the frontier peaks for a count from the set bits of the count, rejecting counts beyond `HIST_MAX_COUNT`.
  - [ ] `HistoryArchive::BuildReceipt()` — Builds a receipt for height h only if the archive frontier root at count equals the independently supplied expected root, derives the covering peak and siblings from h, and self-checks with `verify_leaf_at`.
  - [ ] `HistoryArchive::CheckInvariants()` / `CanonicalWord()` — Validate loaded levels: per-level sizes `count >> l`, level count, and every limb below the KoalaBear prime.

- [ ] `specie/node/src/node/history_accumulator.hpp`
  - [ ] `HistoryAccumulator::Recover()` — Rebuilds the archive from the header ancestry and accepts the stored prefix only if it matches node-for-node; otherwise rewrites.
  - [ ] `HistoryAccumulator::RebuildFromHeaders()` — Appends every header id from the authoritative ancestry, refusing more than `HIST_MAX_HEIGHT + 1` headers.
  - [ ] `HistoryAccumulator::StoredPrefixMatches()` — Compares stored levels, count and root against the header-rebuilt archive.
  - [ ] `HistoryAccumulator::AuthenticatedRootAt()` — Returns the header-rebuilt frontier root at a count (never a store-loaded root), used as the expected root for receipts.
  - [ ] `HistoryAccumulator::OnConnect()` lines 78-106 — Extends the in-memory archive with header ids read from the current ancestry and persists the extension against the previous count and root; readiness is dropped during the update so a partially updated archive is not served.
  - [ ] `HistoryAccumulator::OnReorg()` lines 110-145 — Truncates to the fork count, re-appends the new branch's ids from the ancestry and persists incrementally or by full rewrite; serving resumes only after persistence succeeds.

- [ ] `specie/node/src/node/history_service.hpp`
  - [ ] `HistoryService::ServeProofAtTip()` — Requires the archive leaf at count-1 to equal `hist_leaf(tip_id)` and builds the receipt against the header-authenticated root; the node then verifies it against the aggregate.
  - [ ] `HistoryService::RootAtCount()` — Returns the authenticated root at count only if the leaf at count-1 matches the requested tip id.
  - [ ] `HistoryService::Drive()` lines 50-65 — Chooses recover (no tip or degraded), connect (the archive's last leaf equals the target's leaf at count-1) or reorg (fork found by walking leaves back), so the archive always follows the target ancestry it was given.
  - [ ] `HistoryService::RunDriveLocked()` lines 210-248 — Captures the target tip id before mutating, publishes it only on success and marks the service degraded on exceptions, so the served tip id labels the archive actually built.

- [ ] `specie/node/src/storage/history_store.hpp`
  - [ ] `HistoryStore` — Durable history levels and (count, root) markers explicitly unauthenticated against headers; production-compiled `*ForTest` writers can corrupt stored nodes.

- [ ] `specie/node/src/storage/history_store.cpp`
  - [ ] `HistoryStore::Load()` — Loads the active generation's levels and marker, reporting corruption distinctly; output is authenticated only by the accumulator.

- [ ] `specie/node/src/node/history_worker.hpp`
  - [ ] `HistoryWorker::Loop()` / `Notify()` — background thread that drives the history service toward the latest captured tip outside `cs_main`; collapses notifications into one pending drive, so the archive the light server uses for receipts can lag or race connect/disconnect.
  - [ ] `HistoryWorker::Stop()` / cancel flag — cancels an in-flight drive that may still finish a load, a comparison and up to two persist passes; relevant to whether a partially updated archive can be served or persisted against a different tip.

### node/src/p2p, node/src/rpc — aggregate relay and serving

- [ ] `specie/node/src/p2p/net_processing.h`
  - [ ] `PeerManager::Options::aggregate_relay` / `agg_pull_timeout` / `agg_unsolicited_window` — The `IAggregateRelay` through which received aggregates are verified, plus pull/unsolicited timing options.
  - [ ] `PeerManager::RelayAggregate()` — Announces an adopted aggregate to peers.

- [ ] `specie/node/src/p2p/net_processing.cpp`
  - [ ] `MAX_AGGPROOF_BYTES` / `MAX_UNSOLICITED_AGGPROOF` / `MAX_USELESS_AGGPROOF` lines 103-106 — Aggregate size cap equal to consensus `MAX_AGG_SIZE` and per-peer unsolicited/useless limits.
  - [ ] `PeerManagerImpl::RelayAggregateExcept()` — Sends `MSG_AGGPROOF` invs only when relay is enabled (a non-null verifier is installed).
  - [ ] `PeerManagerImpl::ProcessGetData()` lines 1996-1999 — Always answers GETDATA for `MSG_AGGPROOF` with NOTFOUND; aggregates are served only via GETAGGTIP.
  - [ ] `PeerManagerImpl::ProcessMessage()` INV handling lines 3235-3245 — An aggregate inv for a known block above the branch coverage only resets the pull backoff; it does not fetch or trust the announced aggregate.
  - [ ] `PeerManagerImpl::ProcessMessage()` GETAGGTIP handler lines 3336-3357 — Rate-limited reply with `ActiveAggregate()` bytes (stored, not re-verified) or NOTFOUND.
  - [ ] `PeerManagerImpl::ProcessMessage()` AGGPROOF handler lines 3359-3433 — Requires no trailing bytes and an outstanding pull, drops oversize aggregates unverified, calls `VerifyStoreAndNoteAggRound` for the peer-named ancestor, relays only on rc 0, and punishes only positive rcs other than VK_UNAVAILABLE; the replied ancestor need not equal the requested target.
  - [ ] `PeerManagerImpl::ProcessMessage()` RELBATCH handler lines 3437-3466 — Caps size at `MAX_RELEASE_BATCH_WIRE_BYTES`, requires a solicited delivery, and submits to release admission (screen plus proof verification).
  - [ ] `PeerManagerImpl::MaybeSendAggPull()` — Issues GETAGGTIP for the `AggPullTarget` branch and stamps the acquisition epoch.

- [ ] `specie/node/src/p2p/shim/validation_shim.cpp`
  - [ ] `ProcessNewBlock` shim lines 186-216 — Maps `SubmitDisposition::COVERAGE_PENDING` to a non-punishing `aggproof-coverage-pending` state so uncovered blocks are neither accepted as valid nor treated as invalid.

- [ ] `specie/node/src/rpc/light_serve.hpp`
  - [ ] `RegisterLightServe()` / `kLightAggPerMinute` — Registers the unauthenticated `/light/` surface that serves aggregate bytes to browser light clients.

- [ ] `specie/node/src/rpc/light_serve.cpp`
  - [ ] Light dispatch lines 154-191 — Maps `/light/aggregate[?hash=]` to `getaggregatebytes`, `/light/header(s)` to header RPCs and `/light/membership` to `getmembershipproof`; no verification is applied on this path beyond what those RPCs do.

- [ ] `specie/node/src/rpc/node_rpc.cpp`
  - [ ] `getaggregatebytes()` — Returns raw stored aggregate bytes for a block or for `ActiveAggregateBytes()`; bytes may be self-produced or unverified (store presence only).
  - [ ] `getaggregate()` — Reports whether an aggregate file is stored for a block and its size (metadata only).
  - [ ] `gethistoryproof()` — Serves a history receipt at an explicit tip (any known block) or the latest verified-aggregate tip; verifies it against the stored aggregate via `VerifyHistoryReceiptForTip` only when an aggregate file exists and a receipt verifier is installed, otherwise serves it unverified with `agg_available=false`.
  - [ ] `getmembershipproof()` — Serves membership at the trailing frontier and instructs clients to verify the aggregate for the returned blockhash; no node-side aggregate check.
  - [ ] `verifyrelease()` — RPC dry-run of `NodeContext::VerifyReleaseBundle` for a single release.
  - [ ] `verifyreleasebatch()` / `sendreleasebatch()` — RPC entries into `ReleaseAdmission::DryRunVerify` / `SubmitFromRpc`.
  - [ ] `submitreleaseblock()` — Test/relayer RPC (refused on mainnet) that mines a release block through the full connect path so connect-time release verification runs.
  - [ ] `getaggproofinfo()` — Reports enforcement, coverage and halt status derived from the coverage cursors.

### node/src/mempool — release admission

- [ ] `specie/node/src/mempool/release_admission.hpp`
  - [ ] `ReleaseAdmission` — Ordered release-batch admission: phase A screen, phase B proof verification on a dedicated worker, phase C atomic commit; `DryRunVerify` runs the same checks read-only.

- [ ] `specie/node/src/mempool/release_admission.cpp`
  - [ ] `ReleaseAdmission::RunPhaseA()` — Size cap, strict `DeserializeUnplaced`, single chain id, param-word self-certification, per-record amount bounds and duplicate-nullifier check, then tip-dependent ramp-height (<= AGG_LAG), registration, replay, reserve and fee screens.
  - [ ] `ReleaseAdmission::RunPhaseB()` — Calls `ReleaseVerifier::VerifyBatch` with network id, next height, ABI releases, proof, supplied VK, param words, registered VK commitment, burn contract and live anchor.
  - [ ] `ReleaseAdmission::ProcessJob()` lines 783-860 — Maps verifier rcs (rc<0 local fault, 3/5/7 tip reject, others permanent with penalty) and, if the tip moved but rc is 0, admits at the current tip after re-checking ramp height, registration words and anchor, re-verifying once under a changed anchor; the proof is verified at the snapshot height, not necessarily the admit height.
  - [ ] `ReleaseAdmission::DryRunVerify()` — Read-only phase A and phase B for the `verifyreleasebatch` RPC; reports VerifierUnavailable when no verifier is installed.
  - [ ] `ReleaseAdmission::SubmitFromReorg()` lines 631-655 — Re-queues batches displaced by a reorg after re-running phase A, preferring the local RPC queue and deduplicating by batch id via `m_pending`.
  - [ ] `ReleaseAdmission::WorkerLoop()` lines 695-713 — The single release-verify worker thread draining the RPC queue before the P2P queue; one worker removes worker-vs-worker commit races.
  - [ ] `ReleaseAdmission::ProcessJob()` lines 744-781 — With no installed verifier completes the job as a local fault (`RELEASE_VERIFIER_UNAVAILABLE`) without caching; otherwise runs phase B at the snapshot tip height + 1 with the snapshot registration words and anchor.
  - [ ] `ReleaseAdmission::ProcessJob()` lines 846-858 and 937-945 — If the live anchor changed since phase A, re-runs phase B once against the new anchor, registration words and tip snapshot before committing; a second change rejects.
  - [ ] `ReleaseAdmission::ProcessJob()` lines 861-904 — Under the tip lock rechecks nullifiers unspent, `CheckRelease` at the current next height, and reserve balance, then inserts with the current registration words and anchor; the proof verdict itself was computed at the snapshot height, not the current one.

- [ ] `specie/node/src/mempool/release_mempool.cpp`
  - [ ] `ReleaseMempool::RevalidateAgainstTip()` lines 146-212 — On connect/disconnect evicts pooled batches whose chain is no longer registered, whose registration words or anchor differ from those captured at admission, whose gross exceeds the reserve, whose nullifiers are spent or that fail `CheckRelease` at the new next height; the batch proof is not re-verified.

### node build

- [ ] `specie/node/CMakeLists.txt`
  - [ ] `specied` target lines 255-275 — compiles `aggregate_verifier_fold.cpp`, `release_verifier_fold.cpp`, `history_receipt_verifier_fold.cpp` and `prover_client.cpp` into `specied` only, links `specie_fold`, and defines `SPECIE_HAVE_FOLD` plus `SPECIE_PROVERD_PATH` / `SPECIE_PROVERD_PROFILES` only for that target; the node libraries (where `node_context.cpp` lives) are built without `SPECIE_HAVE_FOLD`, so which verifier (real, null or mock) is installed depends on the wiring in `init.cpp`.

## bitcoin-shell

- [ ] `specie/node/src/bitcoin_shell/protocol.h`
  - [ ] `NetMsgType::AGGPROOF` / `NetMsgType::GETAGGTIP` / `MSG_AGGPROOF` — Wire message types for aggregate relay: AGGPROOF carries ancestor hash then encoded aggregate bytes.

- [ ] `specie/node/src/bitcoin_shell/arith_uint256.cpp`
  - [ ] `arith_uint256::SetCompact()` — the native compact-target decode used by `GetBitsProof()`, header PoW validation and difficulty code; flags negative only for a nonzero mantissa and overflow only above exponent 32-34 depending on mantissa size, so its accept/zero semantics must match the in-circuit nBits decode for every nBits the aggregate covers.
  - [ ] `base_uint<BITS>::operator/=()`, `operator*=()` and the 256-bit add used for `nChainWork` — native work `(~T/(T+1))+1` and cumulative-work accumulation wrap modulo 2^256 without detection; this is the arithmetic behind the cumulative work the node supplies to `specie_verify_aggregate`.
  - [ ] `base_uint<512>` instantiations (`// SPECIE:` modification) — Specie-added 512-bit intermediates for ASERT; the file is recorded as MODIFIED in `provenance/PROVENANCE-bitcoin-shell.tsv`.

- [ ] `specie/node/src/bitcoin_shell/chain.h`
  - [ ] `CBlockIndex` lines 93-118 — Upstream block-index layout (`uint64_t nDataPos`/`nUndoPos`, so `nChainWork` sits at a different offset) under the same `BITCOIN_CHAIN_H` include guard as `node/src/chainstate/chain.h`; translation units of the `bitcoin_shell` library (e.g. `validationinterface.cpp`) compile against this definition while node code uses the native one.

- [ ] `specie/node/src/bitcoin_shell/validationinterface.cpp`
  - [ ] `ValidationSignals::UpdatedBlockTip()` / `BlockConnected()` / `BlockDisconnected()` lines 179-251 — Shell-library code compiled against `bitcoin_shell/chain.h` that receives node-owned `CBlockIndex*` and reads `GetBlockHash()` and `nHeight`; a cross-definition use of the block-index type.

## prover

### prover/fold — workspace, crate manifests, build script and C-ABI boundary

- [ ] `specie/prover/fold/Cargo.toml`
  - [ ] `[workspace]` / `[profile.test]` — Single-member workspace (`specie-fold`) that excludes `vendor` and sets only a test opt-level; it defines no release profile and no feature overrides, so production features and FRI mode come entirely from `specie-fold/Cargo.toml` and the node's cargo invocation.

- [ ] `specie/prover/fold/specie-fold/Cargo.toml`
  - [ ] `[features]` — `default = ["history"]`; `test-seams` enables `p3-fri/test-forge` (FRI final-polynomial forgery seam) and `specie-prover/test-fixtures`; also `fault-injection`, `timing`, `gpu`, `simd-avx512`. Whether a production build of the cdylib/staticlib linked by the node can carry `test-seams`/`fault-injection` depends only on the caller's feature flags.
  - [ ] `[dev-dependencies]` `specie-fold = { features = ["test-seams"] }` — Self dev-dependency that turns on the forge seams for every `cargo test` build of the crate; a test-built artifact (not a release artifact) therefore contains the seams.
  - [ ] `[dependencies]` `plonky2 = { path = "../vendor/plonky2_goldibear/plonky2", features = ["std", "koalabear-ext8"] }` and the `p3-*` path deps — Pins the verifier stack to the vendored plonky2 fork (degree-8 KoalaBear extension feature) and the single vendored Plonky3 copy plus `vendor/p3-uni-stark`; `serde_cbor`, `sha2` (VK digest), `blake3` (pure) come from crates.io.
  - [ ] `[lib] crate-type = ["cdylib", "lib", "staticlib"]` — The same crate is the C-ABI verifier the node links and the Rust library the daemon and tests use, so any `pub` test helper in the crate is part of the shipped library.

- [ ] `specie/prover/fold/specie-fold/build.rs`
  - [ ] `fixture_mod()` — Generates `$OUT_DIR/aggregate_kat_fixture.rs` from `conformance/{regtest,mainnet}/aggregate_kats/vectors.json`, `vk.bin`, `aggregate.bin` (and optional live-genesis files) via `include_bytes!`; the generated module is only `include!`d under `#[cfg(test)]` (`encoding::canonical_fixture`), so pinned KAT bytes do not enter production verification.
  - [ ] `class_cache_build_id()` — Hashes all prover sources, vendored crates, conformance data, lockfiles, cargo feature/cfg env and `rustc -vV` into `SPECIE_FOLD_SAMPLE_CACHE_BUILD_ID`, which keys the cached class sample proofs (`sample_cache.rs`) so a cached sample proof / baked class key is not reused across a code or setting change.
  - [ ] `json_str()` / `json_str_opt()` — Ad-hoc string scanner for `vectors.json` keys that panics on missing keys; determines which hex constants the test fixture uses.

- [ ] `specie/prover/fold/specie-fold/src/lib.rs`
  - [ ] module list and `pub use` re-exports — Declares `testkit` and `work_inline_lab` as unconditional `pub mod` (and `pub use testkit::*`), so the 4.5k-line test kit and the "lab" work circuit are compiled into the production cdylib/staticlib; only items inside them gated by `#[cfg(feature = "test-seams")]` are excluded.
  - [ ] crate doc — States the fold VK is a consensus constant pinned in `vk.rs` / `conformance/mainnet/fold_vk.json`, the aggregate is a versioned wire object (`encoding.rs`) verified through the C ABI (`abi.rs`), and the in-circuit width-16 hash must equal `permute16` byte for byte.

- [ ] `specie/prover/fold/ci/cdylib_boundary.sh`
  - [ ] script body — Builds the release cdylib with default features and fails if any non-`specie_*` symbol is globally exported; confirms the node's linkage surface is only the C ABI (not a soundness check of feature selection).

- [ ] `specie/prover/fold/Cargo.lock`
  - [ ] Pinned crates linked into `specied` through `libspecie_fold` (`serde_cbor 0.11.2`, `sha2 0.10.9`, `blake3 1.8.5`, `rayon 1.12.0`, `rand`/`getrandom` majors) — the dependency lock that the designated verifier profile and `cargo build --locked` rely on; `serde_cbor` decodes on-disk class samples in `sample_cache.rs`.

### prover/fold/specie-fold — C ABI, native verifiers, release screen, bundle, daemon and failure codes

- [ ] `specie/prover/fold/specie-fold/src/abi.rs`
  - [ ] `specie_verify_aggregate()` — C-ABI aggregate verifier: rc 1 on null pointers or zero `vk_len`/`agg_len`, otherwise reads fixed-size header (HEADER_LEN), 32-byte cum work, 48-byte genesis root and 32-byte genesis id from raw pointers and delegates to `verify_aggregate_impl`; the VK bytes are whatever the caller passes (no pin check here).
  - [ ] `verify_aggregate_authenticated_pis()` — Safe Rust twin that returns the verified public-input vector on success, used by Rust callers (e.g. receipt/light paths) that need the authenticated PIs.
  - [ ] `verify_aggregate_impl()` lines 104-125 — Deserializes the VK with `VerifierCircuitData::from_bytes(…, &SpecieGateSerializer)` inside `catch_unwind` (rc 2) and the aggregate with `decode_aggregate` against the VK's own common data (rc 3); there is no comparison of the VK bytes or digest against a pinned value in this function, and a `debug_assert!` (compiled out in release) is the only guard against all-zero genesis root/id.
  - [ ] `verify_aggregate_impl()` lines 127-133 — Requires both `check_cyclic_proof_verifier_data(&proof, &vk.verifier_only, &vk.common)` (the verifier data carried in the proof's PIs equals the supplied VK's cap and circuit digest) and `vk.verify(proof)`; either failing or panicking gives rc 4.
  - [ ] `verify_aggregate_impl()` lines 135-163 — Public-input binding: requires `pis.len() >= 2*12+3*16+1` (a lower bound, not equality with the pinned count), then PI[0..12] == genesis root bytes, PI[12..24] == tip header `state_root`, PI[24..40] == 16-bit groups of genesis id, PI[40..56] == groups of the tip header's recomputed `pow_hash` (rc 5 if header roots non-canonical), PI[56..72] == groups of byte-reversed cum work, PI[72] (as canonical u32 cast to u64) == height.
  - [ ] `verify_aggregate_impl()` lines 164-177 — Network binding: resolves the network from the genesis id via `network_pins::network_of_genesis` (rc 5 when the genesis is not pinned, i.e. fails closed for mainnet), requires `vk.common.num_public_inputs` and `pis.len()` to cover `NET_OFF_CLASSED+2`, and checks the two 16-bit network-id limbs at `NET_OFF_CLASSED`; the offset assumes the classed-with-bridge layout regardless of the supplied VK.
  - [ ] `verify_aggregate_impl()` lines 178-192 (`#[cfg(feature = "history")]`) — Requires the history block to be present and PI[HIST_OFF_CLASSED..+12] to equal the root of `Frontier::genesis(genesis_id)`, i.e. re-derives root(F_1) natively; other PI fields (ring root, base fee, bridge/registry/nullifier roots, history peaks) are not compared here.
  - [ ] `word12_from_bytes_le()` — Parses a 48-byte receipt sibling into 12 KoalaBear limbs, rejecting any limb ≥ p (canonical decode for history paths).
  - [ ] `verify_history_receipt_against_pis()` — Receipt check over already-verified aggregate PIs: checked-add overflow guard on `hist_off`, PI length bounds, network limbs at `hist_off-NET_LIMBS` must equal the expected network, height read from PI[72], peaks read from the PI block, `Frontier::from_authenticated(peaks, height+1)` (rc 7) and `frontier.verify_receipt(claim_height, header, path)` mapping HeightNotInFrontier/OutOfRange→7, PathLength/NonCanonicalHeader→8, PeakMismatch→9.
  - [ ] `specie_verify_history_receipt()` (`#[cfg(feature = "history")]`) — C-ABI receipt verifier: rejects null pointers and `path_len > HIST_PEAKS` (rc 1), runs the full `verify_aggregate_impl` on the tip aggregate first, decodes path words canonically (rc 8), resolves the network from the genesis id (rc 5 if unpinned) and writes the recomputed header id on success; a panic in the receipt check maps to rc 9 (reject).
  - [ ] `specie_fold_prover_new()` / `specie_fold_prover_new_with_ring_depth()` — Prover-handle constructors that refuse unknown network ids and ring depth 0 (null), and pass the caller's `fri_mode` to `FoldProver::new*`; they determine which FRI mode and ring depth the baked fold VK uses.
  - [ ] `specie_fold_prove()` lines 395-485 — Producer-side entry welds before proving: recomputes hashPow and requires it ≤ target from `target_from_nbits` (rc 5), canonical genesis-root decode, base step requires genesis root == prover tip root, fold step requires `prev.public_inputs.len() >= AGG_MIN_PIS` and prev R_latest (PI[12..24]) == tip root, header hashPrev groups == genesis id (base) or prev id_latest (PI[40..56]); the previous aggregate is only decoded, not verified, here.
  - [ ] `specie_fold_prove()` lines 487-530 — Builds the block/ring wraps from the body, then requires header stateRoot == proven R′, ringRoot == proven Q′, and executionRoot == block wrap PI[42..54] (op digest) before `prove_step`; failure after state advance poisons the handle.
  - [ ] `specie_fold_take_last_aggregate()` — Delivers once an aggregate that a prove call could not write (rc 6); no verification.
  - [ ] `specie_fold_prove_bundle()` — Stateless fold step: decodes prev aggregate (decode only), decodes the witness bundle with `STATE_DEPTH` and the prover's ring depth, then `fold_stateless`; returns signed rc (<0 retry, >0 halt) from `FoldFailReason`.
  - [ ] `parse_release_param_words()` — Decodes the 5 release parameter Words from a fixed 5*48-byte buffer with `word_from_bytes_checked_12` (every limb must be < p).
  - [ ] `specie_accept_batch_release_stateless()` — C-ABI release screen: unknown network → -1; null/short inputs → -1; non-canonical registration/param words → -2; `n_rel` must be 1..=MAX_BRIDGE_PROOFS and `releases_len == 4 + n_rel*156` (else Malformed); each record's chain id/dest/nf decoded canonically; then `screen::accept_batch_release_stateless` with `pipeline::canonical_batch_burn_common()`; a caught panic maps to -3 (negative = local fault, not accept).
  - [ ] `specie_fold_set_fri_mode()` / `specie_fold_active_fri_mode()` — Freeze the process-wide FRI mode (0 production, 1 dev) once, returning 1 on a conflicting earlier freeze; and report the active mode used by the release screen.
  - [ ] `specie_fold_release_profile_pin()` — Computes the release verifier profile pin from circuit-built data: SHA-256 of `build_canonical_batch_burn_common()` serialized with `SpecieGateSerializer`, plus the 8 limbs of `batch_release_preproc_commitment()` (D_release), for the node to compare against its compiled pin.

- [ ] `specie/prover/fold/specie-fold/src/screen.rs`
  - [ ] `ReleaseScreenVerdict` / `code()` / `from_code()` — Stable verdict codes (0 Foldable, 1 Malformed … 9 AmountLimitExceeded); only 0 means accept, and `from_code` returns None for unknown codes.
  - [ ] `accept_batch_release_inner()` lines 102-142 — Cheap checks before any proof work: 1..=MAX_BRIDGE_PROOFS releases and `b_cnt == releases.len()`; `check_release_amount(height, gross)` per release; all releases share one chain id; when registration pins are given, param words RELEASE_VK_COMMIT and BURN_CONTRACT equal them; CFG word is `[ENVELOPE_VERSION_V1, *, 0^10]` (limb 1 free) and `chain_id_12(param_words) == chain_id`; below-floor verdict returned before deserializing.
  - [ ] `accept_batch_release_inner()` lines 144-172 — Deserializes the wrap proof canonically against the trusted canonical common (`deserialize_wrap_proof`) and runs `vk::verify_batch_burn_wrap` with the param-word VK commit/burn contract, the caller's `reg_anchor`, chain id, items and `network.domain_limbs(height)`; maps errors to ProofOrVkRejected/AmountRange/AmountLimitExceeded/PiUnbound.
  - [ ] `accept_batch_release_self_cert()` — Fold-side entry with `reg_pins = None`: the VK commit and burn contract are taken from the witness's own param words (bound only via `chain_id_12`), not compared to a registration record.
  - [ ] `accept_batch_release_stateless()` — Node/C-ABI entry that additionally requires param-word VK commit and burn contract to equal the registration record's values.
  - [ ] `accept_release_stateless()` — Legacy single-release gate over the one-to-one burn wrap (doc: Lean KAT export tests only, "must not gain callers"); checks param words against registration, `verify_supplied_wrap`, `pis.len() >= NUM_PIS`, D_release suffix via `release_preproc_commitment()` and PI equalities for amount/dest/nf/chain/anchor/burn; it is a public function in the production library.

- [ ] `specie/prover/fold/specie-fold/src/native.rs`
  - [ ] `MembershipBundle` / `Transcript2` — Inner p3 proof plus public inputs and depth, and the challenges (constraint alpha, PCS alpha, zeta, betas, query indices) replayed natively to drive witness generation for the in-circuit verifier.
  - [ ] `native_transcript2()` — Native Fiat-Shamir replay of the inner STARK: observes degree_bits, trace, preprocessed commitments, PIs, samples alpha, observes quotient commitment, samples zeta, observes all opened values, samples PCS alpha, then per commit-phase round observes commitment and samples beta, observes final poly; the grinding result `check_witness` is computed but discarded (`_ok`), and `log_max_height` is derived from the prover-supplied commit-phase count plus `fri_params().0`.
  - [ ] `native_reduced_openings_for()` — Computes the FRI reduced opening for one query over three fixed batches (trace at zeta/zeta·g, preprocessed at zeta/zeta·g, quotient chunks at zeta) all at trace height; iterates with `zip`, so mismatched opened-row lengths would silently truncate natively (the circuit is the enforcing side).
  - [ ] `native_fold_row()` — Native arity-2 FRI fold interpolation `e0 + (beta - x0)(e1 - e0)/(x1 - x0)` at bit-reversed coset points.
  - [ ] `native_fri_query()` — Native per-query FRI fold trace; asserts exactly one reduced opening at `log_max_height` (GHSA-f69f single-height) and, unless the test seam is active, asserts the folded value equals `final_poly`; does not verify Merkle paths itself (records siblings for the circuit).
  - [ ] `SKIP_NATIVE_FINAL_POLY_CHECK` / `SkipNativeFinalPolyCheck` (`#[cfg(feature = "test-seams")]`) — Thread-local test seam that disables the native final-polynomial assert; `skip_native_final_poly_check()` returns constant false without the feature.
  - [ ] `native_quotient_domains()` / `zp_at_point()` / `native_quotient()` — Recompose the quotient value at zeta from opened chunks using Lagrange-style vanishing ratios over the split quotient domains (`create_disjoint_domain`, `split_domains`).
  - [ ] `native_selectors()` — Computes is_first_row, is_last_row, is_transition and 1/Z_H at zeta on the unshifted trace domain of size 2^degree_bits.
  - [ ] `native_folded()` / `native_folded_t()` — Evaluate `MembershipAir` / `TransitionAir` constraints via `VerifierConstraintFolder` with the opened trace/preprocessed rows, PIs and selectors, giving the alpha-folded constraint value compared to quotient·Z_H.
  - [ ] `challenge2_to_base()` / `reverse_bits_len()` / `log2_strict()` / `ef_monomial()` — Helpers for converting inner-extension values to base limbs and index bit-reversal used in query position derivation.

- [ ] `specie/prover/fold/specie-fold/src/pi_view.rs`
  - [ ] `Word<R>` / `connect_word()` / `connect_word_across_roles()` — Role-typed 12-limb Word targets; welds only same-role Words (cross-role welds take a justification string), but cannot detect a missing weld.
  - [ ] `ChainIdFoldPIs::of()` — Asserts the component PI vector length is `chain_id_fold24::NUM_PIS + 8` and exposes burn contract, anchor genesis, recovery rule, release VK commit, cfg (staleness window free) and chain id by the AIR's exported offsets.
  - [ ] `ReleaseCoinPIs::of()` — Asserts `bridge_release_coin24::NUM_PIS + 8` and exposes net, dest, nf and coin commitment.
  - [ ] `BurnPIsView::of()` — Asserts `bridge_verify::NUM_PIS + 8` and exposes the seven burn statement Words.
  - [ ] `BatchBurnPIsView::of()` — Asserts exactly `BATCH_WRAP_NUM_PIS` (49 statement + 8 D_release) and exposes chain id, anchor, burn contract, batch digest and count used by in-circuit release verification.

- [ ] `specie/prover/fold/specie-fold/src/bundle.rs`
  - [ ] `WitnessBundle` and member types (`AuthPath`, `RingSlot`, `CoinbasePreimage`, `RegEntry`, `RegPath`, `RegSplice`, `SlotOpening`, `NullPath`, `NullSplice`, `BridgeWitness`) — Node-supplied fold witness (paths against R_{H-1}); new roots are header claims verified in-circuit, so the bundle is untrusted witness data whose wrong values should only cause proving failure.
  - [ ] `MAX_BUNDLE_SIZE` and bound constants — Derived size cap (STATE_DEPTH 30, MAX_SEGS, MAX_MATURED 256, RING_DEPTH_MAX 7, stream-2 bound from MAX_BRIDGE_PROOFS).
  - [ ] `Cursor::read_word()` — Rejects any limb ≥ p (NonCanonical).
  - [ ] `decode_envelope()` — Size cap before magic `SWBN`, version, and exact expected state/ring depth.
  - [ ] `decode_bundle()` — Bounded counts, flag 0/1/2 bridge encoding with flag 2 requiring 2..=MAX_BRIDGE_PROOFS ops (unique encoding), unknown tags rejected, trailing bytes rejected.
  - [ ] `encode_bundle()` — Encoder that asserts sibling counts and bridge op count; mirrors `prover/fold/docs/fold-prover-interface.md` §5.3.

- [ ] `specie/prover/fold/specie-fold/src/server.rs`
  - [ ] `serve_verify()` — Verify-only socket: OP_VERIFY parses `rules_version` (ignored), header, height, cum work, genesis root and genesis id from the request and calls `specie_verify_aggregate` with the daemon's own baked VK; the genesis values are client-supplied, so binding depends on the client sending its pinned values.
  - [ ] `serve()` OP_VERIFY — Same verification on the main socket against `(*prover).vk_bytes()`.
  - [ ] `verify_frame()` — Maps verify rc 0/3/4/5 to operation status 0 with the rc in the data (the proof verdict), and other rcs to operation-level errors; a client must read the data verdict, not just status, to avoid treating rejects as accepts.
  - [ ] `serve()` OP_STATUS — Returns height, roots, `vk_digest()`, ring depth, FRI mode and poison flag (145 bytes) so the node can compare the daemon's VK digest to its own pin.
  - [ ] `serve()` OP_VK — Returns the daemon's baked VK bytes (on both sockets).
  - [ ] `OP_SCREEN_RELEASE` constant — Documented as a served op but there is no handler in `serve`/`serve_verify` (falls to rc 2), so the daemon pre-check path does not exist in this server.
  - [ ] `run()` — Bakes `FoldProver` for (network, fri_mode, ring_depth) from argv, seeds genesis with an empty state, binds the unauthenticated UNIX sockets and serves; the FRI mode is whatever the spawner passes.

- [ ] `specie/prover/fold/specie-fold/src/bin/specie-proverd.rs`
  - [ ] `main()` — Daemon entry: requires network id, fri_mode and ring_depth on argv with no defaults and calls `server::run`; FRI mode 1 (dev) is accepted on any network here.

- [ ] `specie/prover/fold/specie-fold/src/fold_rc.rs`
  - [ ] `FoldFailReason` / `FoldFailReason::disposition()` / `signed_rc()` — fold failure taxonomy mapped to commit/retry/halt and signed return codes consumed by the node's producer loop.
  - [ ] `impl From<ProveError> for FoldFailReason` — maps pinning failures (UnpinnedGenesis, NetworkMismatch, BlockNetworkMismatch, BindingFailed) to halting codes.
  - [ ] `is_transient_prover_err!` — classifies only plonky2 `TooManyPermArgFailures` as a transient retry.

- [ ] `specie/prover/fold/specie-fold/tests/wrap_r8_binding_gate.rs`
  - [ ] `r8_reads_the_reduced_openings_targets` lines 97-101 — Parses the source text of `verify_membership_block_proof_with_pi` in `wrap.rs` to check the R8 constraint-fold inputs are bound once from the matching reduced-openings ranges and the quotient from `quotient_chunks_t`; the only evidence of this binding, and textual rather than behavioural.
  - [ ] `the_binding_check_refuses_each_mutation` lines 104-137 — Applies six text mutations (unbound copy, next-row read from local row, reordered ranges, unbound quotient and others) and requires the checker to reject each; returns early if the real source is already rejected.
  - [ ] `the_final_polynomial_forge_seams_are_feature_gated` lines 141-158 — Checks the vendored FRI final-polynomial shift and the native skip flag sit directly under `test-forge` / `test-seams` cfg gates.

### prover/fold/specie-fold — configuration, challenger, encodings, keys, network pins and generators

- [ ] `specie/prover/fold/specie-fold/src/challenger.rs`
  - [ ] `CircuitChallenger` — In-circuit duplex sponge mirroring p3 `DuplexChallenger<_, _, 16, 8>`: state starts all-zero, observations overwrite state[0..8] and permute on 8 buffered inputs, any observe clears the output buffer, samples pop from the end of the 16-element output after a duplex if input is pending; this ordering must match the native challenger exactly for transcript soundness of the wrap.
  - [ ] `CircuitChallenger::duplex()` — Uses `Poseidon2KoalaBearHash::permute_swapped` with a constant false swap; correctness of the in-circuit Poseidon2 gate is assumed here.
  - [ ] `CircuitChallenger::sample_ext_base()` — Samples an inner extension element as DS consecutive base samples (DS must equal D_INNER); no in-circuit bit decomposition here.

- [ ] `specie/prover/fold/specie-fold/src/config.rs`
  - [ ] `SpeciePerm16`, `MyHash2`, `MyCompress2`, `ValMmcs2`, `Challenge2`, `Challenger2`, `MyConfig2` — Inner (block-proof) STARK configuration verified by the wrap: width-16 Poseidon2 `permute16`, padding-free sponge rate 8 / digest 8, Merkle compression, degree-8 (`D_INNER = 8`) extension challenge field, duplex challenger 16/8.
  - [ ] `Challenge` / `MyConfig` (degree-4 extension) — A second inner config with `BinomialExtensionField<Val, 4>`; which proofs use the degree-4 vs degree-8 challenge field determines inner challenge entropy.
  - [ ] `D = 8`, `NHO = 8`, `C = Poseidon2KoalaBearConfig` — Outer plonky2 recursion extension degree and hash-out width used by the fold/wrap circuits and every C-ABI verifier.
  - [ ] `CudaMmcs2` (`#[cfg(feature = "gpu")]`) — GPU commit path delegating `verify_batch` to the CPU `MerkleTreeMmcs`; only commitment construction differs.
  - [ ] `LOG_BLOWUP/NUM_QUERIES/POW_BITS` (2/28/8) and `PROD_LOG_BLOWUP/PROD_NUM_QUERIES/PROD_POW_BITS` (4/62/16) — Dev and production inner FRI triples; the production triple is the one the soundness budget must cover.
  - [ ] `set_fri_mode()` — Freezes the process FRI mode once via compare-exchange (0→prod, else dev); a conflicting later call returns Err.
  - [ ] `active_fri_mode()` / `fri_params()` — When nothing has been frozen, the mode defaults to DEV (1) unless the environment variable `SPECIE_FOLD_PROD=1` is set; `fri_params()` freezes that env-derived choice on first use, so any process that does not call `set_fri_mode(0)` before first use runs with the dev triple.
  - [ ] `make_config2()` / `make_config2_with_pow_bits()` — Builds the inner p3 config from the active FRI triple; `with_pow_bits` allows overriding the grinding bits.
  - [ ] `gpu_merkle_cb()` (`#[cfg(feature = "gpu")]`) — Installs a GPU Merkle-layer callback into plonky2 (`GPU_MERKLE_CB`), falling back to CPU on error.

- [ ] `specie/prover/fold/specie-fold/src/gate_serializer.rs`
  - [ ] `SpecieGateSerializer` — Positional gate-tag table used to decode every VK/common data on the C-ABI path; it includes `LookupGate` and `LookupTableGate` (and Goldilocks/BabyBear Poseidon gates), so a decoded VK/common may contain lookup gates even though the baked circuits do not register lookup tables; tag order is the wire format.

- [ ] `specie/prover/fold/specie-fold/src/encoding.rs`
  - [ ] `AGG_MAGIC`/`AGG_VERSION`/`MAX_AGG_SIZE`/`AGG_HEADER_LEN` — Aggregate envelope `SAGG | 0x01 | proof bytes`, hard cap 524,288 bytes (test-checked against `conformance/consensus_constants.json`).
  - [ ] `encode_aggregate()` — Encodes envelope plus `ProofWithPublicInputs::to_bytes()`.
  - [ ] `decode_aggregate()` — Enforces size cap, magic and version, then `decode_proof_canonical` against the supplied common data.
  - [ ] `decode_proof_canonical()` — Parses with plonky2's reader inside `catch_unwind` and accepts only if re-encoding reproduces the input exactly (rejects trailing bytes and limbs ≥ p that the reader would reduce).

- [ ] `specie/prover/fold/specie-fold/src/vk.rs`
  - [ ] `verifier_only_commit_field()` / `wrap_vk_commit_field()` — Field-native commitment to a release VK: Poseidon2 w24 chain seeded with `DOM_VK_COMMIT` and the cap length over all cap leaves then the circuit digest; this is what the registered RELEASE_VK_COMMIT must equal.
  - [ ] `decode_verifier_only_canonical()` — Parses verifier-only bytes and requires byte-exact re-encoding, so the commitment covers a unique encoding.
  - [ ] `verify_supplied_wrap()` — Accept path for chain-supplied release VKs: size 8..=MAX_WRAP_VK_BYTES, claimed cap height == canonical common's, canonical decode, commitment == registered commit, then verification under the trusted canonical common data (prover cannot supply common data or FRI parameters).
  - [ ] `verify_against_witnessed_wrap()` — Same as above but without the commitment check ("relay-only, never an accept check"); a public function in the production library.
  - [ ] `verify_proof_against_vo()` — Panic-contained verification against an already-parsed verifier-only value and canonical common.
  - [ ] `MAX_WRAP_VK_BYTES` / `MAX_WRAP_PROOF_BYTES` / `deserialize_wrap_proof()` — Size caps (256 KiB / 512 KiB) and canonical proof decode for release wraps.
  - [ ] `verify_batch_burn_wrap()` — Release-batch verifier: 1..=MAX_BRIDGE_PROOFS items, each gross ≤ u32::MAX and ≤ MAX_RELEASE_AMOUNT, `verify_supplied_wrap`, PI count exactly `BATCH_WRAP_NUM_PIS` (57), D_release suffix equals `batch_release_preproc_commitment()`, and PI equalities for chain id, anchor, burn contract, `batch_statement_digest(items, domain)` and count.
  - [ ] `verify_and_apply_wrap_release()` — Single-release verify-then-apply: VK commit/burn contract from the registry callback, anchor from registry, `verify_supplied_wrap`, amount range, `pis.len() >= NUM_PIS` (lower bound), D_release suffix and six PI equalities, fee floor, then applies with a fixed `post_ramp_h = AGG_LAG + 1` rather than the block's height.
  - [ ] `derive_fold_fixed_point()` / `derive_fold_fixed_point_classed()` — Iterate building the cyclic fold circuit until its common data is a fixed point (≤12 iterations); the classed variant is the production VK path.
  - [ ] `fold_verifier_bytes()` / `fold_vk_digest()` / `wrap_vk_commit()` — Serialize verifier data with `SpecieGateSerializer` and SHA-256 it: the digest pinned in `conformance/<net>/fold_vk.json`.

- [ ] `specie/prover/fold/specie-fold/src/network_pins.rs`
  - [ ] `R_GENESIS_HEX` / `REGTEST_GENESIS_ID_HEX` / `TESTNET_GENESIS_ID_HEX` — Pinned empty-state root and regtest/testnet genesis ids welded into the circuit; mainnet has no pin.
  - [ ] `genesis_network_table()` — Network→genesis id table with `(Mainnet, None)`; consumed in-circuit by `c_pin_network_from_genesis` and natively by `network_of_genesis`.
  - [ ] `genesis_network_table_is_well_formed_in()` — Rejects duplicate networks, missing networks, non-64-hex ids and two networks sharing a genesis id.
  - [ ] `network_of_genesis()` — Resolves a 32-byte genesis id to a network, returning None for unpinned ids (fail closed); panics if the shipped table is malformed.
  - [ ] `live_genesis_id()` / `fixture_genesis_id()` / `r_genesis()` — Return pinned regtest/testnet ids (non-regtest maps to testnet's id) and R_genesis bytes.
  - [ ] `R_GENESIS_HEX` byte order — This copy is the genesis root in header field bytes (per-limb little-endian), while the node's `consensus_constants.h` `R_GENESIS_HEX` is per-limb big-endian display hex reversed by `genesis_roots.h`; the two are independent pins that agree only through that convention.

- [ ] `specie/prover/fold/specie-fold/src/bin/gen_fold_vk.rs`
  - [ ] `main()` — Generates the pinned fold VK: bakes class wraps (`--full` → full SIG_CLASSES ladder), work and ring wraps, takes canonical preprocessed commitments from sample proofs, runs `derive_fold_fixed_point_classed` with the bridge weld, writes `conformance/<net>/fold_vk.{json,bin}`; status "production" only when `SPECIE_FOLD_PROD=1` and `--full`, network chosen by `RING_DEPTH` (mainnet iff depth == RING_DEPTH) and the FRI mode taken from the environment.

- [ ] `specie/prover/fold/specie-fold/src/bin/export_verifier_profile.rs`
  - [ ] `main()` — Forces production FRI mode, asserts the prod triple, exports `release-common.bin` (round-trip and determinism checked), prints release degree/PI count/D_release/outer FRI, and reports degree/PI count of the pinned mainnet and regtest fold VKs; feeds `docs/spec/verifier-profile/`.

- [ ] `specie/prover/fold/specie-fold/src/bin/gen_aggregate_kats.rs`
  - [ ] `main()` — Builds the classed aggregate KAT fixture, stops unless sha256(vk.bin) equals the pinned `fold_vk.json` digest, records `specie_verify_aggregate` / receipt rcs for valid and corrupted inputs (bit flip, wrong root, wrong height, truncated VK, bad magic, padding, non-canonical limb) and writes conformance KATs and `cbind/kat_fixture.h`; FRI mode comes from `SPECIE_FOLD_PROD`.

### prover/fold/specie-fold — wrap and fold circuits, caches and proving pipeline

- [ ] `specie/prover/fold/specie-fold/src/canonicity.rs`
  - [ ] `c_pin_header_limb()` — Pins a header limb to a constant by connecting `limb + 2^22` to `2^22 + value`; used for rulesVersion and nVersion limbs.
  - [ ] `c_pin_network_from_genesis()` — Allocates one boolean selector per pinned genesis (mainnet absent), requires `sel·(id_initial − pin) = 0` for each, `Σsel = 1`, and network limbs == Σsel·network_id; panics at build if no genesis is pinned.
  - [ ] `NET_OFF_CLASSED` / `NET_OFF_CLASSED_NO_BRIDGE` / `NET_OFF_DIRECT` / `NET_LIMBS` / `HIST_OFF_*` — Public-input offsets of the network and history blocks per fold lane; the C-ABI verifier hard-codes the classed-with-bridge offsets.
  - [ ] `build_cyclic_ivc_transition_bridge_n12()` — Test/measurement cyclic step verifying a block and a bridge aggregate under witnessed (virtual) verifier data; welds roots, bridge registry/nullifier via `c_bridge_fold_weld`, bridge domain via `c_bind_bridge_domain`, height = condition·inner_height + 1 and optional expiry-height binding.
  - [ ] `build_cyclic_ivc_transition_n12()` / `build_cyclic_ivc_transition2_n12()` — Test-shape cyclic steps with witnessed block VKs that chain roots and height; not the production VK.
  - [ ] `build_cyclic_ivc_canonicity_direct()` — Test/demo canonicity step ("its verifier keys are witnessed"): same header/PoW/work/network/history/base-fee welds as the classed lane but with virtual block/work verifier data and a constant bridge root.
  - [ ] `ClassSet` / `BridgeClassedInputs` — Baked consensus key set: per-class block wrap verifier-only data, work and ring wrap VDs, canonical preprocessed commitments per class and for the ring; bridge aggregate common/VD and genesis registry/nullifier roots.
  - [ ] `lab_selected_block_key()` — Muxes the baked class verifier keys (constants) by selector bits into one `VerifierCircuitTarget`, asserting equal cap lengths; soundness depends on selectors being one-hot (enforced by the caller).
  - [ ] `build_cyclic_ivc_canonicity_classed()` lines 693-710 — Production class selection: all class commons must be identical; one block proof is verified under the muxed constant key; `Σ class_sel = 1` with boolean-safe selectors.
  - [ ] `build_cyclic_ivc_canonicity_classed()` lines 711-817 — Reads block PIs (old/new root, payload len, load, parent base fee/occupancy, coinbase commitments ccb/ccb1/has2, matured leaf/mcb1/has2mat, op digest) via Σ sel·PI; since all class copies are the same proof, this equals the single verified proof's PIs.
  - [ ] `build_cyclic_ivc_canonicity_classed()` lines 819-835 — When bridge is enabled, verifies the bridge-block aggregate under a constant (baked) verifier key and extracts the block's bridge-op digest.
  - [ ] `build_cyclic_ivc_canonicity_classed()` lines 837-847 — Preprocessed-commitment pin: the last 8 PIs of the selected block wrap must equal `canonical_preproc[class]`, so the prover cannot use its own fixed columns.
  - [ ] `build_cyclic_ivc_canonicity_classed()` lines 849-888 — Work proof via `work_inline_lab::direct` (inline, not a separately keyed wrap) and an in-circuit ring Merkle update over `ring_depth` siblings with `c_perm24`, welding ring old/new leaves to the Poseidon2 fold of (ccb, has2·ccb1) and (matured, has2mat·mcb1).
  - [ ] `build_cyclic_ivc_canonicity_classed()` lines 890-960 — Header weld: pow_words[0] = DOM_POW, tail limbs zero, 16-bit range splits on non-root limbs, rulesVersion/nVersion pinned, stateRoot = new root, ringRoot = new ring root, executionRoot = op digest, bridgeRoot zero when bridge disabled, base fee limbs = block PI_FEE, nBits decoded to a 256-bit target bound to the work statement, and an in-circuit hashPow ≤ target bitwise comparison.
  - [ ] `build_cyclic_ivc_canonicity_classed()` lines 962-1022 — Public-input layout: R_initial, R_latest (= new root), id_initial, id_latest (= in-circuit pow-hash groups), cum_latest, height, Q_initial (asserted equal to `q_genesis_at(ring_depth)`), Q_latest, optional reg/null initial/latest, base fee lo/hi, payload len, load, network, history anchor and peaks; offsets asserted against the constants.
  - [ ] `build_cyclic_ivc_canonicity_classed()` lines 1024-1085 — Cyclic carry: `initial_* == inner_initial_*`; entering root/ring/id = condition ? inner latest : initial, equated with block old root, ring old Q and header hashPrev; network carried from inner and decided from genesis; cumulative work = condition·inner_cum + work in 16-bit limbs with carry asserted zero; height = condition·inner_height + 1 (base case not otherwise tied to height).
  - [ ] `build_cyclic_ivc_canonicity_classed()` lines 1086-1120 (history under `#[cfg(feature = "history")]`) — Entering history peaks = inner peaks or F_1 from leaf(id_initial), appends leaf(id_latest) with height bits, re-derives the anchor root(F_1) each step; height canonical bits feed ring slot (low ring_depth bits) and bind block PI_HEIGHT limbs via `c_bind_height_limbs`.
  - [ ] `build_cyclic_ivc_canonicity_classed()` lines 1122-1157 — Bridge weld: reg/null initial carried, `c_bridge_fold_weld` computes latest registry/nullifier and bridgeRoot (connected to header bridgeRoot), and `c_bind_bridge_domain` binds the bridge proof's domain to network and height.
  - [ ] `build_cyclic_ivc_canonicity_classed()` lines 1159-1206 — Base-fee chaining (parent bf/pl/ld from inner or genesis constants), base-fee high limbs zero, latest base fee from header; `conditionally_verify_cyclic_proof_or_dummy(condition, inner, common)`; asserts fold degree ≤ 2^17.

- [ ] `specie/prover/fold/specie-fold/src/wrap.rs`
  - [ ] `AirInputs` — the three AIR-dependent inputs (log quotient degree, native folded-constraint function, symbolic constraint list) that select which inner AIR the otherwise generic in-circuit verifier checks; whoever builds it decides the relation the wrapper key authenticates.
  - [ ] `EvalEnv` / `EvalCache` — in-circuit trace (local/next), preprocessed (local/next), public-value and row-selector targets that constraint evaluation reads; the cache is keyed by symbolic-node address so shared DAG subtrees are emitted once.
  - [ ] `eval_symbolic_rc()` / `eval_symbolic_node()` — translate each Plonky3 `SymbolicExpression` node into subextension-field gates; panic on window offsets other than 0/1 or on entry kinds outside Main/Preprocessed/Public, so the replayed relation is exactly the inner AIR's symbolic constraints.
  - [ ] `wit_base()` / `wit_subext()` / `wit_log` — create free virtual targets set from prover-supplied proof values (commitments, opened values, siblings, PoW witness); everything witnessed this way is only as bound as the later `connect`/hash constraints that consume it.
  - [ ] `hash_row_in_circuit()` — in-circuit padding-free Poseidon2 width-16 sponge (rate 8, overwrite mode) over an opened row, matching the native MMCS leaf hash; row length is fixed at circuit-build time, so variable-length aliasing depends on the baked shape.
  - [ ] `verify_membership_block_proof_with_pi()` lines 216-235 — asserts `fri_params()` query count equals the proof's `query_proofs.len()` and runs the native OOD identity on the real proof before building; shape (degree_bits, commit-phase count, path lengths) is taken from the sample proof and frozen into the circuit.
  - [ ] `verify_membership_block_proof_with_pi()` lines 237-260 — in-circuit transcript prefix: observes constant degree_bits, witnessed trace commitment, witnessed preprocessed commitment and the public-input targets, then exposes the 8 preprocessed-commitment limbs as extra wrap public inputs (the preprocessed commitment is NOT pinned here; the consumer must pin it).
  - [ ] `verify_membership_block_proof_with_pi()` lines 261-306 — draws constraint alpha, observes quotient commitment, draws zeta, observes all opened values (trace, preprocessed, quotient chunks) before drawing the PCS batching alpha, then observes each commit-phase commitment before its folding beta (GHSA-vrmm order replay).
  - [ ] `verify_membership_block_proof_with_pi()` lines 308-324 — observes the final-polynomial value and PoW witness, samples a base element and asserts its low `pow_bits` bits are zero via `low_bits(.., false, EXP0)` (grinding check).
  - [ ] `verify_membership_block_proof_with_pi()` lines 335-375 — derives `log_max_height` from the prover's commit-phase count plus `log_blowup`, and precomputes per-range alpha powers and the zeta-side reduced sums for trace/preprocessed/quotient openings (the five reduced-opening ranges and which use zeta*g).
  - [ ] `verify_membership_block_proof_with_pi()` lines 383-397 — per query, samples the index from the in-circuit challenger, decomposes it into `log_max_height` bits and connects the recomposition to the natively derived index witness.
  - [ ] `verify_membership_block_proof_with_pi()` lines 399-477 — authenticates the trace, preprocessed and quotient input rows against their commitments with Merkle climbs whose left/right swap is driven by the reduced index bits (`bits_reduced + si`).
  - [ ] `verify_membership_block_proof_with_pi()` lines 479-517 — computes the query point x from index bits and recomputes the reduced opening (Horner over each row with pcs_alpha, divided by x-zeta or x-zeta*g); the roll-in bucket is a single trace height.
  - [ ] `verify_membership_block_proof_with_pi()` lines 519-579 — FRI fold chain: rolls in the reduced opening where the natively computed layer descriptor says `ro_add`, authenticates each commit-phase leaf pair against its commitment, folds with beta, and connects the final folded value to the final-polynomial target (degree-0 final poly).
  - [ ] `verify_membership_block_proof_with_pi()` lines 583-623 — computes Z_H(zeta), is_first/is_last/is_transition selectors and inverse zerofier, then folds all symbolic constraints with constraint alpha over the opened values and the public-input targets.
  - [ ] `verify_membership_block_proof_with_pi()` lines 626-657 — recombines quotient chunks via zerofier-ratio factors and extension monomials and connects `folded * inv_zeroifier == quotient`, the OOD constraint identity check.
  - [ ] `verify_membership_block_proof_with_pi()` `corrupt_*` parameters — test perturbation flags compiled into the production function (not cfg-gated); every production caller passes `false`.
  - [ ] `OodMismatch` / `native_ood_check()` — native pre-check that the inner proof's query count matches `fri_params()` and its OOD identity holds, run before building a wrap so a bad inner proof yields a typed error.
  - [ ] `verify_membership_block_proof()` / `verify_transition_block_proof_with_pi()` / `verify_transition_block_proof()` — wrappers over the generic verifier for the testkit Membership/Transition AIRs (test-shaped relations, not the block AIR).
  - [ ] `common_data_for_recursion_kb()` — builds the seed KoalaBear recursion common data (two nested verify layers, ConstantGate forced, padded to 2^12 gates) that starts the cyclic fold fixed-point loop; its shape determines the cyclic VK.
  - [ ] `force_constant_gate()` — adds ConstantGate to the gate set without placing an instance so the cyclic common data's gate set is stable across fixed-point iterations.

- [ ] `specie/prover/fold/specie-fold/src/gadgets.rs`
  - [ ] `c_ext_layer24()` / `c_int_layer24()` / `c_cube()` / `c_perm24()` — in-circuit width-24 Poseidon2 (4+23+4 rounds, x^3 S-box, frozen consensus constants), truncated to 12 limbs; the twin of the native width-24 consensus hash used for every in-circuit root and digest.
  - [ ] `c_vk_commit_field()` — in-circuit commitment of a witnessed verifier key (constants/sigmas cap followed by circuit digest, domain tag `DOM_VK_COMMIT` and cap length) via chained `c_perm24`; binds release-batch verifier data to the registered VK commitment.
  - [ ] `c_bridge_root()` — in-circuit bridgeRoot = H(H(H(reg||null) || DOM_BRIDGE_ROOT) || blockDigest), the header bridge-root derivation the fold compares to the header.
  - [ ] `c_bridge_fold_weld()` — derives `bridge_sel` from whether the block bridge-op digest is all-zero, asserts the initial registry/nullifier roots equal genesis constants, gates equality of the bridge aggregate's entering roots/zero entering digest/exiting digest to the carried values, and selects exiting roots (pass-through on no-op).
  - [ ] `c_bind_bridge_domain()` — when the block's bridge-op digest is nonzero, constrains the compressed bridge aggregate's network and height limbs (after the 72 core PIs) to equal the block's network and height; skipped (ungated) for the identity aggregate.
  - [ ] `c_pow_fold()` — left fold of the header PoW words into the 12-limb Poseidon2 PoW digest (spec def:powdigest).
  - [ ] `c_u32_const()` / `c_u32_add()` / `c_u32_xor_rotr()` — u32 bit-vector arithmetic for in-circuit Blake3; `c_u32_add` assumes inputs are boolean and caps at 3 terms (18-bit split of each half), and xor uses `new_unsafe` booleans.
  - [ ] `c_blake3_g()` / `c_blake3_compress()` — Blake3 G function and 7-round compression over u32 bit vectors with constant IV/counter/len/flags.
  - [ ] `c_blake3_pow()` — single-compression Blake3 PoW hash documented as unused in production.
  - [ ] `c_blake3_hash()` — single-chunk Blake3 (1..16 blocks) with CHUNK_START/CHUNK_END/ROOT flags; used for the outer PoW hash.
  - [ ] `c_canonical_msg_word()` / `c_assert_lt_p_band()` — 31-bit decomposition of a limb with a band check that values with bits 24..30 all set have zero low 24 bits, i.e. the limb is a canonical KoalaBear residue (< p).
  - [ ] `c_hist_height_gate_bits()` / `c_hist_height_bits()` — canonical 31-bit decomposition of the fold height with all bits at or above `HIST_PEAKS` (24) asserted zero, bounding height below 2^24.
  - [ ] `c_hist_height_gate_bits_high_bits_unchecked_for_test()` — production-compiled (not cfg-gated) variant omitting the high-bit check; documented as never used in production.
  - [ ] `c_bind_height_limbs()` — binds a block proof's two 16-bit height limbs to the canonical bits of the fold height.
  - [ ] `c_bind_height_limbs_field_only_for_test()` — production-compiled (not cfg-gated) weaker binding `hi*2^16+lo == height` (field reconstruction, no limb range); documented test-only.
  - [ ] `c_pow_hash_combiner()` — builds the Blake3 PoW preimage bytes (DOM_POW_OUTER, PREFIX_LEN, header pow limbs 1..POW_LIMBS with root limbs as canonical 32-bit words and other limbs as 16-bit splits, then the 12 PoW-digest limbs canonically) and hashes it; limb 0 of the pow words is not part of the loop.
  - [ ] `NBITS_EXP_MIN` / `NBITS_EXP_MAX` / `c_nbits_to_target()` — decodes compact nBits in-circuit: asserts sign bit (bit 23) zero, requires the exponent byte to equal exactly one value in 1..=32 (one-hot indicator sum = 1), and places the 3 mantissa bytes; mantissa-nonzero and MAX_TARGET bounds are not enforced here.
  - [ ] `c_select12()` / `c_all_zero12()` / `c_zero12()` — per-limb select and all-zero test for 12-limb words; `c_all_zero12` is what decides the bridge selector.
  - [ ] `SLOT_OPENING_MAX_DEPTH` / `c_slot_opening_root()` — root implied by opening slot `index-1` with bottom-up siblings, bits from `split_le(index-1, depth)`; depth capped at 30 so `index==0` cannot be proven.
  - [ ] `c_hist_leaf()` / `c_hist_node()` / `c_hist_bag_step()` — domain-separated history MMR hashes (DOM_HIST_LEAF over 16 id groups, DOM_HIST_NODE, DOM_HIST_BAG).
  - [ ] `c_hist_append()` — appends a leaf to the 24-peak frontier by the binary carry recurrence over the entering count bits and asserts no carry out of the last peak.
  - [ ] `c_hist_root()` — bagged history root from peaks selected by count bits with the count in the initial accumulator.

- [ ] `specie/prover/fold/specie-fold/src/fold_core.rs`
  - [ ] `FoldCore` — chain-independent fold constants: the classed cyclic circuit, class sample proofs, work-proof cache keyed by nBits, dummy bridge aggregate, genesis registry/nullifier/state roots, burn common data, ring depth and network id.
  - [ ] `AGG_RW`..`AGG_MIN_PIS` constants — aggregate public-input layout offsets (R_latest 12, id_latest 40, height 72, Q_latest 85, reg_latest 109, null_latest 133, min 145) that every reader of aggregate PIs relies on.
  - [ ] `precheck_header_canonicity()` — native pre-prove checks: header PoW meets the decoded nBits target, previous aggregate has enough PIs, hashPrev equals previous id_latest, and the ring slot's old path reconstructs the previous Q_latest.
  - [ ] `agg_latest_roots()` — reads R_latest/reg_latest/null_latest from a previous aggregate's PIs after the length check.
  - [ ] `witnesses_from_bundle()` — checks the S-path count equals seg count, reconstructs live siblings anchored on the entering root, and requires the implied new root to equal header.stateRoot.
  - [ ] `ring_statement_from_slot()` — computes the ring24 statement (old leaf, coinbase leaf, Q, Q_new, slot) from the bundle's ring slot path.
  - [ ] `entering_height()` — height = previous aggregate's height PI + 1 (or 1 at base), read with `as_canonical_u32`.
  - [ ] `nbits_from_pow_words()` — reassembles nBits from its two 16-bit pow-word limbs for the work witness.
  - [ ] `set_ring_witness()` / `set_work_witness()` — fill the fold's ring-statement and inline work24 row/statement targets; the work row is computed natively from nBits.
  - [ ] `MAX_WRAPPER_ROWS_LOG2` / `assert_wrapper_rows_bounded()` — asserts every wrapper/component circuit the fold verifies has at most 2^19 rows, the size the 137.74-bit (23-challenge) soundness term was computed at.
  - [ ] `FoldCore::new()` lines 241-319 — freezes the FRI mode, loads per-class wrapped samples (canonical preprocessed commitments and verifier data from `sample_cache`), bakes work and ring wraps, derives genesis registry/nullifier/state roots, builds dummy bridge aggregate and bakes/loads the classed fixed point; sets `network_id` to Regtest and the bake trace domain to Mainnet.
  - [ ] `FoldCore::work_proof_for()` — per-nBits cache of work-wrap proofs (no longer consumed by `prove_step`, which inlines work24).
  - [ ] `FoldCore::build_real_bridge_aggregate()` — decodes release-batch VKs/proofs canonically, maps releases to batches, rejects releases at ramp heights and >MAX_BATCHES, builds the bridge-block witness and proves the compressed bridge aggregate.
  - [ ] `FoldCore::prove_step()` lines 533-566 — native preconditions: class index in range, base iff prev is None, genesis id must be a row of the pinned genesis table, its network must equal the core network and the block wrap's network PI.
  - [ ] `FoldCore::prove_step()` lines 571-605 — sets the cyclic witness: base case uses `cyclic_base_proof` with genesis R, id groups, Q_genesis, registry/nullifier genesis, BASE_FEE_GENESIS and network limbs; recursive case sets condition=true and the previous proof; verifier data target set to the core's own VK.
  - [ ] `FoldCore::prove_step()` lines 607-652 — sets ring, bridge aggregate, one-hot class and network selectors, the block wrap proof in its class slot, work witness and pow words, and natively checks the block's parent (baseFee, payload_len, load) triple against the previous aggregate.
  - [ ] `FoldCore::prove_step()` lines 654-663 — proves and then runs `check_cyclic_proof_verifier_data` against the core VK.
  - [ ] `FoldCore::fold()` — stateless node-fed fold: derives entering roots/height from the previous aggregate (or pinned genesis root and header genesis id), checks header canonicity, parses/screens the body, checks bridge-witness kinds and sequential chaining, screens each release batch via `accept_batch_release_self_cert`, checks trace satisfiability, proves and wraps the block, checks Q_new and bridgeRoot against the header, then `prove_step`.
  - [ ] `hist_frontier_of_pis()` / `hist_frontier_of_agg()` — read the history frontier (peaks at `hist_off`) and height from aggregate PIs with bounds checks, building `Frontier::from_authenticated(peaks, height+1)`; only safe on verified aggregates.
  - [ ] `block_network_id()` — decodes the block wrap's network-id PI limbs, rejecting limbs > 0xffff.
  - [ ] `parent_triple_of_agg()` — reads (baseFee, payload_len, load) from the aggregate PIs at `bf_inner_off`, the carried parent fee state.
  - [ ] `precheck_sequential_bridge_witness()` — native replay of register/lock/release registry and nullifier splices from the entering roots with depth checks, ordering of low leaves, duplicate-nullifier rejection and balance under/overflow checks.

- [ ] `specie/prover/fold/specie-fold/src/fold_cache.rs`
  - [ ] `MAINNET_PIN_JSON` / `REGTEST_PIN_JSON` / `pinned_vk_sha256_hex()` — the fold VK sha256 pins compiled in from `conformance/{mainnet,regtest}/fold_vk.json`, selected by ring depth 7 or 3 (other depths unpinned); `extract_pin` is a substring parse.
  - [ ] `anchor_digests()` / `anchor_or_reject()` / `verifier_sha256_hex()` — fail-closed check that a loaded or baked fold circuit's verifier digest equals the pin.
  - [ ] `cache_key()` / `cache_file_name()` / `prune_stale_foldbakes()` / `prune_stale_production_cache()` — cache key over ring depth, FRI mode and pinned digest, and eviction of other `.foldbake` files.
  - [ ] `write_targets()` / `read_targets()` / `read_bounded_count()` — (de)serialization of the fold circuit's target handles (condition, inner proof, bridge agg, ring, selectors, class blocks, work, pow words, verifier data, common data) with only the class-block count bounded.
  - [ ] `store_cyc_tgts()` / `load_cyc_tgts()` — atomic store and length-checked load of the baked circuit data plus targets; the prover-only data and targets are not anchored, only the verifier digest.
  - [ ] `FoldGeneratorSerializer` — generator serializer that resolves each dummy-proof generator against a candidate inner common data by round-trip equality.
  - [ ] `load_or_build_locked()` — file-lock-protected load-or-bake.
  - [ ] `load_or_bake_fixed_point()` — loads/bakes the fold fixed point; anchors against the pinned VK only when `fri_mode == 0` and `SPECIE_FOLD_CACHE_DIR` is set (no anchor when the env var is unset, for dev FRI, or under the test-seams sample-cache bypass).

- [ ] `specie/prover/fold/specie-fold/src/sample_cache.rs`
  - [ ] `WrappedSample` / `WrappedSample::preprocessed_commitment()` — a class wrap sample whose last 8 PIs are taken as the class's canonical preprocessed commitment and baked into the fold circuit by `FoldCore::new`.
  - [ ] `BridgeSample` / `load_bridge()` — cached composed bridge-op samples (lock/release/register) built by testkit composers.
  - [ ] `fresh()` — generates a class sample from a fixed `make_real_wots_chain24_ntx` block and asserts its exposed preprocessed commitment equals the inner proof's commitment.
  - [ ] `fixtures_pristine()` / `can_reuse()` / `cache_directory()` — sample caching opt-in only with `SPECIE_FOLD_SAMPLE_CACHE=1`, matching FRI mode and no active forge/witness-log seam (always pristine without `test-seams`); applies in production builds when the env var is set.
  - [ ] `load_class()` — production bake path: returns the class sample from cache or fresh; the cached sample's verifier data and preprocessed commitment become fold-circuit constants.
  - [ ] `decode()` — validates a cached sample: magic, size, sha256 of payload, build id and class match, standard recursion config, bounded FRI/gate parameters, no LUTs, canonical re-serialization, and native verification of the proof under the decoded verifier data.
  - [ ] `encode()` / `store()` / `load()` / `cached()` / `prune_stale_samples()` — checksummed, build-id-keyed sample persistence under a file lock with round-trip check before store.

- [ ] `specie/prover/fold/specie-fold/src/pipeline.rs`
  - [ ] `fixed_block_air24()` / `make_real_block_proof24()` / `real_block_tx24_ai()` / `native_folded_block_tx24()` / `wrap_real_block_tx24()` — legacy 3-seg block_tx24 wrap (used by testkit), the AIR instance and native folder fixing what the wrap replays.
  - [ ] `HP_NBITS` / `make_work24_bundle()` / `real_work24_ai()` / `native_folded_work24()` / `try_wrap_real_work24()` / `wrap_real_work24()` — work24 wrap at the fixed sample nBits 0x207fffff, whose verifier data is baked into the ClassSet.
  - [ ] `id_groups_kb()` — converts a 32-byte id into 16 little-endian 16-bit groups, the encoding of genesis id/id_latest in aggregate PIs.
  - [ ] `word_bytes12_kb()` — 12-limb word to 48 little-endian bytes (header root encoding in fixtures).
  - [ ] `mine_canonicity_header_*()` — fixture header miners (nBits, rules, version, base fee, bridge root variants) used by KAT generation.
  - [ ] `make_header_pow24_bundle()` / `wrap_real_header_pow24()` — header PoW AIR wrap (no production caller found).
  - [ ] `release_preproc_commitment()` / `derive_release_preproc_commitment()` — D_release for single burns: the PCS commitment of a width-1 all-zero preprocessed column at BURN_ROWS (not AIR-specific).
  - [ ] `batch_release_preproc_commitment()` — D_release for batch burns: commitment of a width-1 all-zero column at BATCH_BURN_ROWS, pinned by abi/vk/screen and the uniform bridge circuit.
  - [ ] `make_burn_bundle()` / `make_batch_burn_bundle()` / `real_batch_burn_ai()` / `native_folded_batch_burn()` — release-attestation STARKs and their wrap relation.
  - [ ] `ForgedTableBurnAir` / `ForgedTableBatchBurnAir` / `make_*_with_forged_table()` — negative-test AIRs with a non-canonical preprocessed table, compiled into production (not cfg-gated).
  - [ ] `wrap_real_batch_burn_cached()` — batch-burn wrap with a `OnceLock` circuit built from the first bundle, asserting `BATCH_WRAP_NUM_PIS`.
  - [ ] `bridge_block_preproc_commitment()` / `make_bridge_block_bundle()` / `real_bridge_block_ai()` / `native_folded_bridge_block()` — BridgeBlock24Air proof and its wrap relation; D_bb is a width-1 zero-column commitment.
  - [ ] `try_wrap_real_bridge_block_cached()` — stage-1 bridge-block wrap (cached circuit) with a PI-count check of NUM_PIS+8.
  - [ ] `dummy_batch_burn_wrap()` — static dummy batch proof and its verifier data used for inactive batch slots.
  - [ ] `bridge_block_stage1_data()` — stage-1 wrap circuit derived from an empty bridge block; its VK is a constant inside the uniform circuit.
  - [ ] `bridge_block_uniform_circuit()` — stage-2 circuit: verifies stage-1 under its constant VK, pins its preprocessed PIs to D_bb; for each of 4 batch slots verifies a batch proof under witnessed verifier data with fixed common data, pins D_release unconditionally, and gates (by the stage-1 `active` PI) equality of in-circuit VK commitment, chain id, anchor, burn contract, digest and count to the stage-1 batch section; exposes core roots, network and height.
  - [ ] `prove_bridge_block_uniform_raw()` — fills the uniform circuit, substituting the dummy batch proof and VK for empty slots.
  - [ ] `wrap_bridge_block_uniform_cached()` — native pre-checks per active batch slot (PI count, native verify under dummy common, VK commitment, chain/anchor/burn/digest/count equality, D_release) before proving.
  - [ ] `bridge_block_compressed_circuit()` / `compress_bridge_block_uniform_proof()` / `wrap_bridge_block_compressed_cached()` — stage-3 compression verifying stage-2 under its constant VK and re-exposing PI_CORE_COUNT+4 PIs; this is the bridge aggregate the fold verifies.
  - [ ] `dummy_bridge_block_compressed_proof()` / `dummy_bridge_block_uniform_proof()` — identity bridge aggregate (height 0, seeded genesis roots, no ops) used for blocks without bridge ops.
  - [ ] `build_canonical_batch_burn_common()` / `canonical_batch_burn_common()` — release-wrapper common data: production FRI loads the pinned `docs/spec/verifier-profile/release-common.bin`; other modes rebuild it.
  - [ ] `make_ring24_bundle()` / `real_ring24_ai()` / `native_folded_ring24()` / `try_wrap_real_ring24()` — ring24 slot-transition wrap; `real_ring24_ai` derives constraints from `Ring24Air::new` while the bundle is proved with `new_with_depth(sibs.len())`.
  - [ ] `make_canonicity_chain()` / `genesis_id_of()` — fixture chain with mined headers anchored at the fixture genesis id.
  - [ ] `wots_chain_air()` / `wots_chain_air_ntx()` — the BlockWotsAir instance (fixed op pattern, height 0) whose symbolic constraints define each class wrap.
  - [ ] `make_real_wots_chain24_ntx()` — deterministic signed block chain used by the production bake (`sample_cache::fresh`) to produce class samples and canonical preprocessed commitments.
  - [ ] `SIG_CLASSES` / `sig_classes_match_consensus_authority` / `class_ntx()` — capacity classes [128,256,512] checked against `state_machine::SIG_CLASSES`.
  - [ ] `native_folded_wots24_c()` / `real_wots24_ai_ntx()` — per-class wrap relation from a fixed op vector (coinbase + 4*NTX-1 delete/insert pairs) at height 0; the production-folded block AIR uses the block's actual ops and height, so wrap soundness relies on constraints not depending on those fields.
  - [ ] `class_circuit_slot()` / `try_wrap_real_wots24_ntx_cached()` — per-class `OnceLock` wrap circuit reused across blocks (`SPECIE_FOLD_WRAP_CACHE=0` rebuilds), verifying each proof after proving.
  - [ ] `wrap_real_wots24_ntx_seed()` / `wrap_wots_class_seed()` — bake-time class circuit build plus sample proof feeding `FoldCore::new`.
  - [ ] `try_wrap_wots_class_cached_with_reason()` — production per-block class wrap entry with native OOD pre-check and typed errors.
  - [ ] `WrapProveError` — OodMismatch/Transient/Failed classification of wrap failures.

- [ ] `specie/prover/fold/specie-fold/src/prove.rs`
  - [ ] `ProveError` — fold-step failures including UnpinnedGenesis, NetworkMismatch, BlockNetworkMismatch, BindingFailed.
  - [ ] `ring_wrap_bundle()` — builds the ring24 slot transition for a block's coinbase leaves.
  - [ ] `TraceDomainGuard` — sets the thread-local trace signing domain (network id, fork id at height) for a block build and restores it.
  - [ ] `FoldProver` — stateful producer wrapping `FoldCore` with held state tree, ring, registry/nullifier, parent triple and genesis root.
  - [ ] `fault_injection` (cfg `fault-injection`) — thread-local fault that makes prove return None or panic; a feature not in default.
  - [ ] `ReleaseWitness::to_wire()` / `to_batch_wire()` — serialize release proof and verifier data into the producer body.
  - [ ] `derive_witness_bundle()` — S-paths, ring slot (h mod 2^depth) and matured preimages from held state.
  - [ ] `parse_block_body()` — producer-body parse with duplicated consensus screens: release ramp height, matured count, tx digest under trace domain, XMSS signature verification, capacity-class bounds, padding to class size.
  - [ ] `FoldProver::new_with_ring_depth()` — bakes the core per ring depth (each depth its own VK) and seeds genesis state.
  - [ ] `FoldProver::set_network()` / `network()` — overrides the core network id (default Regtest from `FoldCore::new`).
  - [ ] `FoldProver::vk_bytes()` / `vk_digest()` / `verify()` / `decode_aggregate()` — VK bytes/digest of the baked circuit and verification/decoding under it.
  - [ ] `FoldProver::prove_step()` / `prove_step_with_ring_path()` — validates ring statement length, path depth and slot range and checks old/new leaf paths reconstruct Q/Q_new before calling `FoldCore::prove_step`.
  - [ ] `FoldProver::derive_bundle_from_body()` / `derive_bridge_witness()` — bundle and bridge splice derivation from held registry/nullifier (rejects duplicate registration, overdraw, duplicate nullifier).
  - [ ] `FoldProver::fold_stateless()` — node-fed fold using the held genesis root at the base step.
  - [ ] `FoldProver::try_build_block_with_batch_witnesses()` lines 932-1240 — held-state block build path that decodes batch VKs canonically and natively verifies release proofs against `burn_common` before folding.
  - [ ] `FoldProver::reset_to_genesis_with()` / `poison()` / `hold_aggregate()` — producer state reset and poison latch.
  - [ ] `forge_matured_buf_for_test()` (cfg `test-seams`) — forge seam on matured coinbase buffer.

- [ ] `specie/prover/fold/specie-fold/src/testkit.rs`
  - [ ] module gating — `testkit` is a `pub mod` re-exported by `lib.rs` (`pub use testkit::*`) and compiled in production; only individual forge seams are `#[cfg(feature = "test-seams")]`.
  - [ ] `MembershipAir` / `TransitionAir` / `membership_ai()` / `transition_ai()` — toy AIRs whose relations the legacy `verify_*_block_proof` wrappers in `wrap.rs` replay.
  - [ ] `make_membership_proof_unverified()` (cfg `test-seams`) / `WrapCorruption::ForgedFinalPoly` — forged-final-polynomial seam driving `p3_fri::prover::FORGE_FINAL_POLY_DELTA`.
  - [ ] `pcs_alpha_kernel()` / `add_kernel_to_query0_row()` — negative test that perturbs an opened row by a vector in the pcs_alpha Horner kernel (checks that row hashing, not only the reduced opening, binds the row).
  - [ ] `membership_wrap_attempt()` / `transition_wrap_attempt()` / `wide_sel_wrap_attempt()` — negative wrap tests (commit, sibling, PoW, query index, opened value, ungrounded PoW, forged preprocessed row).
  - [ ] `build_cyclic_ivc_common()` / `build_cyclic_ivc_block()` / `build_cyclic_ivc_transition*()` — earlier cyclic-IVC prototypes (no production caller).
  - [ ] `verify_pinned_component()` / `track_component()` — verify a component under a constant VK and register its PIs for the PI-weld gate.
  - [ ] `PREPROC_FREE` / `PI_WELD_WAIVERS` / `finish_composition*()` / `pi_weld_unbound()` — build-time PI-weld gate: a component PI is treated as bound if its copy-constraint class reaches any non-PI target, another component, or a public input; listed waivers exempt ranges.
  - [ ] `BALANCE_*_FORGE` / `MINT_*_FORGE` / `*_for_test()` (cfg `test-seams`) — forge seams in bridge composition helpers; no-op defaults without the feature.
  - [ ] `wrap_composed_*()` / `wrap_uniform_op()` / `wrap_bridge_aggregate_uniform()` / `make_identity_bridge_aggregate()` — legacy composed bridge-op circuits also used to generate `sample_cache::load_bridge` samples.
  - [ ] `wrap_bridge_carried_weld*()` / `BridgeForge` (cfg `test-seams`) — forge harness for the carried bridge weld.
  - [ ] `AggregateKatFixture` / `fixture_net_row()` / `fixture_trace_domain()` / `assert_fixture_chain_network()` — KAT fixture plumbing requiring the fixture genesis to be a pinned network row.
  - [ ] `build_aggregate_kat_fixture_classed_depth()` — rebuilds the ClassSet independently of `FoldCore::new` (non-cached `wrap_wots_class`) to produce the aggregate KATs; divergence from the production bake would make KATs and the production VK differ.
  - [ ] `build_live_genesis_fixture()` — live-genesis aggregate fixture used by `bin/gen_aggregate_kats`; asserts empty-state root equals the R_GENESIS pin and verifies each step aggregate.
  - [ ] `fold_noop_coinbase_block()` — fixture helper deriving bridgeRoot from the wrap's op-digest PI.
  - [ ] `verifier_sample()` / `VerifierSample` — packs circuit and proof as a verifier sample for the sample cache.

- [ ] `specie/prover/fold/specie-fold/src/work_inline_lab.rs`
  - [ ] `WorkTargets` — row and statement targets of the inlined work24 AIR inside the fold circuit.
  - [ ] `direct()` — inlines all 2740 work24 symbolic constraints as `assert_zero` on a single row (no selectors), binding the per-block work statement to the decoded target in the fold itself.
  - [ ] `emit()` — symbolic-to-gate translator that panics on next-row or selector entries, so only single-row work constraints are accepted.

### prover/validity — crate, configuration, native hashing and conformance generators

- [ ] `specie/prover/validity/Cargo.toml`
  - [ ] `[features]` block — defines `test-fixtures` (off by default, enabled only through the self dev-dependency) and `gpu`/`simd-avx512`; determines whether the test-only bridge-chain fixture and GPU Merkle backend can be compiled into a production prover/verifier build.
  - [ ] `[dependencies]` p3-* path entries — pins every Plonky3 crate to the vendored `vendor/plonky3/*` copy and `p3-uni-stark` to `vendor/p3-uni-stark`, i.e. which (patched) verifier code the block-proof layer actually uses.

- [ ] `specie/prover/validity/src/lib.rs`
  - [ ] `#[cfg(feature = "test-fixtures")] pub mod dummy_bridge_chain` — the only module gated out of production; all other modules (including models used to build fold witnesses) are always compiled.

- [ ] `specie/prover/validity/src/config.rs`
  - [ ] `type Challenge = BinomialExtensionField<Val, 4>` — the block-STARK challenge field is the degree-4 KoalaBear extension (~124 bits), which bounds the OOD/FRI-folding/batching challenge entropy of the inner proof; contrasts with the degree-8 extension constants added by PLONKY3-MODIFICATIONS #8.
  - [ ] `SpeciePerm16` and its packed `Permutation` impls — wraps the frozen width-16 Poseidon2 as the MMCS and Fiat-Shamir permutation; scalar, NEON, AVX2 and AVX-512 variants must compute the identical permutation for prover/verifier/wrap agreement.
  - [ ] `MyHash` / `MyCompress` / `ValMmcs` / `ChallengeMmcs` type aliases — Merkle leaf hashing is `PaddingFreeSponge<Perm,16,8,8>` (rate 8, 8-element digest) and node compression `TruncatedPermutation<Perm,2,8,16>`, so commitments are 8 KoalaBear elements (~248 bits) and leaf hashing relies on fixed row widths.
  - [ ] `CudaMmcs` (cfg `gpu`) — alternative MMCS that builds the trace tree on the GPU via `cuda_dft::merkle_layers_raw` and `MerkleTree::from_digest_layers` (env `SPECIE_GPU_MERKLE`), delegating `verify_batch` to the CPU MMCS; affects only commitment construction but is selectable in a production build with the `gpu` feature.
  - [ ] `Challenger` / `make_challenger()` — `DuplexChallenger<Val, Perm, 16, 8>` with an empty initial transcript; the native Fiat-Shamir state that the wrap circuit must replay exactly.
  - [ ] `PROD_LOG_BLOWUP` / `PROD_NUM_QUERIES` / `PROD_POW_BITS` and `make_config_production()` — production block-proof FRI parameters (log blowup 1, 216 queries, 16 grinding bits); the inputs to the inner-layer soundness budget.
  - [ ] `make_config()` / `make_config_blowup()` — non-production configs (blowup 1 or explicit, 100 queries, 16 PoW bits) that are public and compiled into production builds; a caller using these instead of `make_config_production` would prove/verify at lower soundness.
  - [ ] `make_fri_config()` — assembles `FriConfig { log_blowup, num_queries, proof_of_work_bits, mmcs }`, `TwoAdicFriPcs` and `StarkConfig`; the single place where inner FRI parameters and hash choices are bound together.

- [ ] `specie/prover/validity/src/poseidon2.rs`
  - [ ] `Consts::frozen()` — the hard-coded width-16 KoalaBear Poseidon2 round constants (8 external, 20 internal) used by the STARK MMCS/challenger; must equal the in-circuit (plonky2 KoalaBear Poseidon2 gate) constants for the wrap to replay the transcript and Merkle checks.
  - [ ] `INTERNAL_DIAG`, `external_linear_layer()`, `internal_linear_layer()` — the width-16 linear layers written out independently of `p3_koala_bear`; any divergence from the in-circuit gate breaks verifier/wrap agreement.
  - [ ] `permute16_into()` / `permute16()` / `permute16_packed()` — the single generic permutation body shared by scalar and SIMD paths used as the proof-system hash.
  - [ ] `perm_block()` / `hash_two()` / `emit_perm()` — native trace-block permutation and in-AIR constraint emitter for width-16 Poseidon2 (degree-3 constraints over committed round states).

- [ ] `specie/prover/validity/src/poseidon2_w24.rs`
  - [ ] `EXT24` / `INT24` / `INTERNAL_DIAG24` / `INTERNAL_SUM_COEFF24` / `Consts24::frozen()` — frozen width-24 consensus-hash constants (8 full, 23 partial rounds) used for header PoW digest, state/ring/history roots; must match the C++ mirror and the fold's in-circuit width-24 hash.
  - [ ] `external_linear_layer()` / `internal_linear_layer()` / `perm_block()` — the width-24 permutation (4x4-block MDS plus circulant; Plonky3 internal matrix) computing the consensus digest.
  - [ ] `hash_two_n12()` — 2-to-1 compression of two 12-limb Words in one permutation (first 12 output limbs); the consensus node/leaf hash for every root the aggregate binds.
  - [ ] `emit_perm()` — in-AIR constraints for the width-24 permutation over a row's committed round states.

- [ ] `specie/prover/validity/src/hash.rs`
  - [ ] `DOM_HIST_LEAF` / `DOM_HIST_NODE` / `DOM_HIST_BAG` — domain tags separating history leaf, node and bag hashes.
  - [ ] `bridge_root_12()` — bridgeRoot = h2(h2(h2(registryRoot, nullifierRoot), [DOM_BRIDGE_ROOT,0^11]), bridgeOpDigest); the value the fold must recompute from the bridge-block output roots and the block's bridgeOpDigest and equate with the header's bridgeRoot.
  - [ ] `coinbase_salt_12()` — coinbase salt h2([height,0^11],[index,0^11]); the block AIR recomputes it from the height PI, so it must be the aggregate-authenticated height.

- [ ] `specie/prover/validity/src/digest_w24.rs`
  - [ ] `FORGE_IGNORE_CAPS` / `set_forge_ignore_caps_for_test()` / `forge_ignore_caps()` — `test-fixtures`-gated forge seam letting traces for over-cap transactions be built; the non-test `forge_ignore_caps()` stub returns false.
  - [ ] `struct_word_versioned()` — structure word placing the four signing-domain limbs in limbs 8-11, which is how the network/fork pair enters each transaction digest proved by the block AIR.

- [ ] `specie/prover/validity/src/bin/dump_constants.rs`
  - [ ] `main()` — generates `vendor/koalabear_poseidon2_v3_truth.json` from this crate's own `Consts::frozen()` / `perm_block`, which `node/consensus/gen_constants.py` then turns into the C++ constants; the "truth" file is therefore derived from the Rust constants, not an independent reference.

- [ ] `specie/prover/validity/src/bin/gen_conformance.rs`
  - [ ] `main()` lines 77-88 — Derives the exported genesis values: R_genesis from `IndexedTree::new` (default depth 30), Q_genesis from `q_genesis` at the default ring depth and the genesis bridge root from the seeded registry and nullifier roots; the fold separately derives them from `BlockStateTree::new(STATE_DEPTH)` and `q_genesis_at(ring_depth)`.
  - [ ] `main()` lines 288-292 — Writes `consensus_constants.json` (the input to the node's generated header) and stops early with `--constants-only`, the mode `ci/constants_equivalence.sh` uses.
  - [ ] `main()` lines 315-322 — Builds the genesis header vector (stateRoot = R_genesis, ringRoot = Q_genesis, zero executionRoot, bridgeRoot over seeded registry/nullifier roots and a zero op digest) written to `header_kats.json`.

### prover/validity — header, difficulty, signing domain, history, execution root and transaction wire

- [ ] `specie/prover/validity/src/header.rs`
  - [ ] `off` module / `PW_OFF_*` / `HEADER_LEN` / `POW_WORDS` / `POW_LIMBS` — the 292-byte header layout and the 99-limb PoW-preimage layout; the canonical offsets the circuit and node must agree on to bind every header field.
  - [ ] `Header::serialize()` / `Header::deserialize()` — canonical 292-byte LE encoding of the consensus header (every field fixed-width, roots byte-for-byte).
  - [ ] `Header::pow_words()` — builds the PoW limb sequence (DOM_POW, scalars as 16-bit groups, 32-byte fields as 16-bit groups, 48-byte roots as 12 canonical 4-byte limbs) and returns None if any root limb is >= p; the canonical-Word-root binding between header bytes and in-circuit field values.
  - [ ] `Header::pow_digest()` — left fold of the 9 PoW words with `hash_two_n12`; the Poseidon2 PoW precommit that the circuit recomputes.
  - [ ] `Header::pow_hash()` / `Header::id()` — outer Blake3 over DOM_POW_OUTER, length, the full 292-byte header and the pow digest, which is also the block identifier; `id()` returns all zeros for a non-canonical-root header instead of an error.
  - [ ] `target_from_nbits()` — compact-target decode rejecting the sign bit and exponents that overflow 32 bytes; does not itself reject a zero mantissa or targets above MAX_TARGET (left to callers).
  - [ ] `meets_target()` — compares the little-endian hashPow, reversed, against the big-endian target (hash <= target).
  - [ ] `payload_root()` — RFC-6962 SHA-256 payloadRoot over body items; the header field the aggregate does not bind (must be checked natively).

- [ ] `specie/prover/validity/src/difficulty.rs`
  - [ ] `asert_target()` / `asert_nbits()` — native ASERT reference for the prescribed nBits; the in-circuit ASERT transition is deliberately absent (air/mod.rs), so nBits correctness is a property the aggregate does not attest and must be enforced natively by every acceptance path.

- [ ] `specie/prover/validity/src/mmr.rs`
  - [ ] `work_from_target()` — per-header work floor(2^256/(target+1)) computed as (~target/(target+1))+1, returning 0 for a zero target; the native reference for the per-block work the fold accumulates and the native aggregate verifier compares.
  - [ ] `add_work()` / `u256_add()` — 256-bit cumulative-work addition that discards the final carry (wraps mod 2^256) rather than failing; the native counterpart of the in-circuit cumulative-work arithmetic.

- [ ] `specie/prover/validity/src/history_w24.rs`
  - [ ] `HIST_PEAKS` / `HIST_MAX_COUNT` / `HIST_MAX_HEIGHT` — 24-slot frontier bounding heights to bits 0..23; the bound the fold's history append and height canonicity must respect.
  - [ ] `id_groups()` / `leaf()` / `leaf_of_groups()` — splits a 32-byte header id into 16 LE 16-bit limbs and hashes them with DOM_HIST_LEAF in one width-24 permutation; the leaf encoding the in-circuit append and receipt verifiers must match.
  - [ ] `node()` / `bag_step()` — domain-separated MMR node and bagging hashes (two `hash_two_n12` calls with DOM_HIST_NODE / DOM_HIST_BAG).
  - [ ] `Frontier::genesis()` — frontier holding only the genesis id as leaf 0; root(F_1) is the history anchor the external verifier re-derives.
  - [ ] `Frontier::from_authenticated()` — builds a frontier from aggregate-exposed peaks/count, checking only `count <= HIST_MAX_COUNT` (it does not check that unoccupied peak slots are zero).
  - [ ] `Frontier::append()` — appends a leaf by count-bit-driven carry/merge, rejecting count > HIST_MAX_HEIGHT; reference for the in-circuit append gadget (occupancy from count bits, no carry past slot 23).
  - [ ] `Frontier::root()` — bags occupied peaks from the highest slot down, seeded with [DOM_HIST_BAG, count], so the root binds the count.
  - [ ] `Frontier::covering_peak()` — derives the covering peak slot and interval start from h and count, rejecting h >= count.
  - [ ] `Frontier::verify_leaf_at()` — receipt check requiring exactly k siblings and deriving path orientation from the position bits, comparing against the stored peak.
  - [ ] `Frontier::verify_receipt()` — recomputes the id from the supplied full header (failing on non-canonical roots) before verifying its leaf at h; the reference receipt verifier.

- [ ] `specie/prover/validity/src/signing_domain.rs`
  - [ ] `Network` / `Network::from_id()` / `network_id()` — designated network ids (mainnet 1, testnet 2, regtest 3); `from_id` rejects undesignated ids.
  - [ ] `Network::fork_schedule()` / `fork_id_at()` / `fork_id_at_in()` — compile-time per-network (activation height, fork_id) table (currently one entry at height 0 each); the circuit must take the pair from this table at the authenticated height.
  - [ ] `Network::domain_limbs()` — splits (network_id, fork_id) into four 16-bit limbs [N0,N1,D0,D1] used in digests and the AIR's domain columns.
  - [ ] `PRODUCTION_PAIRS` / `production_pairs_count()` — number of (network, schedule entry) pairs, which sets a column count in the fork-domain AIR model.
  - [ ] `trace_ctx` module (`set_trace_signing_domain*`, `trace_signing_domain()`) — thread-local signing domain used only during trace generation; correctness relies on the AIR pinning the domain limbs to the schedule rather than to this value.

- [ ] `specie/prover/validity/src/exec_root.rs`
  - [ ] `exec_root_w24::exec_digest_12_txbound()` / `exec_leaf_12_txbound()` / `op_word_12_txbound()` — the Merkle-Damgard executionRoot fold over typed, tx-bound op leaves that the block proof binds to the header executionRoot.
  - [ ] `exec_root_w24::op_word_12_release()` / `exec_leaf_12_release()` — release op leaf storing the gross amount in limbs 4-5; ties the release gross to the executionRoot (release gross-amount binding).
  - [ ] `exec_root_w24::exec_root_12*` (legacy Merkle helpers) — documented as not the executionRoot; a caller using them would compute a different value.

- [ ] `specie/prover/validity/src/state_machine.rs`
  - [ ] `AGG_LAG` — aggregation lag constant; releases at height <= AGG_LAG have no covering aggregate (release eligibility tied to aggregate coverage).
  - [ ] `SIG_CLASSES` / `block_capacity_class()` — capacity classes 128/256/512 and the smallest-fitting-class selection that the fold's per-class wrapper key choice must agree with.
  - [ ] `base_fee_next()` / `BASE_FEE_GENESIS` / `BASE_FEE_MAX` — reference base-fee chaining rule and its 32-bit ceiling equal to the circuit's representation; the fold's base-fee chaining must match.

- [ ] `specie/prover/validity/src/tx_wire.rs`
  - [ ] `word_from_bytes_checked_12()` / `Cur::word()` — consensus Word parse rejecting any non-canonical limb; used for every Word in release-batch witnesses.
  - [ ] `RegParams` / `pw` / `param_words()` — the five param Words (including RELEASE_VK_COMMIT at slot 3 and the cfg Word) folded into chain_id and carried in each batch witness.
  - [ ] `WireBatchWitness` / `deserialize_batch_witnesses()` — strict parse of a block's batch witnesses: count <= MAX_RELEASE_BATCHES, zero batches iff zero releases, each b_cnt in 1..=MAX_BRIDGE_PROOFS, proof/vk length caps before reading, canonical param Words, no trailing bytes, and covered count equal to the release count.
  - [ ] `batch_release_leaf()` — payload leaf of one release, binding the record and SHA-256 of the serialized batch witness (proof, VK, params) into payloadRoot.
  - [ ] `UnplacedReleaseBatch::deserialize()` / `serialize()` / `batch_id()` — strict P2P/RPC release-batch codec (b_cnt bound, gross <= MAX_RELEASE_AMOUNT, length caps, canonical Words, no trailing bytes); batch_id is SHA-256 of the canonical encoding.
  - [ ] `MAX_RELEASE_PROOF_BYTES` / `MAX_RELEASE_VK_BYTES` / `parse_release_witnesses()` — size caps (512 KiB / 256 KiB) enforced before reading proof/VK bytes, and the older per-release witness parser bounded by MAX_BRIDGE_PROOFS.

### prover/validity — ring, registry, nullifier and indexed trees and bridge helpers

- [ ] `specie/prover/validity/src/ring_w24.rs`
  - [ ] `CoinbaseRing::new_with_depth()` / `slot_of()` — ring depth parameter and slot = height mod 2^depth; the ring slot must be derived from the authenticated height and depth must match the network/VK.
  - [ ] `q_genesis()` / `q_genesis_at()` — genesis ring root Q_genesis per depth, a base-case pin of the fold.

- [ ] `specie/prover/validity/src/registry_w24.rs`
  - [ ] `MAX_BRIDGE_PROOFS` / `MAX_RELEASE_BATCHES` — per-block limits (32 ops, 4 batches) that must equal the circuit, producer, codec and native-validation bounds.
  - [ ] `within_bridge_op_ceiling()` / `within_release_batch_ceiling()` — reference ceiling predicates.
  - [ ] `Registry::seeded()` / `Registry::root()` lines 156-172 — Seeds the all-zero sentinel entry at index 0 and computes the root over occupied leaves with the zero ladder; the source of the fold's `reg_genesis` base-case pin and the conformance genesis bridgeRoot.
  - [ ] `aux_word()` / `leaf_hash()` lines 70-91 — Rust mirror of the native registry leaf hashing (`DOM_REGISTRY` aux word, chain id, anchor state and next pointer) that must match `node/consensus/registry_tree.hpp` and the in-circuit registry transition.

- [ ] `specie/prover/validity/src/bridge_register.rs`
  - [ ] `chain_id_12()` — Merkle-Damgard fold of the registration param words (including release_vk_commit) into chain_id, so a registered chain cannot later swap its release verifier.
  - [ ] `SUPPORTED_ENVELOPE_VERSIONS` — envelope versions accepted at registration (only 1); binds the release verifier profile.

- [ ] `specie/prover/validity/src/bridge_verify.rs`
  - [ ] `BatchBurnPIs` / `BATCH_PI_*` / `BATCH_NUM_PIS` / `BATCH_WRAP_NUM_PIS` / `to_pis()` — public-input layout of a batch release proof (chain, anchor, burn contract, digest as 12-limb Words plus count = 49) and the wrapped count (57 = 49 + 8); the layout the release verifier and in-fold release verification bind.
  - [ ] `batch_seed()` / `batch_statement_digest()` — canonical release-statement digest seeded with tag, count and four domain limbs, then folding each (gross, dest, nf); the value the node recomputes from the block's release section.
  - [ ] `BatchBurnAttestAir::eval()` — reference translator AIR: boolean active flags with a contiguous active prefix, count chained to the count PI on the last row, 16-bit gross limbs via bit decomposition, domain limbs constant across active rows and absorbed into the seed, nullifier derived in-circuit from chain_id PI and burn_id, and the final accumulator equal to the digest PI.
  - [ ] `BurnAttestAir` / `BurnPIs` / `expected_nf()` — single-burn reference AIR and nullifier derivation h(chain_id, burn_id).
  - [ ] `ENVELOPE_VERSION_V1` / `conformant_cfg_word()` — config Word [envelope_version, staleness_window, 0^10] that the circuit gate pins.
  - [ ] `prove_burn()` — proves a burn with a caller-supplied `V3Config` (not necessarily the production config).

- [ ] `specie/prover/validity/src/dummy_bridge_chain.rs`
  - [ ] `DummyBridgeChain` — test-only reference source chain/translator, compiled only under `test-fixtures` (lib.rs gate); must not reach a production build.

- [ ] `specie/prover/validity/src/nullifier_w24.rs`
  - [ ] `Nullifier::seeded()` / `Nullifier::root()` — produce the sentinel genesis nullifier root that `fold_core.rs` and `canonicity.rs` use as the base-case constant `null_genesis`; a change here changes the base-case pin.
  - [ ] `leaf_hash()` / `nf_key()` / `zero_ladder()` / `root_from_path()` — native nullifier-tree hashing used by `screen.rs` and the fold's bridge witness checks, which must match the in-circuit nullifier transition.

- [ ] `specie/prover/validity/src/indexed_tree_w24.rs`
  - [ ] `BlockStateTree` (new / `root()`) — produces the empty state-tree root `fold_core.rs` uses as the genesis state root and the tree `screen.rs` and `vk.rs` operate on; its capacity check `next_index` is only a `debug_assert`.
  - [ ] `IndexedTree::root()` / `verify_membership()` — native state-tree root and membership used to build fold witnesses and pre-checks.

### prover/validity/src/air — block, signature, header PoW, work, ring, registry and bridge AIRs

- [ ] `specie/prover/validity/src/air/block_tx24.rs`
  - [ ] `PI_FEE` .. `PI_NETWORK` / `NUM_PIS` constants (lines ~2808-2837) — the block AIR public-input layout: r_old, r_new, emission limbs, coinbase commitment, input/output sums, op digest, owner digest, spent commitment, msg digest, 4 base-fee limbs, fee digest, matured ring leaf, 2 height limbs, bridgeOpDigest, second coinbase/matured flags, payload length, block load, parent (base fee, payload, load) and 2 network-id limbs; the interface the wrapper must expose and the fold must weld.
  - [ ] `public_inputs_fee_msgs_active_slots()` — native PI builder that produces the exact vector order above (height PI left zero, filled by `set_height_pi`; parent triple and network taken from thread-local trace context); the reference the fold's weld and node comparison must agree with.
  - [ ] `set_height_pi()` — writes the block height as two 16-bit limbs, with a `test-fixtures`-gated `FORGE_HEIGHT_PI` override; the production path writes the honest height.
  - [ ] `base_fee_of_pis()` / `parent_triple_after()` — extract the header base fee (low two 16-bit limbs) and the (base fee, payload, load) triple the next block must chain against.
  - [ ] `BlockAir` struct (`c, depth, segs, ops, economics, height, derive_emission`) — AIR parameters; `economics` and `derive_emission` switch off the fee/emission/base-fee/height-era constraint groups and `ops` fixes the preprocessed coinbase selectors, so the wrapper must instantiate it with the production flags and op shape.
  - [ ] `BaseAir::preprocessed_trace()` — builds the preprocessed selector columns (segment start/middle/last, coinbase rows, SGEN on row 0, SFIN on the last real row, power-of-two limb constants) from depth/segs/ops; the commitment that must be pinned by the verifier, with a `test-fixtures`-gated `FORGE_PREPROCESSED_CELL` flip.
  - [ ] `eval_layout()` lines ~3295-3330 — reads all NUM_PIS public values and the preprocessed selectors; the single place where PIs enter the constraint system.
  - [ ] `eval_layout()` lines ~3515-3534 — root chaining: CR equals r_old on the SGEN row, carries across segments, takes each segment's new root at SMLAST, and the final new root equals r_new on the SFIN row; also binds per-segment path roots to r_old.
  - [ ] `eval_layout()` lines ~3726-3760 — coinbase salt derived in-circuit from the height PI (`height_f` into SALTPERM/SALTPERM1) and coinbase output commitments bound to the CCB/CCB1 PIs, with CCB1 forced zero when HAS2 is 0.
  - [ ] `eval_layout()` lines ~3814-3895 — first-row-zero / last-row-equal boundary constraints tying the op digest, bridgeOpDigest (BDACC to PI_BRIDGE_OP_DIGEST), lock weld, fee digest, owner digest and message digest accumulators to their PIs.
  - [ ] `eval_layout()` lines ~3936-4040 — in-circuit base-fee-next derivation: the parent (base fee, payload, load) PIs are bit-decomposed and the header base fee PI limbs equal the derived, clamped next fee, with the upper two base-fee limbs forced zero.
  - [ ] `eval_layout()` lines ~4041-4072 — release eligibility: height from PI limbs compared with AGG_LAG via a 29-bit decomposition on release rows.
  - [ ] `eval_layout()` lines ~4095-4180 — signing-domain binding: digest structure word limbs 8-9 are the network PI and 10-11 the fork limbs; one-hot fork-pair selector constrained against the height PI via 29-bit slack decompositions so the selected (network, fork_id) entry is the one active at the PI height, and the network PI equals the selected entry's network.
  - [ ] `eval_layout()` lines ~4330-4400 — height PI limbs decomposed into 16-bit bit columns on transaction rows (expiry check) and the halving-era selector bound to height (era_h + rem); range checks on the height limbs occur only where those row groups are active.
  - [ ] `fork_pair_table()` / `fork_id_for_trace()` — the (network, activation height, fork_id, next) table the AIR bakes into its constraints, overridable only under `test-fixtures` (`FORGE_FORK_PAIRS`).
  - [ ] `bridge_op_digest_of_slots()` / `bridge_op_digest_of()` — native computation of the bridgeOpDigest PI over the block's bridge-op leaves.
  - [ ] `*_for_test` helpers and `FORGE_*` thread-locals (e.g. `set_forge_leaf_slots_for_test`, `forge_spurious_lock_end_for_test`, `set_forge_unchecked_placement_for_test`) — trace/PI forgery seams; most are `#[cfg(feature = "test-fixtures")]` with production stubs returning honest values, but some pub `*_for_test` helpers (e.g. `floor_check_residuals_for_test`, `refold_*_for_test`) are compiled unconditionally (they only mutate caller-supplied traces).

- [ ] `specie/prover/validity/src/air/block_tx24/compact.rs`
  - [ ] `CompactBlockAir` / `constrain_schedule()` — experimental lane-shared layout of the same BlockAir constraints (same preprocessed trace); a second statement variant whose use under a production key would need its own review.

- [ ] `specie/prover/validity/src/air/header_pow24.rs`
  - [ ] `PI_WORDS` / `PI_TARGET` / `PI_HASH` / `NUM_PIS` — header-PoW lane PI layout: 108 pow-word limbs, 256 target bits MSB-first, 16 hashPow 16-bit groups.
  - [ ] `HeaderPow24Air::eval()` pow-digest fold — recomputes the Poseidon2 left fold of the pow-word PIs in-circuit (8 width-24 permutations).
  - [ ] `HeaderPow24Air::eval()` Blake3 input canonicity weld — each Blake3 message word must equal the 31-bit decomposition of a digest limb with bit 31 zero and a high-7-bits==0x7f implies low-24-bits==0 check, preventing a limb+p alias; remaining message words zero and IV/counter/block_len/flags pinned.
  - [ ] `HeaderPow24Air::eval()` hash<=target scan — 256-step MSB-first comparison between Blake3 output bits and boolean target PIs, accepting equal or less.
  - [ ] module doc — this single-compression Blake3(pow_digest) lane is documented as non-production and differs from the consensus hashPow (Blake3 over DOM_POW_OUTER|len|header|pow_digest), which the fold's direct lane must recompute instead; any production use of this lane would bind the wrong identifier.

- [ ] `specie/prover/validity/src/air/work24.rs`
  - [ ] `PI_TARGET` / `PI_WORK` / `NUM_PIS` — work AIR PIs: 256 target bits MSB-first and work as 16 LE 16-bit groups (272).
  - [ ] `Work24Air::eval()` — proves 2^256 == work*target + work + r with 0 <= r <= target using boolean bit columns, 8-bit limb convolution with 14-bit carries and a pinned final column (no overflow past 2^256), plus an MSB-first r<=target scan; makes per-block work exact and unique.

- [ ] `specie/prover/validity/src/air/chain_id_fold24.rs`
  - [ ] `ChainIdFold24Air::eval()` — proves chain_id as the DOM_CHAIN_ID Merkle-Damgard fold of the five param-Word PIs and pins the cfg Word to [ENVELOPE_VERSION_V1, staleness, 0^10]; release_vk_commit is deliberately left free (bound later by the in-fold release check).
  - [ ] `NUM_PIS` / `param_off()` — PI layout W0..W4 (5x12) || chain_id(12) = 72.

- [ ] `specie/prover/validity/src/air/ring24.rs`
  - [ ] `Ring24Air::preprocessed_trace()` — FOLD/LAST/POW selectors set by the ring depth, so each depth has its own preprocessed commitment that must be pinned per network.
  - [ ] `Ring24Air::eval()` — two-leaf fold proving leaf_old->Q and leaf_new->Q' along the same path, with the SLOT accumulator from path bits equal to the slot PI; the fold must weld slot to height mod 2^depth.
  - [ ] `public_inputs()` — PI layout leaf_old | leaf_new | Q | Q' | slot (49).

- [ ] `specie/prover/validity/src/air/registry_transition24.rs`
  - [ ] `RegistryTransition24Air::eval()` — depth-30 two-leaf Merkle transition with `active` pinned to 1^30 0^2 by boolean, monotone and count==DEPTH constraints, exposing the path index; used by the fold for registry/nullifier root transitions.
  - [ ] `PI_INDEX` / `NUM_PIS` / `public_inputs()` — PI layout leaf_old | leaf_new | old_root | new_root | index (49).

- [ ] `specie/prover/validity/src/air/bridge_block24.rs`
  - [ ] `PI_REG_IN` .. `PI_HEIGHT` / `NUM_PIS` / `pi_batch_off()` — bridge-block PI layout: registry/nullifier/bridge-digest roots in and out (72), four batch summaries of stride 62 (active, chain_id, anchor, burn contract, VK commit, digest, count), network limbs and height limbs (324).
  - [ ] `BridgeBlock24Air::eval()` lines ~1385-1400 — boundary/chaining: first-row roots equal the *_IN PIs, last-row roots equal the *_OUT PIs, segment outputs chain into the next segment's inputs, NOP segments keep the registry root and non-release segments keep the nullifier root.
  - [ ] `BridgeBlock24Air::eval()` lines ~1405-1445 — per-batch accumulators: count chained to the batch count PI, active batch must have count>=1 (inverse column), and each batch digest seeded with [DOM_BURN_BATCH, count, network PI limbs, fork limbs] and equal to the batch digest PI.
  - [ ] `BridgeBlock24Air::eval()` lines ~1445-1470 — release rows bind their chain_id, anchor, burn contract and VK commit to the selected batch's PIs.
  - [ ] `BridgeBlock24Air::eval()` lines ~1690-1715 — P_TMP accumulators: bridge-digest output (PI_BD_OUT) is captured from the hash pipeline or carried through NOP segments.
  - [ ] `fill_fork_domain()` — fills the fork-domain fragment from the row height using the same fork table as the transaction AIR.
  - [ ] `set_forge_release_slots_for_test()` / `release_slot()` — `test-fixtures`-gated batch-slot override; production `release_slot` returns the honest witness slot.
  - [ ] `MAX_OPS` / `MAX_BATCHES` / `TOTAL_ROWS` compile-time asserts — fixes 32 ops and 4 batches in a 2048-row trace, which must equal the native and codec limits.

- [ ] `specie/prover/validity/src/air/block_wots24.rs`
  - [ ] `BlockWotsAir` / `forced_rows()` — combined block + batched-WOTS + XMSS AIR (the statement actually wrapped per capacity class), parameterised by the inner BlockAir and n_tx.
  - [ ] `BlockWotsAir::preprocessed_trace()` — concatenates the block, WOTS-batch and XMSS seam/row selectors; its commitment depends on (depth, segs, ops, n_tx) and must be pinned per class.
  - [ ] XMSS region eval (lines ~590-632) — binds the auth-path root-set digest to the block's owner_digest PI on the PA_RSDBIND row, tying signatures to the spends proved by the block AIR.

- [ ] `specie/prover/validity/src/air/fork_domain_model.rs`
  - [ ] `production_pairs()` — builds the (network_id, activation height, fork_id, next activation) table from `Network::fork_schedule` that the block and bridge-block AIRs bake in.
  - [ ] `SCHEDULE_HEIGHT_MAX` / `IDENTITY_MAGNITUDE_BOUND` — 2^29 height bound making field identities integer-exact; heights at or above 2^29 are unprovable.
  - [ ] `network_witness()` / `network_violations()` — integer model of the network/fork selection constraints mirrored by the AIR fragment.

- [ ] `specie/prover/validity/src/air/base_fee_next_model.rs`
  - [ ] `witness()` / `check()` and bit-width constants — integer model of the in-AIR base-fee-next derivation (byte-limb convolution, carry offsets, clamp), the reference for the PI_FEE binding.

- [ ] `specie/prover/validity/src/air/multi_wots_batch24.rs`
  - [ ] Batched WOTS+ endpoint AIR (`GROUP`, `CHAINS`, column constants, `IS_REAL`) — the signature component composed into `BlockWotsAir` for every capacity class in the production fold (`fold_core.rs` uses it as `mb`); its ends-set and message-set digests are the welds that tie signatures to the block's spends and tx digests.
  - [ ] `sig_message()` — native per-signature message absorb used by `fold_core.rs` to build the block AIR's message public inputs; must equal the in-AIR message-set fold.

- [ ] `specie/prover/validity/src/air/bridge_release_coin24.rs`
  - [ ] `NET_OFF` / `DEST_OFF` / `NF_OFF` / `COIN_OFF` and `public_inputs()` — public-input layout of the release-coin component that `specie-fold/src/pi_view.rs` (`ReleaseCoinPIs`) reads by offset; a layout drift silently re-labels which value is the released coin, destination or nullifier.
  - [ ] Release-coin constraints (salt `h2_12(nf, DOM_BRIDGE_SALT)`, `coin = commitment_of_12(net, dest, s)`) — the statement the fold relies on when it treats the released coin as bound to the nullifier and destination.

### prover/validity/vendor/p3-uni-stark — Plonky3 fork: STARK prover, verifier and constraint folding

- [ ] `specie/prover/validity/vendor/p3-uni-stark/Cargo.toml`
  - [ ] `[dependencies]` — The production uni-STARK crate (shared by the validity prover and the fold) depends only on the single vendored `plonky3/*` copy and has no feature flags, so no test seam is selectable through this crate; any forge seam must enter through `p3-fri`'s `test-forge` feature.

- [ ] `specie/prover/validity/vendor/p3-uni-stark/src/lib.rs`
  - [ ] `mod check_constraints` / `pub use check_constraints::*` — SPECIE LOCAL MODIFICATION #10 exports the native constraint checker in release builds (upstream gated it to debug), so release code can call `check_constraints`; it is a prover-side debug checker, not part of `verify`.

- [ ] `specie/prover/validity/vendor/p3-uni-stark/src/config.rs`
  - [ ] `StarkGenericConfig` — Trait tying together the PCS, the challenge extension field and the Fiat-Shamir challenger type; the `Challenger` bound requires observing PCS commitments and sampling extension elements, which is what fixes the transcript shape of every inner proof.
  - [ ] `StarkGenericConfig::initialise_challenger()` / `StarkConfig` impl — SPECIE LOCAL MODIFICATION #10: each proof starts from a clone of the challenger stored in the config, so any state pre-absorbed into that challenger by the caller (domain separation) becomes part of the transcript; a config built with a non-fresh challenger changes every challenge.
  - [ ] `PcsError` / `Domain` / `Val` type aliases — Fix the base field (`Val`) and the PCS domain type used by the verifier; the base field is the one public values are observed in.

- [ ] `specie/prover/validity/vendor/p3-uni-stark/src/proof.rs`
  - [ ] `Proof<SC>` — The serde-deserialized inner proof: `commitments`, `opened_values`, `opening_proof` and the prover-supplied `degree_bits`; every field is untrusted and must be shape-checked by `verify_inner`.
  - [ ] `Commitments<Com>` — Three commitments (trace, preprocessed, quotient_chunks); the preprocessed one is prover-supplied and only bound by the SPECIE pin in `verify_inner`.
  - [ ] `OpenedValues<Challenge>` — SPECIE LOCAL MODIFICATION #10: opened values at zeta and zeta*g for trace and preprocessed columns plus per-chunk quotient values; these vectors' lengths are attacker-controlled and the encoding is part of the shared production proof format.

- [ ] `specie/prover/validity/vendor/p3-uni-stark/src/verifier.rs`
  - [ ] `verify()` — Entry point: starts from `config.initialise_challenger()` and delegates to `verify_with_challenger`, so the verifier uses whatever challenger state the config carries.
  - [ ] `verify_with_preprocessed()` — Accepts a `_vk: Option<&PreprocessedVerifierData>` but ignores it and calls `verify`; the preprocessed pin therefore comes only from `air.preprocessed_trace()`, not from any supplied verifier key.
  - [ ] `verify_with_challenger()` — SPECIE LOCAL MODIFICATION #2: wraps `verify_inner::<true>` in `catch_unwind` and maps a panic to `VerifierPanicked`, so a malformed proof that panics is rejected rather than crashing (and never accepted).
  - [ ] `verify_for_fold()` — Fold-internal variant calling `verify_inner::<false>` with a caller-supplied challenger and no panic containment; used for internally generated proofs, so it must not be reachable with untrusted proof bytes.
  - [ ] `verify_inner()` lines 103-107 — SPECIE LOCAL MODIFICATION #3: rejects `degree_bits > 28` with `InvalidProofShape` before `1 << degree_bits`; there is no lower bound, so `degree_bits = 0` (height-1 trace, zero FRI rounds) is not rejected here and relies on the PCS shape check.
  - [ ] `verify_inner()` lines 109-119 — Derives `log_quotient_degree` from the AIR's symbolic constraints (with `public_values.len()`), then the trace domain, quotient domain and quotient-chunk domains from the untrusted `degree_bits`; these determine which polynomials and heights the PCS checks.
  - [ ] `verify_inner()` lines 121-133 — Shape check: trace_local/next lengths equal the AIR width, preprocessed_local/next equal the preprocessed width (1 if none), the number of quotient chunks equals `quotient_degree`, and each chunk has exactly `D` extension coordinates; it does not check `public_values.len()` against the AIR's expected count.
  - [ ] `verify_inner()` lines 135-144 — SPECIE LOCAL MODIFICATION #1: recomputes the commitment of the AIR's canonical preprocessed trace (or a zero column of height `degree`) on the trace domain and rejects with `PreprocessedMismatch` if the proof's preprocessed commitment differs, so the prover cannot choose its own fixed columns.
  - [ ] `verify_inner()` lines 146-160 — Fiat-Shamir order: observes `degree_bits`, trace commitment, preprocessed commitment and public values, then samples `alpha` (constraint-combination challenge), observes the quotient commitment, then samples `zeta`; no AIR identifier is absorbed (upstream TODO left in place).
  - [ ] `verify_inner()` lines 161-206 — Builds the three PCS opening rounds (trace and preprocessed at zeta and zeta_next, each quotient chunk at zeta on its chunk domain) and calls `pcs.verify`, with a second `catch_unwind` mapping FRI panics to `FriPanicked` when `CATCH_OPENING_PANICS`.
  - [ ] `verify_inner()` lines 208-234 — Recombines the opened quotient chunks into `quotient(zeta)` using the per-chunk vanishing-polynomial ratios `zps` and the extension basis monomials.
  - [ ] `verify_inner()` lines 236-265 — Evaluates the AIR at zeta through `VerifierConstraintFolder` with Lagrange selectors (`is_first_row`, `is_last_row`, `is_transition`) and checks `folded_constraints * inv_zeroifier == quotient`, returning `OodEvaluationMismatch` otherwise.
  - [ ] `VerificationError` — Error enum (shape, opening, OOD mismatch, FRI panic, preprocessed mismatch, verifier panic); callers must treat every variant as rejection.

- [ ] `specie/prover/validity/vendor/p3-uni-stark/src/prover.rs`
  - [ ] `setup_preprocessed()` / `PreprocessedProverData` / `PreprocessedVerifierData` — Unit-struct placeholders returning `Ok` unconditionally; no preprocessed verifier key is actually produced, so any caller-side "VK" for the inner STARK carries no data.
  - [ ] `prove_with_challenger()` lines 95-100 — SPECIE LOCAL MODIFICATION #4: asserts `trace.height() >= 2` so honest provers never emit a degenerate zero-round FRI proof; this is a prover-side refusal only and does not constrain what the verifier accepts.
  - [ ] `prove_with_challenger()` lines 105-131 — Commits main and preprocessed traces on the same trace domain and replays the verifier's transcript order (log_degree, trace commit, preprocessed commit, public values, then alpha), which defines the canonical transcript the verifier and wrap circuit must match.
  - [ ] `prove_with_challenger()` lines 133-163 — Computes quotient values, splits them into `quotient_degree` chunks of trace height (`split_evals`/`split_domains`), commits them, observes the quotient commitment and samples zeta; trace-height chunking is what makes the single-height FRI opening (GHSA-f69f) hold for honest proofs.
  - [ ] `quotient_values()` — Evaluates the AIR on the quotient coset with `ProverConstraintFolder` and divides by the zerofier; determines what the opened quotient chunks are expected to encode.

- [ ] `specie/prover/validity/vendor/p3-uni-stark/src/folder.rs`
  - [ ] `VerifierConstraintFolder` — Holds the opened main/preprocessed rows (local, next), public values, Lagrange selectors and alpha; `assert_zero` folds each constraint as `acc = acc*alpha + x`, so the number and order of constraints define the random linear combination checked against the quotient.
  - [ ] `VerifierConstraintFolder::is_transition_window()` — Only window size 2 is supported (panics otherwise); transition constraints are gated by `is_transition = zeta/shift - g^{-1}`.
  - [ ] `ProverConstraintFolder` — Prover-side packed counterpart with identical folding order; any divergence between prover and verifier folding would make honest proofs fail rather than admit forgeries.
  - [ ] `AirBuilderWithPublicValues for VerifierConstraintFolder` — Exposes the caller-supplied `public_values` slice to the AIR; out-of-range indexing panics (contained by `catch_unwind`), and surplus public values are observed but unconstrained.

- [ ] `specie/prover/validity/vendor/p3-uni-stark/src/symbolic_builder.rs`
  - [ ] `get_log_quotient_degree()` — Computes the quotient degree as `log2_ceil(max(max_constraint_degree,2) - 1)` from a symbolic evaluation of the AIR; if it under-counts constraint degree, the quotient would be too small for honest proofs (and the verifier's chunk count is derived from the same function).
  - [ ] `get_max_constraint_degree()` / `get_symbolic_constraints()` — Evaluates the AIR over symbolic variables with the given preprocessed width, AIR width and public-value count to collect every constraint and its degree multiple.
  - [ ] `SymbolicAirBuilder` — Symbolic builder whose `is_first_row`/`is_last_row` have degree 1 and `is_transition` degree 0, and whose `assert_zero` records constraints; these degree conventions feed the quotient-degree computation.

- [ ] `specie/prover/validity/vendor/p3-uni-stark/src/symbolic_expression.rs`
  - [ ] `SymbolicExpression::degree_multiple()` — Assigns degree 1 to `IsFirstRow`/`IsLastRow`, 0 to `IsTransition` and constants, and propagates max for add/sub and sum for mul; correctness of this tracking determines the quotient-chunk count.
  - [ ] `impl Mul for SymbolicExpression` — Product degree is the sum of operand degrees, the only place degree grows.

- [ ] `specie/prover/validity/vendor/p3-uni-stark/src/symbolic_variable.rs`
  - [ ] `SymbolicVariable::degree_multiple()` / `Entry` — Main, preprocessed and permutation columns have degree 1; public values and challenges have degree 0.

- [ ] `specie/prover/validity/vendor/p3-uni-stark/src/zerofier_coset.rs`
  - [ ] `ZerofierOnCoset` — Precomputes `Z_H` and its inverses on a coset; prover-side helper (verifier uses `selectors_at_point`), listed only because it determines the honest quotient encoding.

- [ ] `specie/prover/validity/vendor/p3-uni-stark/src/check_constraints.rs`
  - [ ] `check_constraints()` — Debug checker that asserts every constraint on every row (with wraparound next row) and that the preprocessed height matches; exported in release by SPECIE #10 but only called from `prove_with_challenger` under `debug_assertions`, so it is not a verifier check.

### prover/validity/vendor/plonky3 — Plonky3 fork: FRI, PCS and Merkle commitments

- [ ] `specie/prover/validity/vendor/plonky3/fri/Cargo.toml`
  - [ ] `[features] test-forge` — Feature that compiles the final-polynomial forgery seam into `fri/src/prover.rs`; any crate enabling it (specie-fold's `test-seams`) in a production build would make forged proofs producible, so its activation path must be checked.

- [ ] `specie/prover/validity/vendor/plonky3/fri/src/config.rs`
  - [ ] `FriConfig` — Holds `log_blowup`, `num_queries`, `proof_of_work_bits` and the commit-phase MMCS; these are verifier-trusted parameters supplied by the caller's config, never read from the proof.
  - [ ] `FriConfig::conjectured_soundness_bits()` — Returns `log_blowup*num_queries + pow_bits` (ethSTARK conjecture), the formula a soundness budget would use; it ignores extension degree and proximity-gap terms.
  - [ ] `FriGenericConfig` — Trait for the PCS-specific folding (`fold_row`, `fold_matrix`) and extra query bits; arity is fixed at 2.

- [ ] `specie/prover/validity/vendor/plonky3/fri/src/proof.rs`
  - [ ] `FriProof` — Untrusted FRI proof: `commit_phase_commits`, `query_proofs`, a single-element `final_poly` (constant final polynomial) and `pow_witness`; the number of commit-phase commits is prover-chosen and determines the folding depth.
  - [ ] `QueryProof` — Per-query `input_proof` (batch openings) and one `CommitPhaseProofStep` per round; counts are checked in `verifier::verify`.
  - [ ] `CommitPhaseProofStep` — Single sibling value plus Merkle path per round (arity 2).

- [ ] `specie/prover/validity/vendor/plonky3/fri/src/verifier.rs`
  - [ ] `verify()` lines 35-40 — SPECIE shape check: requires exactly `config.num_queries` query proofs and that each has one commit-phase opening per commit-phase commitment, before any `zip_eq`.
  - [ ] `verify()` lines 42-55 — Transcript: for each commit-phase commitment observes it then samples beta; then observes the final polynomial; then checks the grinding witness via `check_witness(proof_of_work_bits, ...)` (observe witness, sample bits, require zero) before query indices are drawn.
  - [ ] `verify()` lines 57-82 — Sets `log_max_height = rounds + log_blowup` (prover-controlled, cross-checked by the PCS), samples each query index with `sample_bits`, obtains reduced openings via `open_input`, requires strictly descending log-heights, and checks the folded evaluation equals `final_poly`.
  - [ ] `verify_query()` lines 106-112 — SPECIE LOCAL MODIFICATION #11 (GHSA-f69f-5fx9-w9r9): requires exactly one reduced opening, at `log_max_height`, so no lower-height polynomial is rolled into the fold without fresh randomness.
  - [ ] `verify_query()` lines 117-146 — For each round, places `folded_eval` and the sibling by index parity, verifies the pair against the round commitment with dims width 2 and height `2^log_folded_height`, and folds with beta via `g.fold_row`.
  - [ ] `verify_query()` lines 148-150 — Rejects if the terminal index is not below `blowup` or if any reduced opening is left unconsumed (release-build check, not a debug assert).
  - [ ] `FriError` — Error enum (shape, commit-phase MMCS, input, final-poly mismatch, PoW); all variants are rejections.

- [ ] `specie/prover/validity/vendor/plonky3/fri/src/two_adic_pcs.rs`
  - [ ] `TwoAdicFriPcs::fri_params()` — SPECIE LOCAL MODIFICATION #6: read-only accessor returning `(log_blowup, num_queries, pow_bits)` used to reconcile a caller's FRI config against a pinned/committed descriptor.
  - [ ] `TwoAdicFriGenericConfig::fold_row()` — Arity-2 fold: interpolates the two evaluations at the bit-reversed subgroup points and evaluates at beta; must match the prover's `fold_matrix` and the in-circuit replay.
  - [ ] `TwoAdicFriGenericConfig::fold_matrix()` — Prover-side even/odd fold of a whole layer; defines the codeword the verifier's `fold_row` checks.
  - [ ] `Pcs::natural_domain_for_degree()` — Trace domain is the subgroup of size `degree` with shift one; `log2_strict_usize` panics on non-powers of two.
  - [ ] `Pcs::commit()` — Commits the bit-reversed coset LDE (shift `generator/domain.shift`, so every committed codeword lives on the `generator` coset) of each matrix; this is what the verifier's `x = generator * g^rev(index)` assumes.
  - [ ] `Pcs::open()` lines 260-280 — SPECIE LOCAL MODIFICATION #7 (GHSA-vrmm): computes each claimed evaluation by coset interpolation and observes it into the transcript before sampling the batching challenge alpha.
  - [ ] `Pcs::open()` lines 282-349 — Reduces all opened matrices into per-log-height reduced codewords with alpha powers and runs `prover::prove`; the per-batch reduced index `index >> (log_global_max - log_batch_max)` defines the opening positions.
  - [ ] `Pcs::verify()` lines 375-384 — Shape check: rejects any empty round and requires the largest committed domain's log-size to equal the number of FRI commit-phase rounds, binding the fold count to the committed domain.
  - [ ] `Pcs::verify()` lines 385-399 — Per query: requires one batch opening per round, one opened row per matrix, and every claimed point's value vector length equal to the opened row length, before any hashing.
  - [ ] `Pcs::verify()` lines 401-413 — SPECIE LOCAL MODIFICATION #7: replays observation of every claimed evaluation (rounds, matrices, points in prover order) and only then samples alpha; points are not observed (they are transcript-derived).
  - [ ] `Pcs::verify()` lines 426-452 — For each batch computes heights `domain.size() << log_blowup`, passes per-matrix widths (from the claimed values) to `mmcs.verify_batch` at the reduced index, so authenticated rows have the expected width and height.
  - [ ] `Pcs::verify()` lines 453-485 — Computes `x` for each matrix from the reversed reduced index and accumulates `alpha^k * (p(x) - p(z))/(x - z)` per log-height, returning reduced openings in descending height order for the FRI single-height check.
  - [ ] `compute_inverse_denominators()` — Prover-side precompute of `1/(X - z)` per opening point; listed because it determines the honest reduced codeword.

- [ ] `specie/prover/validity/vendor/plonky3/fri/src/prover.rs`
  - [ ] `FORGE_FINAL_POLY_DELTA` (lines 15-24) — SPECIE LOCAL MODIFICATION #5: `#[cfg(feature = "test-forge")]` thread-local delta used to forge the final polynomial in negative tests; exists only when `test-forge` is enabled.
  - [ ] `prove()` — Runs the commit phase, grinds the PoW witness after the final polynomial is observed, then samples `num_queries` indices and answers them; defines the honest transcript order the verifier replays.
  - [ ] `commit_phase()` lines 100-123 — Commits each folded layer as width-2 rows, observes the commitment, samples beta, folds, and rolls in the next input of equal length; stops at `blowup` evaluations and asserts the remainder is constant (final polynomial degree 0).
  - [ ] `commit_phase()` lines 124-126 — Under `test-forge`, adds the thread-local delta to `final_poly` before observing it, producing a proof the honest verifier must reject; compiled out without the feature.
  - [ ] `answer_query()` — Opens the sibling pair at `index >> i >> 1` in each round; defines the commit-phase opening positions.

- [ ] `specie/prover/validity/vendor/plonky3/fri/src/fold_even_odd.rs`
  - [ ] `fold_even_odd()` — Reference even/odd fold of a coefficient-domain vector with beta; not on the verifier path but documents the fold the two-adic config implements.

- [ ] `specie/prover/validity/vendor/plonky3/commit/src/pcs.rs`
  - [ ] `Pcs` trait — Defines `commit`/`open`/`verify` and the nested `(commitment, [(domain, [(point, values)])])` verify input; the verifier trusts the domains it is handed by the STARK layer, so domain derivation in `verify_inner` is security-critical.

- [ ] `specie/prover/validity/vendor/plonky3/commit/src/mmcs.rs`
  - [ ] `Mmcs::verify_batch()` — Trait contract: verify opened rows of a batch at `index`, with smaller matrices indexed by `index >> (log_max_height - log_height)`; the `dimensions` argument is caller-supplied and must come from the verifier, not the proof.

- [ ] `specie/prover/validity/vendor/plonky3/commit/src/domain.rs`
  - [ ] `TwoAdicMultiplicativeCoset::next_point()` — Returns `x * g`, giving zeta_next for the transition opening.
  - [ ] `TwoAdicMultiplicativeCoset::create_disjoint_domain()` — Quotient domain of size `2^ceil(log min_size)` with shift multiplied by the field generator, disjoint from the trace subgroup.
  - [ ] `TwoAdicMultiplicativeCoset::split_domains()` — Splits the quotient domain into `num_chunks` trace-height cosets with shifts `shift * g^i`; defines the quotient chunk domains whose heights feed the single-height FRI opening.
  - [ ] `TwoAdicMultiplicativeCoset::zp_at_point()` — Evaluates the domain's vanishing polynomial at a point; used to recombine quotient chunks.
  - [ ] `TwoAdicMultiplicativeCoset::selectors_at_point()` — Computes first-row, last-row, transition selectors and `1/Z_H` at zeta; division by zero if zeta lands in the trace subgroup (negligible probability).

- [ ] `specie/prover/validity/vendor/plonky3/commit/src/adapters/extension_mmcs.rs`
  - [ ] `ExtensionMmcs::verify_batch()` — Flattens opened extension-field rows to base-field coordinates and multiplies each dimension width by `EF::D` before delegating to the inner Merkle MMCS, so the FRI commit-phase width check is enforced in base-field units.

- [ ] `specie/prover/validity/vendor/plonky3/merkle-tree/src/mmcs.rs`
  - [ ] `MerkleTreeMmcs::verify_batch()` lines 120-130 — Checks one opened row per dimension and (SPECIE LOCAL MODIFICATION #7, GHSA-3g92) that each opened row's length equals the expected width before hashing, preventing variable-length sponge input aliasing.
  - [ ] `MerkleTreeMmcs::verify_batch()` lines 132-140 — Requires the path length to equal `log2_ceil(max_height)`; the index's bits above that height are not checked here (the FRI terminal-index check covers the commit phase).
  - [ ] `MerkleTreeMmcs::verify_batch()` lines 142-194 — Hashes the tallest matrices' rows into the leaf, walks the path compressing with siblings by index parity, injects hashed rows of shorter matrices at their padded height, and compares to the commitment.
  - [ ] `MerkleTreeMmcs::open_batch()` — Prover-side opening at reduced indices with sibling digests per layer; defines the path layout the verifier expects.
  - [ ] `MerkleTreeError` — Error variants for batch size, width, height and root mismatch.

- [ ] `specie/prover/validity/vendor/plonky3/merkle-tree/src/merkle_tree.rs`
  - [ ] `MerkleTree::from_digest_layers()` — SPECIE LOCAL MODIFICATION #9: builds a tree from GPU-computed digest layers with no recomputation or consistency check; a wrong GPU layer yields an honest-looking commitment to different data (prover-side, `gpu` feature path).
  - [ ] `MerkleTree::new()` — Builds the tree and asserts that matrices whose heights round to the same power of two have equal heights; defines the leaf/injection layout the MMCS verifier replays.
  - [ ] `first_digest_layer()` / `compress_and_inject()` — Hash concatenated rows of the tallest matrices into leaves, then compress pairs and inject shorter matrices' row digests at their level.

### prover/validity/vendor/plonky3 — Plonky3 fork: challengers and symmetric hashing

- [ ] `specie/prover/validity/vendor/plonky3/challenger/src/lib.rs`
  - [ ] `FieldChallenger::observe_ext_element()` / `sample_ext_element()` — Observes an extension element as its `D` base coordinates and samples one as `D` consecutive base samples; extension degree (8 in production) sets challenge entropy.
  - [ ] `CanObserve::observe_slice()` — Observes values element-by-element; no length prefix is absorbed, so variable-length observed lists (e.g. public values) are separated only by their verifier-fixed position in the transcript.

- [ ] `specie/prover/validity/vendor/plonky3/challenger/src/duplex_challenger.rs`
  - [ ] `DuplexChallenger::duplexing()` — Overwrite-mode duplex: writes up to RATE (8) buffered inputs into the state, permutes the width-16 state and refills the output buffer with the whole state (including capacity elements).
  - [ ] `CanObserve<F>::observe()` — Clears buffered output and buffers the input, duplexing once RATE inputs accumulate; guarantees any sample after an observe reflects it.
  - [ ] `CanObserve<Hash<F,F,N>>::observe()` — Observes all N digest elements of a commitment.
  - [ ] `CanSample<EF>::sample()` — Duplexes if inputs are pending or output is exhausted, then pops outputs (from the end of the buffer) for each base coordinate of the sampled element.
  - [ ] `CanSampleBits::sample_bits()` — Samples one base element and masks the low `bits`; the bounds `bits < 64` and `2^bits < p` are only `debug_assert`s, so in release a caller asking for ≥31 bits over KoalaBear gets non-uniform/biased indices.

- [ ] `specie/prover/validity/vendor/plonky3/challenger/src/grinding_challenger.rs`
  - [ ] `GrindingChallenger::check_witness()` — Observes the PoW witness and requires `sample_bits(bits) == 0`; this is the verifier's grinding check.
  - [ ] `impl GrindingChallenger for DuplexChallenger::grind()` — Prover search over all base-field witnesses; the witness is a field element (canonical by type).

- [ ] `specie/prover/validity/vendor/plonky3/challenger/src/multi_field_challenger.rs`
  - [ ] `MultiField32Challenger` — Challenger affected by advisory GHSA-vj64-rjf3-w3v7; per `PATCHES.md` it is not instantiated by the validity or fold configurations (which use `DuplexChallenger`), so its relevance is only to confirm non-use.

- [ ] `specie/prover/validity/vendor/plonky3/symmetric/src/sponge.rs`
  - [ ] `PaddingFreeSponge::hash_iter()` — Overwrite-mode sponge with no padding or length encoding: a partial final chunk overwrites only its prefix and the empty input returns the all-zero state without permuting, so inputs of different lengths can collide unless every caller fixes the input length (the GHSA-3g92 precondition enforced by the MMCS width checks).
  - [ ] `MultiField32PaddingFreeSponge` — Multi-field packing sponge; not used by the production configurations (which use `PaddingFreeSponge<Perm,16,8,8>`).

- [ ] `specie/prover/validity/vendor/plonky3/symmetric/src/compression.rs`
  - [ ] `TruncatedPermutation::compress()` — 2-to-1 Merkle compression: places two 8-element digests into a zero-initialised width-16 state, permutes and truncates to 8; no domain separation from leaf hashing (relies on padding-free sponge leaves being distinct inputs).

- [ ] `specie/prover/validity/vendor/plonky3/symmetric/src/hash.rs`
  - [ ] `Hash<F, W, DIGEST_ELEMS>` — Digest/commitment wrapper deserialized via serde as a fixed-size array; element canonicity is delegated to the field's `Deserialize`.

- [ ] `specie/prover/validity/vendor/plonky3/symmetric/src/permutation.rs`
  - [ ] `Permutation` / `CryptographicPermutation` — Traits the challenger, sponge and compression are generic over; the instantiated permutation (KoalaBear Poseidon2 width 16) must equal the in-circuit gate.

### prover/validity/vendor/plonky3 — Plonky3 fork: KoalaBear field, extensions and Poseidon2

- [ ] `specie/prover/validity/vendor/plonky3/koala-bear/src/koala_bear.rs`
  - [ ] `KoalaBearParameters` (`MontyParameters`) — Prime `2^31 - 2^24 + 1` and Montgomery constants for the base field of the inner STARK.
  - [ ] `TwoAdicData for KoalaBearParameters` — Two-adicity 24 and the generator table; bounds the largest trace/LDE domain (log height ≤ 24) and defines the FRI evaluation points.
  - [ ] `BinomialExtensionData<8> for KoalaBearParameters` — SPECIE LOCAL MODIFICATION #8: degree-8 challenge field `x^8 - 3` with `DTH_ROOT`, `EXT_GENERATOR` and extension two-adic generators; correctness (irreducibility) of this polynomial is unchecked by code and determines alpha/zeta/beta entropy.
  - [ ] `BinomialExtensionData<4> for KoalaBearParameters` — Upstream degree-4 extension parameters, retained alongside degree 8.

- [ ] `specie/prover/validity/vendor/plonky3/koala-bear/src/poseidon2.rs`
  - [ ] `KoalaBearDiffusionMatrixParameters` (width 16 and 24) — Internal diffusion diagonal shifts for KoalaBear Poseidon2; the width-16 instance is the challenger/Merkle permutation that the in-circuit KoalaBear Poseidon2 gate must reproduce.

- [ ] `specie/prover/validity/vendor/plonky3/koala-bear/src/lib.rs`
  - [ ] module exports — Selects the scalar vs. AVX2/AVX-512/NEON packed implementations by target feature; packed Poseidon2/field arithmetic must equal scalar for proofs to match (checked by `poseidon2_packed` per PATCHES.md).

- [ ] `specie/prover/validity/vendor/plonky3/monty-31/src/monty_31.rs`
  - [ ] `impl Deserialize for MontyField31` — Reads a `u32` and calls `from_canonical_u32`, whose range check is only a `debug_assert`; in release, values ≥ p are silently reduced mod p, so every serde-decoded field element (commitments, opened values, final poly, PoW witness) has non-canonical aliases unless the outer decoder enforces canonicity.
  - [ ] `impl Serialize for MontyField31` — Serializes the canonical `u32`; canonical re-encoding comparison is the only way to detect aliased inputs.
  - [ ] `AbstractField::from_canonical_u32/u64/usize()` — `debug_assert!(n < P)` then wrap; in release these are wrapping conversions (e.g. `from_canonical_usize(degree_bits)` in the transcript).
  - [ ] `MontyField31::new()` — Converts any `u32` to Montgomery form via `(x << 32) mod p`, i.e. reduces mod p.

- [ ] `specie/prover/validity/vendor/plonky3/monty-31/src/extension.rs`
  - [ ] `BinomiallyExtendable for MontyField31` — Wires `W`, `DTH_ROOT`, `EXT_GENERATOR` from the field's `BinomialExtensionData` with no validity checks ("left to the implementor").
  - [ ] `HasTwoAdicBionmialExtension::ext_two_adic_generator()` — Returns base-field generators up to the base two-adicity and the table entries above it, asserting `bits <= EXT_TWO_ADICITY`.

- [ ] `specie/prover/validity/vendor/plonky3/monty-31/src/poseidon2.rs`
  - [ ] `DiffusionMatrixMontyField31::permute_mut()` / `permute_state()` — Scalar internal-layer linear map for Poseidon2 over MontyField31; part of the native permutation the in-circuit gate must match.

- [ ] `specie/prover/validity/vendor/plonky3/monty-31/src/data_traits.rs`
  - [ ] `FieldParameters` / `BinomialExtensionData` / `TwoAdicData` traits — Parameter traits through which KoalaBear's prime, generator, extension and two-adic constants are supplied.

- [ ] `specie/prover/validity/vendor/plonky3/field/src/extension/binomial_extension.rs`
  - [ ] `BinomialExtensionField` (serde derive) — Extension element serialized as its `D` base coordinates; inherits the base field's non-canonical decoding.
  - [ ] `impl Mul for BinomialExtensionField` — Generic schoolbook multiplication reducing with `x^D = W` for D=8; native reference for the in-circuit extension arithmetic gates.
  - [ ] `Field::try_inverse()` — For D=8 uses `frobenius_inv()`; used by the verifier for quotient/selector divisions.

- [ ] `specie/prover/validity/vendor/plonky3/field/src/extension/mod.rs`
  - [ ] `BinomiallyExtendable` / `HasFrobenius` / `HasTwoAdicBionmialExtension` — Trait definitions for `w`, `dth_root`, Frobenius and extension two-adic generators used by the degree-8 challenge field.

- [ ] `specie/prover/validity/vendor/plonky3/field/src/field.rs`
  - [ ] `AbstractField::from_canonical_*` contracts — Declares the "canonical" constructors whose range checks are implementation-defined (debug-only in MontyField31).
  - [ ] `TwoAdicField::two_adic_generator()` — Generator lookup used to derive FRI/query evaluation points.

- [ ] `specie/prover/validity/vendor/plonky3/poseidon2/src/lib.rs`
  - [ ] `Poseidon2::new_from_rng_128()` — Derives round constants from an RNG with round numbers from `poseidon2_round_numbers_128`; the production constants are frozen elsewhere and must equal what this produces for seed 1.
  - [ ] `Poseidon2::permute_mut()` — External/internal round structure of the native permutation that the challenger, sponge and in-circuit gates must match.

- [ ] `specie/prover/validity/vendor/plonky3/poseidon2/src/round_numbers.rs`
  - [ ] `poseidon2_round_numbers_128()` — Table of (full, partial) rounds per (width, S-box degree) for 31-bit fields, e.g. (16,3)→(8,20); panics for unchecked pairs.

### prover/validity/vendor/plonky3 — Plonky3 fork: AIR interface, BLAKE3 AIR and utilities

- [ ] `specie/prover/validity/vendor/plonky3/air/src/air.rs`
  - [ ] `BaseAir::width()` / `BaseAir::preprocessed_trace()` — The AIR's declared main width and canonical preprocessed matrix; the verifier's shape check and preprocessed pin take both directly from these.
  - [ ] `AirBuilder` (`when_first_row`, `when_last_row`, `when_transition`, `assert_bool`, `assert_eq`) — Boundary/transition gating helpers through which block-AIR public-input and chaining constraints are expressed.

- [ ] `specie/prover/validity/vendor/plonky3/blake3-air/src/air.rs`
  - [ ] `Blake3Air::eval_cols()` lines 244-298 — Specie backport: booleanity of all input, chaining-value, counter, block-length and flag bits; binds `initial_row0` to packed chaining values and `initial_row2` to the IV constants; composed into `header_pow24` for the in-circuit PoW digest.
  - [ ] `Blake3Air::eval_cols()` lines 300-450 — Verifies the seven rounds with message permutation between rounds and the final output XORs against chaining values and the last round state.
  - [ ] `Blake3Air::verify_round()` — Applies four column and four diagonal quarter rounds per round.
  - [ ] `Blake3Air::quarter_round_function()` — Constrains each G-function step with `add3`/`add2` modular additions and `xor_32_shift` rotations, which also range-check the limbs.
  - [ ] `impl Air for Blake3Air::eval()` — Standalone form evaluating `eval_cols` on the whole row (single-row, no transition constraints).

- [ ] `specie/prover/validity/vendor/plonky3/blake3-air/src/utils.rs`
  - [ ] `add3()` — Specie variant constraining `a = b + c + d mod 2^32` via a cubic on the full 32-bit accumulator and on the low 16-bit limb; soundness relies on limbs being range-checked elsewhere (via `xor_32_shift`) and the field-size bound.
  - [ ] `add2()` — Quadratic analogue for `a = b + c mod 2^32`.
  - [ ] `xor_32_shift()` — Asserts `c` bits boolean and binds both 16-bit limbs of `a` to the packed XOR of `b` and rotated `c`.
  - [ ] `xor_var()` / `pack_bits_le()` — Boolean XOR expression and little-endian bit packing used throughout.

- [ ] `specie/prover/validity/vendor/plonky3/blake3-air/src/columns.rs`
  - [ ] `Blake3Cols` — Column layout (inputs, chaining values, counter/len/flags bits, initial rows, 7 full rounds, final helpers, outputs) borrowed at an offset by composing AIRs; layout mismatch between generator and AIR would mis-bind the PoW digest.

- [ ] `specie/prover/validity/vendor/plonky3/blake3-air/src/generation.rs`
  - [ ] `generate_trace_rows_with_params()` — Witness generator for chosen chaining value, counter, block length and flags; defines the honest trace the AIR must accept.

- [ ] `specie/prover/validity/vendor/plonky3/blake3-air/src/constants.rs`
  - [ ] `IV` / `permute()` — BLAKE3 IV constants bound into `initial_row2` and the message-word permutation schedule used between rounds.

- [ ] `specie/prover/validity/vendor/plonky3/util/src/lib.rs`
  - [ ] `log2_strict_usize()` — Panics (via `assert_eq`, also in release) on non-powers of two; reached from verifier domain derivation.
  - [ ] `log2_ceil_usize()` — Used for Merkle path length and quotient-domain sizing.
  - [ ] `reverse_bits_len()` — Bit-reversal used to map query indices to evaluation points in FRI and the PCS.

### prover/fold/vendor/plonky2_goldibear — plonky2 fork: crate manifests and features

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/Cargo.toml`
  - [ ] `[features] koalabear-ext8` — Feature that compiles the degree-8 KoalaBear `GenericConfig` instance; specie-fold enables it together with `std`, so it selects which extension field the fold/wrap challenges and openings live in.
  - [ ] `[features] default = ["gate_testing", "parallel"]` / `disable-randomness` — Default features compiled into production; `disable-randomness` (forwarded to `plonky2_field`) would make prover randomness deterministic and must not be enabled in a production build.
  - [ ] `[dependencies] p3-*` path dependencies — p3-field/p3-poseidon2/p3-koala-bear/p3-monty-31/p3-symmetric come from the workspace (vendored Telos Plonky3 @ cf7bd91), so the KoalaBear field arithmetic and canonical-decode behaviour used by the recursive verifier are the vendored Plonky3 ones.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/field/Cargo.toml`
  - [ ] `[features] disable-randomness` — Optional feature that swaps the OS RNG for a deterministic counter in `Sample::rand`. It must never be enabled in a production prover or verifier build.

### prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk — plonky2 fork: PLONK verifier, circuit data and builder

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/verifier.rs`
  - [ ] `verify()` — Native PLONK verifier entry: runs `validate_proof_with_pis_shape`, hashes the public inputs with `InnerHasher`, derives all challenges seeded by `verifier_data.circuit_digest`, then calls `verify_with_challenges`. Note it never recomputes `circuit_digest` from `constants_sigmas_cap`, so binding of the digest to the cap depends on the caller pinning both.
  - [ ] `verify_with_challenges()` — Evaluates the vanishing polynomial at zeta, checks `vanishing_i(zeta) == Z_H(zeta) * reduce_with_powers(quotient_chunk_i, zeta^n)` for each of the `num_challenges` chunks, then calls `verify_fri_proof` with caps `[constants_sigmas_cap (from verifier data), wires_cap, plonk_zs_partial_products_cap, quotient_polys_cap]`.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/validate_shape.rs`
  - [ ] `validate_proof_with_pis_shape()` — Calls `validate_proof_shape` and checks `public_inputs.len() == common_data.num_public_inputs`.
  - [ ] `validate_proof_shape()` — Checks the three cap heights equal the configured `cap_height` and that every opening-set vector (constants, sigmas, wires, zs, zs_next, partial products, quotient polys, lookup zs) has the length implied by `CommonCircuitData`; the FRI opening proof shape is deferred to `validate_fri_proof_shape`.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/get_challenges.rs`
  - [ ] `get_challenges()` (native) — Fiat-Shamir order: observe circuit_digest, public_inputs_hash, wires_cap → draw `num_challenges` betas and gammas (and lookup deltas reusing betas/gammas) → observe zs/partial-products cap → draw `num_challenges` alphas → observe quotient cap → draw extension zeta → observe all openings → FRI challenges; betas/gammas/alphas are base-field elements.
  - [ ] `ProofWithPublicInputs::get_challenges()` / `fri_query_indices()` — Destructures the proof and forwards caps, openings, commit-phase caps, final poly and PoW witness to `get_challenges`, with the caller-supplied circuit digest.
  - [ ] `CompressedProofWithPublicInputs::get_challenges()` / `get_inferred_elements()` — Same transcript for compressed proofs plus re-simulation of FRI folding to reconstruct elided coset values before decompression.
  - [ ] `CircuitBuilder::get_challenges()` (in-circuit) — `RecursiveChallenger` replay of the same transcript order with the inner circuit digest target and public-inputs hash target; must stay in lock-step with the native order and challenge counts (`inner_common_data.config.num_challenges`).
  - [ ] `ProofWithPublicInputsTarget::get_challenges()` — Forwards a proof target's caps/openings/FRI data to the in-circuit challenge derivation.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/vanishing_poly.rs`
  - [ ] `eval_vanishing_poly()` — Native evaluation at zeta of, per challenge i, `L_0(x)(Z(x)-1)`, the partial-product chain checks over `num_routed_wires` numerators `w + beta*k_j*x + gamma` / denominators `w + beta*sigma_j + gamma`, optional lookup terms, and gate constraints, combined with each alpha via `reduce_with_powers_multi`.
  - [ ] `eval_vanishing_poly_circuit()` — In-circuit version of the same vanishing polynomial (s_ids = k_j*x, `check_partial_products_circuit`, `ReducingFactorTarget` alpha reduction); must match the native term order exactly.
  - [ ] `evaluate_gate_constraints()` — Sums each gate's `eval_filtered` output (selector-filtered by `selectors_info`) into `num_gate_constraints` slots; the gate set and selector layout come from `CommonCircuitData`, not from the proof.
  - [ ] `evaluate_gate_constraints_circuit()` — In-circuit gate-constraint evaluation via `eval_filtered_circuit` for each gate in the inner common data.
  - [ ] `eval_vanishing_poly_base_batch()` — Prover-side batched evaluation over the LDE coset used to compute the quotient; must agree with the verifier's term order.
  - [ ] `check_lookup_constraints()` / `check_lookup_constraints_circuit()` / `get_lut_poly()` / `get_lut_poly_circuit()` — Lookup (LogUp-style RE/SLDC) constraint terms with `NUM_COINS_LOOKUP` deltas per challenge; only active when `num_lookup_polys != 0` (fork claims no baked circuit registers lookup tables, GHSA-hj49-h7fq-px5h).

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/proof.rs`
  - [ ] `ProofWithPublicInputs::get_public_inputs_hash()` — Hashes public inputs with `InnerHasher::hash_no_pad` (unpadded sponge over a fixed-length vector determined by `num_public_inputs`).
  - [ ] `ProofWithPublicInputs::from_bytes()` / `to_bytes()` — Proof (de)serialization via `Buffer::read_proof_with_public_inputs(common_data)`; field elements are read through `RichField::read_from_buffer`, so canonicity of decoded elements depends on that impl (see hash_types.rs) and trailing-byte handling on the buffer reader.
  - [ ] `CompressedProofWithPublicInputs::verify()` — Compressed-proof verify path: checks PI count, derives challenges, infers FRI elements and decompresses before `verify_with_challenges`; it skips `validate_proof_shape` on the decompressed proof.
  - [ ] `CompressedProofWithPublicInputs::from_bytes()` / `decompress()` — Deserialization and decompression of the compressed proof format.
  - [ ] `OpeningSet::to_fri_openings()` — Orders the zeta batch as constants, sigmas, wires, zs, partial products, quotient (+ lookup zs) and the g*zeta batch as zs_next (+ lookup zs_next); this order must match `fri_all_polys`/`fri_next_batch_polys` in circuit_data.rs.
  - [ ] `OpeningSetTarget::to_fri_openings()` — In-circuit counterpart of the opening-batch ordering.
  - [ ] `ProofChallenges` / `ProofChallengesTarget` — Challenge containers (betas, gammas, alphas, deltas, zeta, FRI challenges).

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/circuit_data.rs`
  - [ ] `CircuitConfig::SPECIE_*` constants lines 122-133 (SPECIE LOCAL MODIFICATION #11) — Shipped recursion profile: 174 wires, 64 routed, 23 challenges, 2 constants, security_bits 100, max quotient degree 8, rate_bits 4, cap_height 4, PoW 22 bits, 59 query rounds, `ConstantArityBits(2, 5)`; these determine permutation/gate-combination challenge entropy and FRI soundness of wrap/fold/release layers.
  - [ ] `CircuitConfig::standard_recursion_config_kb()` — Builds the production KoalaBear `CircuitConfig` from the SPECIE_* constants with `zero_knowledge: false`.
  - [ ] `CircuitConfig::specie_profile_reference()` — A second "Specie" config built on `standard_recursion_config()` (rate_bits 3, 28 queries, PoW 16, arity (3,5)) with only wires/routed/challenges overridden; if used anywhere in production it yields a weaker FRI profile than `standard_recursion_config_kb`.
  - [ ] `CircuitConfig::standard_recursion_config()` — Upstream base profile (rate 3, cap 4, PoW 16, 28 queries, arity (3,5), num_challenges 0) inherited by the GL/BB/reference configs.
  - [ ] `VerifierOnlyCircuitData` — The verifying key: `constants_sigmas_cap` plus `circuit_digest`; both are independent fields, and `from_bytes` / `to_bytes` (de)serialize them without recomputing the digest.
  - [ ] `CommonCircuitData` — Verifier-side circuit shape (config, fri_params, gates, selectors_info, quotient_degree_factor, num_gate_constraints, num_public_inputs, k_is, num_partial_products, lookup counts, luts); not committed to by `circuit_digest`, so verifiers must use pinned/frozen common data.
  - [ ] `CommonCircuitData::from_bytes()` / `to_bytes()` — Common-data (de)serialization through a `GateSerializer`; a verifier that loads common data from untrusted bytes would let the prover choose gates/params.
  - [ ] `CommonCircuitData::get_fri_instance()` / `get_fri_instance_target()` — Builds the FRI instance: all polys opened at zeta and the Z (and lookup) polys at `g*zeta`, where g is the trace-domain generator.
  - [ ] `CommonCircuitData::fri_oracles()` / `fri_all_polys()` / `fri_next_batch_polys()` / `num_quotient_polys()` / range helpers — Oracle layout (constants+sigmas, wires, zs+partial products+lookups, quotient) and per-oracle polynomial counts used by shape validation and FRI combination.
  - [ ] `CircuitData::verify()` / `VerifierCircuitData::verify()` / `verify_compressed()` — Public verify entry points delegating to `plonk::verifier::verify` or the compressed path.
  - [ ] `MockCircuitData` — Mock circuit data produced by `mock_build` (no sigma commitment, no verifier data); must not be reachable in production verification.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/circuit_builder.rs`
  - [ ] `NUM_COINS_LOOKUP` — Number of lookup challenge coins per challenge repetition (4).
  - [ ] `CircuitBuilder::new()` / `check_fri_security_bits()` — Asserts at construction that `num_query_rounds*rate_bits + proof_of_work_bits` (capped at extension-field bits) meets `security_bits` (ethSTARK conjectured formula).
  - [ ] `register_public_input()` / `add_virtual_public_input()` — Registers targets that are hashed into the public-inputs hash; anything not registered is invisible to the verifier.
  - [ ] `public_input_targets()` / `num_copy_constraints()` / `copy_constraint_pairs()` lines ~301-313 (SPECIE LOCAL MODIFICATION #6) — Read-only accessors used by Specie's weld-completeness checks.
  - [ ] `add_verifier_data_public_inputs()` — Registers circuit_digest and the constants_sigmas_cap as the final public inputs for cyclic recursion; any PI registered afterwards breaks `VerifierCircuitTarget::from_slice` layout.
  - [ ] `add_virtual_bool_target_unsafe()` / `add_virtual_bool_target_safe()` — Unsafe variant creates a BoolTarget without a booleanity constraint; safe variant adds `assert_bool`.
  - [ ] `connect()` / `connect_extension()` / `assert_zero()` / `assert_one()` — Copy constraints via the permutation argument, only between routable wires.
  - [ ] `constant()` / `constant_hash()` / `constant_merkle_cap()` / `constant_verifier_data()` — Turns pinned values (e.g., verifier data) into constant-gate-backed targets, the mechanism for fixing inner VKs in-circuit.
  - [ ] `set_domain_separator()` — Optional domain separator hashed into the circuit digest.
  - [ ] `blind_and_pad()` lines ~937-956 (SPECIE LOCAL MODIFICATION #8) — Pads to a power of two with NoopGates; contains the `SPECIE_FOLD_DEBUG_ROWS` env-gated diagnostic print.
  - [ ] `randomize_unused_pi_wires()` — Adds random-value generators for unused PublicInputGate wires to dodge permutation-argument division by zero.
  - [ ] `try_build_with_options()` lines ~1160-1185 — Hashes all public inputs in-circuit and connects the hash to the `PublicInputGate` wires, which is what binds the claimed PI hash to the witness.
  - [ ] `try_build_with_options()` lines ~1223-1234 — Build-time assertions: total FRI arity ≤ degree_bits+rate_bits−cap_height, `ext_bits − degree_bits ≥ security_bits` (zeta soundness), and `(F::bits − degree_bits) * num_challenges ≥ security_bits` (permutation/gate-combination challenge soundness).
  - [ ] `try_build_with_options()` lines ~1343-1354 — Circuit digest = hash(constants_sigmas_cap ‖ domain_separator_digest ‖ degree_bits); explicitly does not include gate constraints or other common data (upstream TODO).
  - [ ] `try_build_with_options()` lines ~1372-1379 — `goal_common_data` mismatch (cyclic recursion) only warns and returns `success=false`, which `build_with_options` turns into a panic.
  - [ ] `mock_build()` — Builds without committing sigmas and returns `MockCircuitData`; test/dev path.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/config.rs`
  - [ ] `Hasher` trait (`hash_no_pad`, `hash_pad`, `hash_or_noop`, `two_to_one`) — Native hashing interface; `hash_or_noop` returns inputs of ≤ NUM_HASH_OUT_ELTS elements unhashed (used for Merkle leaves).
  - [ ] `AlgebraicHasher` (`permute_swapped`, `hash_or_noop_circuit`, `hash_n_to_m_no_pad_circuit`) — In-circuit sponge in overwrite mode; `hash_or_noop_circuit` zero-pads short inputs to match the native noop.
  - [ ] `Poseidon2KoalaBearConfig` (D=4 impl and `#[cfg(feature = "koalabear-ext8")]` D=8 impl) — The production GenericConfig: KoalaBear base field, `BinomialExtensionField<KoalaBear, 8>` challenges under ext8, `Poseidon2KoalaBearHash` for both Hasher and InnerHasher.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/permutation_argument.rs`
  - [ ] `Forest` (`add`, `find`, `merge`, `compress_paths`, `wire_partition`) — Union-find over targets that turns copy constraints into wire partitions.
  - [ ] `WirePartition::get_sigma_polys()` / `get_sigma_map()` — Builds the sigma permutation polynomials `k_{col} * g^{row}` from partition cycles; correctness here defines which copy constraints the committed sigmas enforce.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/plonk_common.rs`
  - [ ] `eval_l_0()` — Native `L_0(x) = (x^n−1)/(n(x−1))` with the x=1 special case.
  - [ ] `eval_l_0_circuit()` — In-circuit L_0; documented as unsound if x can be 1 (zeta is an extension-field challenge).
  - [ ] `reduce_with_powers_multi()` / `reduce_with_powers()` / `reduce_with_powers_circuit()` / `reduce_with_powers_ext_circuit()` — Alpha-power combination of constraint terms and quotient chunk recombination.
  - [ ] `PlonkOracle` / `salt_size()` — Oracle indices and blinding flags that determine leaf widths checked in FRI shape validation.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/vars.rs`
  - [ ] `EvaluationVars` / `EvaluationTargets` — Opened constants/wires and the public-inputs hash handed to gate constraint evaluation (the PublicInputGate reads the hash from here).
  - [ ] `EvaluationVars::get_local_subext_algebra()` / `EvaluationTargets::get_local_subext_algebra()` (SPECIE LOCAL MODIFICATION #10, lines ~64 and ~269) — Read subextension-algebra elements from local wires for the subext arithmetic gates.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/copy_constraint.rs`
  - [ ] `CopyConstraint` — Pair of targets plus context name recorded by `connect`; input to the permutation argument and to Specie's copy-constraint introspection.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/prover.rs`
  - [ ] `prove_with_partition_witness()` lines ~184-187 (SPECIE LOCAL MODIFICATION #1) — `MAX_PERM_ARG_RETRIES` raised 3→10; prover-only retry bound for permutation-argument division by zero.
  - [ ] `internal_prove_with_partition_witness()` — Prover transcript (digest, PI hash, wires cap, betas/gammas, zs cap, alphas, quotient cap, zeta, openings) that must mirror `get_challenges`.
  - [ ] `wires_permutation_partial_products_and_zs()` / `all_wires_permutation_partial_products()` — Prover computation of Z and partial products per challenge.

### prover/fold/vendor/plonky2_goldibear/plonky2/src/fri — plonky2 fork: FRI verifier and recursive FRI

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/fri/mod.rs`
  - [ ] `FriConfig` — rate_bits, cap_height, proof_of_work_bits, reduction_strategy, num_query_rounds; part of the verifier's pinned parameters.
  - [ ] `FriConfig::fri_params()` / `FriParams` (`lde_bits`, `final_poly_bits`, `final_poly_len`, `total_arities`) — Instance-sized FRI parameters; reduction arities are derived from degree_bits, not from the proof.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/fri/verifier.rs`
  - [ ] `verify_fri_proof()` — Native FRI verifier: shape validation, PoW check, `num_query_rounds == query_round_proofs.len()`, then per-query verification zipping challenge indices with query rounds.
  - [ ] `fri_verify_proof_of_work()` — Requires `fri_pow_response.as_canonical_u64().leading_zeros() ≥ pow_bits + (64 − field_bits)`.
  - [ ] `fri_verify_initial_proof()` — Authenticates each oracle's leaf against its initial cap at `x_index` (zip over evals_proofs and caps).
  - [ ] `fri_combine_initial()` — Combines opened leaves with alpha powers into `Σ alpha-shifted (reduced_evals − reduced_opening)/(x − point)` per batch.
  - [ ] `fri_verifier_query_round()` — Per query: checks consistency of `evals[x_index_within_coset]` with the previous eval, interpolates with beta_i, authenticates the coset leaf against `commit_phase_merkle_caps[i]`, and finally checks `final_poly(x) == old_eval`.
  - [ ] `compute_evaluation()` — Coset interpolation (barycentric) of the folded value at beta.
  - [ ] `PrecomputedReducedOpenings::from_os_and_alpha()` — Alpha-reduces claimed openings per batch.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/fri/validate_shape.rs`
  - [ ] `validate_fri_proof_shape()` — Checks commit-phase cap heights, per-query initial leaf widths (num_polys + salt) and Merkle path lengths, step count and per-step evals length (= arity) and path lengths, and final_poly length; it does not itself check `commit_phase_merkle_caps.len() == reduction_arity_bits.len()` (excess caps are absorbed into the transcript, too few would panic on indexing).

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/fri/challenges.rs`
  - [ ] `Challenger::observe_openings()` — Absorbs all claimed opening values (both batches) before FRI alpha.
  - [ ] `Challenger::fri_challenges()` — Native FRI transcript: alpha → for each commit-phase cap observe then draw beta → observe final poly coeffs → observe PoW witness then draw PoW response → draw `num_query_rounds` indices as `canonical_u64 % lde_size`.
  - [ ] `RecursiveChallenger::observe_openings()` / `fri_challenges()` — In-circuit FRI transcript in the same order; query indices are raw field targets later bit-decomposed by `low_bits`.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/fri/recursive_verifier.rs`
  - [ ] `check_recursion_config()` — Build-time assertion that wires/routed wires suffice for RandomAccessGate and CosetInterpolationGate at the max arity.
  - [ ] `fri_verify_proof_of_work()` (in-circuit) — `assert_leading_zeros` on the PoW response target with the same bit threshold as native.
  - [ ] `verify_fri_proof()` (in-circuit) — PoW check, precomputed reduced openings, and one `fri_verifier_query_round` per query proof; query count/final-poly length are only `debug_assert`ed against params (shape fixed by virtual-target allocation).
  - [ ] `fri_verify_initial_proof()` / `fri_combine_initial()` (in-circuit) — Authenticates initial oracle leaves with a shared cap index and combines them with alpha.
  - [ ] `fri_verifier_query_round()` (in-circuit) — Decomposes x_index with `low_bits(..., are_noncanonical_indices_ok, F::bits())`, derives the cap index from the top bits, checks `random_access_extension(evals) == old_eval`, interpolates, verifies the commit-phase Merkle path, and connects the final-poly evaluation to `old_eval`.
  - [ ] `are_noncanonical_indices_ok()` — Soundness justification that non-canonical bit decompositions of query indices are acceptable by comparing ambiguous-element probability against `rate * 1e-5`; for KoalaBear this gates whether canonical bits are enforced.
  - [ ] `compute_evaluation()` (in-circuit) — CosetInterpolationGate-based folding at beta.
  - [ ] `add_virtual_fri_proof()` / `add_virtual_fri_query()` / `add_virtual_fri_initial_trees_proof()` / `add_virtual_fri_query_step()` — Allocate proof targets with shape fixed by `FriParams` and inner common data, which is what makes in-circuit shape checks implicit.
  - [ ] `PrecomputedReducedOpeningsTarget::from_os_and_alpha()` — In-circuit alpha reduction of claimed openings.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/fri/proof.rs`
  - [ ] `FriProof` / `FriQueryRound` / `FriQueryStep` / `FriInitialTreeProof` — Native FRI proof structure (commit-phase caps, query rounds, final poly, PoW witness).
  - [ ] `FriProofTarget` and target structs — In-circuit FRI proof structure.
  - [ ] `FriInitialTreeProof::unsalted_eval()` / `FriInitialTreeProofTarget::unsalted_eval()` — Extract polynomial evaluations from opened leaves, stripping salt when hiding.
  - [ ] `FriProof::compress()` / `CompressedFriProof::decompress()` — Path compression and inferred-value elision for the compressed format.
  - [ ] `FriChallenges` / `FriChallengesTarget` — alpha, betas, PoW response, query indices.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/fri/structure.rs`
  - [ ] `FriInstanceInfo` / `FriOracleInfo` / `FriBatchInfo` / `FriPolynomialInfo` — Describe which oracle polynomials are opened at which points; drive leaf-width and combination checks.
  - [ ] `FriOpenings` / `FriOpeningBatch` (and Target variants) — Claimed opening values per batch absorbed into the transcript.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/fri/reduction_strategies.rs`
  - [ ] `FriReductionStrategy::reduction_arity_bits()` — For `ConstantArityBits(2,5)` (Specie) repeatedly folds by 4 while degree_bits > 5 and the last tree stays above cap height; determines number of folding rounds and final-poly length.
  - [ ] `min_size_arity_bits()` — Alternative `MinSize` strategy (not the Specie profile).

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/fri/oracle.rs`
  - [ ] `PolynomialBatch::prove_openings()` — Prover FRI opening: draws alpha after openings were observed and builds the combined quotient; must mirror the verifier's batching order.
  - [ ] `PolynomialBatch::from_values()` / `from_coeffs()` — LDE and Merkle commitment of polynomial batches with cap height.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/fri/prover.rs`
  - [ ] `fri_committed_trees()` — Prover commit phase: observe each cap then draw beta, then observe final coefficients.
  - [ ] `fri_proof_of_work()` — Grinding search and re-check of the PoW response via the normal challenger.
  - [ ] `fri_prover_query_rounds()` / `fri_prover_query_round()` — Prover query index derivation and opening.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/fri/witness_util.rs`
  - [ ] `set_fri_proof_target()` — Assigns a native FRI proof into proof targets for recursion (prover-side witness filling).

### prover/fold/vendor/plonky2_goldibear/plonky2/src/recursion — plonky2 fork: cyclic, conditional and recursive verification

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/recursion/cyclic_recursion.rs`
  - [ ] `VerifierOnlyCircuitData::from_slice()` — Reads circuit_digest and constants_sigmas_cap from the tail of a public-input vector (layout `[..., digest, cap]`).
  - [ ] `VerifierCircuitTarget::from_slice()` / `to_bytes()` / `from_bytes()` — In-circuit extraction of the same tail as verifier-data targets and its serialization.
  - [ ] `CircuitBuilder::conditionally_verify_cyclic_proof()` — Connects the inner cyclic proof's PI-carried verifier data to this circuit's verifier-data PIs, then verifies either the cyclic proof (condition true) or `other_proof` under `other_verifier_data`; it does not enforce the real VK, so external verifiers must call `check_cyclic_proof_verifier_data`.
  - [ ] `CircuitBuilder::conditionally_verify_cyclic_proof_or_dummy()` — Same with a dummy proof/VK on the false branch (base case).
  - [ ] `check_cyclic_proof_verifier_data()` — External check that the proof's PI-carried constants_sigmas_cap and circuit_digest equal the pinned verifier data.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/recursion/dummy_circuit.rs`
  - [ ] `cyclic_base_proof()` — Builds a base-case dummy proof whose PI tail carries the real cyclic verifier data and caller-chosen nonzero PIs.
  - [ ] `dummy_proof()` / `dummy_circuit()` — Dummy circuit matching a given `CommonCircuitData` (NoopGates + gate set + PIs) and a proof for it.
  - [ ] `CircuitBuilder::dummy_proof_and_vk()` — Allocates the dummy proof and dummy verifier data as virtual targets filled only by `DummyProofGenerator` (not constrained to constants), so on the false branch any proof valid under any VK with the same common data is accepted; the branch condition and use of its PIs must be constrained by the caller.
  - [ ] `DummyProofGenerator` — Witness generator that sets the dummy proof and verifier-data targets; serializes them with the generator.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/recursion/recursive_verifier.rs`
  - [ ] `CircuitBuilder::verify_proof()` — In-circuit PLONK verifier: asserts PI count, hashes PIs in-circuit, derives challenges from the given inner circuit digest, and calls `verify_proof_with_challenges`.
  - [ ] `verify_proof_with_challenges()` — In-circuit vanishing-poly evaluation, quotient recombination `Z_H(zeta)*Σ zeta^{n i} t_i` connected to each vanishing value, and FRI verification against `[inner constants_sigmas_cap, wires, zs, quotient]` caps.
  - [ ] `add_virtual_proof_with_pis()` / `add_virtual_proof()` / `add_opening_set()` — Allocate inner proof targets with shape from inner common data (leaf counts per oracle, opening-set sizes including num_challenges partial products).

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/recursion/conditional_recursive_verifier.rs`
  - [ ] `conditionally_verify_proof()` — Selects proof and verifier data with `condition` and verifies the selected one; the unselected proof is not verified.
  - [ ] `conditionally_verify_proof_or_dummy()` — Conditional verification against a dummy proof/VK.
  - [ ] `select_proof_with_pis()` / `select_vec()` / `select_hash()` / `select_cap()` / `select_opening_set()` / `select_opening_proof()` — Element-wise selection of every proof component; `select_vec` uses `zip_eq` so both proofs must have equal PI counts.

### prover/fold/vendor/plonky2_goldibear/plonky2/src/iop, src/hash — plonky2 fork: challenger, targets, witnesses and hashing

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/iop/challenger.rs`
  - [ ] `Challenger` (`observe_element`, `observe_hash`, `observe_cap`, `get_challenge`, `get_extension_challenge`, `duplexing`, `compact`) — Native overwrite-mode duplex sponge; duplexes when the input buffer reaches RATE, extension challenges are D consecutive base challenges popped from the output buffer.
  - [ ] `RecursiveChallenger` (`observe_*`, `get_challenge`, `absorb_buffered_inputs`, `compact`, `from_state`) — In-circuit sponge that must produce identical challenges to the native challenger (absorbs buffered inputs in RATE chunks before squeezing).

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/iop/ext_target.rs`
  - [ ] `ExtensionTarget` / `SubextTarget` / `ExtensionAlgebraTarget` / `SubextAlgebraTarget` — In-circuit extension and subextension element representations (SubextTarget is Specie's #10 addition).
  - [ ] `convert_to_ext()` / `convert_to_subext()` / `constant_extension()` / `flatten_target()` / `unflatten_target()` — Embedding of base/subext values into the extension and flattening for Merkle leaves.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/iop/target.rs`
  - [ ] `Target::is_routable()` — Only routed wires (and virtual targets) can take copy constraints.
  - [ ] `BoolTarget::new_unsafe()` — Wraps a target as boolean without a constraint; soundness depends on every caller adding `assert_bool` or equivalent.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/iop/witness.rs`
  - [ ] `WitnessWrite::set_proof_with_pis_target()` / `set_proof_target()` / `set_verifier_data_target()` — Prover-side assignment of inner proofs and verifier data into targets; witness values carry no soundness unless constrained.
  - [ ] `PartitionWitness::set_target_returning_rep()` — Detects conflicting assignments within a copy-constraint partition during witness generation.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/iop/generator.rs`
  - [ ] `WitnessGenerator` / `SimpleGenerator` traits and `generate_partial_witness()` — Generators compute witness values only and add no constraints; any value produced solely by a generator (e.g., `RandomValueGenerator`, dummy proofs, unsafe bools) is prover-chosen.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/hash/merkle_proofs.rs`
  - [ ] `verify_merkle_proof_to_cap()` (native) — Hashes the leaf with `hash_or_noop`, walks siblings by index bits, and compares to `cap[index >> len]`; leaf length is not checked here (done by FRI shape validation).
  - [ ] `CircuitBuilder::verify_merkle_proof_to_cap()` / `verify_merkle_proof_to_cap_with_cap_index()` — In-circuit path walk using `permute_swapped` with index bits, zeroing the capacity, and `random_access` into the cap by cap index.
  - [ ] `connect_hashes()` / `connect_merkle_caps()` / `connect_verifier_data()` — Copy-constraint equality of hashes, caps (with `zip_eq`) and verifier data; used to pin cyclic/inner VKs.
  - [ ] `MerkleProof` / `MerkleProofTarget` — Sibling-list proof types.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/hash/merkle_tree.rs`
  - [ ] `MerkleCap` (`height`, `flatten`) — Cap type; `flatten` feeds the circuit digest and `height` is checked in shape validation.
  - [ ] `MerkleTree::new()` / `prove()` — Prover-side tree construction and path generation with cap height.
  - [ ] `GPU_MERKLE_CB` / `new_gpu()` / `gpu_fill()` lines ~334-400 (SPECIE LOCAL MODIFICATION #12) — Optional GPU digest-layer callback used when installed and `SPECIE_GPU_MERKLE` != "0" for KoalaBear/Poseidon2 trees with ≥1024 leaves of width >8; a divergent GPU hash would produce commitments the verifier rejects (prover-only).

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/hash/hash_types.rs`
  - [ ] `impl RichField for KoalaBear` — `read_from_buffer` decodes a u32 via `KoalaBear::from_canonical_u32`, which only `debug_assert`s `< p` and then wraps, so non-canonical encodings (values ≥ p) are accepted in release builds; `hash_out_elements_from_bytes` explicitly reduces mod p.
  - [ ] `HashOut` (`from_vec`, `from_partial`, `GenericHashOut::from_bytes`/`to_bytes`) — Digest type; `from_partial` zero-pads short inputs (used by `hash_or_noop`).
  - [ ] `HashOutTarget` / `MerkleCapTarget` (`from_partial`) — In-circuit digest/cap types.
  - [ ] `RichField::EXP0/EXP1` for KoalaBear (31, 24) — Field-shape constants used by the canonical-bits check in `range_check.rs`.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/hash/hashing.rs`
  - [ ] `PlonkyPermutation` trait — Width/rate permutation interface with overwrite-mode `set_from_slice`/`set_from_iter`.
  - [ ] `compress()` — Two-to-one compression: zero state, x in [0,8), y in [8,16), permute, take first 8.
  - [ ] `hash_n_to_m_no_pad()` / `hash_n_to_hash_no_pad()` — Unpadded overwrite-mode sponge; collision resistance only holds for fixed-length inputs (variable-length aliasing risk if lengths are not fixed by the verifier).
  - [ ] `CircuitBuilder::hash_or_noop()` / `hash_n_to_hash_no_pad()` / `hash_n_to_m_no_pad()` — In-circuit sponge entry points.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/hash/poseidon2_koalabear.rs`
  - [ ] `permute16()` (SPECIE LOCAL MODIFICATION #13) — Hand-written width-16 Poseidon2 over KoalaBear (4+4 full rounds, 20 partial, x^3 S-box, Specie external/internal layers) that must equal the validity prover's `permute16` byte-for-byte, since the fold verifies the block STARK's MMCS in-circuit.
  - [ ] `INTERNAL_DIAG` / `EXTERNAL_CONSTANTS` / `INTERNAL_CONSTANTS` — Frozen round constants and internal diagonal.
  - [ ] `external_linear_layer()` / `internal_linear_layer()` — Linear layers shared by native and (via the gate) in-circuit evaluation.
  - [ ] `Poseidon31Permutation` / `Permuter31` — 16-wide, rate-8 permutation wrapper; the generic `Permuter31 for F` round-trips through u64 into KoalaBear, and the `Target` impl panics so in-circuit use must go through `permute_swapped`.
  - [ ] `Poseidon2KoalaBearHash` (`Hasher`: `hash_no_pad`, `two_to_one`; `AlgebraicHasher::permute_swapped`) — 8-element digest hash; `permute_swapped` routes inputs and the swap bit into a `Poseidon2KoalaBearGate` slot.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/hash/path_compression.rs`
  - [ ] `compress_merkle_proofs()` / `decompress_merkle_proofs()` — Merkle path compression for compressed FRI proofs; only relevant if compressed proofs are accepted.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/hash/mod.rs`
  - [ ] module list — Registers `poseidon2_koalabear` (Specie addition) alongside upstream hashes.

### prover/fold/vendor/plonky2_goldibear/plonky2/src/gates — plonky2 fork: gates

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/gate.rs`
  - [ ] `Gate` trait (`eval_unfiltered` / `eval_unfiltered_circuit` / `num_constraints` / `degree`) — The contract every custom gate must satisfy: the native verifier's `eval_unfiltered` and the recursive verifier's `eval_unfiltered_circuit` must compute identical constraint vectors, and nothing in the framework checks this. A mismatch compiles, proves and verifies.
  - [ ] `Gate::eval_unfiltered_base_one()` default — Lifts base-field wires to the extension and keeps only coefficient 0 of each constraint, with only a `debug_assert` that the value is in the base field. Gates that do not override it, including the Specie subextension gates, rely on this lifting being exact on base-field points.
  - [ ] `Gate::eval_filtered()` / `eval_filtered_circuit()` — Multiply each gate's constraints by its selector filter after stripping the `num_selectors + num_lookup_selectors` constant prefix. The native and in-circuit versions must strip the same prefix and use the same group range, or a gate's constraints are checked on the wrong rows.
  - [ ] `compute_filter()` / `compute_filter_circuit()` — Build the selector filter `prod_{i in group, i != row} (i - s)`, plus `(UNUSED_SELECTOR mod p - s)` when there are several selector groups, natively and in-circuit. This is what turns gate constraints off on rows where another gate sits.
  - [ ] `Gate::id()` usage — The gate id string is what the selector index (`selector_polynomials`) and the serializer use to tell gates apart. Two gates with colliding ids would share a selector slot.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/selectors.rs`
  - [ ] `UNUSED_SELECTOR` — Placeholder `u32::MAX`, reduced mod p (33554429 for KoalaBear), marks a row whose gate is outside a selector group. It must never equal a real gate index, or that gate's constraints would turn on for unrelated rows.
  - [ ] `selector_polynomials()` — Groups gates greedily by degree (`|G| + max degree <= max_degree`) and builds one selector polynomial per group, set to the gate index or `UNUSED_SELECTOR`. The resulting `SelectorsInfo` is serialized into common data, and the verifier's gate filtering trusts it.
  - [ ] `selectors_lookup()` / `selector_ends_lookups()` — Build the lookup-argument selectors (TransSre, TransLdc, InitSre, LastLdc, and the per-LUT end markers). These are relevant only if a circuit registers LUTs; the advisory record says the fold builders register none.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/poseidon2_koalabear.rs`
  - [ ] `USE_INTERNAL_PERMUTATION_GATE` / `USE_EXTERNAL_PERMUTATION_GATE` consts — Select how `permute_swapped` lays out the in-circuit KoalaBear Poseidon2. The internal-round gate is disabled, so partial rounds use `add_many_extension` and `mul_const_add_extension`. The external 4x4 MDS uses `ApplyMat4Gate`. This decides which gate set actually authenticates every in-circuit hash.
  - [ ] `Poseidon2KoalaBearGate` wire layout (`wire_input`/`wire_output`/`wire_swap`/`wire_delta`/`wire_full_sbox_0`/`wire_partial_sbox`/`wire_full_sbox_1`, `ROUTED_WIRES_PER_OP`) — Only inputs, outputs and swap are routed (`2*16+1` per op). Delta and S-box witnesses are advice wires constrained solely by this gate's equations.
  - [ ] `eval_unfiltered()` lines 211-316 — Native constraint set: `swap` is boolean, `delta_i = swap*(rhs-lhs)` for the 8 capacity lanes, an initial external linear layer, then first-half full rounds (round 0 unwitnessed, later rounds witnessed at S-box input). These are followed by `N_PARTIAL_ROUNDS` partial rounds on `state[0]` with the J+Diag internal layer, second-half full rounds, and output equality. The S-box is x^3.
  - [ ] `eval_unfiltered_base_one()` lines 318-408 — Base-field copy of the same constraint sequence, used by the prover's quotient computation. It must match `eval_unfiltered` exactly.
  - [ ] `eval_unfiltered_circuit()` lines 410-513 — In-circuit replay of the same constraints for recursive verification. It must agree term for term with `eval_unfiltered`, or the outer layer checks a different hash than the native verifier.
  - [ ] `num_constraints()` / `degree()` — Declares `num_ops*(16*(N_FULL-1) + N_PARTIAL + 16 + 1 + 8)` constraints at degree 3. The count must equal the length of the vectors the eval functions return, because the verifier combines constraints positionally.
  - [ ] `deserialize()` — Rebuilds the gate from `common_data.config` (`num_ops` is derived from the config, not from the bytes), so the decoded gate's shape follows whatever circuit config the VK bytes carry.
  - [ ] `complete_wires()` — Fills unused op slots with zero inputs and `swap = 0` so that unused slots still satisfy the constraints.
  - [ ] `Poseidon2KoalaBearGenerator::run_once()` — Witness generation that computes delta, S-box inputs and outputs. It is prover-only, but it must produce values that satisfy the constraints above, which serves as a cross-check of the constraint order.
  - [ ] `sbox_circuit()` / `add_rc()` / `add_rc_circuit()` — The x^3 S-box and external round-constant addition from `EXTERNAL_CONSTANTS[round]`, natively and in-circuit. The constants come from `hash/poseidon2_koalabear.rs`.
  - [ ] `permute_internal_mut()` / `permute_internal_mut_circuit()` — The Specie internal linear layer `state[i] = sum(state) + state[i]*INTERNAL_DIAG[i]`, which per the comment must match `prover/src/poseidon2.rs::internal_linear_layer`. A divergence from the native width-16 permutation used by the inner STARK breaks the transcript and Merkle replay.
  - [ ] `permute_external_mut()` / `permute_external_mut_circuit()` / `apply_mat4_circuit()` — External layer: the 4x4 MDS applied to each block of four, then the circulant sum-of-blocks. In-circuit it goes through `ApplyMat4Gate` when `USE_EXTERNAL_PERMUTATION_GATE` is set, otherwise through the inline adds.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/poseidon2_internal_permutation_koalabear.rs`
  - [ ] `Poseidon2InternalPermKbGate` — Specie-added KoalaBear internal-layer gate, currently unused (`USE_INTERNAL_PERMUTATION_GATE = false`) and not registered in `SpecieGateSerializer`. It becomes soundness-relevant if the flag is flipped, and a key built with it could not be decoded by the C-ABI verifier.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/apply_mat4.rs`
  - [ ] `ApplyMat4Gate::eval_unfiltered()` / `eval_unfiltered_circuit()` — Constrains each op's 4 output ext-algebra wires to the Poseidon2 4x4 MDS `[2 3 1 1; 1 2 3 1; 1 1 2 3; 3 1 1 2]` of its inputs. This gate carries every external round of the in-circuit KoalaBear Poseidon2.
  - [ ] `new_from_config()` / `wires_input()` / `wires_output()` — `num_ops = num_routed_wires / (8*D)`. Inputs and outputs are all routed, so copy constraints tie them to the surrounding hash state.
  - [ ] `deserialize()` — Reads `num_ops` from the VK bytes. The gate id includes `num_ops`, so a differently sized gate is a different selector entry.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/arithmetic_subext.rs`
  - [ ] `ArithmeticSubextGate` (file header, PLONKY2-MODIFICATIONS #10) — Specie-added gate computing `c0*x*y + c1*z` over the degree-`DS` inner extension inside a degree-`D` circuit. The wrap circuit uses it to replay the inner KoalaBear STARK's arithmetic. The header states that native/in-circuit agreement is guarded only by `specie-fold/tests/subext_algebra.rs`.
  - [ ] `eval_unfiltered()` — Native constraint: `output - (m0*m1)*c0 - addend*c1` per `DS` coefficient, using `SubextAlgebra` multiplication with `w = BinomiallyExtendable<DS>::w()`.
  - [ ] `eval_unfiltered_circuit()` — In-circuit version via `mul_subext_algebra` / `scalar_mul_subext_algebra` / `scalar_mul_add_subext_algebra` / `sub_subext_algebra`. It must match `eval_unfiltered`.
  - [ ] `id()` — Includes `DS`, so that gates at different arithmetic degrees do not collide in the selector index or serializer.
  - [ ] no `eval_unfiltered_base_one` override — Relies on the default lifting in `gate.rs` for the prover's base-field evaluation.
  - [ ] `num_ops()` / `wires_ith_*()` / `degree()` — `4*DS` routed wires per op, degree 3, and `num_constraints = num_ops*DS`.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/multiplication_subext.rs`
  - [ ] `MulSubextGate::eval_unfiltered()` / `eval_unfiltered_circuit()` — Specie-added degree-`DS` product `output = c0*m0*m1` inside the degree-`D` circuit (PLONKY2-MODIFICATIONS #10). The two evaluations must agree, and only the specie-fold coherence test checks this.
  - [ ] `id()` / `num_ops()` / wire layout — The id carries `DS`. The gate uses `3*DS` routed wires per op.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/arithmetic_extension.rs`
  - [ ] `ArithmeticExtensionGate::eval_unfiltered()` / `eval_unfiltered_base_one()` / `eval_unfiltered_circuit()` — Degree-`D` `c0*x*y + c1*z` gate used by every `*_extension` gadget in the recursive verifier, including challenge arithmetic, vanishing poly evaluation and FRI reductions.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/multiplication_extension.rs`
  - [ ] `MulExtensionGate::eval_unfiltered()` / `eval_unfiltered_circuit()` — Degree-`D` `c0*x*y` gate backing `mul_extension` in the recursive verifier.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/arithmetic_base.rs`
  - [ ] `ArithmeticGate::eval_unfiltered()` / `eval_unfiltered_circuit()` — Base-field `c0*x*y + c1*z` gate behind `arithmetic`/`mul`/`add`/`mul_add`. Every base-field weld, carry and comparison in the fold circuit uses it.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/base_sum.rs`
  - [ ] `BaseSumGate::eval_unfiltered()` / `eval_unfiltered_circuit()` — Constrains `sum = Σ limb_i * B^i` and `prod_{j<B}(limb_i - j) = 0` for every limb. It is the only boolean or limb enforcement behind `split_le`, so bit decompositions of query indices, grinding samples, heights and PoW words rest on it.
  - [ ] `new_from_config()` — `num_limbs = min(log_floor(p-1, B), num_routed_wires-1)`, which is 30 for KoalaBear with B=2. A 31-bit `split_le` therefore spans two gates.
  - [ ] `deserialize()` — Reads `num_limbs` from the bytes. The id includes `B`.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/constant.rs`
  - [ ] `ConstantGate::eval_unfiltered()` / `eval_unfiltered_circuit()` — Constrains each constant wire to the row's constant-polynomial value. All in-circuit constants, including pinned VK caps and digests and genesis constants, are bound this way.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/public_input.rs`
  - [ ] `PublicInputGate::eval_unfiltered()` / `eval_unfiltered_circuit()` — Constrains wires `0..NUM_HASH_OUT_ELTS` of the PI row to `public_inputs_hash`, the hash the verifier computes from the supplied public inputs. This is the sole link between the proof's public inputs and the witness.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/noop.rs`
  - [ ] `NoopGate` — Zero-constraint padding gate. Every row carrying it imposes nothing beyond copy constraints, and the lookup builder places one after LUT rows to zero the next row.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/add_many.rs`
  - [ ] `AddManyGate::eval_unfiltered()` / `eval_unfiltered_base_one()` / `eval_unfiltered_circuit()` — Constrains `sum_wire = Σ addends` per op. It backs `add_many`, which `assert_canonical_bits` uses for the hi/lo bit sums and the hash gadgets use for full-state sums.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/coset_interpolation.rs`
  - [ ] `CosetInterpolationGate::eval_unfiltered()` / `eval_unfiltered_circuit()` — Constrains `evaluation_point = shift*shifted_point` and the chained barycentric partial interpolation (intermediate eval/prod wires) to the claimed evaluation value. The recursive FRI verifier uses it to fold coset evaluations at each reduction step.
  - [ ] `deserialize()` / `id()` — `subgroup_bits`, `degree` and the barycentric weights are read verbatim from the serialized gate and not recomputed, so the gate's semantics depend on the pinned common-data bytes. The id embeds the weights.
  - [ ] `partial_interpolate_ext_algebra()` / `partial_interpolate_ext_algebra_target()` — The native and in-circuit barycentric step kernels shared by the two eval paths.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/exponentiation.rs`
  - [ ] `ExponentiationGate::eval_unfiltered()` / `eval_unfiltered_circuit()` — Square-and-multiply chain over `power_bits`, constraining intermediates and the output. The gate does not itself constrain the bits to be boolean, so soundness depends on callers (`exp_from_bits`) supplying bits from `split_le`/BaseSum.
  - [ ] `max_power_bits()` — Sizes the gate from `num_wires` and `num_routed_wires`. `exp_from_bits` zero-pads shorter exponents up to this count.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/random_access.rs`
  - [ ] `RandomAccessGate::eval_unfiltered()` / `eval_unfiltered_circuit()` — For each copy: index bits are boolean, `Σ bit_i 2^i = access_index`, the tree-fold select over `2^bits` list items equals the claimed element, and the extra-constant wires equal the constants. This backs `random_access*` gadgets, including `random_access_verifier_data` used to select among verifier keys in-circuit.
  - [ ] `deserialize()` / `id()` — `num_copies`, `bits` and `num_extra_constants` are read from the bytes. `sample_cache.rs`/`fold_cache.rs` in specie-fold downcast this gate.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/reducing.rs`
  - [ ] `ReducingGate::eval_unfiltered()` / `eval_unfiltered_circuit()` — Constrains `acc_{i+1} = acc_i*alpha + coeff_i` (base-field coefficients, ext-algebra accumulators). In-circuit `reduce_base` uses it for alpha-combinations of opened leaf values in the recursive FRI verifier.
  - [ ] `max_coeffs_len()` — `min(num_routed_wires - 3D, (num_wires - 2D)/(D+1))` coefficients per row. Coefficient wires must be routed for the copy constraints to bind the opened values.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/reducing_extension.rs`
  - [ ] `ReducingExtensionGate::eval_unfiltered()` / `eval_unfiltered_circuit()` — The same Horner-style accumulation with extension-field coefficients. It backs `ReducingFactorTarget::reduce` for combining extension openings (zeta and g*zeta batches) in-circuit.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/lookup.rs`
  - [ ] `LookupGate` — Lookup-argument "looking" gate. It is registered in `SpecieGateSerializer` (so it is decodable from VK bytes) but, per the vendor advisory record (GHSA-hj49-h7fq-px5h), never instantiated by the fold circuit builders.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/lookup_table.rs`
  - [ ] `LookupTableGate::eval_unfiltered()` — Returns no constraints itself (the LUT is enforced through the lookup polynomials in the vanishing poly). It is registered in the Specie serializer, and its id embeds a LUT hash. Relevant only if a pinned key contains LUTs.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/poseidon2_internal_permutation.rs`
  - [ ] `Poseidon2InternalPermutationGate` — The fork's BabyBear-shift internal-layer gate. It is registered in `SpecieGateSerializer` (decodable for KoalaBear keys) but its arithmetic is not the Specie KoalaBear internal layer. A pinned key that contained it would verify a different hash.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/poseidon2_babybear.rs`
  - [ ] `Poseidon2BabyBearGate` — BabyBear Poseidon2 gate (x^7 S-box), registered in `SpecieGateSerializer` but not used by KoalaBear circuits. It is decodable from key bytes only.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/poseidon_goldilocks.rs`
  - [ ] `PoseidonGate` — Goldilocks Poseidon gate, registered in `SpecieGateSerializer` and unused by the KoalaBear fold. It is decodable from key bytes only.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/poseidon_goldilocks_mds.rs`
  - [ ] `PoseidonMdsGate` — Goldilocks Poseidon MDS gate, registered in `SpecieGateSerializer` and unused by the KoalaBear fold. It is decodable from key bytes only.

### prover/fold/vendor/plonky2_goldibear/plonky2/src/gadgets — plonky2 fork: gadgets

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gadgets/range_check.rs`
  - [ ] `assert_canonical_bits()` (SPECIE LOCAL MODIFICATION #7) — For `p = 2^EXP0 - 2^EXP1 + 1`, it sets `h = Σhi_bits - (EXP0-EXP1)`, `maybe_0 = 1 - h*inverse_or_zero(h)`, and asserts `maybe_0 * Σlo_bits = 0`. The effect is that the low 24 bits must be zero when all high bits are set. It returns early (no check) for `bits.len() <= EXP1`, and is only a full canonicity check when `bits.len() == EXP0` (31). The pre-fix version added rather than subtracted `EXP0-EXP1`, making the check vacuous.
  - [ ] `low_bits()` — Splits `x` into `num_bits` (≤ EXP0) bits with `split_le`, applies `assert_canonical_bits` unless `are_noncanonical_indices_ok`, and truncates. Specie's `wrap.rs` uses it for in-circuit FRI query indices and grinding samples with canonicity on.
  - [ ] `range_check()` — Just `split_le(x, n_log)`. It is a true range check only when `n_log` is below the field bit length (31). For `n_log == 31` it admits two decompositions of values below `2^31 - p`.
  - [ ] `split_low_high()` / `LowHighGenerator` — Witnesses `low`/`high`, range-checks each, and connects `high*2^n_log + low = x`.
  - [ ] `assert_bool()` — Constrains `b*b - b = 0`.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gadgets/split_join.rs`
  - [ ] `split_le()` — Decomposes `integer` into `num_bits` little-endian bits using `ceil(num_bits/30)` BaseSum<2> gates, asserts the surplus limbs zero, and connects the field recombination to `integer`. It does not check canonicity: for `num_bits >= 31` the integer sum can wrap mod p, so callers needing a unique decomposition must add `assert_canonical_bits`. specie-fold `gadgets.rs` calls `split_le(limb, 31)` and `split_le(height, 31)` directly.
  - [ ] `WireSplitGenerator` / `SplitGenerator` — Prover-side witness generators for the bits. They do not affect what the verifier accepts.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gadgets/split_base.rs`
  - [ ] `le_sum()` — Recombines bits to a target, either with arithmetic gates or a BaseSum<2> gate with the bits connected to its limbs. It asserts at build time that `num_bits <= log_floor(p, 2)` (30 for KoalaBear) so the sum cannot wrap.
  - [ ] `split_le_base()` — Base-B decomposition through one BaseSumGate with the sum connected to `x`. No canonicity check is made.
  - [ ] `assert_leading_zeros()` — `range_check(x, 64 - leading_zeros)`. For a 31-bit field and widths ≥ 31 this does not bound `x`, so it is Goldilocks-oriented and unsafe if reached on KoalaBear.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gadgets/arithmetic.rs`
  - [ ] `inverse_or_zero()` / `QuotientOrZeroGenerator` — Returns a purely witness-supplied value (`1*inv`) with no constraint. Soundness of every caller, notably `assert_canonical_bits`, must hold for any prover choice of `inv`. The generator id collision fix is PLONKY2-MODIFICATIONS #2.
  - [ ] `is_equal()` / `EqualityGenerator` — Constrains `equal*(x-y) = 0` and `(x-y)*inv = 1-equal`, which forces `equal` to be the correct boolean although it is allocated with `add_virtual_bool_target_unsafe`.
  - [ ] `arithmetic()` / `arithmetic_special_cases()` / `add_base_arithmetic_operation()` — Base arithmetic with constant folding and memoization. Special cases return existing targets or constants, so a mis-detected constant would silently drop a constraint.
  - [ ] `add_many()` — Sums terms with AddManyGate chunks above a threshold.
  - [ ] `exp_from_bits()` / `exp()` / `exp_from_bits_const_base()` — Exponentiation from caller-supplied BoolTargets. `exp` derives bits via `split_le` with no canonicity check, and the const-base variant uses `product *= 1 + bit*(base^2^i - 1)` arithmetic.
  - [ ] `div()` / `inverse()` — Field division through a witness quotient constrained by multiplication.
  - [ ] `not()` / `and()` / `or()` / `_if()` — Boolean combinators that assume their inputs are already constrained boolean (`new_unsafe` outputs).

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gadgets/arithmetic_extension.rs`
  - [ ] `arithmetic_subext()` / `mul_const_subext()` — Place `ArithmeticSubextGate` / `MulSubextGate` ops via `find_slot` and connect operand targets to the gate wires (PLONKY2-MODIFICATIONS #10).
  - [ ] `div_subext()` / `inverse_subext()` — Witness quotient `q` via `QuotientGeneratorSubext`, constrained only by `y*q = x`. Unlike `div_extension`, it does not force `y != 0`, so for `x = y = 0` the quotient is unconstrained. Callers in the wrap circuit must not divide by a possibly-zero inner value.
  - [ ] `mul_add_subext_algebra()` / `mul_subext_algebra()` / `scalar_mul_subext_algebra()` / `scalar_mul_add_subext_algebra()` / `sub_subext_algebra()` — In-circuit degree-`DS` algebra used by the subext gates' `eval_unfiltered_circuit`. The wrap-around terms are multiplied by `w_DS` through `inner_product_extension`, mirroring `SubextAlgebra::mul`.
  - [ ] `add_subext()` / `sub_subext()` / `constant_subext()` / `connect_subext()` — Coefficient-wise base-field ops on `SubextTarget`s, used to carry inner-STARK extension values through the wrap.
  - [ ] `div_add_extension()` / `div_extension()` / `inverse_extension()` / `QuotientGeneratorExtension` — Degree-`D` division: it constrains `y*inv = 1` (so `y != 0`) and returns `x*inv + z`.
  - [ ] `arithmetic_extension()` / `arithmetic_extension_special_cases()` — Degree-`D` arithmetic with constant folding and memoization, the workhorse of the recursive verifier's challenge and opening arithmetic.
  - [ ] `mul_add_ext_algebra()` / `mul_ext_algebra()` — In-circuit `ExtensionAlgebra` multiplication with `F::w()` wrap terms, used by gate `eval_unfiltered_circuit` implementations.
  - [ ] `exp_u64_extension()` / `exp_power_of_2_extension()` / `PowersTarget` — Extension exponentiation and power sequences used for zeta powers, shifts and reducing-factor offsets.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gadgets/subext_quotient.rs`
  - [ ] `QuotientGeneratorSubext::run_once()` — Prover-side degree-`DS` quotient computation. It panics on a zero denominator, but that is a prover guard only: the circuit constraint (`div_subext`) does not exclude a zero denominator.
  - [ ] `QuotientGeneratorSubext::serialize()` / `deserialize()` — Generator (de)serialization for cached prover data. `try_into().unwrap()` panics on a wrong-length target vector.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gadgets/select.rs`
  - [ ] `select()` / `select_ext()` / `select_ext_generalized()` — Compute `b*x - (b*y - y)`. They are correct only if `b` is boolean-constrained elsewhere, since `select_ext_generalized` explicitly accepts non-binary `b`.
  - [ ] `select_subext()` (SPECIE LOCAL MODIFICATION #10) — Limb-wise select on `SubextTarget`, used for branch and capacity-class selection of inner-proof values in the wrap/fold.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gadgets/random_access.rs`
  - [ ] `random_access()` — Selects `v[access_index]` through a RandomAccessGate slot. `vec_size` must be a power of two (`log2_strict`), and `vec_size == 1` returns `v[0]` with no constraint on `access_index`.
  - [ ] `random_access_verifier_data()` / `random_access_merkle_cap()` / `random_access_hash()` / `random_access_extension()` — Index-select whole verifier keys (constants-sigmas cap plus circuit digest), caps and hashes. This is how a circuit can choose among several pinned keys by an in-circuit index such as a capacity class.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gadgets/interpolation.rs`
  - [ ] `interpolate_coset()` — Connects coset shift, values and evaluation point to a CosetInterpolationGate row and returns its evaluation wire. The recursive FRI verifier uses it for per-step coset folding.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gadgets/hash.rs`
  - [ ] `permute()` / `permute_swapped()` — In-circuit permutation entry points (swap forced false for `permute`) that dispatch to `AlgebraicHasher::permute_swapped`, i.e. the Poseidon2KoalaBear gate path, for transcripts and Merkle hashing.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gadgets/polynomial.rs`
  - [ ] `PolynomialCoeffsExtTarget::eval_scalar()` / `eval()` / `eval_with_powers()` — In-circuit polynomial evaluation, used for the FRI final-polynomial check in the recursive verifier.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/gadgets/lookup.rs`
  - [ ] `add_lookup_from_index()` / `add_all_lookups()` — Lookup gadget that places LookupGate/LookupTableGate rows plus a trailing NoopGate. Soundness-relevant only if a circuit registers LUTs. The upstream zero-padding issue (GHSA-hj49-h7fq-px5h) is recorded as unreachable because the fold builders register none.

### prover/fold/vendor/plonky2_goldibear/plonky2/src/util — plonky2 fork: partial products, reducing and serialization

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/util/partial_products.rs`
  - [ ] `check_partial_products()` — Native PLONK permutation-argument check: for each `max_degree` chunk, `prev_acc*Π num - next_acc*Π den` over the accumulator chain `Z(x), partials…, Z(gx)`. It uses `zip_eq`, so a length mismatch panics instead of being skipped.
  - [ ] `check_partial_products_circuit()` — In-circuit version of the same chain check for recursive verification. It must match the native one.
  - [ ] `num_partial_products()` — `ceil(n/max_degree) - 1`. It determines how many partial-product openings the proof must carry (used in opening-set and FRI leaf sizing).

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/util/reducing.rs`
  - [ ] `ReducingFactor::reduce()` / `reduce_ext()` / `shift()` — Native alpha-reduction (Horner) used by the native FRI verifier to combine opened values.
  - [ ] `ReducingFactorTarget::reduce_base()` / `reduce()` — In-circuit alpha-reduction. Short inputs use arithmetic gates, longer ones Reducing(Extension)Gates with zero-padding at the high end. It must equal the native reduction term order.
  - [ ] `ReducingFactorTarget::shift()` — Multiplies by `alpha^count` and resets the count. A wrong `count` bookkeeping would misalign the batched openings.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/util/mod.rs`
  - [ ] `reverse_bits()` — Bit-reversal helper used for FRI/Merkle index conventions.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/util/serialization/mod.rs`
  - [ ] `Read::read_field()` → `RichField::read_from_buffer` — For KoalaBear it reads a u32 and calls `from_canonical_u32`, whose only range check is a `debug_assert` (monty-31 `from_wrapped_u32`). In release builds a non-canonical encoding `>= p` is silently reduced, so plonky2-encoded proofs, public inputs and keys are not canonical unless the caller re-checks.
  - [ ] `read_usize_vec()` and the other "specie: no reserve on untrusted stream length" sites (PLONKY2-MODIFICATIONS #3) — Lengths come from the stream and vectors grow without pre-reserving. This is abort-safety only; the lengths are not checked against expected shapes here.
  - [ ] `read_merkle_proof()` — Reads the sibling count as a u8 from the stream. The verifier must check the path length against the tree height elsewhere.
  - [ ] `read_merkle_cap()` — Reads `1 << cap_height` hashes. For `read_verifier_only_circuit_data` the cap height itself comes from the bytes.
  - [ ] `read_opening_set()` — Reads each opening vector with lengths derived from `common_data` (constants, sigmas, wires, zs, lookup zs, partial products, quotient chunks), so proof shape follows the supplied common data.
  - [ ] `read_fri_initial_proof()` / `read_fri_query_step()` / `read_fri_query_rounds()` / `read_fri_proof()` — FRI proof decoding with round count, arity and final-poly length from `common_data.fri_params`, plus the grinding `pow_witness` via `read_field`.
  - [ ] `read_proof()` / `read_proof_with_public_inputs()` — Decode a proof. The PI count is read from the stream (`pi_len`) and not compared with `common_data.num_public_inputs`, and no trailing-byte check is made here; both are left to the caller.
  - [ ] `read_compressed_proof_with_public_inputs()` lines 1210-1233 — Infers the PI count as `remaining / size_of::<u64>()`, which is wrong for 4-byte KoalaBear elements. It is relevant only if any Specie path decodes compressed proofs.
  - [ ] `read_common_circuit_data()` — Decodes the entire `CommonCircuitData` (circuit config, FRI params and query count, grinding bits, cap height, selectors, quotient degree, `num_public_inputs`, `k_is`, LUTs, gates) from bytes. Any verifier that accepts common data from an untrusted source lets the prover choose the soundness parameters.
  - [ ] `read_fri_config()` / `read_fri_params()` / `read_circuit_config()` / `read_fri_reduction_strategy()` — Decode `rate_bits`, `cap_height`, `num_query_rounds`, `proof_of_work_bits`, `num_challenges`, `reduction_arity_bits`, `degree_bits` and `hiding` with no bounds or minimums.
  - [ ] `read_selectors_info()` — Decodes selector indices and group ranges, with no consistency check against the gate list.
  - [ ] `read_verifier_only_circuit_data()` / `read_verifier_circuit_data()` — Decode the constants-sigmas cap (height from the stream) and the circuit digest. This is the VK format the pins and the C-ABI verifier consume.
  - [ ] `Buffer::read_exact()` / `remaining()` / `unread_bytes()` — Bounds-checked buffer reads. `unread_bytes`/`remaining` are what callers must check to reject trailing bytes.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/util/serialization/gate_serialization.rs`
  - [ ] `read_gate_impl!` / `get_gate_tag_impl!` / `impl_gate_serializer!` — A gate is decoded by a u32 positional tag into the serializer's type list, then type-specific `deserialize`, and an unknown tag errors. Tags are list positions, so `SpecieGateSerializer`'s ordering is part of the VK wire format.
  - [ ] `default::DefaultGateSerializer` — The upstream gate list (no subext gates). A verifier using it instead of `SpecieGateSerializer` would fail to decode Specie keys or map tags differently.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/plonky2/src/util/serialization/generator_serialization.rs`
  - [ ] `impl_generator_serializer!` / `read_generator_impl!` — Positional-tag generator (de)serialization used by `specie-fold/src/fold_cache.rs` for cached prover data. It affects witness generation only, not what the verifier accepts.

### prover/fold/vendor/plonky2_goldibear/field — plonky2 fork: field and extension arithmetic

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/field/src/extension_algebra.rs`
  - [ ] `ExtensionAlgebra::mul()` — Native degree-`D` algebra multiplication with `F::w()` wrap terms, used by gate `eval_unfiltered` (ApplyMat4, arithmetic/mul extension, reducing, coset interpolation). It must mirror `mul_add_ext_algebra` in-circuit.
  - [ ] `SubextAlgebra` (`DS_DIVIDES_D`, `from_coeffs`, `to_coeffs`, `scalar_mul`, `Add`/`Sub`) — Specie-added degree-`DS` algebra over `F::Extension` coefficients, with a compile-time assert that `DS | D`.
  - [ ] `SubextAlgebra::mul()` — Native degree-`DS` multiplication with `w_ds = BinomiallyExtendable<DS>::w()`. It must equal both the inner STARK's binomial extension multiplication and `mul_add_subext_algebra` in-circuit.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/field/src/types.rs`
  - [ ] `HasExtension` — Maps a field to `BinomialExtensionField<F, D>` from p3. This is the KoalaBear extension used for recursive challenges and openings (degree 8 under `koalabear-ext8`).
  - [ ] `Sample::rand()` / `tests_non_rand` (feature `disable-randomness`) — With `disable-randomness` enabled, all "random" field sampling becomes a deterministic counter RNG, affecting prover blinding, permutation-argument retries and any verifier-side randomness drawn via `rand()`. The feature is declared in `field/Cargo.toml` and `plonky2/Cargo.toml` and is not enabled by `specie-fold`.
  - [ ] `impl Sample for KoalaBear` — Uniform sampling in `[0, p)` via `gen_range`.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/field/src/lib.rs`
  - [ ] `KOALABEAR_NUM_HASH_OUT_ELTS` / `KOALABEAR_EXTENSION_FIELD_DEGREE` — KoalaBear hash-out width 8 and default extension degree 4. The production fold overrides the degree to 8 through the `koalabear-ext8` config in `plonk/config.rs`, while gate unit tests still use 4.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/field/src/extension/mod.rs`
  - [ ] `flatten()` / `unflatten()` — Convert between extension elements and base limbs (`unflatten` only `debug_assert`s divisibility). They are used when extension openings are absorbed or passed as base-field targets.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/field/src/cosets.rs`
  - [ ] `get_unique_coset_shifts()` — Derives the PLONK permutation coset shifts `k_i = g^i` and asserts there are enough distinct cosets. Verifiers use `k_is` from the deserialized common data, not this function.

- [ ] `specie/prover/fold/vendor/plonky2_goldibear/field/src/interpolation.rs`
  - [ ] `interpolate()` / `barycentric_weights()` / `interpolate2()` — Native barycentric interpolation used by the native FRI verifier's coset folding, the counterpart of the CosetInterpolationGate in-circuit.

## repo-level (cmake, conformance pins, docs/spec, ci)

### cmake, CMakeLists.txt — build integration and generated pin headers

- [ ] `specie/cmake/Rust.cmake`
  - [ ] `SPECIE_FOLD_PREBUILT` lines 43, 102-104 — when set, the fold verifier library linked into `specied` is taken from an arbitrary path with no hash or profile check against `docs/spec/verifier-profile.json` (unlike the "pinned" wording on `SPECIE_PROVER_PREBUILT`), so the designated verifier binary is not enforced by the build.
  - [ ] `specie_fold_build` custom target lines 106-124 — builds `cargo build --locked --release -p specie-fold [--features simd-avx512] --lib --bin specie-proverd` with RUSTFLAGS unset; this fixes the production feature set (default `history`, no `test-seams` / `fault-injection` / `p3-fri/test-forge`) for the linked verifier and daemon.
  - [ ] in-tree source checks lines 11-38 — refuse `SPECIE_PROVER_DIR` / `SPECIE_FOLD_DIR` that are not this checkout's real `prover/validity` and `prover/fold` directories, binding the built verifier to the in-tree vendored forks.
  - [ ] `SPECIE_PROVERD_PROFILES` loop lines 126-166 — builds extra `specie-proverd` daemons per CPU profile (only `simd-avx512` feature differs) and emits the profile table the node uses to pick a daemon binary at startup.

- [ ] `specie/cmake/GeneratedHeaders.cmake`
  - [ ] fold VK drift check lines 51-77 — at configure time regenerates `fold_vk.gen.h` from `conformance/{mainnet,regtest}/fold_vk.{bin,json}` and fails the build if the committed header differs, tying the compiled-in VK to the conformance pin files (not to the current circuit source).
  - [ ] release profile pin drift check lines 79-104 — regenerates `release_profile_pin.gen.h` from `docs/spec/verifier-profile.json` and `release-common.bin` and fails on drift, tying the node's release common-data digest and D_release to the profile.

- [ ] `specie/cmake/gen_fold_vk.py`
  - [ ] `main()` — reads the VK bytes from `fold_vk.bin` and the digest from the `fold_vk_sha256` field of `fold_vk.json`, emitting both into `fold_vk.gen.h` without checking that SHA-256(bin) equals the JSON digest; a missing regtest pair emits an empty `FOLD_VK_REGTEST` stub (length 0, empty digest).
  - [ ] `emit_vk()` — emits `<NAME>_SHA256`, `<NAME>_LEN` and the byte array constants that the node's VK pin check compares at startup.

- [ ] `specie/cmake/gen_release_profile_pin.py`
  - [ ] `main()` — checks `release-common.bin` length and SHA-256 equal the `release.common_data` entry of the verifier profile and that D_release has exactly 8 canonical KoalaBear elements (< 0x7F000001), then emits `RELEASE_COMMON_SHA256(_BYTES)`, `RELEASE_COMMON_BYTES` and `RELEASE_D_RELEASE` for the node.

- [ ] `specie/CMakeLists.txt`
  - [ ] `BUILD_TESTING` block lines 34-40 — `option(BUILD_TESTING ... OFF)`; when ON, `add_compile_definitions(SPECIE_TEST_SEAMS)` applies to every C++ target including `specied`, so a node built with tests enabled carries all C++ test seams (Rust `test-seams` features are not affected because `Rust.cmake` never passes them).

- [ ] `specie/cmake/BitcoinShell.cmake`
  - [ ] `bitcoin_shell` sources and include directories lines 134 and 212-220 — Builds the vendored shell (including `validationinterface.cpp`) with `node/src/bitcoin_shell` first on its include path, `-w` and `-UNDEBUG`, so `<chain.h>` resolves to the shell copy there and to the native copy in node libraries.

- [ ] `specie/cmake/gen_consensus_constants.py`
  - [ ] `main()` lines 32-100 — Generates `consensus_constants.h` from `conformance/consensus_constants.json`, emitting header offsets, domain tags, `R_GENESIS_HEX`, `Q_GENESIS_HEX` (only if present) and `BASE_FEE_GENESIS`; the configure-time drift check in `GeneratedHeaders.cmake` compares its output with the committed header but not with the prover source.

- [ ] `specie/rust-toolchain.toml`
  - [ ] `[toolchain] channel = "nightly-2026-10-08"` — the compiler for the linked verifier; required for the unstable `specialization` feature in `plonky2_goldibear/field` and named as the toolchain the reference verifier in `verifier-profile.json` was built with.

### conformance, docs/spec, docs/security — pins, verifier profile, spec artifacts, spec tools and soundness calculator

- [ ] `specie/conformance/mainnet/fold_vk.json`
  - [ ] pin record — mainnet (ring depth 7) fold VK digest `e1582045…`, classes [128,256,512], inner FRI 4/57/16, outer FRI rate 4 / 54 queries / PoW 22 / cap 4, degree_bits 17, 587 public inputs, recursion config "21ch/sec100"; this is the pin compiled into the node and predates the source's 23/59/62 recursion-profile raise (known, pending rebake).

- [ ] `specie/conformance/regtest/fold_vk.json`
  - [ ] pin record — regtest (ring depth 3) fold VK digest and parameters compiled into the node as `FOLD_VK_REGTEST`; same staleness caveat as the mainnet pin.

- [ ] `specie/docs/spec/verifier-profile.json`
  - [ ] `runtime` block — designates `fri_mode` 0, the required init sequence (`specie_fold_set_fri_mode(0)` before any common-data construction, no later changes) and inner FRI 4/57/16 with extension degree 8; differs from the source and soundness calculator (62 inner queries), known pending rebake.
  - [ ] `aggregate` block — designates 587 public inputs, degree_bits 17, outer FRI rate 4 / cap 4 / PoW 22 / 54 queries, arity-bits 2 / final-poly-bits 5, and the two keys (ring depth 7 = mainnet bin, ring depth 3 = regtest bin) by SHA-256.
  - [ ] `aggregate.baked_genesis_network_bindings` — records baked genesis-id bindings only for network ids 2 (testnet) and 3 (regtest); there is no entry for network id 1 (mainnet).
  - [ ] `release` block — designates envelope version 1, frozen common data (765 bytes, SHA-256 pinned), 49 statement / 57 wrapper public inputs, degree_bits 15, the all-zero 2x1 dummy table and the 8-element D_release.
  - [ ] `entry_points` / `reference_binary` / `dependency_lock` / `build` — name the C-ABI entry points (`specie_verify_aggregate`, `specie_accept_batch_release_stateless`, `specie_verify_history_receipt`, mode setter/getter) and pin the reference binary, Cargo.lock and toolchain that the designated verifier is built from.
  - [ ] `acceptance_scope` — states that native block validity, registered trust inputs and network selection are outside what the verifier attests, so callers must supply them.

- [ ] `specie/docs/spec/network-parameters.json`
  - [ ] network table — fixes signing network ids (mainnet 1, testnet 2, regtest 3), MAX_TARGET (`0x1e010000`) and the launch fork schedule; `publication_genesis` is an all-zero dummy identifier explicitly "not an operational network pin", so there is no published mainnet genesis pin.

- [ ] `specie/docs/security/soundness-calc.py`
  - [ ] `folding_and_query()` — the FRI query/folding error model (rate, queries, grinding term `2^(31-pow_bits)/P`, bias, per-round folding error over the degree-`extension_degree` field) used to justify every layer's parameters.
  - [ ] `best_partial()` — searches the Johnson-regime multiplicity `m` maximising min(query, fold) bits; its result is the claimed per-layer soundness.
  - [ ] `permutation_term()` — PLONK grand-product error as `reps * (ext_deg*log2 P - log2(64 * 2^log_rows))`, with 64 routed wires; does not model gate-combination or lookup challenges.
  - [ ] `hash_collision()` / `leading_term()` — digest-collision exponents for 8-element digests and the Chiesa et al. extraction leading term applied to each layer's bits.
  - [ ] `CAT1_LAYERS` / `DEPLOYED_LAYERS` — the parameter sets the calculator evaluates (inner 62 queries / PoW 16 / arity 2 at 2^18; wrapper 2^19, fold 2^17, release 2^15 at 59 queries / PoW 22 / arity 4; extension degree 8); compare against `verifier-profile.json` (57/54) and the source configs.

- [ ] `specie/docs/spec/tools/check_spec_proof_pis.py`
  - [ ] `check()` — CI check that the spec's block-AIR and aggregate public-input tables match the source PI offsets (network pair is the block PI tail, history offset follows the network pair) and that the aggregate PI count equals the pinned key metadata.

- [ ] `specie/docs/spec/tools/check_release_profile.py`
  - [ ] `check()` — CI check that the profile's artifacts, pinned source trees, exported circuit metadata, genesis network bindings and runtime constants agree with the current source; mismatch is a CI failure only, not a runtime check.

- [ ] `specie/docs/spec/tools/check_verifier_binary.py`
  - [ ] `main()` — replays committed acceptance vectors through the designated reference `.so`, asserting `specie_fold_active_fri_mode() == 0` before and after and canonical PI limbs.

- [ ] `specie/docs/spec/tools/refresh_verifier_profile.py`
  - [ ] `main()` — regenerates the verifier profile from an export run, refusing exports without a passing acceptance run, with build paths outside `/build`/`/cargo`, or whose depth-7 and depth-3 keys differ in shape.

- [ ] `specie/conformance/rebake_provenance.json`
  - [ ] stamp record lines 1-21 — Committed stamp shows `snapshot_dirty_files: 26` with `span_pin`, `lean_proofs` and `acceptance` all `not_run`; no gate checks these states (`rebake_land.sh` checks only commit reachability, `check_kat_independence.sh` skips this file).

- [ ] `specie/docs/spec/spec-artifacts.json`
  - [ ] `files[]` entries lines 102-106, 256-260, 303-326 — SHA-256 and size pins for both `fold_vk.bin`, `verifier-profile.json`, the reference `.so`, `release-common.bin` and `release_accept.json`, rewritten by `gen_spec_artifacts.py --write` in `rebake_land.sh` so they follow each bake.

### ci — gate entry points, change routing and rebake flow

- [ ] `specie/ci/gate.sh`
  - [ ] `run_component` / `--selftest` lines 35-61 — Runs prover-gate and node-gate and counts a component failure (self-test proves a later failure after a pass still turns the gate red); the verdict is only as strong as the sub-gates' exit codes.
  - [ ] genesis preflight lines 67-68 — Runs `check_genesis_network_pins.py` before either component on every tier; the only pin check gate.sh itself mandates.

- [ ] `specie/ci/prover-gate.sh`
  - [ ] `run_cargo_tests` / `par_tests` lines 128-205 — Fails on non-zero cargo exit, missing summary or `0 passed; 0 ignored`, but cannot see a `#[test]` that returns early with a SKIP message (counted as passed), e.g. `release_accept_kats_reproduce_prod`.
  - [ ] verifier profile and artifact pins stage lines 214-218 — Every tier runs `check_release_profile.py`, `check_genesis_network_pins.py`, `prover_pin.sh --source-only` and `vendor_integrity.sh`; these compare against committed pins and re-derive nothing.
  - [ ] fold-weld, pow-weld, stateless-seam and outcome-matrix stages lines 227-267 — Grep/marker lint scripts; none executes a circuit.
  - [ ] acceptance-vector reproduction lines 269-277 — Reruns `lean_accept_export` and `cmp`s with `formal/kat/accept_vectors.json` (a missing output fails), but the reference was produced by the same exporter.
  - [ ] `fold_vk_pin` lines 329-341 and `VK_PIN_OK` enforcement lines 578-581 — Re-derives both production circuits against the committed VKs, but only in the full tier; the fast tier used for circuit updates never checks VK against circuit.
  - [ ] fold consensus lane lines 343-378 — Runs aggregate/release KATs, `wrap_r8_binding_gate`, `specie_profile_pin`, `vd_pinning_adversarial` and others on every tier without setting `SPECIE_FOLD_PROD`, so the prod-FRI arm of `release_accept_kats` skips and reports as passing.
  - [ ] full-tier fold negatives lines 389-436 — Runs wrap verifier/transition negatives, stateless reorg, preprocessed-pin negative and consensus-gate tests in the full tier only; heavy acceptance tests run only with `GATE_HEAVY=1` and otherwise print SKIP and pass.
  - [ ] optional VK reproduction and wrap-matrix freshness lines 507-515 — `check_vk_fresh.sh` runs only with `VK_FRESH=1` (default prints skipped, gate green), and `check_wrap_matrix_fresh.sh` runs without `--strict` so evidence-hash drift is only a note.

- [ ] `specie/ci/node-gate.sh`
  - [ ] genesis boundary and reorg tripwire lines 59-60 and 123-124 — Runs `check_genesis_network_pins.py` and `reorg_effect_matrix.sh`, both fatal under `set -e`, before the build.
  - [ ] `fold_vk.gen.h` drift lines 137-143 — Regenerates the header from committed `fold_vk.bin`/`.json` with `cmake/gen_fold_vk.py` and diffs; shows only header-to-generator agreement, nothing ties the pin to the circuit.
  - [ ] CTest count and skip policy lines 193-204 and 260-275 — Requires a minimum selected test count, JUnit results equal to the selection and no CTest-reported skips; does not catch test bodies that return early.
  - [ ] `run_tier` and vendor integrity lines 166-174 and 328-342 — Collects each tier's failure and exits non-zero at the end; `vendor_integrity.sh` runs last.

- [ ] `specie/ci/release.sh`
  - [ ] release flow lines 22-61 — Requires a clean tree and a new tag, runs `gate_selftests.sh --before-record`, mutation shards and `release_record.py assemble/validate`; node evidence may be attached only when it is the only missing item.

- [ ] `specie/ci/release_record.py`
  - [ ] `STEPS` / `REQUIRED_OUTPUT` lines 57-72 — Required release lanes (surface closure, binding coverage, full gate, prover suite, release acceptance); a step passes only with exit 0 and its required output markers present.
  - [ ] `vk_info()` / `build_info()` lines 115-140 — Records fold VK digests and FRI/classes from `conformance/*/fold_vk.json` (with a bytes-vs-digest check), the current `rustc`/`cargo` versions, default features parsed from `specie-fold/Cargo.toml` text and hard-coded `SPECIE_FOLD_PROD=1` and ring depths, rather than values read from the artifact actually built.
  - [ ] `assemble()` lines 501-536 — Refuses a dirty tree unless `--allow-dirty`, runs or marks MISSING each step, attaches node evidence and the release-trees hash; the dirty-file list is recorded but not counted against the verdict.
  - [ ] `finish_record()` lines 539-565 — Verdict COMPLETE only when no required step, mutation matrix or node evidence is FAIL or MISSING and each network's VK bytes match their digest; formal audit and Verus are recorded as not required.
  - [ ] `validate()` lines 598-640 — Re-checks a record against HEAD: release scope and trees hash, VK digests, and that each PASS step's log is unchanged and still contains its required markers.

- [ ] `specie/ci/prelaunch.sh`
  - [ ] prelaunch steps lines 18-23 — The only script that makes `check_vk_fresh.sh` (independent VK re-derivation) mandatory, run once before launch rather than per change.

- [ ] `specie/ci/circuit.sh`
  - [ ] bake phase lines 69-72 — Runs the change's own test, then `rebake.sh` and `rebake_land.sh`; the new VK is produced by the generator and then checked only against itself.
  - [ ] finish phase lines 99-107 — Exports the snapshot and replays C-ABI acceptance, then regenerates the verifier profile (`refresh_verifier_profile.py`) and the prover pin (`prover_pin.sh --regen`) before the fast gate, so the pins are rewritten by their own tools inside the flow meant to check them.

- [ ] `specie/ci/change.sh`
  - [ ] circuit routing lines 20-26 — Stops on paths `change_plan.py` maps to `circuit`; whether a circuit edit goes through the circuit flow depends entirely on `ci/test_map.txt`, everything else runs only mapped tests.

- [ ] `specie/ci/rebake.sh`
  - [ ] fold VK and aggregate KAT bake lines 82-92 — Bakes both networks; the VK MATCH in `gen_aggregate_kats` compares against the pin the same bake just wrote (self-referential).
  - [ ] cheap cascade lines 117-133 — Re-extracts and verifies extraction goldens and runs `release_accept_kats` with `SPECIE_FOLD_PROD=1`; on red stamps every gate red and exits.
  - [ ] Lean and acceptance lines 137-191 — Lean lane defaults to `not_run`; acceptance (`release_acceptance.sh` and C-ABI replay) runs only with `--full`, otherwise recorded `not_run`.

- [ ] `specie/ci/rebake_stamp.sh`
  - [ ] `state_of` / gate parsing lines 15-27 — Any gate not named is recorded `not_run`, never green.
  - [ ] snapshot / dirty lines 31-74 — Excludes bake outputs (conformance, `fold_vk.gen.h`, vendor manifest, `release_accept.json`) from the dirty count and requires the snapshot to be an ancestor of HEAD.
  - [ ] exit policy line 109 — Exits non-zero only when `artifacts=red`; red or `not_run` Lean, acceptance or span-pin never fail it.

- [ ] `specie/ci/rebake_land.sh`
  - [ ] mixed-set check lines 22-30 — Requires `fold_vk.bin` and `aggregate_kats/vk.bin` to share a hash; both come from the same bake, so this is consistency, not correctness.
  - [ ] `EXPORT_VERSION` bump lines 32-53 — On VK rotation requires `EXPORT_VERSION` to be HEAD's value plus one.
  - [ ] derived-pin regen vs `--check` lines 60-116 — Write mode regenerates `fold_vk.gen.h`, `release_profile_pin.gen.h`, `spec-artifacts.json` and the vendor manifest from the new artifacts; check mode only diffs against generator output.
  - [ ] spec-artifacts check lines 95-99 — Runs `gen_spec_artifacts.py` with `|| true` and fails only if its output mentions `spec-artifacts.json`, so a generator crash or other error falls through as a pass.
  - [ ] acceptance vectors lines 118-134 — Regenerates or compares `formal/kat/accept_vectors.json` using the dev-FRI exporter (`env -u SPECIE_FOLD_PROD`).

- [ ] `specie/ci/formal_audit.sh`
  - [ ] `plain_lane` and lane roster lines 71-143 — Any exit other than 0 or a declared CONDITIONAL is a FAIL, and differential lanes must print evidence lines, so a silent lane cannot pass.
  - [ ] `lean_lane` / `adjudicate_queue` lines 177-232 — A queued lane needs rc 0 and `VERDICT: GREEN`; a missing `.rc` file counts as FAIL.
  - [ ] verdict and evidence lines 246-306 — Checks the source did not change during the run and the verdict matches counters; plain lanes are not listed in `passed_lanes`, and the script runs only at prelaunch.

- [ ] `specie/ci/formal_audit_production.sh`
  - [ ] production lanes lines 44-70 — Reports rc 2 as NEVER RAN rather than PASS, but the tier is explicitly non-gating and not called by `release.sh` or `prelaunch.sh`.

- [ ] `specie/ci/change_plan.py`
  - [ ] `load_map()` / `main()` circuit routing — decides from `ci/test_map.txt` whether a change stops for `ci/circuit.sh` (rebake) or runs ordinary tests; first matching prefix wins.
  - [ ] `check()` — the `--check` lint that fails when code has no map line or a line selects nothing; it does not check that soundness-relevant paths route to `circuit`.

- [ ] `specie/ci/test_map.txt`
  - [ ] Prefix routing lines — `prover/fold/` routes to `circuit`, but `prover/validity/` (block AIR and components the fold wraps) routes to `cmd:prover-fast`, and `node/consensus/` routes to `cmd:fallback`; per `docs/changes.md`, whether an AIR edit is a circuit change is "the author's call", so an AIR edit can land without a rebake or key rotation.

- [ ] `specie/ci/release_scope.py`
  - [ ] `RELEASE_TREES` — the trees whose git object IDs the release record hashes; it omits `docs`, although `docs/spec/verifier-profile/release-common.bin` is compiled into the release verifier via `include_bytes!` (`pipeline.rs` `canonical_batch_burn_common()`) and `docs/spec/verifier-profile.json` feeds the generated pin headers.

### ci — pin, freshness and integrity checks

- [ ] `specie/ci/check_vk_fresh.sh`
  - [ ] whole script — re-derives both production fold VKs with `gen_fold_vk` and compares them with the committed `conformance/*/fold_vk.{json,bin}`; the only check that the compiled-in pins match the current circuit source.

- [ ] `specie/ci/check_genesis_network_pins.py`
  - [ ] `check()` — CI check that the fold circuit's baked genesis pins agree with the node's chain parameters and that base fixtures use the regtest pin.

- [ ] `specie/ci/constants_equivalence.sh`
  - [ ] whole script lines 1-27 — Regenerates `consensus_constants.json` from the in-tree prover (`gen_conformance --constants-only`) and the C++ header from it, failing on any difference; it is referenced only from `ci/README.md` and is not invoked by `gate.sh`, `node-gate.sh`, `prover-gate.sh` or `release.sh`.

- [ ] `specie/ci/check_wrap_matrix_fresh.sh`
  - [ ] triple compare lines 24-35 — Compares the pinned blowup/queries/PoW with `PROD_*` constants in `config.rs` without rerunning the wrap mutation matrix, so a wrap-verifier source change keeping the triple passes.
  - [ ] `evidence_hash` lines 36-44 — Drift is only a note unless `--strict` (prover-gate does not pass it), and an import failure leaves the hash empty and silently skips the check.

- [ ] `specie/ci/wrap_matrix_evidence.pin`
  - [ ] evidence record lines 19-29 — Hand-maintained record (profile 4/57/16, head, evidence hash, 16/16 rows, 0 survived); with no wrap-verifier rows in `binding_coverage.tsv`, this and `mutants_fold_wrap` are the only mutation evidence for in-circuit verifier bindings.

- [ ] `specie/ci/check_wrapper_derived_fresh.py`
  - [ ] `PINS` / `BASELINE` lines 41-79 — 7 of 8 fixtures carrying a `*_vk_commit` are baselined stale against the current wrapper; only `node/test/fixtures/release_accept.json` is claimed fresh, based on a hand-entered wrapper digest.
  - [ ] `main` lines 131-230 — Fails on unpinned definers, changed bytes, unbaselined staleness or a baselined fixture becoming fresh, and fails safe when blind; compares only `fold_vk.bin` digests without recomputing any `vk_commit`, and runs only in formal-audit/Lean checks, not `gate.sh`.

- [ ] `specie/ci/vendor_integrity.sh`
  - [ ] `vendored_files` lines 17-31 — Pinned surface is consensus headers, conformance JSON, VERSION, both `fold_vk.{json,bin}` and aggregate KATs; `node/src/consensus/fold/*` (including `fold_vk.gen.h` and `aggregate_verifier_fold.cpp`) is not pinned.
  - [ ] verify and reverse check lines 51-64 — Compares `git hash-object` with the manifest and fails on unpinned files; `--regen` (lines 33-42), called automatically by `rebake_land.sh`, rewrites the manifest from disk, so it catches drift but is not an independent derivation.

- [ ] `specie/ci/vendor_pin.manifest`
  - [ ] fold VK and KAT blob pins lines 53-65 — Blob hashes for both networks' `fold_vk` and aggregate KATs; `aggregate_kats/vk.bin` has the same blob as `fold_vk.bin`, so the KAT VK is the pin itself.

- [ ] `specie/ci/consensus_pin_surface.txt`
  - [ ] header list lines 1-27 — Consensus headers feeding vendor integrity; contains no fold-verifier glue or generated VK header.

- [ ] `specie/ci/prover_pin.sh`
  - [ ] tree compare lines 62-81 — Compares `HEAD:prover/validity` with the pinned tree and requires a clean tree; `prover/fold` (the in-circuit verifier) is outside the pin.
  - [ ] `--regen` lines 45-58 — Records the current tree with no verification; invoked automatically by `circuit.sh finish`.

- [ ] `specie/ci/prover_pin.manifest`
  - [ ] pin record lines 3-5 — Tree and commit hash for `prover/validity` only.

- [ ] `specie/ci/check_conformance_stamp.py`
  - [ ] source vs VERSION lines 36-59 — Requires `EXPORT_VERSION`, `SPEC_VERSION` and `RULES_VERSION` in Rust source to equal `conformance/VERSION`; a regex that stops matching fails.
  - [ ] artifact stamps lines 60-88 — Checks version-string consistency only; unstamped artifacts such as `fold_vk.json` are counted but not checked.

- [ ] `specie/ci/check_spec_artifact_pins.py`
  - [ ] `run` lines 32-62 — Re-hashes every `path`/`sha256` entry in `spec-artifacts.json` (including both `fold_vk.bin` and `verifier-profile.json`) and fails when there are no pins.
  - [ ] `--selftest` lines 65-81 — Three mutation controls; nothing in any gate, workflow or self-test calls this script.

### ci — seam, weld, binding-coverage, reject/outcome and negative-control checks

- [ ] `specie/ci/check_test_seams.py`
  - [ ] `SEAM_DEF` / `GUARD_DEF` patterns and the two-half check — requires every `*_for_test` / `*_forge` seam in `prover/validity/src` and `specie-fold/src` to sit behind a test-only cfg and have no non-test caller; coverage is limited to names matching these regexes (e.g. `corrupt_*` flags or `testkit` functions are not matched).

- [ ] `specie/ci/check_fold_weld_faithfulness.sh`
  - [ ] `MARKERS` loop lines 11-29 — `grep -rqF` for 8 rejection-message strings anywhere under `specie-fold/tests`; does not run tests or check which test contains the string (a comment satisfies it).
  - [ ] doc existence lines 31-32 — Checks only that `bridge-fold-bindings.md` exists.

- [ ] `specie/ci/check_pow_weld_completeness.sh`
  - [ ] `MUST_WELD` / `waiver_reason` lines 14-22 — Lists the header fields that must be welded in-circuit and waives `PAYLOADROOT` (light-client payload acceptance), so payloadRoot binding is never checked.
  - [ ] per-field loop lines 26-41 — Requires a `PW_OFF_<f>` constant and a textual `pow_words[...PW_OFF_<f>]` reference in `canonicity.rs`, without checking that the reference is constrained.

- [ ] `specie/ci/check_stateless_seam.sh`
  - [ ] stateless grep lines 16-22 — Greps `fold_core.rs` for `self.(tree|ring|reg|null|matured_buf)`; chain state reached under any other name passes.

- [ ] `specie/ci/check_binding_coverage.py`
  - [ ] `check_registered` lines 50-70 — Checks that a marker, connect or helper string is present in source (comments stripped only for connect/helper).
  - [ ] `gated_files` lines 90-100 — Treats any `--test name` text in prover-gate.sh or its helpers as gated regardless of tier or `GATE_HEAVY`.
  - [ ] `main` tiers lines 230-322 — Missing execution or mutation evidence is reported, not a failure; only contradictions fail, and the script runs in self-tests and release assembly, not `gate.sh`.

- [ ] `specie/ci/binding_coverage.tsv`
  - [ ] fold-bridge-carried rows 36-39 — Row 39 (`bd_in == ZERO12`) has no executed or mutation evidence (closed by analysis).
  - [ ] fold-step-pi rows 40-53 — Class-slot VK BAKED (row 50) and rows 46, 52, 53 have no mutation evidence, and the registry has no rows for the wrap verifier or aggregate PI binding.

- [ ] `specie/ci/check_kat_independence.sh`
  - [ ] family listing lines 14-25 — Excludes `fold_vk`, `consensus_constants` and `rebake_provenance`, so the VK pin has no independent-consumer requirement.
  - [ ] reference checkers lines 27-42 — Checks that each cited `check_*.cpp` exists and appears in `make -n check` (presence only, not what it asserts).

- [ ] `specie/ci/check_outcome_matrix.sh`
  - [ ] variant inventory lines 10-39 — Requires every wrap/release/register/registry error variant name to appear in `gate-outcomes.md` and cited `.rs` files to exist; a name inventory only.

- [ ] `specie/ci/check_reject_completeness.sh`
  - [ ] FOLD manifest lines 40-48 — Classifies `AggregateInvalid`, `AggregatePiMismatch` and `MissingAggregate` as FOLD, exempting them from the native export check.
  - [ ] negative controls lines 117-134 — Carries its own three mutation controls, so it cannot pass vacuously.

- [ ] `specie/ci/reorg_effect_matrix.sh`
  - [ ] `src_cells` / `manifest_cells` diff lines 14-36 — Compares `REORG-EFFECT-CELL:` markers in `node/src` with the manifest; an unmarked reorg effect cannot be discovered.
  - [ ] token check lines 38-44 — `grep -qF` for each test token anywhere in the listed test file; does not establish what the test asserts or that it ran.

- [ ] `specie/ci/reorg_effect_cells.manifest`
  - [ ] `agg-cursor` rows lines 11-12 — Point at `aggproof_retain_tests.cpp` with tokens `uncoverable_heavier_branch_causes_no_disconnect` and `cursor_does_not_survive_a_reorg_off_its_branch`; the `reorg-failed-payloads` token (line 14) is prose, not a test name.

- [ ] `specie/ci/negative_controls.sh`
  - [ ] `probe` lines 24-42 — Mutates a file, requires the gate to fail with the expected diagnostic, then restores; a mutation that changes no bytes is VACUOUS.
  - [ ] VK and genesis probes lines 95-103 — Probes only `fold_vk.gen.h` drift and `check_genesis_network_pins --source-only`; no probes for vendor integrity, prover pin, wrap-matrix freshness, pow-weld, stateless seam, reorg matrix, `fold_vk_pin` or the release-profile check, and it runs only from `gate_selftests.sh`.

- [ ] `specie/ci/prover_checks/negative_controls.sh`
  - [ ] `probe` lines 31-42 — Same pattern without an expected-diagnostic check: any non-zero exit, including a crash, counts as going red.
  - [ ] fold-weld, outcome-matrix and KAT-map probes lines 73-91 — Drops a fold-weld marker, adds an untracked `ReleaseError` variant and a phantom checker; negative evidence for those lint scripts only.

- [ ] `specie/ci/prover_checks/test_source_guards.py`
  - [ ] `test_prover_source_pin_checks_tree_and_dirty_source_before_any_build` lines 93-117 — With fake git/cargo shows `prover_pin.sh --source-only` fails on tree drift or dirty source before building.
  - [ ] `test_production_fold_has_no_weak_height_binding` lines 175-209 — Source scan that the production classed step and fold modules contain no field-only `PI_HEIGHT` reconstruction or legacy builder calls, with positive and negative controls.
  - [ ] `test_agg_size_cap_agrees_across_p2p_cpp_rust_and_docs` lines 264-293 — Cross-checks `MAX_AGG_SIZE` across C++, Rust, P2P and docs.
  - [ ] rebake guards lines 315-346 — Text asserts that `rebake.sh` unsets the sample cache and that the rebake stamp excludes outputs and checks reachability.

- [ ] `specie/ci/prover_checks/test_release_profile_scope.py`
  - [ ] scope tests lines 47-64 and 82-122 — Checks that library, config, vendored plonky2 and AIR edits remain pinned by `check_release_profile` and that every `source_overlay` exemption is content-pinned with a sha256 and reason.

- [ ] `specie/ci/prover_checks/test_prover_runner.py`
  - [ ] runner tests lines 70-82 and 241-255 — Show a zero-test batch or a non-zero exit behind a success summary cannot pass, and that `gen_spec_artifacts.check_release_fri` rejects stale-triple or dev-FRI release fixtures.

- [ ] `specie/ci/surface_closure.sh`
  - [ ] section 3 lines 100-197 — File-level closure requiring every fold test file to be gated, opt-in or exempt (`aggproof_rule_e2e` exempt as not a consensus invariant); file counting cannot see tests that return early.

- [ ] `specie/ci/csm_conformance_map.py`
  - [ ] `--check` lines 195-205 — Fails only if an OK-marked MUST in `CSM-STATE-MACHINE.md` (including the coverage-gate invariants) names no test; WARN and unmarked statements pass, and nothing calls the script.

- [ ] `specie/ci/crash_seam_lint.sh`
  - [ ] whole script lines 1-87 — Requires every literal crash-injection label passed to `MaybeKill`/`CrashArmedFor` in `node/src` to appear as a string in node test code and at least ten labels to exist; it shows a test names the crash point, not that recovery from it is correct.

### ci — assertion, panic, thread-safety, lock-order, write-ordering, duplicate-definition and word-width lints

- [ ] `specie/ci/assert_policy.sh`
  - [ ] Embedded compile-database check — fails if any `/node/src/` or `/miner/src/` TU builds with `-DNDEBUG` in Release; Rust crates (where release profiles drop `debug_assert`) and header-only `node/consensus/` code outside those TUs are outside its scope.

- [ ] `specie/ci/check_panic_unwind.sh`
  - [ ] `FILES` loop and canary — greps three Cargo.toml files for `panic = "abort"`; does not inspect RUSTFLAGS, `.cargo/config`, CMake cargo invocations or the vendored crates' manifests, while the `catch_unwind` defence it protects is what maps verifier panics to rejection codes.

- [ ] `specie/ci/thread_safety_live.sh`
  - [ ] Thread-safety gate — checks that `-Werror=thread-safety` stays on and that guarded chainstate sources are not compiled with `-w`; libraries built with `-w` (`specie_consensus`, `specie_storage`, `bitcoin_shell` in `node/CMakeLists.txt` / `cmake/BitcoinShell.cmake`) and state guarded by mutexes other than `cs_main` are outside its proof.

- [ ] `specie/ci/lockorder.sh`
  - [ ] whole script lines 1-53 — DEBUG_LOCKORDER/assert-on rebuild running three integration tests, the `commit_path` unit suite and seven functional tests; described as nightly/pre-release and not invoked by `node-gate.sh` or `gate.sh`, so lock-discipline violations on other paths (release worker, history worker, light serve) are outside its coverage.

- [ ] `specie/ci/durable_write_ordering.py`
  - [ ] whole script lines 1-44 — Textual scan listing `node/src` C++ functions that call at least two named persistence primitives; it does not resolve callees, so writes through helpers (e.g. bridge `Persist` via `PersistBridgeBestEffort`, aggregate-store or history-store writes) are invisible to it.

- [ ] `specie/ci/durable_write_ordering.sh`
  - [ ] whole script lines 1-46 — Checks that the scan output, `ci/durable_write_ops.manifest` and the DURABLE-WRITE-ORDERING table agree one-to-one; it verifies registration, not ordering or crash recovery.

- [ ] `specie/ci/durable_write_ops.manifest`
  - [ ] manifest rows lines 3-8 — The six registered multi-store write functions (`BlockCommit::Connect/Disconnect`, `InvalidateBlock`, `OnReconsiderBlock`, `PersistTxLocations`, `NodeContext::Startup`); aggregate-store and history-archive writers are absent.

- [ ] `specie/ci/namespace_collision.sh`
  - [ ] whole script lines 1-32 — Fails on basename collisions only for namespaces that exist as subdirectories of `bitcoin_shell/`; top-level shell headers such as `bitcoin_shell/chain.h` versus `node/src/chainstate/chain.h` are not compared, so the shared `BITCOIN_CHAIN_H` definition pair is outside its check.

- [ ] `specie/ci/word_width_tripwire.sh`
  - [ ] whole script lines 1-39 — Text grep over first-party `node/src` for 8-limb uint32 buffers, times-four limb strides over single-letter indices and `< 8` limb loops that would truncate a 12-limb Word; strides over longer index names are not matched.
