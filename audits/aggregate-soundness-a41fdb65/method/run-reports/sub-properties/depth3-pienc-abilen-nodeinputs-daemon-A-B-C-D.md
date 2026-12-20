# Sub-property Audit Run: public-input encoding, C-ABI lengths, node verify inputs, prover-daemon client

**Batch**: `security-properties.md` l.137, l.138 (Verifier input handling and node acceptance / Wire-format canonicity and parsing) and l.140, l.141 (… / External aggregate verifier binding)

Static reading only. There are no compilers, cargo or network in this container. Every "would confirm" item below names the test or fault injection that would settle it.

Known and pending (operator), recorded once: the checked-in fold VKs (`fold_vk.gen.h`), `docs/spec/verifier-profile.json` and derived fixtures predate the 23/59/62 recursion-profile raise. I did no work on that mismatch. Every argument below is about the code paths, whichever key bytes end up pinned.

## Items audited
- A (Public-input encoding agreement): the argument closes. Every value the node passes across the boundary was traced through three places: node encoding (C++), ABI decoding and comparison (`abi.rs:verify_aggregate_impl`), and circuit registration (`canonicity.rs:build_cyclic_ivc_canonicity_classed`). Byte order, limb width and limb count agree for genesis root, tip state root, genesis id, id_latest (hashPow), cumulative work, height, network id, root(F_1) and the base-fee limbs. No issue filed.
- B (C-ABI buffer-length binding): the argument closes at the composed boundary, meaning the C++ seam together with the ABI. The Rust exports take header, work, genesis, claim-header, param-word and registration-word pointers with no length. Every in-tree caller checks span sizes first: `AggregateInputsWellSized`, `CheckHistoryReceipt`, `FoldReleaseVerifier::VerifyBatch`, and in the daemon `Rd::take`. Rejecting tests exist for the in-process and daemon wrappers. I recorded this as a fragility and did not file it.
- C (Node aggregate verification inputs): the argument closes. All six node verify sites derive inputs from the node's own `CBlockIndex` and its compile-time pins via `DeriveAggVerifyInputs` / `VerifyAggregateForAncestor`. The peer supplies only the ancestor hash, which is looked up in the index. The ABI then derives network id and root(F_1) itself from that genesis id. No issue filed.
- D (Prover-daemon client verification): partly closes, with one gap that is already filed. The key-pin check happens on connect and on every reconnect, and the daemon verifies under exactly the key bytes it reported. Verify inputs are node-derived and the IPC encoding is checked. Verdict mapping fails closed. The gap: daemon-produced aggregates are stored (and relayed) before any verification. That is the known issue `issues/plausible/producer-stores-and-folds-on-unverified-aggregates.md` (relay half: `aggregate-serving-selects-by-store-presence-not-verification.md`). I did not re-file it.

## Items deferred
- None.

## Items skipped
- None.

## Sub-leaves identified
- Inside A: `Genesis-pin cross-language agreement`. The node's `R_GENESIS_HEX` (per-limb big-endian display hex, reversed by `genesis_roots.h`) and the Rust `network_pins::R_GENESIS_HEX` (raw header bytes) encode the same root. The node's `TESTNET/REGTEST_GENESIS_HASH` (uint256 display hex) reversed equal the Rust `TESTNET/REGTEST_GENESIS_ID_HEX`. Checked by hand (see A, step 6). Holds.
- Inside A: `Base-fee width agreement`. The header carries a u64 base fee as four 16-bit limbs. The circuit forces limbs 2 and 3 to zero. The node caps `BASE_FEE_MAX = 2^32-1`. `BASE_FEE_GENESIS = F_FEE = 2` on both sides. Holds.
- Inside B: `Wrapper-only length contract`. The length contract for the C ABI is enforced only in the wrappers, not in the exported functions. Holds for every in-tree caller (see B).
- Inside C: `Verify-header reconstruction fidelity`. `CBlockIndex::GetBlockHeader()` reproduces all 292 header bytes: all 13 fields are stored, and hashPrev comes from `pprev->GetBlockHash()`. Index entries loaded from disk are keyed by `CDiskBlockIndex::ConstructBlockHash()`, which recomputes the hash from those same fields. Holds.
- Inside D: `Daemon verify-key instance identity`. The bytes the daemon returns for OP_VK on the `.verify` socket are the same `Arc<Vec<u8>>` (`vk_cached`) it passes to `specie_verify_aggregate` for OP_VERIFY on that socket. Holds, assuming the local daemon binary is the honest one.
- Inside D: `Daemon IPC verdict polarity`. Holds (see D, step 4).
- Inside D: `Produced-aggregate verification before store`. Fails. Known issue, not re-filed.
- Inside D: `Producer/verifier independence`. In `-prove` mode the installed `AggregateVerifier` is `VerifierClient`, the same daemon process that produced the aggregate. Its top-height check in `ProduceBundleUpTo` is therefore not independent of the producer. No soundness gap, because the verifier path is the same `specie_verify_aggregate` under the pinned-digest key with node inputs. Recorded as a design note.

## Context loaded
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE; `context/specie/TARGET.md`; the property header and the l.133-166 subtree of `security-properties.md`; `missing.md`.
- code-locations: the whole `node/src/consensus/fold` section (l.5-126), `node_fold_client` / `node_producer_env` (l.136-160), and the `prover/fold` C-ABI / daemon section (l.162-266). Spot-checked `genesis_roots.h` (l.137), `DeriveAggVerifyInputs` (l.525), `network_pins.rs` (l.873-879), `pipeline.rs` (l.1003-1007), `work24.rs` (l.1248).
- spec-statements: `#aggproof-external-verifier-checks` (l.199-201), `#chainagg-public-input-layout` (l.318-321), the block-proof PI table (l.252), `def:powdigest` limb rule (l.139), `rule:forkchoice` work definition (l.189), `#fpsm-verified-only` (l.617-619), `#fpsm-fold-inputs` (l.627).
- failure-modes: l.157-171 (PI layout/encoding, external comparison incomplete, length-less C-ABI pointers), l.404-410 (external verifiers, daemon trust, producer store-before-verify), l.414 (check-use copies).
- Code read:
  - `prover/fold/specie-fold/src/abi.rs` (verify, receipt and release exports)
  - `canonicity.rs` (direct and classed fold PI registration, cum-work carry, network pin)
  - `pipeline.rs` (`id_groups_kb`, `word_bytes12_kb`)
  - `gadgets.rs` (`c_pow_hash_combiner` byte assembly)
  - `network_pins.rs`
  - `server.rs` (`serve_verify`, `serve`, `run`)
  - `prover/validity/src/header.rs` (`deserialize`, `pow_words`, `pow_hash`)
  - `air/work24.rs` header
  - `node/src/consensus/fold/{aggregate_verifier.hpp, aggregate_verifier_fold.cpp, cum_work.hpp, fold_vk.hpp, specie_fold.h, prover_client.{hpp,cpp}, release_verifier_fold.cpp, history_receipt_verifier{.hpp,_fold.cpp}}`
  - `node/src/node/node_context.cpp` (all aggregate-verify call sites: 783-800, 4225-4290, 4360-4400, 4490-4600, 4884-4937, 5200-5280)
  - `node/src/node/init.cpp` 420-560
  - `node/src/chainstate/{chain.h, block.cpp, blake3_pow.cpp (PowHash), chainparams.cpp}`
  - `node/src/consensus/{genesis_roots.h, consensus_constants.h}`
  - `node/src/p2p/net_processing.cpp` AGGPROOF handler
  - `node/test/consensus/{fold_aggregate_kat_test.cpp, prover_client_reconnect_test.cpp}`, grep only, for negative evidence.

## Argument summary

### A — Public-input encoding agreement

Claim, strongest reading: for each value the external verifier binds (`#aggproof-external-verifier-checks`), three things must hold:
- The node's byte encoding, the ABI's decode and comparison, and the circuit's registered limbs denote the same integer or field vector.
- The same holds for header-derived limbs the circuit welds internally: base fee, height and ids.
- No conversion in between is lossy.

The adversary is a prover choosing PI values to exploit any mismatch. "Node comparison" means the node-supplied arguments, because there is no C++ reader of aggregate PIs: grep for PI offsets in `node/src` finds only comments.

1. **Genesis root, PI[0..12).**
   - Node: `RGenesisStateRootBytes()` (`genesis_roots.h:25-40`) turns 12 big-endian display limbs into per-limb little-endian bytes.
   - ABI: `word_bytes12_kb(&pis[0..12]) != *groot_arr` (`abi.rs:139`). `word_bytes12_kb` writes limb i as canonical u32 little-endian at bytes 4i..4i+4 (`pipeline.rs:178-182`).
   - Same layout on both sides. Because the comparison runs on canonical re-encoded bytes, a non-canonical node byte string could never match. The node's value is a pin, so this cannot happen.
   - The circuit registers `initial_root` as 12 field elements (`canonicity.rs:962-964`). Pinning it to R_genesis is known Info `genesis-state-root-not-pinned-in-fold-circuit.md` and outside A.
2. **Tip state root, PI[12..24).**
   - ABI: compares `word_bytes12_kb` against `Header::deserialize(hdr).state_root`, which is the raw 48 bytes at `off::STATE_ROOT` (`header.rs:110-129`).
   - The node serializes `stateRoot` raw (`block.cpp:Serialize`).
   - Circuit: `r_latest == new_root == pow_words[PW_OFF_STATEROOT..]` (`canonicity.rs:900-901, 965-967`). Native `pow_words.root()` takes u32 little-endian per limb and rejects values ≥ p (`header.rs:156-166`).
   - Agrees.
3. **Genesis id and id_latest, PI[24..40) and [40..56).**
   - The ABI uses `id_groups_kb(id)`: group g = `id[2g] | id[2g+1]<<8` (`pipeline.rs:185-187`). That is 16 little-endian 16-bit groups over the raw 32 bytes.
   - The node's gid is `g->GetBlockHash()` copied from `uint256::begin()`. That is the raw Blake3 output, written by `blake3_hasher_finalize(&h, out.begin(), 32)` (`blake3_pow.cpp:98-105`).
   - Rust `pow_hash` returns the raw Blake3 bytes (`header.rs:198-207`). For id_latest the ABI recomputes `hdr.pow_hash` from the node's header (`abi.rs:148-151`).
   - In circuit, `id_groups[g] = le_sum(out[g/2][16*(g%2)..+16])` (`canonicity.rs:927-929`), where `out` is the Blake3 output as eight u32 words of little-endian bits. The PoW comparison reads the same bit convention (byte = 31 - s/8, bit `out[byte/4][8*(byte%4)+7-s%8]`). So group g is bytes 2g and 2g+1 little-endian. This matches `id_groups_kb`.
   - Base case: `id_initial` is welded to `pow_words[PW_OFF_HASHPREV+g]` (`canonicity.rs:1054-1060`), which are 16-bit limbs `u[2i] + 2^8 u[2i+1]` per `def:powdigest` (spec l.139; native `bytes16` `header.rs:150-155`; node `PowWords bytes16` `blake3_pow.cpp:33-37`).
   - Agrees.
4. **Cumulative work, PI[56..72).**
   - Node: `CumWorkBE(nChainWork(A) - nChainWork(genesis))` reverses the `ArithToUint256` little-endian bytes into big-endian (`cum_work.hpp:21-28`).
   - ABI: reverses back to little-endian, then `id_groups_kb` (`abi.rs:152-157`). That gives 16 little-endian 16-bit limbs with limb 0 least significant.
   - Circuit: `cum_latest[g] = low16(cond*inner_cum[g] + work.PI_WORK[g] + carry)` with the carry propagating upward from g=0 and the final carry asserted zero (`canonicity.rs:1072-1082`). `work24` exposes work as "16-bit little-endian groups" (`work24.rs:10, 53`).
   - Spec: "sixteen little-endian 16-bit limbs" (spec-statements l.321). Genesis cumulative work is zero (l.189). The node subtracts the genesis `nChainWork`, and the circuit's base step uses `cond=0`, so cum = work(block 1).
   - Agrees.
   - The work formula itself (node `GetBitsProof` vs AIR `floor(2^256/(T+1))`) is l.145 (Native expected-value fidelity) and outside this batch. A related issue is already filed: `fold-nbits-decode-omits-max-target-bound.md`.
5. **Height, PI[72].**
   - ABI: `pis[72].as_canonical_u32() as u64 != height` (`abi.rs:158`). This is lossless for heights below p, and the circuit bounds height below 2^24 through `c_canonical_msg_word` / `c_bind_height_limbs` (`canonicity.rs:1104-1118`).
   - Node: `(uint64_t)A->nHeight`. The circuit computes `height = cond*inner_height + 1`.
   - Agrees.
6. **Network id (PI[149..151)) and root(F_1) (PI[151..163)).**
   - ABI: `network_of_genesis(gid)` then limbs `[id & 0xffff, id >> 16]` at `NET_OFF_CLASSED` (`abi.rs:160-172`).
   - Circuit: `c_pin_network_from_genesis` uses the same table run through `id_groups_kb`, and `lo = net_id & 0xffff`, `hi = net_id >> 16` (`canonicity.rs:56-97`). `NET_OFF_CLASSED = 149` and `HIST_OFF_CLASSED = 151` match the spec table (l.321).
   - root(F_1): `Frontier::genesis(gid).root` uses `history_w24::id_groups` (same grouping as `id_groups_kb`, `history_w24.rs:32-34`). In circuit, `c_hist_leaf(id_initial)` uses those same groups.
   - Cross-language pin check, done by hand:
     - Node `TESTNET_GENESIS_HASH` "acde58…d0b6" reversed = Rust `TESTNET_GENESIS_ID_HEX` "b6d02895…deac".
     - Node `REGTEST_GENESIS_HASH` "7768b2…e46c" reversed = Rust "6ce4c35f…6877".
     - Node `R_GENESIS_HEX` limb "0b0d385d" maps to bytes `5d 38 0d 0b` = Rust "5d380d0b…", and likewise for the other limbs checked.
   - Agrees. The mainnet row is `None` in Rust, so mainnet fails closed with rc 5 (see out-of-scope).
7. **Base fee.**
   - Header u64 → four 16-bit limbs in `pow_words`, both native (`header.rs:181`, `u16s(base_fee,4)`) and node (`blake3_pow.cpp` `u16s`).
   - Circuit: range-checks those limbs to 16 bits (`canonicity.rs:887-890`), welds them to the block AIR `PI_FEE..+4` (`canonicity.rs:911-917`), asserts limbs 2 and 3 are zero, and exposes `bf_lo` / `bf_hi` (`canonicity.rs` direct 600-603; classed lane analogous).
   - Spec block PI table: "four LE 16-bit limbs, upper two zero" (l.252). Node `BASE_FEE_MAX = 4294967295` (`consensus_constants.h:73`).
   - Genesis parent base fee constants: `BASE_FEE_GENESIS & 0xffff` and `>>16`, with `F_FEE = 2` in both languages.
   - The external verifier does not compare base-fee PIs. They are bound through id_latest = hashPow(header) by spec design (l.272). Agrees.
8. **Failure-mode cross-check (l.157-171).**
   - Layout drift: the layout is asserted at build time (`assert_eq!(off, NET_OFF_CLASSED…)`, `canonicity.rs:1008-1018`), and offsets match the spec table. The fixture drift is the known pending rebake.
   - Lossy conversion: none found.
   - Hard-coded offsets independent of the supplied key: the key is the node's pinned key (C, D), so they are not exploitable.
   - Optional block skipped under a feature flag: `history` is a default feature (Cargo.toml `default = ["history"]`). Feature selection is outside A.

Would confirm (dynamic): `fold_aggregate_kat_test` already checks `CumWorkBE(magic)` against the fixture and rejects wrong cum work, genesis root, height and gid (`fold_aggregate_kat_test.cpp:168-237`). It uses fixture gid and groot, not the node's `RGenesisStateRootBytes()` / chainparams hash. Two additions would close the last hand-checked step: `CHECK(RGenesisStateRootBytes() == fixture groot)`, and a regtest functional run that verifies a real aggregate through `DeriveAggVerifyInputs`.

### B — C-ABI buffer-length binding

Claim: every statement buffer crossing `specie_fold.h` is read only within a length the caller checked against the expected size.

1. **Length-less pointers** in the exports:
   - `specie_verify_aggregate`: header 292, cum 32, groot 48, gid 32 (`abi.rs:83-86`).
   - `specie_verify_history_receipt`: the same plus claim_header 292; path is `48*path_len` with `path_len ≤ HIST_PEAKS` (`abi.rs:262-271`).
   - `specie_accept_batch_release_stateless`: reg_vk_commit, reg_burn_contract, reg_anchor 48 each; param_words 240 (`abi.rs:700-705`). releases_bytes *is* length-checked in Rust: `rb.len() == 4 + n_rel*156` with 1 ≤ n_rel ≤ MAX_BRIDGE_PROOFS (`abi.rs:707-716`).
   - `specie_fold_prove` / `specie_fold_prove_bundle`: header, r_genesis48, genesis_id32.
   - `specie_fold_release_profile_pin`: output buffers of 32 bytes and 8 u32.
2. **Caller checks**, each against the authoritative size:
   - `FoldVerifier::Verify` → `AggregateInputsWellSized` (`aggregate_verifier.hpp:33-39`): `HEADER_BYTES` (292, `consensus_constants.h:30`) = Rust `HEADER_LEN` (`header.rs:18`), and 32/48/32.
   - `ProverClient::Verify` runs the same check before framing (`prover_client.cpp`, `Verify`). The daemon's `serve_verify` / `serve` read exact sizes with `Rd::take(HEADER_LEN|32|48|32)` and `agg_len` (`server.rs:134-157, 283-299`).
   - Receipt: `CheckHistoryReceipt` checks both headers, cum, groot, gid, path ≤ 24 and limb canonicity, and packs exactly `48*path.size()` bytes (`history_receipt_verifier.hpp:89-128`). It is the only caller (`node_context.cpp:5266`; `RealHistoryReceiptVerifier` is a passthrough).
   - Release: `FoldReleaseVerifier::VerifyBatch` checks param 240, regs 48 and releases ≥ 4 (`release_verifier_fold.cpp:28-31`). It is the only implementation behind all three `VerifyBatch` callers (`bridge_state.cpp:683`, `node_context.cpp:2722`, `release_admission.cpp:428`).
   - Produce side: inputs come only via the daemon's `Rd::take`.
   - Profile pin: `got_d` is `std::array<uint32_t, RELEASE_D_RELEASE.size()>`, which is 8 (`release_profile_pin.gen.h:22`).
   - Every node-side source is a fixed-size `std::array` (`AggVerifyInputs`: `HeaderBytes`, `array<uint8_t,32/48/32>`), so the spans are well sized by construction.
3. **Negative evidence:**
   - `fold_aggregate_kat_test.cpp:269-277` checks that `foldverifier_short_gid` and similar inputs give `MALFORMED_INPUT`.
   - `prover_client_reconnect_test.cpp:713-715` checks a 291-byte header and a 47-byte groot give `MALFORMED_INPUT`.
4. **Gap judgement.** The exported ABI itself carries no lengths, so the property holds only because each wrapper checks. That is a fragility: a future or out-of-tree caller of the `cdylib` (for example a light-client or bridge consumer, whose code is not in `targets/`) would have to re-establish the contract. Per AVOIDING-FALSE-POSITIVES §1 there is no in-tree attack path. Failure-modes l.168 and prior runs (`depth1-forkint-repro-guards-wire`, `roots-A-B-C-D-composition`) already record it. Not filed.

Would confirm: build the node under ASan, call `specie_verify_aggregate` directly with a 291-byte heap header, and expect an ASan report. That demonstrates the contract is caller-side. Then grep the final link for any other importer of `specie_verify_*`.

### C — Node aggregate verification inputs

Claim: for every aggregate verification the node performs, these values come from the node's own block index and compile-time pins, never from the aggregate or the peer:
- genesis root
- genesis id
- A's stateRoot, hashPow and height
- cumulative work
- network id
- root(F_1)

Spec: `#aggproof-external-verifier-checks`, l.199-201.

1. **Call sites.** All go through `DeriveAggVerifyInputs(A)` or `VerifyAggregateForAncestor(A)`:
   - startup restore (`node_context.cpp:783-800`)
   - connect-gate coverage scan (4262)
   - peer store and re-adopt (`VerifyStoreAggImpl`, 4517-4572)
   - producer top check (4912-4917)
   - `LatestAggregateTip` (5212-5219)
   - history-receipt tip (5257)
2. **Where A comes from.** A is `LookupBlockIndex(hash)` of the ancestor hash the peer sends (`net_processing.cpp:3361-3395`: only `ancestor` and `agg` are read) or of the node's own active-chain walk. No header bytes, height or work come from the peer.
3. **The values** (`node_context.cpp:4360-4378`):
   - `header = A->GetBlockHeader().Serialize()`. `GetBlockHeader` rebuilds all 13 fields from the index, with hashPrev = `pprev->GetBlockHash()` (`chainstate/chain.h:139-156`). Index entries are created from validated headers (`CBlockIndex(const CBlockHeader&)`). On load from disk they are keyed by `ConstructBlockHash()`, recomputed from the same fields (`chain.h:306-311`).
   - `height = A->nHeight`.
   - `cum_work = CumWorkBE(A->nChainWork - genesis->nChainWork)`.
   - `groot = RGenesisStateRootBytes()`. This is a compile-time pin and the same constant `CreateGenesisBlock` writes into the genesis header (`chainparams.cpp:61-63`).
   - `gid = A->GetAncestor(0)->GetBlockHash()`: the index genesis, which chainparams pins (`consensus.hashGenesisBlock != *_GENESIS_HASH` fails, `chainparams.cpp:160-229`).
4. **Values derived inside the ABI from those inputs** (`abi.rs:137-188`):
   - A's hashPow (`hdr.pow_hash`)
   - network (`network_of_genesis(gid)`, which fails closed for unpinned ids)
   - root(F_1) (`Frontier::genesis(gid).root`)

   None is taken from the proof. The VK is `FoldVkFor(rules_version, m_ring_depth)` from the embedded pin, digest-checked at startup (`init.cpp` `CheckFoldVkDigest`). In daemon mode the inputs are the same node-derived values (D).
5. **Failure-mode cross-check:**
   - "Verifier input derived from the proof or the peer": not present.
   - "Verification inputs derived for the wrong block (any branch)": A may be on a side branch. Which branch the verdict may count for belongs to the coverage sub-properties (l.159). The values still come from the node's index for A.
   - The known issue `aggregate-acceptance-ignores-native-block-verdict.md` covers A being a header-only or natively failed block.

Would confirm: a unit test with a mock `AggregateVerifier` that captures inputs. `prover_client_reconnect_test` / the KAT test use such mocks. Drive `VerifyAndStoreAggregate(hash_of_side_branch_block, agg)` and assert that the captured header, height and cum work equal that index entry's, and that gid equals chainparams genesis.

### D — Prover-daemon client verification

Claim:
- (i) The node checks the daemon's verifying key against its own pin before trusting any verdict, and again after any reconnect.
- (ii) Daemon verification runs the full `specie_verify_aggregate` check set under that key, with node-derived inputs.
- (iii) The node maps daemon replies fail-closed.
- (iv) Daemon-produced aggregates are verified before they are stored.

Adversary: remote provers and peers. The local daemon binary and socket directory are inside the operator's trust boundary (0700 `mkdtemp` dir; connect-mode is refused for `-prove`, `init.cpp:497-499`).

1. **Key pin.**
   - `ConnectVerifySocket` → `CheckVerifyVk`: OP_VK on the `.verify` socket, then SHA-256 compared with `FoldVkFor(RULES_VERSION, m_ring_depth)`. It fails closed when no pin exists (`prover_client.cpp` `CheckVerifyVk`), and a failure sets `m_ok = false`.
   - `RequestResilient` re-runs `CheckVerifyVk` on every verify-socket reconnect, including after `RestartOwnedDaemon`.
   - For production FRI, init also checks the main socket's `PreflightVkDigest` (`init.cpp:470-479`).
   - The verifier is installed only after `daemon_client->ok()` (`init.cpp:463, 499`). A dev-FRI daemon (`-provefri=1`) gets a VK that differs from the production pin, so `CheckVerifyVk` fails and init aborts. This fails closed.
2. **The checked key is the key used.**
   - On the `.verify` socket, OP_VK returns `vk` and OP_VERIFY passes that same `vk` to `specie_verify_aggregate` (`server.rs:122-164`). Both are the `vk_cached = Arc::new((*prover).vk_bytes())` handed to every verify thread (`server.rs:361-381`).
   - So the digest the node checked belongs to the exact bytes deserialized for verification. This rests on the daemon binary being the genuine one; integrity of the daemon binary path is l.333 (failure modes) / the known Info `linked-fold-verifier-not-bound-to-designated-profile.md`.
3. **Full checks with node inputs.**
   - `VerifierClient::Verify` forwards `in.*` from `DeriveAggVerifyInputs` (C).
   - `ProverClient::Verify` frames `u32 rules_version | header[292] | u64 height LE | cum[32] | groot[48] | gid[32] | u32 agg_len | agg`.
   - The daemon parses the same layout (`Rd::u32`, `take(292)`, `u64`, `take(32/48/32)`, `u32`, `take(agg_len)`, `server.rs:136-145`). The u64 is little-endian on both sides.
   - The daemon then calls the same `specie_verify_aggregate`, so the check set equals the in-process path.
   - `rules_version` is ignored by the daemon (single key). Harmless for soundness, because `rulesVersion` is pinned in circuit and bound through hashPow (`canonicity.rs:891-894`).
4. **Verdict mapping.**
   - `verify_frame` puts rc 0/3/4/5 into the data with op status 0. rc 1 and 2 become op-level errors (`server.rs:54-59`).
   - The client returns `VERIFIER_UNAVAILABLE` on transport failure, `op_rc != 0`, a verdict size other than 4, or a verdict outside 0..5. Otherwise it returns the verdict, with only 0 meaning accept (`prover_client.cpp` `Verify`).
   - Responses cannot desynchronize: verify requests are serialized under `m_verify_mu`, and a failed or timed-out fd is closed and replaced rather than read again.
   - Holds.
5. **Verify before store: fails.**
   - `DriveToTarget` calls `env.Commit` on fold rc 0 without verifying (`producer_driver.cpp:62-77`).
   - `ProduceBundleUpTo` verifies only the top height, after all heights are committed, and relays every height whether or not that check passed (`node_context.cpp:4900-4937`).
   - This violates `#fpsm-verified-only` ("MUST NOT store or fold on an unverified aggregate"). Already filed as `producer-stores-and-folds-on-unverified-aggregates.md` (which names this sub-property) and `aggregate-serving-selects-by-store-presence-not-verification.md` (relay). Not re-filed.
6. **Failure-mode cross-check (l.405, l.308, l.414):**
   - "Daemon verification trusted without re-checking the key the daemon actually uses": closed by step 2.
   - "Without the node supplying its own pinned genesis values": closed by step 3.
   - "Startup check on embedded key vs daemon key": closed. Both the embedded and the daemon key are checked against the same pin, at connect and at reconnect.

Would confirm:
- (a) The existing `prover_client_reconnect_test` should be extended with a fake daemon whose OP_VK returns the pinned bytes but whose OP_VERIFY answers 0 for everything. It would document that the guarantee rests on daemon integrity. Expected: accepted. This is a design statement, not a bug.
- (b) A fake daemon replying with op_rc 0 and a 4-byte verdict of 7 should get `VERIFIER_UNAVAILABLE`.

## Issues filed
- None. A, B and C close. D's open gap is the already-filed `producer-stores-and-folds-on-unverified-aggregates.md` (plus `aggregate-serving-selects-by-store-presence-not-verification.md`).

## Unanchored findings
- None.

## Out-of-batch findings / out-of-scope observations
- Mainnet fails closed: the Rust genesis table has `(Mainnet, None)` (`network_pins.rs:20`), while the node pins `MAINNET_GENESIS_HASH` (`chainparams.cpp:35`). Every mainnet aggregate returns rc 5, so blocks above `AGG_LAG` never activate. This is pre-launch liveness, out of scope (node-liveness). It fails closed.
- `rules_version != 1` divergence: the in-process verifier returns `VK_UNAVAILABLE` (2, "local gap, do not penalise"). The daemon path ignores `rules_version` and returns 4 or 5 (reject, possibly `EraseProvablyBadAggregateAt`). Different reject polarity for such headers; acceptance is unaffected. Peer-penalty and liveness only.
- `CheckReleaseProfilePin` sizes the output buffer from `RELEASE_D_RELEASE.size()`, but the Rust side writes exactly 8 `u32` with no `static_assert(RELEASE_D_RELEASE.size() == 8)`. Fragility only. It is local, the generator decides the size, and no attacker is involved.
- `verify_aggregate_impl`'s guard against an all-zero genesis root or id is a `debug_assert!`, compiled out in release (`abi.rs:107-111`). Not exploitable, because the node's values are pins and an all-zero gid maps to no network (rc 5).
- Related, in another audit and outside this batch (l.145): `audits/state-consistency/issues/plausible/duplicate-cblockheader-gethash-definitions-odr.md`. Two `CBlockHeader::GetHash` definitions are linked, and node ids, and therefore `gid`, depend on the Specie one winning.

## Missing from targets
- Light-client and bridge-consumer code that might link `libspecie_fold` directly (already listed in `missing.md`). It is needed to check whether any out-of-tree caller of the length-less exports exists (B).
- The `nightly-2026-10-08` toolchain and a CMake/ASan build, needed for the "would confirm" items above. This is an environment requirement, not a target dependency.

## Items to add to enumeration lists
- **To `security-properties.md`** (children of l.141, Prover-daemon client verification):
  - `Daemon verify-key instance identity — the key bytes the daemon reports on its verify socket are the instance it verifies with, and the node re-checks them against its pin on every (re)connect.`
  - `Produced-aggregate independent verification — an aggregate a node produced is verified with node-derived inputs before store, relay or fold input, by a verifier whose verdict does not depend on the producing process.` This makes the `-prove`-mode self-verification explicit.
- **To `security-properties.md`** (child of l.137): `Cross-language pin agreement — each pinned constant duplicated between C++ and Rust (R_genesis, genesis ids per network, BASE_FEE_GENESIS, BASE_FEE_MAX vs the circuit's zero upper base-fee limbs) denotes the same value under each side's byte-order convention.`
- **To `failure-modes.md`** (under l.160-163):
  - `Duplicated genesis or parameter pins written in different byte-order conventions in two languages (display hex vs raw bytes), agreeing only by convention and with no test comparing them.`
  - `Daemon and in-process verifier paths interpret the same input differently (an ignored ruleset argument, different unavailable/reject codes), so the node's verdict depends on which verifier is installed.`
- **To `code-locations.md`:**
  - `specie/node/src/chainstate/chain.h` `CBlockIndex::GetBlockHeader()` (lines 139-156) and `CDiskBlockIndex::ConstructBlockHash()` (306-311): rebuild the 292-byte header the aggregate verifier binds from index fields; the hash key on load is recomputed from those fields.
  - `specie/node/src/chainstate/blake3_pow.cpp` `PowHash()` (84-108): writes the raw Blake3 output into `uint256`, the byte order `gid` and hashPrev take across the ABI.
  - `specie/prover/fold/specie-fold/src/server.rs` `run()` `vk_cached` (361-381): one `Arc` shared by OP_VK and OP_VERIFY on the verify socket.
- **To `spec-statements.md`:** none new. `#aggproof-external-verifier-checks`, `#chainagg-public-input-layout` and the block-proof PI table cover what the arguments cite.

## Ambiguities / uncertainties
- D(iv) "before storing them": I read it as covering the producer's commit of its own daemon output. That gap is already filed. If the coordinator reads D as covering only verification of *peer* aggregates in daemon mode, D closes fully.
- A, step 3 relies on the in-circuit Blake3 gadget emitting little-endian-bit u32 words in the same order the native byte serialization uses. I checked the convention from the PoW-comparison indexing, not from the Blake3 gadget itself. Gadget correctness belongs to the recursive-gadget sub-properties.
