# Sub-property Audit Run: Block body interpretation agreement, children A-D

**Batch**: `security-properties.md` lines 53-56, the first four children of "Block body interpretation agreement" (line 52).

**Items audited** (aviation-style readback):
- A (Exact, canonical body parse): the argument closes for verdict agreement on node-reachable bodies. Both producer-body parsers and the relayed parser agree on section order, coinbase/matured/release/batch counts, amount bounds, Word canonicity and trailing bytes, and accepted bodies re-serialize byte-exactly. Two gaps, both filed Info: (1) the `n_tx <= 0xFFFF` bound exists only on the C++ side and is masked downstream; (2) the formal/differential assurance covers a legacy decoder, not the one the fold runs.
- B (Relayed and producer framings map to the same block): the argument closes. relayed → `DeserializeBlockBody` → `SerializeProducerBody` → `deserialize_producer_body_batch_v2` is lossless for every record the fold consumes. The uncommitted counts (n_tx, n_rel, m, tx_len) are fixed by strict parsing plus payloadRoot item structure, and the witness sections affect only release-proof acceptance, with the bytes and `b_cnt` hashed into each release leaf.
- C (Transaction wire decode agreement): the argument closes. `ReadTxFrom` (C++) and `parse_tx` (Rust) accept exactly the same bytes and decode the same version, counts, fee_max, expiry, v2 and v3 fields, slots and signature bytes. The signature sub-decoders (`specie_xmss::deserialize` and `xmss_sig::deserialize`) agree field by field.
- D (Coinbase wire-total agreement): the argument closes at the wire level and at the equation level. The producer `emission` field is forced equal to the sum of coinbase amounts on both sides and carries no other effect. That sum must equal emis(h) + Σsec_fee + Σrelease_fee natively (`validate_block`) and in-circuit (ACB final-row identity with signed carry). The coinbase count is 1..MAXCB on both sides. The in-circuit side relies on seg0 being preprocessed-SCB under the pinned class key and on the ERA2/height binding; I cite both here and argue neither (they belong to siblings).

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Relayed-body parse is injective and re-serializes byte-exactly (DeserializeBlockBody ∘ SerializeBlockBody = id)`. The argument closes; see A.3.
- Inside A: `Producer-body parse accept sets agree between C++ DeserializeProducerBody and Rust deserialize_producer_body_batch_v2`. Closes except for the n_tx cap (filed Info).
- Inside A/B: `Formal and differential mirrors of the body decoder target the production decoder`. Gap: they target the legacy decoder (filed Info).
- Inside B: `Uncommitted section counts and tx length prefixes are uniquely determined by the payloadRoot items for any valid body`. The argument closes, relying on tx/release leaf length-disjointness for valid transactions; see B.3.
- Inside C: `XMSS signature byte decoding (length, canonical limbs, leaf-index bound, field order) agrees between node and circuit-side prover`. The argument closes.
- Inside D: `Producer emission field carries no effect beyond equality with the coinbase sum`. The argument closes.

**Context loaded**:
- Code: `node/src/tx/transaction.cpp` (whole file), `node/src/tx/transaction.hpp` (constants, `IsKnownTxVersion`), `node/src/node/producer_body.hpp` (whole), `node/src/node/node_fold_client.hpp`, `node/src/node/node_producer_env.hpp::BlockSegParams`, `node/src/node/node_context.cpp` (`SubmitBlock` size gate, `BlockWireByHash`, GBT body framing, release-template size check), `node/src/rpc/node_rpc.cpp::submitblock` (CompactSize stripping), `node/src/ledger/payload_root.cpp`, `node/src/ledger/sig_scheme.h`, `node/src/ledger/xmss_verify.cpp`, `node/consensus/xmss_w24.hpp::deserialize`, `node/consensus/ledger.hpp` (`emission`, `validate_inner`, `validate`, `validate_block` coinbase section), `node/src/ledger/ledger_abi.cpp`, `node/src/chainstate/block_commit.cpp::Connect` (lines 66-175), `node/src/chainstate/block_prescreen.hpp::TotalReleaseFees`; `prover/validity/src/tx_wire.rs` (whole), `prover/validity/src/xmss_sig.rs::deserialize`, `prover/validity/src/sig.rs::wots_deserialize`, `prover/validity/src/state_machine.rs` (constants), `prover/validity/src/air/block_tx24.rs` (ACB/AOUT accumulators lines 3540-3560, SCB2/PI_HAS2 lines 3340-3347, economics/derive_emission final-row identities lines 3902-3934, preprocessed SCB/IS_SEG1 lines 3236-3260); `prover/fold/specie-fold/src/prove.rs::parse_block_body` (lines 215-410), `fold_core.rs` (lines 340-470, 690-830); `formal/wire/README.md`, `formal/wire/twin_differential.rs`, `formal/wire/wire_rec_patch.py` (grep), `formal/Specie/Block/BodyWireDecode.lean` (grep), `formal/verus/tx_wire/tx_wire_verus.rs` header.
- Spec statements: `#txwire-field-layout`, `#txwire-deser-rejects`, `#txwire-unplaced-relay`, the signature-serialization statement (spec-statements.md line 175), `#bridgelock-wire`, `#register-wire-format`, `#def-payload-items`, `#def-releaseleaf`, `#relayedextra-presence`, `#relayedextra-release-section`, `#relayedextra-witness-section`, `#bodygrammar-coinbase-total`, `#bodygrammar-matured-slots`, `#bodygrammar-exact-parse`, `#rule-bodysize`, `#bodywire-two-framings`, `#bodywire-byte-layout`, `#bodywire-section-rules`, `#bodywire-decode-vs-validity`, `#bodywire-payload-projection`, `#bodywire-uncommitted-counts`, `#blockproof-eq3-fee-split`, coinbase rule (line 571), `#foldprod-boundary`.
- Failure modes: the "Block body interpretation disagreement" subtree (failure-modes.md lines 78-94, all children), the "Coinbase and emission disagreement" lines 164-170, line 20 (signature over a different encoding), line 343 (non-canonical trailing data), line 365 (crash vs reject), line 374 (path subsets).

## Argument summary

### A — Exact, canonical body parse

**Claim (strongest reading).** For every byte string: (i) the node's relayed-body parser `tx::DeserializeBlockBody`, the node's producer-body parser `DeserializeProducerBody`, and the fold's producer-body parser `deserialize_producer_body_batch_v2` give the same accept/reject verdict for corresponding framings, at least on every body whose verdict can affect a block verdict. (ii) Each enforces `#bodygrammar-exact-parse`: section order, count bounds, amount and slot bounds, Word canonicity, no short or long body, no trailing bytes. (iii) Re-serializing an accepted body reproduces the input bytes. Adversary: block producer (relayed bodies) and prover (producer bodies fed to the fold).

**A.1 Section order.** Relayed (`transaction.cpp:621-677`): `u8 n_cb | cb* | u32 n_mat | slot* | u32 n_tx | (u32 len | tx)* | [releases | batches]`. Producer C++ (`producer_body.hpp:85-158`) and Rust (`tx_wire.rs:833-872`): `u64 emission | u8 n_cb | cb* | u32 n_mat | slot* | u32 n_tx | tx* | [releases | batches]`. The two producer parsers use the same order. The relayed order is the same apart from the emission prefix and per-tx length frames (`#bodywire-byte-layout`).

**A.2 Per-field bounds, compared.**

| Field | Relayed C++ | Producer C++ | Producer Rust (fold) | Spec |
|---|---|---|---|---|
| emission | — | `<= MAXCB*A_MAX` and `== Σcb` | `<= MAXCB*A_MAX` and `== Σcb` (u128) | must equal prescribed total (see D) |
| n_cb | 1..MAXCB (2) | 1..MAXCB | 1..MAXCB | 1..MAXCB |
| cb amount / owner | `<= A_MAX`, canonical | same | same | same |
| n_mat / slot | `<= MAXCB`, `< LEDGER_CAPACITY` | same | `<= MAXCB`, `< CAPACITY` | same |
| n_tx | `<= 0xFFFF` | `<= 0xFFFF` | **unbounded** | unbounded in the consensus spec; node spec 0xFFFF |
| tx | `Deserialize` within the length frame (strict) | `ReadTransactionPrefix` (self-delimiting) | `parse_tx` (self-delimiting) | see C |
| release section | absent iff at end of body; `1..=32`; gross `<= MAX_RELEASE_AMOUNT`; idx `< CAP`; 3 canonical Words | same (`ParseBridgeInSections`) | same | `#relayedextra-*` |
| batch section | `1..=4`; `b_cnt 1..=32`; plen `<= 512 KiB` (0 allowed); vlen `<= 256 KiB` (0 allowed); 5 canonical Words; `Σb_cnt == n_rel` | same | same (`deserialize_batch_witnesses`) | same |
| trailing | `r.done()` | `off == size` | `c.i == len` (inside `deserialize_batch_witnesses` when releases are present) | reject |

Constants checked as equal: `LEDGER_CAPACITY = 1<<LEDGER_DEPTH` vs `CAPACITY = 1<<DEPTH`. I did not trace numeric equality of the two depths beyond the existing static_asserts and the block-roots runs. MAXCB = 2 on both sides; MAX_INPUTS/OUTPUTS = 32; A_MAX = 2^32-1; WIRE_SIG_LEN = 7192; MAX_BRIDGE_PROOFS = 32 and MAX_RELEASE_BATCHES = 4 (`consensus_constants.h:87,89`, `registry_w24.rs:28,32`); MAX_RELEASE_AMOUNT = 1e9 (static_assert in `ledger_abi.cpp`); proof and vk caps `1<<19` and `1<<18` on both sides.

Gap A-1 (filed Info, `producer-body-tx-count-bound-only-in-cpp-parser`): the n_tx bound is the only accept-set difference. It cannot reach a verdict, because every valid tx has at least one input (`ledger.hpp:342`) with a full 7,192-byte signature, the fold limits signatures to `<= 512`, and producer bodies reach the fold only as the node's own `SerializeProducerBody`. MAX_PAYLOAD (33.5 MB) does not mask it: 65,536 empty txs is about 1.25 MB.

**A.3 Byte-exact re-serialization.**
- Relayed: `SerializeBlockBody(DeserializeBlockBody(x)) == x`. Coinbase and matured are copied field by field. Each tx frame is `len | bytes`, where `Deserialize` consumed exactly `len` bytes and `Serialize` writes the same fields in the same order (`sig_len := sig.size()`, which equals the parsed `sig_len`), so the frame reproduces. The release section is emitted iff `releases` is non-empty, which matches the parse rule (an absent section only at end of body, and `nrel >= 1` when present). The batch section is reproduced field by field, including zero-length proof/vk. One-to-one.
- Producer (C++ and Rust): the emission is re-derived as Σcb, and the parse enforces that equality, so it reproduces too. The rest is as above, without frames.
- The Rust and C++ tx serializers use the same layout (C below), so a body the node produced re-parses to the same records in Rust.

**A.4 Non-canonical Words.** Every 48-byte Word field (cb owner, tx owner/salt, v2 chain_id/dest/nonce, v3 four param Words, release chain_id/dest/nf, batch params) is checked per limb `< p` on all three parsers (`IsCanonicalWord`; `word_from_bytes_checked_12`). The u32 field scalars (`mint_selector`, `envelope_version`, `staleness_window`) are checked `< p` on both sides. Signature-internal field elements are not checked at body parse on either side. They are checked identically by the signature decoders at verification (C.3).

**A.5 Crash vs reject (failure-modes line 365).** `SerializeBlockBody`/`AppendBridgeInSections` contain `assert`s (assertions stay on in Release per TARGET.md). Their preconditions (n_cb >= 1, 1 <= m <= 4, Σb_cnt == n_rel) are exactly what the parser guarantees, and the node serializes only parsed or locally assembled bodies. The template path `AssembleTemplateBlockBytesWithReleases` validates b_cnt and the sums before serializing (code-locations line 474). No reachable abort found. Rust `serialize()` `expect`s only on version/payload inconsistency, which parsed txs cannot have.

**A.6 Assurance check.** Gap A-2 (filed Info, `formal-body-decoder-correspondence-targets-legacy-net-release-decoder`): the Lean/Aeneas correspondence, the Kani twins and `twin_differential.rs` all target `deserialize_producer_body_with_releases_and_witnesses_v2`. That decoder has no n_cb bound, uses net releases, and pairs witnesses 1:1 with no `b_cnt`. The fold uses `deserialize_producer_body_batch_v2`. The Lean `decodeBody` encodes the legacy grammar (`releases.length = witnesses.length`; coinbase may be empty). Production agreement today rests on the reading above, not on the formal track.

**Conclusion A.** The verdict-level argument closes. The literal "accept exactly the same producer bodies" fails only on the n_tx cap, which is masked downstream.

### B — Relayed and producer framings map to the same block

**Claim.** Every framing in which the node receives or emits a body (P2P `CBlock` with a CompactSize-prefixed body, `submitblock` raw or prefixed, GBT `body_hex`, the durable body store, the producer `block_wire` handed to the fold) yields the same records the fold consumes. Uncommitted counts, length prefixes and witness sections cannot change effects.

**B.1 Framings enumerated.**
- P2P: `CBlock` = 292-byte header plus `m_specie_body` as a CompactSize vector, trailing bytes rejected (code-locations 517-518). `ProcessNewBlock` rebuilds `header || body` and calls `SubmitBlock`.
- RPC `submitblock` (`node_rpc.cpp:939-982`) strips a minimal CompactSize prefix only when its declared length equals the remaining bytes and its first byte is `>= 2`. A valid relayed body starts with `n_cb ∈ {1,2}`. With `fb = 2` it would be stripped only if the body were 3 bytes long, and no valid body is. Bytes `0xFD`/`0xFE` would be `n_cb = 253/254`, which is invalid. So no valid body is misread.
- GBT returns `SerializeBlockBody` (relayed framing), the same framing `submitblock` expects.
- Producer: `BlockWireByHash` = header || `SerializeProducerBody(bb)` where `bb` comes from `GetBlockBody` (node-parsed relayed body). `NodeFoldClient::Fold` sends `block_wire[0..292]` and the remainder to the daemon. The daemon parses it with `deserialize_producer_body_batch_v2` (`prove.rs:274`, `fold_core.rs:371, 775`). All three fold call sites use the same decoder on the same bytes.

**B.2 Lossless mapping.** `SerializeProducerBody` writes every field of `BlockBody` the fold reads: cb (amount, owner), matured slots, each tx via the same `tx::Serialize` used for payload leaves, releases (chain_id, gross, dest, nf, idx), and batches (b_cnt, proof, vk, params). The emission is derived. The Rust decoder reads the same fields in the same order (C.1). Fields the fold derives rather than reads, and that therefore cannot be supplied by framing: coinbase salt (`coinbase_salt_12(h, i)`), release net (`release_net(h, gross)`), mint commitment, chain_id for v3, emission emis(h). Matured preimages come from the bundle, not the body. The body's matured-slot count must equal the bundle's preimage count (`prove.rs:299-302`), and natively it must equal the ring pop count (Connect, code-locations line 29).

**B.3 Uncommitted counts.** payloadRoot items (`payload_root.cpp:63-100`) are cb leaf, matured leaf (count plus slots, always present), one leaf per tx (`Serialize(tx)`), and one 188-byte leaf per release (record plus SHA-256 of `b_cnt|plen|proof|vlen|vk|params`). Not items: n_tx, n_rel, m, tx_len (`#bodywire-uncommitted-counts`).
- tx_len is forced: `Deserialize` must consume exactly `len`.
- The n_tx vs n_rel split is fixed by the items as long as no valid tx leaf can be 188 bytes. A valid tx has at least one input with a full signature, so its length is at least 19 + 7,304 + 108 > 188. A 0-input tx is never valid natively. A valid tx leaf is therefore never confused with a release leaf (the static assert `kMinCanonicalTxWireBytes > kReleaseLeafBytes` encodes this).
- The batch partition is fixed because each release leaf hashes its batch's encoding *including* `b_cnt`. Leaf 0's hash fixes batch 0's `b_cnt`, which fixes the start of batch 1, and so on. Two partitions with equal leaves would need a SHA-256 second preimage.
- The witness bytes reach effects only through release-proof verification (`BridgeState::ApplyBlock` natively; `accept_batch_release_self_cert` and the bridge aggregate in the fold), and they are committed through the leaf hash. Pruning after coverage is allowed by `#def-releaseleaf`, and the fold never sees pruned bodies because `BlockWireByHash` serializes what `GetBlockBody` returns.

**B.4 Body size.** `rule:bodysize` measures the *producer* body. The node checks the *relayed* body (`SubmitBlock`, `node_context.cpp:2791`) and the producer-assembly path checks its own estimate (`node_context.cpp:5674`). relayed = producer − 8 + 4·n_tx. The two measures differ, but the maximum class-bounded block (≤ 512 signatures ≈ 3.7 MB plus ≤ 4 × 768 KiB witnesses) is far below 33,488,896, so the difference cannot change a verdict. Recorded as a safe-by-margin observation, not filed.

**Conclusion B.** The argument closes. The remaining question, whether the body the fold proves is the body bound by `payloadRoot` (`GetBlockBody` reads the on-disk body without re-checking payloadRoot, code-locations 480), belongs to sibling line 57 and is not argued here.

### C — Transaction wire decode agreement

**Claim.** For every byte string, C++ `ReadTxFrom` (via `Deserialize`/`ReadTransactionPrefix`) and Rust `parse_tx` (via `deserialize`/body decoders) agree on accept/reject and decode identical (version, n_in, n_out, fee_max, expiry, v2 lock fields, v3 RegParams, per-input amount/owner/salt/idx/sig bytes, per-output amount/owner/salt/idx). Signature bytes decode identically in the verifiers.

**C.1 Field-by-field comparison** (`transaction.cpp:245-321` vs `tx_wire.rs:324-383`):
- version ∈ {1,2,3}: `IsKnownTxVersion` vs the explicit check. Same.
- n_in, n_out (u8) `<= 32` each. 0 is allowed at parse on both sides and rejected natively by `validate_inner`/`validate` (tx-shape sibling).
- fee_max `<= A_MAX`; expiry `<= A_MAX`. Both.
- v2: `n_out == 1` checked before the blob; chain_id canonical; a_lock `<= A_MAX`; mint_selector `< p`; dest and nonce canonical. Same order and same accept set.
- v3: `n_out == 1`; burn_contract, anchor_genesis, recovery_rule, release_vk_commit canonical; envelope_version and staleness_window `< p`. Same.
- input: amount `<= A_MAX`, owner/salt canonical, idx `< CAPACITY`, sig_len `<= 7192`, then sig bytes. Same accept set. The check order differs (Rust checks the amount before reading the owner), but any rejection in either order is a rejection.
- output: amount, owner, salt, idx with the same bounds.
- Serializers: C++ `Serialize` and Rust `try_serialize` write the same layout, so round-trips across languages are the identity on accepted bytes.

**C.2 Exactness.** `Deserialize`/`deserialize` reject trailing bytes. The body decoders use the self-delimiting prefix forms, followed by an exact-end check for the whole body.

**C.3 Signatures.** Both parsers accept `sig_len < 7192` (the spec requires exactly 7192; see the out-of-scope note). Both verifiers then require exactly 7192: native `VerifyXmssSig` (`sig_len != kXmssSigBytes → false`) and fold `xmss_sig::deserialize` (`buf.len() != XMSS_SIG_BYTES → None`). Field order is sigma[CHAINS] Words, kp[KP] u32, auth[H] Words, leaf_index u32, kp_tree[XKP] u32 on both (`xmss_w24.hpp:224-266`; `xmss_sig.rs:56-88` + `sig.rs:74-94`). All limbs and scalars `< p` on both sides, and `leaf_index < 2^H` on both. The accept sets are identical.

**C.4 Version-specific derived values** (mint commitment, chain_id via `RegParamsChainId` vs `RegParams::chain_id`, digest) are decoded from identical fields. Digest and domain agreement is the "Signing-digest agreement" sibling. I note that the fold uses `trace_signing_domain()` (thread-local) where the node uses `domain_limbs(network_id, height)`; not argued here.

**Conclusion C.** The argument closes.

### D — Coinbase wire-total agreement

**Claim.** The producer body's `emission` field, the coinbase count and the coinbase amounts are checked against the prescribed total `emis(h) + Σsec_fee(tx) + Σrelease_fee(a, h)` identically, so a body passes on one side iff it passes on the other (`#bodygrammar-coinbase-total`, coinbase rule line 571, `#blockproof-eq3-fee-split`).

**D.1 Emission field.** The relayed body has no emission field. The producer body's field is written as Σcb (`producer_body.hpp:41-44`; `tx_wire.rs:283`) and both parsers require `emission == Σcb` and `<= MAXCB*A_MAX`. The fold then discards it (`_coinbase_total`, `prove.rs:274`) and uses `emis(h)` (`prove.rs:277`). So "emission == prescribed" is equivalent on both sides to "Σcb == prescribed". The field has no other effect and is excluded from payloadRoot (the cb leaf is `n_cb | outputs`). The reject reason differs from the spec's `BodyMalformed` (natively `CoinbaseWrongEmission`), but accept/reject is the same.

**D.2 Native equation.** `BlockCommit::Connect` → `specie_ledger_check_block_view` → `specie_core::validate_block` (`ledger.hpp:612-614`): `cbsum == emission(h) + sec_fees + total_release_fees`, with `required <= MAXCB*A_MAX`, computed in `__int128`. `total_release_fees = Σ specie_release_fee(h, gross)` only when `h > AGG_LAG` (`block_prescreen.hpp:53-59`). Releases at `h <= AGG_LAG` are rejected earlier by prescreen and in the fold (`prove.rs:279-282`), so the gating is consistent. Count: `1 <= n_cb <= MAXCB` at parse and again in `validate_block`. Amounts `<= A_MAX`; salt derived; zero-commitment check (negligible).

**D.3 Circuit equation.** In `BlockAir` with `economics && derive_emission` (set by the fold: `fold_core.rs:831`), the final-row identity `ACB_lo − em_lo − sec_lo − rel_lo = kc·2^16` and `ACB_hi − em_hi − sec_hi − rel_hi = −kc` holds, with `kc` a 12-bit value offset by 2048 (`block_tx24.rs:3902-3916`). `em` is constrained to `Σ_k ERA2_k·(EMISSION_INITIAL >> k)` (lines 3922-3933). `ACB` accumulates the 16-bit limbs of segments marked `SCB` (preprocessed, seg 0) or `SCB2` (seg 1, constrained boolean, `SCB2 = PI_HAS2` at seg 1, and seg 1 only) (lines 3340-3347, 3553-3561). So the in-circuit coinbase is 1 or 2 outputs, with the count exposed via `PI_HAS2`. The fold separately rejects counts outside 1..MAXCB (`fold_core.rs:729-733`) before proving. Carry range: lo-limb sums are at most about (2 + 512 + 32)·65,535 / 2^16 ≈ 546 < 2048, so the carry cannot wrap. Totals up to `MAXCB·A_MAX` are representable.

**D.4 Dependencies cited, not argued here.** (a) Seg 0 is the coinbase under the designated class's preprocessed commitment. `BlockAir.ops` is built from the body's segments and maps a second `CoinbaseInsert` to `OutputInsert` for the preprocessed trace (`fold_core.rs:827-828`). Whether the pinned VK fixes `SCB` at seg 0 is a VK-pin question (aggregate/class siblings). (b) `ERA2` one-hot is bound to the authenticated height (height/emission siblings). (c) The per-tx `SEC` and per-release `RELF` limbs equal the native sec_fee/release_fee (fee siblings). With those as given, the D argument closes.

**Conclusion D.** The argument closes at the wire level and at the coinbase-total equation level, with dependencies (a)-(c) stated.

## Issues filed
- `/workspace/audits/native-circuit/issues/plausible/formal-body-decoder-correspondence-targets-legacy-net-release-decoder.md` (Info)
- `/workspace/audits/native-circuit/issues/plausible/producer-body-tx-count-bound-only-in-cpp-parser.md` (Info)

## Unanchored findings
- None.

## Out-of-batch findings (bear on the main property, belong to sibling sub-properties)
- Line 57 (Body committed by header is body proved): `BlockWireByHash` serializes whatever `GetBlockBody` returns, and the on-disk lookup does not re-check payloadRoot (code-locations line 480). The fold also never binds payloadRoot. In addition, a block whose body contains no-segment transactions (0-in/0-out) yields the same in-circuit transition as the body without them, so the aggregate cannot distinguish bodies that differ only in such transactions. The node rejects them (`MalformedNoInputs`), but any proof-relying path that does not re-run the native body checks would accept the header. Suggest the line-57 dispatch check this explicitly.
- Line 61 (tx shape, zero-input txs): both parsers accept n_in = 0 / n_out = 0. Natively `validate_inner`/`validate` reject them. In-circuit, an empty tx contributes no segment and only a `txfe` entry. Whether the circuit (or the fold) rejects a 0-in tx, or simply cannot see it, should be argued under tx-shape agreement.
- Signing domain: the fold's `parse_block_body` signs over `trace_signing_domain()` (thread-local), not an explicit (network, height). Belongs to the signing-digest agreement sibling.

## Out-of-scope observations (not filed)
- Both parsers accept `sig_len < 7192`, while `#txwire-field-layout` and the signature statement say a parser MUST reject a different length. This is shared by both sides and masked by both verifiers, so it is not a native/circuit disagreement.
- `BLOCK-BODY-WIRE-FORMAT.md` says n_cb is parsed as 1..MAX_OUTPUTS and limited to MAXCB at connect. The code limits it to MAXCB at parse. Documentation drift with no verdict effect.
- The `formal/verus/tx_wire` header states `proof_len <= 2^21`, while the code uses `1 << 19`. Documentation drift in a legacy-decoder proof.
- The node checks MAX_PAYLOAD on the relayed body size while the spec defines it on the producer body. Unreachable at current parameters (see B.4).

## Items to add to enumeration lists
- **To `security-properties.md`** (under line 53): `Formal and differential mirrors of the body decoder (Lean decodeBody, Aeneas/Kani twins, twin_differential) target the decoder the fold actually runs (deserialize_producer_body_batch_v2)`.
- **To `failure-modes.md`** (under "Block body interpretation disagreement"): `Formal or differential correspondence proved against a legacy decoder (net releases, 1:1 witnesses, no coinbase-count bound) while production uses a different batch decoder`; `Parse-level count bound (n_tx) enforced by one codec only, with agreement depending on downstream tx-shape rules`; `Payload-leaf kind disambiguation (tx vs release) relying on validity of signatures rather than on parse-time length checks`.
- **To `code-locations.md`**: `formal/wire/twin_differential.rs` (differential against the legacy decoder); `formal/wire/README.md` and `formal/wire/wire_rec_patch.py` (scope of the wire attestation); `formal/Specie/Block/BodyWireDecode.lean::decodeBody` (legacy 1:1 grammar); `prover/validity/src/tx_wire.rs::deserialize_producer_body_with_releases_and_witnesses_v2` (legacy decoder, formal target only); `node/src/rpc/node_rpc.cpp::submitblock` CompactSize-prefix stripping (lines 952-978); `prover/validity/src/air/block_tx24.rs` ACB/SCB2/PI_HAS2 constraints (lines 3340-3347, 3553-3561) and the coinbase-total final-row identity (3902-3916).
- **To `spec-statements.md`**: none new; `#bodygrammar-exact-parse`, `#bodywire-uncommitted-counts` and `#blockproof-eq3-fee-split` already cover what I cited.

## Missing from targets
- None needed. The Lean/Aeneas generated translation and `integration/expected_theorems.txt` exist but were not built (no toolchain).

## Ambiguities / uncertainties
- "Both sides accept exactly the same producer bodies" (A): I read "both sides" as the node's C++ producer parser and the fold's Rust parser, plus the relayed parser under the framing map. On the literal reading A fails on the n_tx bound. On the verdict reading it holds. I filed at Info.
- D's in-circuit side relies on the VK pin fixing seg 0 as `SCB` and on the ERA2/height binding. If a future dispatch finds either pin weak, revisit D.
- Tests or harnesses that would confirm each item: (A) a cross-language codec fuzzer comparing `DeserializeProducerBody` and `deserialize_producer_body_batch_v2` on mutated `producer_body_kats`/`parse_boundary_kats` bodies, plus an n_tx = 65,536 boundary case; (B) a property test that `deserialize_producer_body_batch_v2(SerializeProducerBody(DeserializeBlockBody(x)))` reproduces the same records as `DeserializeBlockBody(x)` for every `parse_boundary_kats` accept case; (C) running `conformance/tx_kats.json` mutants through both `tx::Deserialize` and `tx_wire::deserialize`; (D) fault injection setting the producer emission field to Σcb ± 1 (both parsers must reject), and a block with Σcb = prescribed ± 1 through `validate_block` and the BlockAir prover (both must reject).
