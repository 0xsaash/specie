# Sub-property Audit Run: depth-4 leaves: upstream advisory coverage, independent normative reference, framing and size, canonical encodings

**Batch**: `security-properties.md` l.50, l.132, l.135, l.136 (four depth-4 leaves; primary focus `verifier-input-handling-and-node-acceptance/wire-format-canonicity-and-parsing`)

Items audited:
- A (Upstream advisory coverage): partially established. All six recorded dispositions (GHSA-m23j, -3g92, -hj49, -vrmm, -f69f, -vj64) hold in code, natively and in the wrap circuit. Completeness of the advisory list cannot be shown from in-tree evidence (no source, cutoff or upstream export), and the GHSA-hj49 "unreachable" verdict rests on an unasserted no-lookup invariant (true today: `luts.len() == 0` in all pinned commons). Info issue filed: `advisory-dispositions-unanchored-and-lookup-unreachability-unasserted`.
- B (Independent normative reference for shared definitions): gap. The width-24 consensus Poseidon2 is anchored to an upstream (Sage-derived) KAT and a derived-diagonal criteria test. The width-16 proof-system Poseidon2 is checked only against vectors generated from its own constant table, and the degree-8 challenge-field constants have no test. All current values are correct by first-principles check. Info issue filed: `poseidon2-w16-and-degree8-extension-constants-have-no-independent-reference`.
- C (Framing and size checks): argument closes. Every untrusted aggregate, wrap proof or VK, release batch, body release section, receipt and bundle is size-capped, and where the format has one its magic and version are checked, before any proof parsing (Rust `encoding.rs:decode_aggregate`, `vk.rs`, `screen.rs`, `bundle.rs:decode_envelope`; C++ `release_batch.cpp:DeserializeUnplaced`, `transaction.cpp:ReadBridgeInSections`, `witness_bundle.cpp:DecodeWitnessBundle`, `net_processing.cpp` AGGPROOF and RELBATCH).
- D (Canonical field and hash encodings): argument closes. plonky2 objects go through decode-then-re-encode byte equality (`decode_proof_canonical`, `decode_verifier_only_canonical`). Every hand-rolled codec (C++ and Rust) rejects limbs >= p and trailing bytes and has a single encoding per object.

Items deferred:
- none

Items skipped:
- none (the known pending rebake of fold VKs, verifier profile and fixtures for the 23/59/62 raise is recorded once here as known; the lookup-count scan in A was run on those stale artifacts and the conclusion is stated with that caveat)

**Sub-leaves identified**:
- Inside A: `Advisory-disposition fidelity (native)`: holds for all six.
- Inside A: `Advisory-disposition fidelity (in-circuit replay)`: holds (m23j, f69f, vrmm, 3g92 replayed or fixed by the pinned circuit shape).
- Inside A: `Unreachability invariants asserted`: gap (no assertion of `luts.is_empty()` on production circuits or pins).
- Inside A: `Advisory list completeness (Plonky3, plonky2, both Telos forks, dated cutoff)`: not settleable in-tree; filed as a verification gap.
- Inside B: `w24 consensus hash anchored externally`: holds.
- Inside B: `w16 proof-system hash anchored externally`: gap.
- Inside B: `w16 internal-matrix criteria checked`: gap (values correct, untested).
- Inside B: `Degree-8 extension constants checked`: gap (values correct, untested).
- Inside B: `Gate semantics anchored`: holds only transitively. The Poseidon2KoalaBear gate is anchored to w16 (unanchored), `c_perm24` to w24 (anchored), and the subext gates to p3 degree-8 arithmetic (shared constants).
- Inside C: `Size cap before parse`: holds for all object types.
- Inside C: `Magic/version before parse`: holds (SAGG/0x01; SWBN/1; release envelope version through the CFG param word, before proof decode).
- Inside C: `Element counts against expected shape`: holds (aggregate PI count = pinned common via plonky2 `validate_proof_with_pis_shape`; release PI count exactly 57; release records exact `4 + 156n`; receipt path exactly k; bundle counts bounded; flag-2 count >= 2).
- Inside D: `Limb canonicity`: holds.
- Inside D: `Byte-exact round trip / no trailing bytes`: holds.
- Inside D: `Optional/conditional fields have one encoding`: holds (bundle flags 0/1/2; body release section absent vs non-empty, with a present zero-count section rejected).

**Context loaded**: `security-properties.md` (full); `TARGET.md`; code-locations for `node/src/consensus/fold/*`, `specie-fold/src/{abi,encoding,vk,screen,bundle,server,native,wrap,sample_cache}.rs`; failure-modes §"Vendored proof-system fork…" (l.148-155), §"Checks that cannot detect…" (l.362-368), §"Aggregate, wrap or release-batch deserialization…" (l.379-391); spec statements `#word-canonical-def`, `#hash-instances-def`, `#envelope-canonical-encoding`, `#aggwire-format-and-limits`, `#aggwire-canonical-proof-bytes`, `#release-pi-count-57-and-encoding`, `#hist-receipt-verification`, `#body-wire-release-batch-section`, `#body-wire-decode-bounds`, `#relayer-abi-release-record-idx`, `#verifier-profile-fri-params`, `#phs-adopt-table`. I also read the vendored code (`plonky3/fri/src/{verifier,two_adic_pcs}.rs`, `merkle-tree/src/mmcs.rs`, `p3-uni-stark/src/verifier.rs`, `koala-bear/src/{koala_bear,poseidon2,extension}.rs`, `plonky2/src/util/serialization/mod.rs`, `hash/hash_types.rs`, `hash/poseidon2_koalabear.rs`, `plonk/validate_shape.rs`), the C++ codecs (`tx/release_batch.cpp`, `tx/transaction.cpp`, `consensus/fold/{witness_bundle.cpp,history_receipt_verifier.hpp,prover_client.cpp}`, `chainstate/aggregate_store.cpp`, `p2p/net_processing.cpp`, `rpc/light_serve.cpp`), and the KAT/vector tooling (`dump_constants.rs`, `gen_constants.py`, `check_poseidon2_w24_profile.py`, `pq_w24_primitives.rs`, `pq_w24_diagonal_validation.rs`, `poseidon2_dep_independent.rs`, `perm_diff.rs`, `perm24_gadget_vs_native.rs`, `node/consensus/Makefile`, `ci/spec_lint.sh`). Prior run logs were used only to learn which upstream artifacts were missing.

## Argument summary

### A: Upstream advisory coverage

Claim (strongest reading): for every advisory published against Plonky3, plonky2 and the Telos forks the bases derive from, the vendored code either carries the fix or the vulnerable code is unreachable on every production path that verifies untrusted proofs. This covers the native verifiers (node C-ABI, release screen, daemon) and the in-circuit replays that the aggregate relies on.

Steps:
1. Enumerate advisories. The only in-tree list is `prover/validity/vendor/PATCHES.md:48-57` (six rows). It has no source, date or scope, the plonky2 fork's docs have no advisory section, and there is no upstream export or network access. **The argument cannot close here.** This step is a verification gap, not a finding. I did not add advisories from memory, because I cannot verify their IDs or contents here.
2. Disposition fidelity, per advisory, against code:
   - m23j: `fri/src/verifier.rs:35-40` (query and commit-opening counts), `zip_eq` at l.71-74; `two_adic_pcs.rs:385-397` (batch and matrix counts). In-circuit, `wrap.rs:218-222` ties the query count to `fri_params()`. The round loops are fixed by the pinned class circuit.
   - f69f: `verifier.rs:110-112,148`; `native.rs:252-255`; in-circuit a single reduced opening at `trace_log_height` (`wrap.rs:516-524`). Quotient chunks are trace-height (uni-stark split domains).
   - vrmm: `two_adic_pcs.rs:401-413` observes all opened values before `alpha`. `wrap.rs:287-297` uses the same order (trace local/next, preprocessed local/next, quotient), which matches the PCS round, matrix and point order.
   - 3g92: `p3-uni-stark/src/verifier.rs:122-132`, `two_adic_pcs.rs:393-395`, `mmcs.rs:125-130`.
   - vj64: only `DuplexChallenger<_,_,16,8>` is instantiated (`specie-fold/src/config.rs:60,159`, `validity/src/config.rs`). A grep finds no `MultiField32Challenger`, `SerializingChallenger` or `HashChallenger` outside the vendored Plonky3 crate.
   - hj49: no production `add_lookup_table*`; the vendored callers are `#[cfg(test)]` (`recursion/recursive_verifier.rs:209`). The aggregate VK is the pinned one, the release common data is frozen (`verify_supplied_wrap` never takes common data from the submitter), and the daemon uses its baked VK. A byte scan of `fold_vk.bin` (mainnet and regtest) and `release-common.bin` shows `num_lookup_polys = num_lookup_selectors = luts.len() = 0`. **Gap**: nothing asserts this. The only check is the dev sample cache (`sample_cache.rs:169`), and `SpecieGateSerializer` still decodes `LookupGate`/`LookupTableGate`.
3. Failure-mode cross-check: "fixed natively but not in the in-circuit replay": no instance among the six. "'Not reachable' relying on a configuration invariant": hj49 relies on one, holds today and is unguarded (filed). "Upstream fix to a native-only check not mirrored in the native replay": `native.rs` mirrors f69f; the replay is witness generation only.

Verdict: dispositions hold. Coverage completeness is unproven, so this is reported as audited with a verification-gap issue. The step that would settle it is diffing a dated GHSA export for the four repositories against the table, plus an assertion test (inject a one-row lookup table into a production builder and require the bake to fail).

### B: Independent normative reference for shared definitions

Claim: every hash permutation, gate and constant table used both natively and in-circuit has at least one check against a vector or derivation that does not come from the same constant source the implementations share. Otherwise one shared error would make every copy agree and nothing would catch it.

- Width-24 Poseidon2 (consensus digest, `c_perm24`): Rust `Consts24::frozen()` matches the profile constants (`check_poseidon2_w24_profile.py` checks the Rust arrays). An independent Python permutation reproduces the upstream Plonky3 `test_poseidon2_width_24_random` vector, which is present in the vendored `koala-bear/src/poseidon2.rs:154-173` and whose comment cites Sage. The Rust test `w24_reproduces_upstream_plonky3_kat` checks the same vector. The diagonal is derived from the published upstream small diagonal and tested for invertibility and non-derogatory minimal polynomial (`pq_w24_diagonal_validation.rs`). C++ `check_poseidon2_w24.cpp` reproduces `permutation_1_to_24`, which the Python checker computes from the externally anchored profile. In-circuit, `perm24_gadget_vs_native.rs` checks `c_perm24` against native Rust, with a negative control. **Closes.**
- Width-16 Poseidon2 (FRI/MMCS/challenger, plonky2 `Poseidon2KoalaBearHash` and its gates): every vector derives from `Consts::frozen()` (`dump_constants.rs`). The C++ table is generated from the JSON, and the Rust/plonky2/C++ cross-checks compare copies of one table. There is no upstream KAT and no matrix-criteria test. **Gap (filed).** First-principles check of today's values: the diagonal equals the documented list, and `M_I` is invertible with a degree-16 minimal polynomial.
- Degree-8 extension constants (`koala_bear.rs:89-103`): shared by p3 `BinomialExtensionField<_,8>` and the plonky2 subext gates. The upstream test macros are instantiated only for degree 4. **Gap (filed).** Today's values are correct: `W = 3` is a non-residue, `DTH_ROOT` is right, and the generator orders are 2^25, 2^26 and 2^27.
- Gates: plonky2 gate eval-coherence tests compare a gate's native evaluation with its in-circuit one, not with a normative vector. The ApplyMat4 gap is already filed (`apply-mat4-gate-eval-coherence-untested`). The anchoring of gate semantics is only as good as the hash it implements (above).
- Other constant tables (genesis roots, zero ladder, domain tags) are derived from w24 and checked by `check_spec_genesis_roots.py` and `check_zero_ladder.cpp`, so they inherit the w24 anchor. Domain tags are pinned by lint (an existing native-circuit issue covers C++ hand literals).

### C: Framing and size checks

Claim: for each untrusted object type, the size cap is enforced, and where the format has them, magic and version are checked, before any parser allocates from or interprets object-controlled content. A different magic or version is rejected.

| Object | Entry (untrusted source) | Size before parse | Magic/version | Count/shape |
|---|---|---|---|---|
| Aggregate (SAGG) | p2p AGGPROOF (`net_processing.cpp:3359-3390`), then `FoldVerifier` / C-ABI or daemon OP_VERIFY | Rust `decode_aggregate` l.46 checks the cap first. The p2p cap at l.3383 comes after Bitcoin vector deserialization and solicitation (spec order: solicit, size, verify); trailing message bytes are rejected l.3364 | `SAGG`, `0x01` (l.49-53) | PI count equals the pinned VK's `num_public_inputs` (plonky2 `validate_proof_with_pis_shape`), plus the explicit lower bounds in `verify_aggregate_impl` |
| Stored aggregate | `AggregateStore::Read/Size/Write` | cap at l.39, 92, 117 | via Rust verify | — |
| Release batch (unplaced) | RELBATCH / RPC through `DeserializeUnplaced` | `MAX_RELEASE_BATCH_WIRE_BYTES` (l.93), proof <= 512 KiB, VK <= 256 KiB before allocation | envelope version via CFG word checked in `accept_batch_release_inner` before proof decode | `1..=32` records, `b_cnt*152` precheck, exact end |
| Body release section | `ReadBridgeInSections` | per-proof and per-VK caps before resize | — | `nrel 1..=32`, `nwit 1..=4`, `sum b_cnt == nrel`, no trailing (`DeserializeBlockBody` `r.done()`) |
| Release screen C-ABI | `specie_accept_batch_release_stateless` | `releases_len == 4 + 156*n` exact; proof cap (`deserialize_wrap_proof` l.142); VK cap and claimed cap height (`verify_supplied_wrap` l.70-75) before `from_bytes` | — | PI count exactly 57 (`verify_batch_burn_wrap`) |
| Fold in-circuit release | `fold_core.rs:386-397` | VK and proof bounded by the body parser (256/512 KiB); no claimed-cap-height precheck (DoS only, inside `catch_unwind`) | — | `rel_to_batch.len() == wire_releases.len()` |
| Receipt | C++ `CheckHistoryReceipt`; Rust `specie_verify_history_receipt` | path <= HIST_PEAKS both sides | — | exactly k siblings (`verify_leaf_at` → `PathLength`) |
| Witness bundle | C++ `DecodeWitnessBundle`; Rust `decode_envelope`/`decode_bundle` | `kMaxBundleSize` / `MAX_BUNDLE_SIZE` first | `SWBN`, 1, state and ring depth | bounded counts, flag-2 count >= 2 |
| Daemon frames | `server.rs:read_frame_bounded`, `ProverClient::Request` | 128 MiB / 1 MiB frame caps | protocol version op | OP_VERIFY request trailing bytes ignored (trusted local client; out of scope) |

Failure modes checked: "size/magic/version after parsing": none. "element counts not compared": none on accept paths. "compressed-proof format decodable": the reader used is `read_proof_with_public_inputs` (uncompressed), and canonical re-encode would reject any other layout. "panic mapped to accept": decode panics map to rc 3 or `None`. Closes.

### D: Canonical field and hash encodings

Claim: for every untrusted object, each field element, Word limb and hash limb is checked `< p` (or the decode is followed by byte-exact re-encoding), there are no trailing bytes, and the decoder is injective, so each accepted object has exactly one byte encoding.

- plonky2 proofs and VKs: the KoalaBear reader is `from_canonical_u32(u32)` (`hash_types.rs:103-107`), which reduces silently in release, and `read_hash` uses `from_bytes`. `ProofWithPublicInputs::from_bytes` does not check for trailing bytes. Canonicity comes from `decode_proof_canonical` (`encoding.rs:62-72`: `proof.to_bytes() == bytes`) and `decode_verifier_only_canonical` (`vk.rs:54-61`). Because `to_bytes` is a function of the decoded value, byte equality makes decoding injective, so there is one encoding per proof. Callers: aggregate verify (rc 3), release screen (`screen.rs:144,247`), fold release decoding (`fold_core.rs:388-389`), prev-aggregate decode in the producer. A grep shows no other `from_bytes` on untrusted bytes in `specie-fold/src` (the remaining one is the pinned aggregate VK, `abi.rs:116`). The dev sample cache uses `serde_cbor`, which is a bake input, not a wire object.
- Hand-rolled codecs: C++ `IsCanonicalWord` (`transaction.cpp:162-167`, limb `>= FIELD_MODULUS` rejects; `static_assert` that it equals `KB::P`), `BatchReader::word`, `ReadCanonWord`, `HistWordCanonical`. Rust `word_from_bytes_checked_12`, `Cursor::read_word` (`bundle.rs:340-352`), `word12_from_bytes_le` (`abi.rs:198-208`), `Cur::word` (`tx_wire.rs:308-313`). All reject `>= p`. Each codec ends with an exact-length or `done()`/`remaining()==0` check. Scalars (u32/u64) are fixed-width little-endian, so they are injective.
- Statement values read out of verified PIs (`as_canonical_u32`) and header roots compared bytewise against canonical PI words: a non-canonical header root fails `pow_hash` (rc 5) or byte equality.
- Identity keys: `ComputeBatchId` hashes raw bytes that `DeserializeUnplaced` accepted. Because that decoder is injective, raw bytes equal `SerializeUnplaced(parsed)`. Non-canonical inner proof or VK bytes give a different id but are rejected by the Rust screen before anything is accepted.

Rust/C++ side by side: both bundle codecs are equivalent in encoding (the C++ size bound is larger, which only matters for liveness). The release-batch codecs differ only in when they reject: C++ rejects `plen == 0` and `vlen == 0` and applies a whole-object cap, while Rust rejects `gross > MAX` at decode. Neither admits a second encoding. Body release section (C++) vs producer body (Rust, node-built) agree on canonical Words and trailing bytes. Closes.

**Issues filed**:
- `/workspace/audits/aggregate-soundness/issues/plausible/advisory-dispositions-unanchored-and-lookup-unreachability-unasserted.md` (Info)
- `/workspace/audits/aggregate-soundness/issues/plausible/poseidon2-w16-and-degree8-extension-constants-have-no-independent-reference.md` (Info)

**Unanchored findings**: none.

**Out-of-batch / out-of-scope observations** (not filed):
- `specie_accept_batch_release_stateless` returns -2 (negative, "local fault") for non-canonical record or param words submitted by a submitter. Under the node's polarity convention, rc < 0 means "verifier unavailable", not reject. Today this cannot be reached from the wire, because every C++ caller packs Words that canonical decoders already produced (`EncodeAbiReleases`/`EncodePlacedAbiReleases`) or that come from registry state. It is fragile if a new caller forwards raw bytes. This fits under "Verifier verdict mapping".
- The block-body release section accepts `proof_len == 0` or `vk_len == 0` (`transaction.cpp`, `if (plen && …)`), while `DeserializeUnplaced` rejects them. Both reach rejection (`VerifyBatch` returns 1 on empty input; canonical decode fails), so this is a cross-implementation inconsistency without impact.
- The daemon OP_VERIFY and OP_PROVE request parsers ignore trailing frame bytes (`server.rs:136-145`). The client is the local node; out of scope.
- `fold_core.rs:388` decodes chain-supplied release VK bytes without the claimed-cap-height precheck that `verify_supplied_wrap` applies (a `1 << cap_height` loop under `catch_unwind`). Liveness only.

**Missing from targets**:
- Dated GHSA or advisory exports for Plonky3/Plonky3, 0xPolygonZero/plonky2, telosnetwork/plonky3 and telosnetwork/plonky2_goldibear (or the operator's `ADVISORIES.md`). Needed to settle A's completeness. Would live under `targets/specie/deps/` or `targets/upstream/`.
- Pristine upstream Telos Plonky3 @ cf7bd91 and plonky2_goldibear @ 3244adf7. Needed to confirm no unrecorded divergence affects any disposition.
- Upstream source for the width-16 KoalaBear Poseidon2 constants and diagonal (current Plonky3 `koala-bear` with its width-16 test vectors, or the Horizen Labs Poseidon2 reference and Grain-LFSR script). Needed to give B's w16 hash an independent vector.

**Items to add to enumeration lists** (proposals only; not applied):
- To `security-properties.md` (under Upstream advisory coverage): `Advisory ledger completeness — the advisory list names its sources (both upstreams and both Telos forks) and cutoff, and is re-checked before release.` and `Unreachability invariant enforcement — every "not reachable" disposition's configuration invariant (no lookup tables, single-height openings, DuplexChallenger only) is asserted on production circuits and pinned artifacts.`
- To `security-properties.md` (under Independent normative reference): `Proof-system hash anchoring — the width-16 Poseidon2 used for STARK/FRI/plonky2 hashing is checked against an external vector and its matrix against the Poseidon2 criteria.` and `Challenge-field parameter validation — degree-8 extension constants (W, DTH_ROOT, two-adic generators) are checked from first principles.`
- To `failure-modes.md`: `Golden-vector file generated by the implementation it anchors (dump-from-source), so regenerating vectors after a constant change keeps every copy green.` and `Production extension degree has no instantiation of the upstream field-test macros (only another degree is tested).` and `Verifier ABI returns local-fault polarity for submitter-supplied malformed input, so a future caller passing raw bytes turns a reject into "unavailable".`
- To `code-locations.md`: `prover/validity/src/bin/dump_constants.rs` (generates the w16 truth vectors from the table they anchor); `node/consensus/gen_constants.py`; `docs/spec/tools/check_poseidon2_w24_profile.py`; `prover/validity/tests/pq_w24_primitives.rs`, `pq_w24_diagonal_validation.rs`, `poseidon2_dep_independent.rs`; `prover/validity/vendor/plonky3/koala-bear/src/koala_bear.rs:89-103` (degree-8 extension constants); `prover/fold/vendor/plonky2_goldibear/plonky2/src/hash/hash_types.rs:103-107` (KoalaBear reader reduces silently); `node/src/tx/release_batch.cpp:DeserializeUnplaced`; `node/src/tx/transaction.cpp:ReadBridgeInSections`.
- To `spec-statements.md`: `docs/spec/poseidon2-w24-profile.json` `provenance` and `known_answer_tests.plonky3_width24_random` (the external anchor for the consensus hash); spec.tex verifier-profile sentence "Both extension degrees are 8" as the designation the degree-8 constants must satisfy.

**Ambiguities / uncertainties**:
- A's claim names "Plonky3 or plonky2". I read it to include the Telos forks the bases come from. Under a narrower reading, completeness is still unsettleable here.
- The lookup-count scan is a byte-pattern heuristic on pinned artifacts that predate the 23/59/62 rebake (known). A real decode after the rebake should confirm `luts` is empty.
- For B I treated width-16 Poseidon2 as "normatively designated by source revision" (`verifier-profile.json` designates source trees, not a constant table). If the operator regards the truth JSON as the normative definition, the finding becomes "the normative definition is generated from the implementation", which is the same gap.
