# Sub-property Audit Run: hash domain separation, reject-code inventory, diagnostic precedence, verdict kind

**Batch**: `security-properties.md` lines ~166-177. These are four depth-2 sub-properties: one under Arithmetic and encoding agreement, three under Reject-reason agreement. Grandchildren were argued as part of their parents.

**Items audited**:
- A (Hash injectivity and domain separation — every hashed structure either side relies on is tagged and length-bound so distinct records cannot share a digest): the argument closes on the condition of CICO hardness of Poseidon2-W24. Leaf kinds are distinguished by op tag, domain tag, fixed positional layout or value range. Every fold whose length is not committed starts from a fixed seed and folds structured leaves. `h2` is a truncated permutation with no feed-forward, so preimages and collisions are trivial on unconstrained input pairs. Binding therefore holds only because every site where the circuit opens an `h2` output constrains one half. That invariant is undocumented; filed at Info as `h2-truncated-permutation-binding-rests-on-undocumented-structured-half-invariant`.
- B (Reject-code inventory agreement — the native and Rust reject enumerations match, and every code maps to an enforced condition on both sides): the argument closes. I read both enums directly: 31 `Reject`/`RejectReason` entries and 14 `BlockReject` entries, with identical names and order. Ordinals are pinned C++ → `consensus_constants.json` ← Rust. Every non-reserved code's condition is enforced natively; seven are reserved conditions that both sides permit. Twelve codes are never emitted by either implementation (details below). This is a documentation matter only, and I did not file it.
- C (Diagnostic precedence does not change verdicts — differing check order or diagnostic precedence never causes one side to accept what the other rejects): the argument closes. No native, Rust-screen or ABI check returns accept early. Every early return is a reject or a local fault. Where a local-fault class and a reject class could both apply, the reject-class checks run first (block_commit.cpp, bridge_state.cpp, screen.rs).
- D (Verdict-kind agreement — a consensus-input violation yields a block reject on both sides, never an abort, local fault, retry or pass on one side), including its child Untrusted proof shape bounded before use: the argument closes for all four verify paths (aggregate decode and verify, release proofs, history receipt, daemon). Proof shape comes from pinned common data, untrusted lengths are capped before decode, and every decode or verify runs under `catch_unwind` and maps a panic to a positive reject. The remaining verdict-kind divergences are already filed and are cited rather than re-filed: `daemon-aggregate-verifier-ignores-rules-version-and-remaps-abi-rcs`, `mainnet-genesis-pinned-natively-but-absent-from-fold-network-table`, `native-registry-full-registration-classified-local-fault-not-reject`. The documented connect-time "park, not condemn" policy for body-bound root lies is recorded as a design note.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Payload-root leaf kinds are positionally separated`. The payloadRoot leaves are untagged byte strings in the order [coinbase, matured, tx…, release…], hashed with RFC-6962 (0x00/0x01 prefixes). Coinbase and matured always sit at indices 0 and 1. A tx leaf and a release leaf could only be confused if one byte string parsed as both. A valid tx is always longer than 188 bytes because it carries signatures. For the reverse, a 188-byte release leaf would have to parse as a tx, which means grinding the hash-output `chain_id` until about 15 bytes hit fixed values: version, counts, and `fee_max`/`expiry`/`amount <= A_MAX = 2^32-1`. That is about 2^120 work. The argument closes, by size and range rather than by tags.
- Inside A: `Every circuit opening of an h2 output has a structured half (CICO)`. This covers state and ring leaves (segment first-row input lanes 2..11 forced zero, `block_tx24.rs:3482-3484`), registry and nullifier leaves (`[ni,0^11]` inner half, `DOM_REGISTRY`), and the history MMR (tagged). The argument closes on the CICO condition; filed as Info because it is undocumented.
- Inside A: `Empty-sentinel separation for bridge-op digest`. The fold welds the bridge aggregate only when `bd != 0` (`gadgets.rs:175-204`) and pins `bd_in = 0` (`agg_pis[24..36]`). A non-empty bridge-op list folding to 0 is a CICO instance, because each leaf is `h2(A_structured, ·)`. The argument closes.
- Inside B: `Non-emitted codes are enforced under another verdict class`. `BaseFeeWrong` is enforced by `RequiredBaseFee` in SubmitBlock, pending-verify and reconstruct. `ReleaseAtRampHeight` is enforced by `PrescreenBody`→VALUE_FAIL and by the AIR range check at `block_tx24.rs:4051`. `ExecRootMismatch` and `BodyMalformed` are enforced by `DeriveV9Transition` and the parse. `BridgeLockReserveMismatch` holds structurally, since the credit is derived from `a_lock`. The argument closes.
- Inside D: `Release verifier negative codes are unreachable from block content`. The code paths are: `-1` (network id, null pointers, `releases_len<4`) is node-controlled; `-2` (non-canonical words) is pre-checked by `witness_shape_ok` and by the decoders; `-3` (a panic) has every untrusted decode and verify wrapped in its own `catch_unwind`, and the remaining code is bounds-checked. The argument closes. One fragility, also noted by the earlier run: any new reachable panic in `accept_batch_release_inner` outside the inner catches would halt every node (FATAL) instead of rejecting.

**Context loaded**:
- Docs: `AUDIT-GUIDE.md`, `AVOIDING-FALSE-POSITIVES.md`, `SECURITY-ISSUE-TEMPLATE.md`; `security-properties.md` (header and lines 140-213); `context/specie/TARGET.md`; `missing.md`. The earlier run log `arith-reject-entrypoints-mirror-parents.md` and the ring/matured run were read as research material; their conclusions were re-derived, not reused. Existing plausible issues were scanned for duplicates.
- failure-modes.md: §Hash domain-separation gap (lines 356-360), §Reject-reason and verdict-kind disagreement (361-372), §C ABI failure semantics (427-432), and lines 221-222 on release-VK shape.
- code-locations.md: `CommitResult`, `ClassifyValueGateResult`, `BridgeState::ApplyError`, the `op_leaf`/exec digest entries, `hash_two_n12`, the history tagged entries, the registry and nullifier leaves, `DOM_*`, `verify_aggregate_impl` panic mapping, `RejectReason`/`REJECT_REASONS`, `VERIFIER_UNAVAILABLE`/`VK_UNAVAILABLE`/`MALFORMED_INPUT`.
- Spec: `specie-data-structures-spec.tex` Def. hash, Def. wordfold, §domain separation tag registry (lines 160-210); `docs/reject-reasons.md`.
- Code read:
  - Native: `node/consensus/{ledger.hpp (enums, validate_inner, validate_block, validate_placement), exec_root.hpp, payload.hpp, poseidon2_w24.hpp (hash_two_n12, SPECIE_ENSURE), state_tree.hpp}`; `node/src/{ledger/ledger_abi.cpp, ledger/payload_root.cpp, tx/transaction.cpp (StructWord, LockWord, RegParamsChainId, Serialize, ReadTxFrom, TxidWithDomain), chainstate/block_commit.cpp (Connect 100-200), chainstate/bridge_state.cpp (ApplyBlock), chainstate/coin_state_commit_sink_graft.cpp (verdict mapping), consensus/fold/{aggregate_verifier.hpp, aggregate_verifier_fold.cpp, release_verifier_fold.cpp, history_receipt_verifier.hpp, prover_client.cpp Verify}, node/node_context.cpp (ClassifyAggCoverage, AggproofVerdict, history receipt)}`.
  - Rust: `prover/validity/src/{state_machine.rs (enums, registries, release fee and amount checks), poseidon2_w24.rs, history_w24.rs, bridge_verify.rs (batch_seed), signing_domain.rs, air/block_tx24.rs (matured and segment constraints, ramp-height), air/bridge_block24.rs (PI_BD_IN)}`; `prover/fold/specie-fold/src/{abi.rs, encoding.rs, vk.rs, screen.rs, server.rs, gadgets.rs (c_bridge_fold_weld, c_pow_fold), canonicity.rs 771-883, fold_core.rs 370-395, prove.rs 815-840}`; vendored plonky2 `util/serialization/mod.rs` (proof and VK readers), `plonk/validate_shape.rs`, `plonk/verifier.rs`, `recursion/cyclic_recursion.rs`.
  - CI and tests (for evidence only): `ci/check_reject_channels.sh`, `ci/check_reject_completeness.sh`, `docs/spec/tools/check_reject_ordinals.py`, `node/test/unit/ledger/reject_ordinal_pin_tests.cpp`.

## Argument summary

### A — Hash injectivity and domain separation

**Claim (strongest reading).** For every hashed structure whose digest one side relies on to identify a record, two distinct records accepted by either side cannot produce the same digest. This must hold against any block producer or prover, who may supply openings where the circuit takes them as witness. Breaking Poseidon2, BLAKE3 or SHA-256 is excluded.

**Primitive.** Both sides compute `h2(x,y) = Perm24(x||y)[0:12]` with no feed-forward (`poseidon2_w24.hpp:123-132`, `poseidon2_w24.rs:149-154`; spec lines 175-176). `Perm24` is efficiently invertible, because `x^3` is a bijection and `gcd(3,p-1)=1`. So for unconstrained pairs `h2` has trivial preimages and collisions. Every step below therefore has to show that each opening site, and each fold compared against a committed value or sentinel, has at least one structured half. Each such step then reduces to CICO, the standard Poseidon assumption that the out-of-scope exclusion covers. Sites where both sides compute forward from authenticated data are injective as functions of those data under the same assumption, and no opening is involved.

**A1. Leaf-type separation.**
- Execution and bridge-op leaves (`exec_root.hpp:op_word/op_leaf`): `leaf = h2(A, right)` with `A = [op_type, tx_index, idx_lo, idx_hi, gross_lo|0, gross_hi|0, 0^6]`. `op_type ∈ {0..5}` sits in limb 0, so leaves of different op kinds have different `A` and are distinct unless CICO fails. Lock and register force `idx = 0`, and only op 4 carries gross. The right halves are `C` (ops 0/1/2), `h2(commitment, mint)` (3), `h2(coin, nf)` (4) and `h2(chain_id, chain_id)` (5), all under the tag. The bridge-op digest uses the same `op_leaf` over ops 3/4/5 only, and lands in a different header field (inside `bridgeRoot`), so no site substitution is possible.
- Coin commitment versus other Word records: `h2(h2(aw, owner), salt)` with `aw = [lo16, hi16, 0^10]`. The mint token word `[BMNT=0x424D4E54, sel, 0^10]` has limb 0 above 2^16, so it can never equal an `aw`. The tx-digest floating word `[LAST=0x4C415354, 0..]` is likewise out of `aw`'s range. Separated by range.
- Ring leaf `h2(c0, c1|0)`: the arity is ambiguous only if `c1 = 0`. Present commitments are outputs of the segment first-row permutation, whose input has lanes 2..11 forced to zero (`block_tx24.rs:3482-3484`), and `has2mat`/`mcb1` are bound at `:3441-3442, 3766-3769`. Making them zero is CICO. Natively, `CommitmentIsEmpty` is explicit (`ledger.hpp:401, 649`). Closes.
- Tree nodes versus leaves (state, ring, registry, nullifier): every membership path has fixed depth and position bits derived from the index, so a node cannot be presented as a leaf. Leaves of different trees go under different roots, which are separate PIs. `bridgeRoot = h2(h2(h2(R, N), [BROT,0..]), bd)` is order-sensitive and tagged.
- Registry and nullifier leaves: `h2(h2(cid, h2(anchor, [REGI, mono, bal…])), h2(nv, [ni, 0^11]))` versus `h2(v, h2(nv, [ni, 0^11]))`. They are separate roots with a structured inner half. Closes.
- History: the leaf is `Perm([HLEF, groups16, 0..])`; nodes and bag steps are `h2(h2(·,·), [HNOD|HBAG, 0^11])` (`history_w24.rs:39-49`). Fully tagged.
- Payload leaves (SHA-256, RFC-6962): see the sub-leaf above. Positional plus size and range separation; closes.

**A2. Bare-compression site separation.** The untagged `h2` sites are tree nodes, exec and bridge-op folds, tx-digest folds, commitment layers, the coinbase salt, the release pair, the register pair and the ring leaf. For each I asked whether any verifier accepts a value produced at one site as if it came from another:
- Merkle sites accept only fixed-depth positional paths against their own root PI.
- Folds are recomputed forward by both sides and compared with a header or PI field dedicated to that fold.
- Openings of the ring pop, input leaves and registry/nullifier low leaves are structured, as in A1.
- The coinbase salt `h2([h,0..],[i,0..])` is untagged, but salts are opaque to every other check, and equal commitments in distinct slots are allowed on both sides.

Closes conditionally (the filed Info issue).

**A3. Fold length binding.**
- Tx digest: `StructWord` carries `n_in`, `n_out`, version, fee, expiry and domain (`transaction.cpp:84-104`), and the v2/v3 tails have fixed length.
- `chain_id`: fixed five Words from `[CHID]`.
- `batch_statement_digest`: seeded with `count` and domain (`bridge_verify.rs:36-45`).
- `vk_commit`: seeded with `cap_len`, and the cap height is checked equal to the canonical one before decode (`vk.rs:70-76`).
- History root: seeded with `count`.
- WOTS pk fold: 133 ends, fixed.
- PoW digest fold: fixed `POW_WORDS` (`gadgets.rs:c_pow_fold`).
- `batch_witness_digest`: length-prefixed proof and VK.
- **Not length-bound:** the exec root and the bridge-op digest (seed `ZERO12`, no count). A collision between lists of different lengths would need `h2(d, leaf) = ZERO12` with a structured `leaf`, which is CICO. The `bd = 0` sentinel case is argued above.

Closes conditionally.

### B — Reject-code inventory agreement

1. **Membership and order.** `ledger.hpp:223-280` and `state_machine.rs:499-562` list identical names in identical order. Rust `TxInvalid(RejectReason)` is a payload variant, and the C++ side carries the sub-code separately (`*sub`). Ordinals are pinned at runtime: `reject_ordinal_pin_tests.cpp` compares the C++ casts with `conformance/consensus_constants.json`, which `gen_conformance.rs:90-96` exports from Rust `REJECT_REASONS`/`BLOCK_REJECTS`, and `check_reject_ordinals.py` checks the spec lists against that JSON. `ci/check_reject_channels.sh` checks names only (enum versus doc), not enforcement.
2. **Native enforcement per code.** `validate_inner`, `validate`, `validate_bridge_lock`, `validate_bridge_register`, `validate_block` and `validate_placement` (`ledger.hpp:330-674`) emit 30 of the 45 codes. The five non-reserved codes that are never emitted are enforced elsewhere, as listed in the sub-leaf. The seven reserved codes (`DuplicateNewCommitment`, `BridgeLockChainIdMismatch`, `BridgeLockFieldsInV1`, `BridgeLockMalformedCommitment`, `CoinbaseBelowFloor`, `CoinbaseDuplicateCommitment`, `ReleaseBeforeAggLag`) describe conditions that both sides permit or that cannot be encoded. I checked that the node really permits them: there is no duplicate-commitment check, coinbase outputs are floor-exempt, `mint_selector >= p` is rejected at decode (`transaction.cpp:ReadTxFrom`), v1 has no lock fields on the wire, and `chain_id` is single-sourced.
3. **Circuit side.** The `docs/reject-reasons.md` channel table names an AIR/fold/VK-shape channel for every non-reserved code. I spot-checked `BridgeTxNotLast` (`block_tx24.rs`, `rule:bridgeposition`), `ReleaseAtRampHeight` (`:4051`) and matured count (`:3441`). Per-rule circuit enforcement is the subject of the already-ticked transaction-validity, coinbase and bridge sub-properties, and I relied on those for the remaining codes.
4. **Bridge enums.** C++ `ApplyError` maps every reject member to `BRIDGE_MISMATCH` or `VALUE_FAIL` and every local member (`Internal`, `VerifierUnavailable`, `LocalStateMissing`) to `RELEASE_VERIFY_UNAVAILABLE` (`block_commit.cpp:163-183`). Rust `ReleaseScreenVerdict` codes 1-9 are positive, so they become `BadReleaseProof` and then `VALUE_FAIL`. `InactivePool` and `StateRejected` are reserved on both sides.
5. **Gap noted, not filed.** Twelve codes are dead on both sides. The `exec_root.hpp:2-3` comment says `validate_block` "rejects ExecRootMismatch", which it does not. `reject-reasons.md` lists `ReleaseAtRampHeight` as AIR-only, although the node enforces it in `PrescreenBody`. These are documentation inaccuracies with no verdict effect.

### C — Diagnostic precedence does not change verdicts

1. **Native connect** (`block_commit.cpp:100-200`) runs parse → `PrescreenBody` (exhaustive switch, all rejects) → ledger value gate (`ClassifyValueGateResult`: `<0` local, `>0` VALUE_FAIL) → bridge-presence local check → `ApplyBlock` → bridge-root compare → state. Each step only returns a non-OK result, so a conjunction evaluated in any order gives the same accept set.
2. **Order of reject versus local-fault classes.** Tx rules are checked before bridge apply. Inside `ApplyBlock` (`bridge_state.cpp:578-760`), witness count and shape, chain-id uniformity and `IsRegistered` are rejects and run before `LocalStateMissing` and the verifier call. The Rust screen checks amounts and parameters before any decode (`screen.rs:102-142`). So a block that has both a reject-class and a local-class condition is rejected rather than halted, except where the local fault is real local state.
3. **Release-verifier ordering.** The C++ `CheckRelease` amount gates run after `VerifyBatch`, but the Rust screen performs the same amount checks first and returns positive codes. `VALUE_FAIL` and `BRIDGE_MISMATCH` both become `REJECT_INVALID` (`coin_state_commit_sink_graft.cpp:350-365`).
4. **Releases at `height <= AGG_LAG` skip verification** in `ApplyBlock`. That relies on `PrescreenBody` rejecting them first with the exactly complementary predicate (`block_prescreen.hpp:40` versus `bridge_state.cpp:600`), on the only verdict path. Closes.
5. **Aggregate verify** (`abi.rs:105-205`) returns Ok only after VK decode, proof decode, verification and every PI comparison. The Rust release screen and `verify_batch_burn_wrap` return `Foldable`/`Ok` only at the end. The circuit is a conjunction.

### D — Verdict-kind agreement (with the untrusted-proof-shape child)

1. **Native aborts on block content.** The `SPECIE_ENSURE` sites I swept (`permute24` canonicality, `amount_word_12`, `mint_commitment_12`, ring `leaf_of` above MAXCB, `apply_releases` canonicality and sum, nullifier low leaf) each have an earlier parse-time or validation-time guard. Coinbase count is limited to 1..MAXCB at parse (`transaction.cpp:628`). `mint_selector`, amounts and Words are checked in `ReadTxFrom`. Release Words are pre-checked in `ApplyBlock`. The release sum is at most 256 × `MAX_RELEASE_AMOUNT`. The earlier run's canonicality sweep agrees.
2. **Aggregate path.** `decode_aggregate` caps input at 512 KiB before parsing (`encoding.rs:46`). The plonky2 reader takes every count from the pinned `common`: caps `1<<cap_height`, query rounds, arities, opening widths. Merkle-proof lengths are `u8`. The PI count `read_usize` feeds an iterator with no pre-reservation, so it is bounded by the bytes available. Canonical re-encoding is enforced. `verify` calls `validate_proof_with_pis_shape` first (`verifier.rs:29`). Decode, `check_cyclic_proof_verifier_data` and verify each run under `catch_unwind` and return rc 3 or 4 (`abi.rs:115-133`). The VK is node-pinned. The node classifies `rc<0` and `rc==2` as unavailable and every other positive rc as Invalid (`node_context.cpp:4202-4215`).
3. **Release path.** The node pre-checks non-empty proof and VK and canonical Words. The ABI bounds `n_rel` and the exact length (`abi.rs:705-711`). The screen bounds the proof at 512 KiB and the VK at 256 KiB, and checks `cap_height` equal to canonical before VK decode (`vk.rs:70-76, 142`). Shape is taken from `canonical_batch_burn_common`, never from the proof. Decode and verify catch panics and return false, which becomes positive `ProofOrVkRejected`/`Malformed`. The rest of the code (`check_release_amount`, `chain_id_12`, `batch_statement_digest`, `domain_limbs`) contains no reachable panic. Positive codes become `BadReleaseProof` → `VALUE_FAIL` → `REJECT_INVALID`. In-circuit, the release verifier fixes the same common, so shapes agree in both directions.
4. **History receipt.** `path_len <= HIST_PEAKS` is checked at entry, the aggregate goes through the same bounded `verify_aggregate_impl`, path Words are canonicality-checked, the frontier check runs under `catch_unwind` (rc 9), and the node maps a VK decode failure to `HISTORY_VK_UNAVAILABLE`. This is a light-client service and yields no block verdict.
5. **Daemon.** Frames are capped at 128 MiB, the request is parsed with bounded `take`, and the daemon calls the same `specie_verify_aggregate`. `verify_frame` passes rc 0/3/4/5 as verdicts and turns 1/2 into op errors, which the client reads as `VERIFIER_UNAVAILABLE`. Its rc 1 class differs from the in-process path (Invalid), which is already filed in `daemon-aggregate-verifier-ignores-rules-version-and-remaps-abi-rcs`. A daemon crash degrades to unavailable, never to accept.
6. **Prover-side decode of a chain VK without the cap-height pre-check** (`fold_core.rs:388`, `prove.rs:832`): with release overflow semantics `1 << cap_height` wraps, but the reader does not pre-reserve, stops at EOF and runs under `catch_unwind`. For node-valid blocks the VK has already passed `verify_supplied_wrap`, so the canonical cap height holds and completeness is unaffected.
7. **Classes already filed:**
   - `network_of_genesis == None → rc 5 → Invalid` classifies a local configuration gap as a bad aggregate (root cause in `mainnet-genesis-pinned-natively-but-absent-from-fold-network-table`).
   - A full registry gives `Internal` → halt (`native-registry-full-registration-classified-local-fault-not-reject`).
   - The connect-time `BODY_MISMATCH` park for a body-bound root lie is a deliberate policy (`CSM-STATE-MACHINE.md` §1). It never accepts, and is recorded as a note.

## Issues filed
- `audits/native-circuit/issues/plausible/h2-truncated-permutation-binding-rests-on-undocumented-structured-half-invariant.md` (Info)

## Unanchored findings
- None.

## Out-of-scope observations
- `docs/reject-reasons.md` lists `ReleaseAtRampHeight` as AIR-only, but the node also enforces it in `PrescreenBody`. The `exec_root.hpp:2-3` comment claims `validate_block` rejects `ExecRootMismatch`, which it does not (the check is in `DeriveV9Transition` and the header compare). Twelve reject codes are never emitted by either implementation. These are documentation drift with no verdict change.
- `StructWord` encodes only the low 32 bits of `fee_max` and `expiry`. This is inert because both are capped at `A_MAX = 2^32-1` at decode (`transaction.cpp:ReadTxFrom`).

## Items to add to enumeration lists
- **To `security-properties.md`**:
  - Under Hash injectivity: `Opening-site structure — every site where a prover supplies a preimage of a committed Word (Merkle leaf, ring pop, registry or nullifier low leaf, VK commit) constrains one h2 half by a tag, zero padding or a structured hash output, since h2 is an invertible truncated permutation`.
  - Under Hash injectivity: `Empty-sentinel separation — a fold or root that gates a weld on equality with ZERO12 (bridge-op digest) cannot reach ZERO12 from a non-empty structured input`.
- **To `failure-modes.md`**:
  - `Truncated-permutation compression (no feed-forward) opened with both inputs witness-free, so a prover inverts the permutation to produce arbitrary openings`.
  - `A fold whose seed is a witness or PI not pinned in-circuit (bd_in), letting a prover drop a prefix of the fold while matching the digest`. Production pins `bd_in`; this is a sibling of the length-binding pattern.
  - `Reject-code documentation names a single enforcement channel while the code enforces it on another side, or a code comment claims a code is emitted where it is not`.
  - `Chain-supplied VK decoded on a prover path without the cap-height pre-check used on the verify path`.
- **To `code-locations.md`**:
  - `node/consensus/payload.hpp` (`payload_root`, `release_leaf`, `batch_witness_digest`).
  - `prover/validity/src/bridge_verify.rs:batch_seed`.
  - `prover/fold/specie-fold/src/gadgets.rs:c_bridge_fold_weld` (`bd_in` pin, `bd != 0` gate).
  - `prover/fold/specie-fold/src/server.rs:verify_frame`, `serve_verify`.
  - Vendored `plonky2/src/util/serialization/mod.rs` (`read_proof_with_public_inputs`, `read_verifier_only_circuit_data`, `read_merkle_cap`).
  - `node/test/unit/ledger/reject_ordinal_pin_tests.cpp`, `ci/check_reject_channels.sh`.
- **To `spec-statements.md`**: Def. hash `h2(x,y) := H(x||y)[0:12], with no feed-forward. Each use site specifies its exact preimage.` (`specie-data-structures-spec.tex:175-176`); Def. wordfold (`:179-184`).

## Missing from targets
- None needed. No toolchain is available, so the `h2` inversion check proposed in the issue (compose `Perm24^{-1}` from the frozen constants) and the reject ordinal pin tests could not be run.

## Ambiguities / uncertainties
- A: the "injectivity" claim is necessarily conditional on CICO hardness, because `h2` alone is not collision-resistant on unconstrained inputs. I treated CICO as covered by the "cannot break Poseidon2" exclusion. If the user reads that exclusion more narrowly, the filed Info issue becomes the main finding.
- B: "every code maps to an enforced condition on both sides". I verified the native side per code. For the circuit side I relied on the channel table and on already-ticked per-rule sub-properties, with three spot checks.
- D: I read "never a retry" as excluding the documented connect-time park policy, which never accepts. If the user means verdict class literally, that policy is a known deviation (see the earlier run `arith-reject-entrypoints-mirror-parents.md`).
- Tests that would settle residual risk:
  - Fault injection: a panic in `accept_batch_release_inner` outside the inner catches, to confirm the node halts with FATAL.
  - A crafted aggregate with `pi_len = 2^40`, to confirm `decode_aggregate` returns rc 3 without excessive allocation.
  - A script inverting `Perm24`, to demonstrate the preimage property.
