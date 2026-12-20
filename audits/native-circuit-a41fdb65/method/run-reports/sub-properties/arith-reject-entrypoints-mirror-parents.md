# Sub-property Audit Run: arithmetic / reject-reason / native-entry-point / mirror parents

**Batch**: four top-level internal nodes of `security-properties.md`, each audited as a parent:
- `#arithmetic-and-encoding-agreement` (line 158)
- `#reject-reason-agreement-where-it-changes-acceptreject` (line 170)
- `#native-entry-points-apply-one-rule-set` (line 175)
- `#mirror-and-reference-faithfulness` (line 183)

For each, I argue the parent's claim, read the glue that joins its children, and judge whether the children as written compose to the parent. Children argued in passing are listed under "Items deferred" with a re-dispatch hint. They are not reported as audited.

## Items audited
- **A (Arithmetic and encoding agreement):** The parent argument closes for the native decoders and the primitives they feed. Every native wire decoder rejects values `>= p`; none reduces them. These are the tx, body, bridge sections, XMSS/WOTS signatures, header roots via `PowWords`, and the P2P unplaced release batch. The Rust decoders the prover and the node-linked fold use reject the same set. Shared hash primitives (W24 Poseidon2 constants, MDS, internal layer, `amount_word_12`, commitments, salts, mint commitment) match in C++, Rust and the fold gadget. Native `permute24` aborts on any non-canonical limb, and every untrusted path is canonicality-checked before reaching it. The in-circuit canonical-bit gadget, BLAKE3, integer widths and domain-separation children were not argued here and are deferred. No issue filed.
- **B (Reject-reason agreement where it changes accept/reject):** The argument closes for accept/reject sets, with one design-level caveat recorded below. The C++ `Reject`/`BlockReject` and Rust `RejectReason`/`BlockReject` enumerations match in membership and order. Reject codes are diagnostic only: every positive ledger code maps to `VALUE_FAIL` and every positive release-screen code to `BadReleaseProof`, so no code changes a verdict. Caveat (verdict kind): at connect and admission, a body-bound root lie is parked or dropped (`BODY_MISMATCH` / `LIE`), never condemned, while `SubmitBlock` condemns the same block. A caught Rust panic in the release verifier halts the node (`-3` → `RELEASE_VERIFY_UNAVAILABLE` → FATAL) instead of rejecting. Neither leads to acceptance. Both are intentional per `CSM-STATE-MACHINE.md` §1 and the `abi.rs` comment. Not filed.
- **C (Native entry points apply one rule set):** The argument closes. Every path that yields a verdict or post-state reaches `BlockCommit::Connect`. Effects for every path come from the same `DeriveCheckedEffects` → `DeriveV9Transition` (`payloadRoot`, ring/exec roots, capacity class with the real matured count, bridge position, base fee from `index.pprev`). The paths are submit-with-parent, pending-verify, reconstruct-from-disk, admission and local mint. Caller-supplied effects are never trusted. Connect checks that the live coin root equals `pprev->stateRoot` before applying. `SubmitBlock`-only checks are either repeated at connect or weaker than the connect check. No issue filed.
- **D (Mirror and reference faithfulness):** The gap was filed as `lean-release-accept-evidence-targets-legacy-single-release-gate` (Info). The production Rust mirror the node consults for a verdict is the release accept screen. Its fee, floor, cap and canonicality rules match C++ `CheckRelease`/`release_net`. But the Lean accept KATs and the `ReleaseAcceptedM` PI conjuncts are exported from `screen::accept_release_stateless`, a legacy single-release, flat-fee gate that production never calls, so they do not establish agreement for the production batch gate. The recursion-profile VK/profile rebake is already recorded as known and is not re-reported.

## Items deferred
Children argued only in passing, each with a re-dispatch hint:
- A / Field and Word canonicality agreement → Canonical bit-decomposition gadgets: not argued. Re-dispatch focused on `gadgets.rs`, `canonicity.rs` and the vendored plonky2 `split_le` / range-check call sites, checking for the x+p alias at 31 bits.
- A / Limb decomposition agreement, Integer-width agreement: spot-checked (amount limbs, release fee u128 vs `__int128`). Re-dispatch with ASERT 512-bit, sec-fee and base-fee arithmetic.
- A / Hash-primitive agreement → Outer BLAKE3 agreement: not argued. Re-dispatch on the `c_blake3*` gadgets against `node/third_party/blake3`.
- A / Hash-primitive agreement → Recursion-field Poseidon2 agreement: `c_perm24` was checked against C++ and Rust (constants are imported from the same tables, and the mat4 and internal layer match). The recursion layer's own `Poseidon2KoalaBearConfig` gates were not checked. Re-dispatch.
- A / Hash injectivity and domain separation (and its three children): not argued. Re-dispatch.
- B / Reject-code inventory, Diagnostic precedence, Verdict-kind agreement → Untrusted proof shape bounded before use: argued in passing for the release path only. Aggregate and history-receipt verify paths not argued. Re-dispatch the shape child over `decode_aggregate`, `specie_verify_history_receipt` and the daemon.
- C / all five children (Single-snapshot, Admission computed, Validated copy consumed, Consensus rules at connect, Verdict independence + host/config): argued in passing in the C argument below. Verdict independence (host, CPU dispatch, anchor checkpoint gate) was not argued. Re-dispatch with `anchor_checkpoint_gate_`, BLAKE3 SIMD dispatch and `-aggproof` flags.
- D / Rust native mirrors, Lean model and premise inventory (5 children), Conformance vectors, Verifier profile and keys (2 children), Agreement evidence (4 children): only the release-screen mirror and the Lean accept KAT were argued. Re-dispatch the Lean NativeChecks premise inventory and the differential harness separately.

## Items skipped with reason
- None.

## Sub-leaves identified
- Inside B: `Release-verifier fault class at connect — a panic or negative return in the node-linked Rust release verifier on chain-supplied proof/VK bytes is unreachable, because a reachable one halts every node (FATAL) where the circuit only fails to prove` — the argument closes conditionally. `verify_supplied_wrap` and `decode_proof_canonical` each wrap their own `catch_unwind` and map a panic to a positive reject. The remaining code in `accept_batch_release_inner` has bounds-checked indexing and canonical inputs. The node pre-checks canonicality and non-empty proof/VK, so `-1`/`-2` are unreachable from the block. `panic_unwind_pinned.rs` pins the unwind strategy.
- Inside C: `Non-MATCH admission and connect parks are never escalated to condemnation for a body-bound consensus violation` — this holds by design (`CSM-STATE-MACHINE.md` §1, "a non-MATCH block is dropped from selection, never condemned"). The consequence is an asymmetry with `SubmitBlock`. Effect: no accept disagreement; there is a peer-punishment and storage asymmetry.

## Context loaded
- Docs: `AUDIT-GUIDE.md`, `AVOIDING-FALSE-POSITIVES.md`, `SECURITY-ISSUE-TEMPLATE.md`; `security-properties.md` in full; `context/specie/TARGET.md`; `missing.md`; earlier run logs (bridge/capclass/aggpi/history, header/basefee/body/validtx), read as research.
- failure-modes.md: §"Arithmetic and encoding primitive disagreement", §"Reject-reason and verdict-kind disagreement", §"Native entry points apply different rule sets", §"Model or reference drift" (lines 336-425).
- code-locations.md: entries for `BlockCommit::Connect`, `CoinStateCommitSink::{GetPayload,OnConnect,VerifyRootsForAdmission}`, `NodeContext::{SubmitBlock,DeriveCheckedEffects,VerifyBlockRootsForAdmission,ReconstructConnectPayload,DeriveV9Transition,ComputeRingTransition,ConnectAssembledBlock}`, `ReadTxFrom`, `DeserializeBlockBody`, `ReadBridgeInSections`, `IsCanonicalWord`, `ApplyPlaced`, `permute24`, `BridgeState::ApplyBlock`, `FoldReleaseVerifier::VerifyBatch`, the reject enums.
- Code read:
  - Node: `node/src/chainstate/{block_commit.cpp, block_prescreen.hpp, block_transition.cpp, coin_state_commit_sink_graft.cpp (GetPayload, OnConnect), chainstate_manager.cpp (ConnectFromFork, ConnectTip, AdmissionVerdictFor, FindMostWorkCandidate), bridge_state.cpp (ApplyBlock release section)}`; `node/src/node/node_context.cpp` (SubmitBlock 2783-3006, ConnectAssembledBlock 2015-2125, ComputeRingTransition / DeriveV9Transition 3192-3320, DeriveCheckedEffects / admission / pending / reconstruct 3843-3976); `node/src/tx/transaction.cpp` (ReadTxFrom, DeserializeBlockBody, ReadBridgeInSections); `node/src/ledger/{payload_root.cpp, ledger_abi.cpp, xmss_verify.cpp}`; `node/consensus/{poseidon2_w24.hpp, poseidon2.hpp (apply_mat4), xmss_w24.hpp (deserialize), ledger.hpp (reject enums, release_fee)}`; `node/src/consensus/bridge_release_gate.hpp`; `node/src/consensus/fold/release_verifier_fold.cpp`.
  - Prover: `prover/validity/src/{tx_wire.rs (decoders), xmss_sig.rs, sig.rs (wots_deserialize), hash.rs, poseidon2_w24.rs, state_machine.rs (reject enums, release fee), signing_domain.rs}`; `prover/fold/specie-fold/src/{abi.rs (verify_aggregate, release ABI, prove header weld), screen.rs, vk.rs (verify_supplied_wrap, verify_batch_burn_wrap, deserialize_wrap_proof), encoding.rs (decode_proof_canonical), gadgets.rs (c_perm24), prove.rs (parse_block_body, TraceDomainGuard), fold_core.rs (fold, entering_height)}`.
  - Formal and tests: `formal/kat/{gen_acceptkat.py, AcceptKat.lean}`, `formal/Specie/Machines/BridgeModel.lean:177`, `formal/docs/nativechecks-inventory.md` §20-21, `prover/fold/specie-fold/tests/{lean_accept_export.rs, release_native_fold_parity.rs}` headers.
  - Spec: `node/specs/CSM-STATE-MACHINE.md` §1 (parent-relative root admission).

## Argument summary

### A — Arithmetic and encoding agreement
Claim (strongest reading): for every value carried as a field element, both sides interpret the same bytes as the same element or both reject. For every shared primitive, both sides compute the same function on the shared domain. Adversary: any block or peer author.

1. **Native decoders reject `>= p`.**
   - `transaction.cpp:ReadTxFrom` checks with `IsCanonicalWord`: chain_id, dest and nonce (v2); the 4 param Words (v3); owner and salt on every input and output. It requires `mint_selector`, `envelope_version` and `staleness_window` to be `< p`, and amounts `<= A_MAX`.
   - `DeserializeBlockBody` checks coinbase owners. `ReadBridgeInSections` checks release chain_id, dest and nf, and the 5 param Words.
   - The header (`blake3_pow.cpp:PowWords`) checks stateRoot, ringRoot, executionRoot and bridgeRoot. `PowHash` returns `nullopt`, and `AcceptBlockHeader` rejects with "high-hash".
   - Signatures: `xmss_w24.hpp:deserialize` checks every sigma, auth and kp limb and requires `leaf_index < 2^H`.
2. **Rust decoders reject the same set.**
   - `tx_wire.rs:Cur::word` always calls `word_from_bytes_checked_12`. `parse_tx` and `deserialize_producer_body_batch_v2` mirror the C++ checks field by field: version, counts, `A_MAX`, `mint_selector`, envelope and staleness `< 0x7f000001`, idx `< CAPACITY`, `sig_len <= WIRE_SIG_LEN`, gross `<= MAX_RELEASE_AMOUNT`, and the plen/vlen caps, which are equal: `1<<19`/`1<<18` on both sides.
   - `xmss_sig::deserialize` and `sig::wots_deserialize` match the C++ codec.
   - The fold ABI's `word12_from_bytes_le` and `verify_aggregate_impl` compare header roots byte-wise against canonical PI encodings, and `pow_hash` rejects non-canonical roots.
   - Production code uses the unchecked `word_from_bytes_12` only on canonical-by-construction bytes. No untrusted call site was found.
3. **Reduce-versus-reject is moot for hashing.** The native `permute24` does not reduce: `SPECIE_ENSURE(s[i] < P)` aborts. The abort path is therefore the risk, not reduction. Every native call site that hashes untrusted Words receives them after step 1:
   - commitments in `AppendBodyOps` and `TxidWithDomain`;
   - `RegParamsChainId`;
   - `ReleaseSalt` / `DeriveReleasedCoin`;
   - `ComputePayloadRoot`, which is SHA-256 over bytes, not Poseidon2;
   - `ComputeExecutionRoot`, which takes derived commitments;
   - `IsNullifierSpent`, which pre-checks canonicality and reports "not spent".
   `ApplyPlaced` reads effects without a canonicality check (`RdW12`), but those effects are derived from hash outputs, which are canonical.
4. **Hash primitive identity.**
   - The C++ `RC_BEG24`/`RC_END24`/`RC_PART24`/`DIAG24`/`SUM_COEFF24` spot-check equal to `poseidon2_w24.rs`.
   - The round structure is the same: 4+23+4 rounds, x^3, initial external layer.
   - `apply_mat4` (C++) and `c_ext_layer24` (fold gadget) compute the same matrix [[2,3,1,1],[1,2,3,1],[1,1,2,3],[3,1,1,2]].
   - The internal layer `s_i = SUM_COEFF*Σs + DIAG_i*s_i` is the same in C++ and in the gadget, which imports the Rust tables.
   - `amount_word_12` is a 16/16 split in limbs 0 and 1 on both sides. Rust panics and C++ aborts above `A_MAX`, but decoders reject earlier.
   - `coinbase_salt_12` truncates to u32 identically. Heights are below 2^24, so the `% P` is inert.
   - The `release_fee` formulas are identical (`u128` vs `unsigned __int128`, floor division, `max(F_FEE, ·)`).
5. **Gaps / composition.** The children as written cover the parent, provided the deferred in-circuit children hold: bit-decomposition canonicality, BLAKE3, recursion Poseidon2 gates, domain separation. Those carry the in-circuit half of the claim, which I did not argue.

### B — Reject-reason agreement where it changes accept/reject
Claim: the set of blocks each side refuses is the same. Where diagnostics differ, the verdict does not. A consensus-input violation is a reject on both sides, never a pass, abort or retry on one.

1. **Inventory.**
   - `ledger.hpp:223-260` `Reject` and `state_machine.rs:499-536` `RejectReason` match name for name and in order. `BlockReject` matches, with Rust's `TxInvalid(RejectReason)` as a payload variant.
   - Codes reach verdicts only through `ClassifyValueGateResult`: `<0` → `COINSTATE_ERR` (local), `>0` → `VALUE_FAIL`.
   - In the release ABI, `rc>0` → `BadReleaseProof` → `VALUE_FAIL`. No code distinguishes accept from reject beyond its sign.
2. **Precedence.**
   - `Connect` runs parse → signatures → `PrescreenBody` (ceiling, position, expiry, release height, register envelope) → value gate → bridge apply → effects → state root. Each early return is a reject class, never an accept, so ordering cannot turn a reject into an accept.
   - `OnConnect` additionally gates `VALUE_FAIL`/`STATE_MISMATCH`/`BRIDGE_MISMATCH` behind local-integrity checks. These convert a reject into a halt, never into an accept.
3. **Verdict kind.**
   - (a) A body-bound consensus violation found by `DeriveV9Transition` is handled three ways depending on the path. The violations include ring/exec root lie, capacity class 0 with the real matured count, release below floor (via `CheckRelease` in `AppendBodyOps`), and bad bridge position. In `SubmitBlock` (parent bodies present) it gives `MarkHeaderFailedOnStructuralReject`. At admission it gives `LIE` (dropped, never condemned). At connect it gives `PayloadOutcome::Mismatch` → `BODY_MISMATCH` → park plus `RECONSTRUCT_RETRY`. This matches `CSM-STATE-MACHINE.md` §1 and does not cause acceptance. It does diverge in kind from the circuit side, which simply has no proof.
   - (b) Release verifier. Node `rc<0` → `VerifierUnavailable` → `RELEASE_VERIFY_UNAVAILABLE` → `ENGINE_POISONED` → FATAL. Negative codes reachable from block content: `-1` needs network-id or arg-shape faults, which are node-controlled. `-2` needs non-canonical words, which the node pre-checks (`witness_shape_ok`) and the decoder rejects. `-3` needs a panic. Inside `accept_batch_release_inner`, proof decode and VK decode/verify each have their own `catch_unwind` → positive reject. The rest is length-checked indexing on canonical data. So the step holds, with one fragility: any future reachable panic in that function halts all nodes on one block.
4. **Composition.** The children cover the parent. Their wording ("never an abort ... retry ... on one side") flags (a) as a literal mismatch. Because the spec makes it deliberate, I record it as a note, not an issue.

### C — Native entry points apply one rule set
Claim: submit, connect, reconstruct, pending verify, admission and local mint compute the same verdict and post-state from the block's own parent and height.

1. **Single derivation.**
   - `DeriveV9Transition(parent, height, bb)` is the only place effects, ring root and exec root are derived. It is called by:
     - `SubmitBlock` with `parent` and `parent->nHeight+1`;
     - `DeriveCheckedEffects`, with `index.pprev` and `index.nHeight`, through `VerifyPendingPayload` and `ReconstructConnectPayload`;
     - `VerifyBlockRootsForAdmission`;
     - the mint and template paths.
   - It uses ancestor bodies only (via `ComputeRingTransition`), not live state, so all callers see the same inputs.
   - `RequiredBaseFee(pprev)` is checked in the same three verdict paths.
2. **Connect is authoritative and uses only validated copies.**
   - `GetPayload` uses a pending body only after `m_verify_pending` re-derives effects. Caller effects are discarded, the code fails closed without a verifier, and otherwise re-reads the stored body.
   - `OnConnect` checks the live coin root against `pprev->stateRoot` (`ENGINE_POISONED` if they differ). It then passes `index.nHeight`, `index.baseFee`, `index.stateRoot`, `index.bridgeRoot` and the body-derived `bridgeOpDigest` to `Connect`.
   - `Connect` re-parses the same bytes, re-verifies signatures and applies the full rule set.
   - Local mint (`ConnectAssembledBlock`) goes through `SetPendingPayload` → `ActivateBestChain` → the same connect.
3. **Submit-only checks.**
   - `CheckHeaderContextFree`, nBits, MTP and future time are repeated in `AcceptBlockHeader`.
   - `BlockCapacityClass(..., matured=0, ...)` is weaker than the connect check with the real matured count.
   - `MAX_PAYLOAD_BYTES` applies only in `SubmitBlock`. Every network block enters via `SubmitBlock`, and own-mint blocks are bounded by the template. This is a sliver, recorded under out-of-scope.
4. **Admission memo** (`m_admission_matched`, keyed by `CBlockIndex*`, never invalidated): the verdict is a function of the block hash (fixed parent chain plus payloadRoot-bound bodies). `CBlockIndex` objects are not freed, so the memo is sound. Admission is a selection filter only; connect re-derives everything.
5. **Prover side uses the block's own height.**
   - `fold_core::fold` sets the trace signing domain with `entering_height(prev_agg) = prev_height+1`.
   - `prove.rs` uses `self.height+1`.
   - `parse_block_body` takes `h` from the same source.

### D — Mirror and reference faithfulness
Claim: every component that claims to mirror one side computes that side's rules.

1. **Rust mirror the node consults for a verdict: release screen.**
   - Its fee, floor and cap (`check_release_amount`) equal C++ `release_net` / `CheckRelease`.
   - It requires one chain id per batch, as C++ `ApplyBlock` does.
   - It binds the registry pins and checks the `cfg` word. The C++ side relies on `chain_id_12(params) == chain_id`, which binds `cfg` through registration.
   - The bridge parent run argued the binding to the in-circuit check.
2. **Rust mirror the prover consults for completeness: `parse_block_body` / `tx_wire`.** The rules match the node (step A.2). The extra screens (ramp height, matured count, signatures, class) are equal to or weaker than node rules for node-valid blocks.
3. **Lean accept evidence: gap, filed.** `gen_acceptkat.py` and `AcceptKat.lean` are generated from `screen::accept_release_stateless`. That gate is flat-fee and single-release with per-release PIs. Its own module doc says it "must not gain callers". The generator calls it "the decision behind the C-ABI `specie_accept_release_stateless`", but that symbol no longer exists. `ReleaseAcceptedM`'s PI conjuncts do not model the production 57-PI batch wrap (batch digest, count, domain limbs) or the ad-valorem fee.
4. **Parity evidence.** `release_native_fold_parity.rs` compares `accept_batch_release_self_cert` with `accept_batch_release_stateless` on Regtest. Both are thin wrappers over the same `accept_batch_release_inner`, so this is a self-comparison of one Rust implementation, not native C++ against the circuit. Recorded under enumeration additions.
5. **Known item:** the fold VK / verifier-profile rebake for the 23/59/62 recursion raise. It is recorded once as known and not re-investigated.

## Issues filed
- `issues/plausible/lean-release-accept-evidence-targets-legacy-single-release-gate.md` (Info)

## Unanchored findings
- None.

## Out-of-scope observations
- `MAX_PAYLOAD_BYTES` (rule:bodysize) is enforced only in `SubmitBlock`, not in `Connect` or `ConnectAssembledBlock`. Every peer block enters through `SubmitBlock`, so verdicts agree. A locally minted oversize block would connect locally and be refused by peers. That is a local-mint robustness issue, not a node/circuit disagreement.
- `formal/docs/nativechecks-inventory.md` §21 cites `Reject::RegParamsChainId`, which exists in neither enum. This is a documentation stale reference; it is included in the filed issue as context.

## Items to add to enumeration lists
- **To `security-properties.md`**: under Reject-reason agreement / Verdict-kind agreement, add `Node-linked Rust verifier panics on block-supplied bytes are unreachable — a caught panic maps to a node halt, not a reject, so every reachable panic is a network-wide halt the circuit does not share`.
- **To `failure-modes.md`**:
  - `Formal or KAT evidence exported from a legacy or test-only twin of a production gate (different fee rule, PI layout or batching), while the generator and docs describe it as the production decision`.
  - `Native-versus-fold parity test compares two wrappers of the same Rust function on one network, cited as native/circuit parity`.
  - `Body-bound consensus violation condemned on one native path (submit) but only parked or dropped on others (admission, connect), so condemnation of a block depends on arrival order`.
- **To `code-locations.md`**:
  - `prover/fold/specie-fold/src/screen.rs` (`accept_batch_release_inner`, `accept_release_stateless`).
  - `prover/fold/specie-fold/src/vk.rs` (`verify_supplied_wrap`, `verify_batch_burn_wrap`, `deserialize_wrap_proof`).
  - `prover/fold/specie-fold/src/encoding.rs:decode_proof_canonical`.
  - `formal/kat/gen_acceptkat.py`, `formal/kat/AcceptKat.lean`.
  - `prover/fold/specie-fold/tests/{lean_accept_export.rs, release_native_fold_parity.rs, panic_unwind_pinned.rs}`.
  - `node/src/chainstate/block_prescreen.hpp`.
- **To `spec-statements.md`**: `node/specs/CSM-STATE-MACHINE.md` §1 "A non-MATCH block is dropped from selection, never condemned (`BLOCK_FAILED_VALID`) from the verdict", and the LIE definition.

## Missing from targets
- No toolchain (cargo, cmake, Lean), so `lean_accept_export`, `release_native_fold_parity` and `gen_acceptkat.py --check` could not be run to confirm the evidence gap dynamically.

## Ambiguities / uncertainties
- B's verdict-kind child, read literally, is violated by the documented admission/connect park policy. The user should decide whether the property means "reject vs accept" or "reject vs park/halt". I read it as the former for filing purposes.
- The tests that would settle the remaining risks:
  - A fault-injection test making `accept_batch_release_inner` panic, to confirm node FATAL vs reject.
  - A unit test changing `release_fee_bps` only in Rust, to confirm the Lean KATs stay green.
  - A `SubmitBlock` vs out-of-order-arrival test with a ring-root lie, to confirm condemn vs park.
