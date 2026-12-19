# `NativeChecks` field register

[`NativeChecks`](../Specie/Block/BlockComposition.lean) collects the **21 fields** assumed natively by the Lean block composition (`validBlock_scaffold`) rather than derived from the proof trace. Every field is a consensus premise supplied from outside the Lean model: this register maps each field to the Lean proposition, the enforcing production code, and the correspondence evidence and limits.

This document does not claim that the C++ node is proved by Lean. The Lean theorem is conditional on `NativeChecks` (alongside `ValidParent`, `ComponentProofs`, `CryptoAssumptions`, and `BridgeEvidence`). Completeness and path resolution are checked by [`check_nativechecks_inventory.py`](../../ci/lean/check_nativechecks_inventory.py).

## 1. `height`

- **Lean premise:** `hdr.height = ctx.parent.height + 1`.
- **Production enforcement:** Structural by construction. Wire headers carry no height field; `BlockManager::AddToBlockIndex` (`node/src/chainstate/block_manager.cpp`) assigns `pindex->nHeight = pprev->nHeight + 1` (and `0` at genesis) when indexing a header against its parent.
- **Evidence and limits:** Every connect, relay, and aggregate-verification path derives height from the indexed `CBlockIndex` rather than untrusted header bytes. Because `Header.height` is model-only, no wire-format check exists; correspondence rests on index-height propagation across node consumers.

## 2. `prev`

- **Lean premise:** `hdr.prevId = headerId ctx.parent`.
- **Production enforcement:** Structural by parent lookup. `ChainstateManager::AcceptBlockHeader` (`node/src/chainstate/chainstate_manager.cpp`) and `BlockManager::AddToBlockIndex` (`node/src/chainstate/block_manager.cpp`) resolve `header.hashPrevBlock` via `LookupBlockIndex`, rejecting unconnecting headers whose parent is not indexed.
- **Evidence and limits:** `conformance/header_kats.json` pins header serialization and block-id derivation, tested by `node/test/unit/consensus/header_kat_tests.cpp`. In Lean, `formal/Specie/Block/PowInstantiated.lean` instantiates `headerId` via `formal/Specie/Block/PowHeaderRel.lean` (lossless encoding of the 32-byte PoW hash into `Word`), and `formal/kat/PowKat.lean` checks the PoW digest stages against exported vectors.

## 3. `version`

- **Lean premise:** `hdr.formatVersion = Q.FORMAT_VERSION ∧ hdr.rulesVersion ∈ Q.ACCEPTED_RULES`.
- **Production enforcement:** `CheckBlockHeaderFields` (`node/src/chainstate/validation.cpp`) enforces exact equality `header.nVersion == BLOCK_FORMAT_VERSION` (rejecting `"bad-version"` before PoW on every header path) and exact equality `header.rulesVersion == consensus::RULES_VERSION` (rejecting `"bad-rulesversion"`).
- **Evidence and limits:** Both conjuncts are natively enforced at least as tightly as Lean assumes (`node/test/unit/chainstate/csm_validation_tests.cpp` and `csm_header_reject_tests.cpp`), and the proof also binds `formatVersion` in the header limbs (`formal/Specie/Protocol/ValidBlock.lean`).

## 4. `pow`

- **Lean premise:** `PoWValid hdr`.
- **Production enforcement:** `CheckBlockHeader` (`node/src/chainstate/validation.cpp`) and `ChainstateManager::AcceptBlockHeader` (`node/src/chainstate/chainstate_manager.cpp`) call `specie::consensus::CheckProofOfWork` (`node/src/chainstate/pow.cpp`), which checks compact-target validity (`nBits`), canonical field-prime limb bounds on header roots, and `hash <= target`.
- **Evidence and limits:** `conformance/header_kats.json` and `node/test/unit/consensus/header_kat_tests.cpp` test PoW digest, target checks, and non-canonical rejection. In Lean, `formal/Specie/Machines/PowSpec.lean` models compact-target decode and PoW comparison, `formal/Specie/Block/PowInstantiated.lean` specializes the block scaffold to concrete BLAKE3 PoW (`PowHeaderRel`), and `formal/kat/PowKat.lean` plus `formal/instances/RefChainPowTwin.lean` check stage-by-stage agreement against exported vectors.

## 5. `difficulty`

- **Lean premise:** `hdr.nBits = H.asertNbits a.nTime ctx.parent.nTime ctx.parent.height` for `hdr.height >= 2` (anchored at height `1`), and `hdr.nBits = Q.MAX_TARGET_NBITS` for `hdr.height < 2`.
- **Production enforcement:** `ContextualCheckBlockHeader` (`node/src/chainstate/consensus_graft.cpp`) compares `header.nBits` against `GetNextWorkRequired` / `RequiredBitsForHeader`, which computes the ASERT target via `specie::consensus::CalculateASERT` (`node/src/chainstate/pow.cpp`) using 512-bit intermediate arithmetic and saturating shift clamping.
- **Evidence and limits:** `conformance/difficulty_kats.json` is shared across Rust, C++ (`node/test/unit/consensus/asert_kat_tests.cpp`), and Lean (`formal/Specie/Block/AsertSpec.lean`, generated via `ci/lean/gen_difficulty_vectors.py`). `AsertSpec.lean` models the exact integer ASERT calculation and compact encoding; `Prim.asertNbits` remains an abstract parameter in the generic scaffold until wired to `AsertSpec`.

## 6. `time`

- **Lean premise:** `median (((ctx.parent :: ctx.older).take 11).map Header.nTime) < hdr.nTime`.
- **Production enforcement:** `ContextualCheckBlockHeader` (`node/src/chainstate/consensus_graft.cpp`) checks `header.nTime > pindexPrev->GetMedianTimePast()` (rejecting `"time-too-old"`). The node also enforces an upper future-time bound (`MAX_FUTURE_BLOCK_TIME`, rejecting `"time-too-new"`) that is outside `NativeChecks`.
- **Evidence and limits:** Exercised by `node/test/unit/chainstate/consensus_graft_timestamp_tests.cpp` and the RefChain fixtures (`formal/instances/RefChainNative.lean`). Genuine native consensus rule (cannot be proved solely from the intra-block trace).

## 7. `parses`

- **Lean premise:** `decode hdr.rulesVersion body.words = some (coinbase, matured, txs, releases)`.
- **Production enforcement:** Block-body deserialization in `node/src/tx/transaction.hpp` (invoked by `NodeContext::SubmitBlock` in `node/src/node/node_context.cpp` and `BlockCommit::Connect` in `node/src/chainstate/block_commit.cpp`) parses wire bytes into `BlockBody` with canonical field-limb and exact-length checks; malformed bodies are rejected before execution.
- **Evidence and limits:** Shared wire-boundary vectors in `conformance/parse_boundary_kats.json` and `conformance/tx_kats.json` are checked by `node/test/unit/node/parse_boundary_kat_tests.cpp`, `node/test/unit/tx/body_parse_boundary_tests.cpp`, and `node/test/unit/tx/transaction_tests.cpp`; Lean decoding is modeled in `formal/Specie/Block/BodyWireDecode.lean` and exercised by `formal/kat/ExecKat.lean` and `formal/instances/RefChainDecode.lean`. Cross-implementation parser equivalence is vector-tested, not formally proved.

## 8. `payload`

- **Lean premise:** `hdr.payloadRoot = H.payloadRoot body.words`.
- **Production enforcement:** `specie::ledger::ComputePayloadRoot` (`node/src/ledger/payload_root.cpp`) recomputes the RFC-6962 SHA-256 Merkle root over coinbase, transaction, matured-slot, and release leaves. `NodeContext::SubmitBlock`, `NodeContext::DeriveCheckedEffects`, and `NodeContext::VerifyBlockRootsForAdmission` (`node/src/node/node_context.cpp`) verify equality against `header.payloadRoot`.
- **Evidence and limits:** `conformance/payload_kats.json` provides shared vectors checked by C++ (`node/test/consensus/reference/check_payload.cpp`) and Lean (`formal/kat/PayloadKat.lean`, `formal/instances/RefChainPayloadBinds.lean`).

## 9. `size`

- **Lean premise:** `H.payloadBytes body.words <= Q.MAX_PAYLOAD`.
- **Production enforcement:** `NodeContext::SubmitBlock` (`node/src/node/node_context.cpp`) rejects any block payload exceeding `specie::consensus::MAX_PAYLOAD_BYTES` (`33,488,896` bytes, `node/src/consensus/consensus_constants.h`), and `node/src/chainstate/body_store.cpp` enforces the same cap on body storage.
- **Evidence and limits:** Constant parity (`MAX_PAYLOAD = 33488896`) matches `conformance/consensus_constants.json`, `node/consensus/ledger.hpp`, and `formal/instances/RefChainPrim.lean`. Occupancy and payload-byte bounds are tested by `conformance/occupancy_kats.json` and `node/test/consensus/reference/check_occupancy_kats.cpp`.

## 10. `capacity`

- **Lean premise:** `H.blockCapacityLoad cb_len total_in total_out n_v2 n_v3 matured_len releases_len <= Q.MAX_BLOCK_LOAD`.
- **Production enforcement:** `specie_core::block_capacity_load` and `specie_core::block_capacity_class` (`node/consensus/ledger.hpp`) compute proving capacity load against `TOP_SIG_CLASS = 512`. The full premise (including `matured.size()`) is enforced in `NodeContext::DeriveV9Transition` (`node/src/node/node_context.cpp`), called from `DeriveCheckedEffects` and `VerifyBlockRootsForAdmission` before connect; `NodeContext::SubmitBlock` also runs an early check with `n_matured = 0`.
- **Evidence and limits:** Constant parity (`MAX_BLOCK_LOAD = 512`) matches `TOP_SIG_CLASS` across `conformance/consensus_constants.json`, `node/consensus/ledger.hpp`, and `formal/instances/RefChainPrim.lean`. Shared vectors in `conformance/occupancy_kats.json` are checked by `node/test/consensus/reference/check_occupancy_kats.cpp`, `node/test/consensus/reference/check_capacity_class.cpp`, and `prover/validity/src/state_machine.rs`. Callers must distinguish `block_capacity_load` (proving-class bound) from `block_load` (base-fee steering).

## 11. `ring_root`

- **Lean premise:** `∃ r, RingStep ctx.ring hdr.height (body.coinbase.map (commit H)) r ∧ hdr.ringRoot = ringRoot r`.
- **Production enforcement:** `NodeContext::DeriveV9Transition` / `ComputeRingTransition` (`node/src/node/node_context.cpp`) pushes the wire coinbase commitments into the maturity ring and compares the resulting root against `header.ringRoot` in `NodeContext::DeriveCheckedEffects` and `NodeContext::VerifyBlockRootsForAdmission`.
- **Evidence and limits:** This check supplies the wire-to-proof binding for coinbase outputs (`RingWelds` connects `header.ringRoot` to the trace coinbase). Exercised across the RefChain ring fixtures (`formal/instances/RefChainRingTwin.lean`, `formal/instances/RefChainNative.lean`) and `conformance/coinbase_kats.json`.

## 12. `release_height`

- **Lean premise:** `body.releases ≠ [] → Q.AGG_LAG < hdr.height`.
- **Production enforcement:** Enforced natively at `NodeContext::SubmitBlock` (`node/src/node/node_context.cpp`), `BlockCommit::Connect` (`node/src/chainstate/block_commit.cpp`), and `node/consensus/ledger.hpp` (`AGG_LAG = 6`, `node/src/consensus/consensus_constants.h`), rejecting any block carrying op-4 releases at `height <= AGG_LAG`. Also enforced in-circuit by the release-height constraint.
- **Evidence and limits:** Constant parity (`AGG_LAG = 6`) matches `conformance/consensus_constants.json` and `formal/instances/RefChainPrim.lean`. Both native and in-circuit channels are tracked in `docs/security/REJECT-REASON-CHANNELS.md` and exercised in `node/test/unit/node/bridge_k32_connect_tests.cpp`.

## 13. `bridge_ops`

- **Lean premise:** `Specie.Machines.BridgeShape.BridgeOpsWithinLimit H body` (at most `MAX_BRIDGE_PROOFS = 32` bridge operations).
- **Production enforcement:** `BridgeOpsWithinCeiling` and `NoTxAfterBridgeOp` (`node/src/consensus/bridge_op_ceiling.hpp`), invoked at `NodeContext::SubmitBlock` (`node/src/node/node_context.cpp`) and `BlockCommit::Connect` (`node/src/chainstate/block_commit.cpp`), enforce the combined per-block bridge-operation ceiling `n_v2 + n_v3 + n_rel <= MAX_BRIDGE_PROOFS` (`32`), the per-block release-batch cap `MAX_RELEASE_BATCHES` (`4`), and contiguous suffix placement (`v1* (v2|v3)*`).
- **Evidence and limits:** Production enforcement is tested by `node/test/unit/consensus/bridge_op_ceiling_tests.cpp` and `node/test/unit/node/bridge_k32_connect_tests.cpp`. The premise uses the production ceiling; `MAX_RELEASE_BATCHES = 4` is enforced in `Specie/Block/BatchPayload.lean` and `Specie/Block/BatchBridge.lean`.

## 14. `release_amounts`

- **Lean premise:** `∀ r ∈ body.releases, 0 <= r.gross ∧ r.gross <= Q.A_MAX ∧ r.gross <= Q.MAX_RELEASE_AMOUNT ∧ r.net = r.gross - releaseFee Q H hdr.height r.gross ∧ Q.FLOOR <= r.net`.
- **Production enforcement:** `specie::consensus::CheckRelease` (`node/src/consensus/bridge_release_gate.hpp`), `specie_core::release_net_ok` (`node/consensus/ledger.hpp`), and the prover release screening path (`prover/validity/src/bridge_verify.rs`, `prover/fold/specie-fold/src/screen.rs`) enforce `gross <= A_MAX`, `gross <= MAX_RELEASE_AMOUNT` (`1,000,000,000` units), and `net = gross - release_fee(height, gross) >= FLOOR` (`21,000` units).
- **Evidence and limits:** Production bounds and boundary rejects (`BelowFee`, `AmountRange`, `AmountLimitExceeded`) are tested by `node/test/consensus/reference/check_bridge_release_kats.cpp`, `node/test/unit/node/bridge_k32_connect_tests.cpp`, and `prover/validity/src/bridge_verify.rs`. The premise matches production: the height-dependent release fee and `MAX_RELEASE_AMOUNT` are both modelled.

## 15. `execution_root`

- **Lean premise:** `hdr.executionRoot = (opTable H body).foldl H.P ZERO`.
- **Production enforcement:** `NodeContext::DeriveV9Transition` (`node/src/node/node_context.cpp`) builds the canonical operation list and MD-fold via `BuildBlockOps` (`node/src/chainstate/block_transition.hpp`), and `NodeContext::DeriveCheckedEffects` and `NodeContext::VerifyBlockRootsForAdmission` verify equality against `header.executionRoot`.
- **Evidence and limits:** Supplies the wire-to-trace execution link (`Specie.Protocol.ExecLink.exec_link_of_native`). Shared vectors in `conformance/execution_kats.json` are checked by C++ (`node/test/consensus/reference/check_exec.cpp`) and Lean (`formal/kat/ExecKat.lean`), and the in-circuit digest weld is pinned by `docs/security/REJECT-REASON-CHANNELS.md`.

## 16. `tx_nonempty`

- **Lean premise:** `∀ tx ∈ body.txs, tx.inputs ≠ [] ∧ (tx.kind = .spend → tx.outputs ≠ [])`.
- **Production enforcement:** `node/consensus/ledger.hpp` rejects transactions with zero inputs (`Reject::MalformedNoInputs`) and spend transactions with zero outputs (`Reject::MalformedNoOutputs`), and `validate_bridge_lock` / `validate_bridge_register` require `outputs.size() == 1`.
- **Evidence and limits:** Genuinely native by necessity: a transaction emitting no operations produces no trace segment for the AIR to inspect. Exercised by `node/test/consensus/reference/check_differential.cpp` and `conformance/placement_kats.json`.

## 17. `wire_sig`

- **Lean premise:** `∀ tx ∈ body.txs, ∀ inp ∈ tx.inputs, SigVerify inp.coin.owner (message hdr.height Q H tx) inp.sig`.
- **Production enforcement:** `VerifyBlockSignatures` (`node/src/chainstate/block_commit.cpp`) dispatches through `node/src/ledger/sig_scheme.h` to `VerifyXmssSig` (`node/src/ledger/xmss_verify.cpp`), verifying each input's XMSS-root signature over the transaction digest seed under the input coin's owner root.
- **Evidence and limits:** `conformance/xmss_signature_kats.json` is verified by `node/test/consensus/reference/check_xmss_signature_kats.cpp`, `node/test/consensus/reference/check_xmss_bds.cpp`, and `node/test/consensus/reference/check_xmss_kats.cpp`; Lean digest and signature-adapter vectors are checked by `formal/kat/DigKat.lean` and `formal/kat/SigKat.lean`. In the composed block theorem, `SigVerify` (`formal/Specie/Protocol/SigVerifyInst.lean`) remains an abstract parameter rather than a proved equivalence to the C++ XMSS verifier.

## 18. `head_rules`

- **Lean premise:** For each wire transaction, `1 <= tx.expiry ∧ hdr.height <= tx.expiry`, `0 <= tx.feeMax <= Q.A_MAX`, `tx.expiry <= Q.A_MAX`, and `realizedFee + secFee <= tx.feeMax`.
- **Production enforcement:** `node/consensus/ledger.hpp` enforces expiry (`Reject::ExpiredTx`), 32-bit field bounds on `fee_max` and `expiry` (`Reject::AmountOverflow`), and the signed fee ceiling (`Reject::FeeCeilingExceeded`) across spend, lock, and register transactions.
- **Evidence and limits:** Wire-head bounds are checked natively because the execution operation table does not carry `fee_max` or `expiry`; the proof separately checks the trace head (`v1_head_attested`). Exercised by `conformance/fee_model_kats.json`, `conformance/placement_kats.json`, `node/test/consensus/reference/check_differential.cpp`, and `docs/security/REJECT-REASON-CHANNELS.md`.

## 19. `lock_chain`

- **Lean premise:** `tx.kind = .lock a o mc → o.canonical ∧ mc = mintCommit Q H o`.
- **Production enforcement:** Structural by construction. Wire v2 lock transactions carry the mint opening `(chain_id, a_lock, mint_selector, dest, nonce)` rather than a separate commitment; `LockFields::mint_commitment` (`prover/validity/src/tx_wire.rs`) and `Tx::derived_mint_commitment` (`node/src/tx/transaction.hpp`) derive `mc` directly from the opening, while wire parsing and `validate_bridge_lock` (`node/consensus/ledger.hpp`) enforce canonical field-element bounds (`mint_selector < p`).
- **Evidence and limits:** Honest decoder-refinement assumption: closing it formally requires proving decoder correspondence between the wire opening and `Kind.lock`. Derivation vectors are checked by `conformance/bridge_mint_kats.json`, `node/test/consensus/reference/check_bridge_mint_kats.cpp`, and `formal/kat/BridgeKat.lean`.

## 20. `lock_amount`

- **Lean premise:** `tx.kind = .lock a o mc → Q.FLOOR <= a ∧ a <= Q.A_MAX`.
- **Production enforcement:** `validate_bridge_lock` (`node/consensus/ledger.hpp`) enforces `MIN_LOCK_AMOUNT <= a_lock <= A_MAX` (`MIN_LOCK_AMOUNT = 21,084` units, `A_MAX = 2^32 - 1`, rejecting `Reject::BridgeLockAmountOutOfRange`), plus `change >= FLOOR` on the required single change output.
- **Evidence and limits:** Because `MIN_LOCK_AMOUNT > FLOOR`, production strictly implies the weaker Lean native input (`Q.FLOOR <= a`). Exercised by `node/test/consensus/reference/check_differential.cpp` and `node/test/unit/node/bridge_k32_connect_tests.cpp`.

## 21. `register_chain`

- **Lean premise:** `tx.kind = .register cid p → cid = chainIdFold Q H p`.
- **Production enforcement:** Structural by construction. Wire v3 registration transactions carry only `RegParams` and never transmit `chain_id`; `RegParams::chain_id` (`prover/validity/src/tx_wire.rs`) and `RegParamsChainId` in `BuildLedgerBlockView` (`node/src/chainstate/ledger_block_view.cpp`) and `BridgeState::ApplyBlock` (`node/src/chainstate/bridge_state.cpp`) derive `chain_id` deterministically by folding the canonical parameter words with `DOM_CHAIN_ID`.
- **Evidence and limits:** Checked by `conformance/registration_kats.json`, `node/test/consensus/reference/check_registration_kats.cpp`, `formal/kat/BridgeKat.lean`, and `formal/kat/AcceptKat.lean`.

# Summary across all 21 fields

| Category | Fields | Notes |
|---|---|---|
| Structural by construction | `height`, `prev`, `lock_chain`, `register_chain` | Index-assigned height/parent lookup and derived `mint_commitment`/`chain_id` (never transmitted) |
| Shared-vector differential (C++, Rust, Lean) | `difficulty`, `payload`, `execution_root` | Same KAT family consumed across implementations |
| Natively enforced with KAT / differential coverage | `version`, `time`, `size`, `capacity`, `ring_root`, `release_height`, `bridge_ops`, `release_amounts`, `tx_nonempty`, `head_rules`, `lock_amount` | Native node checks backed by unit tests, KATs, and RefChain fixtures |
| Decoder-refinement or abstract-predicate premise | `parses`, `pow`, `wire_sig` | Wire-parser equivalence and abstract `SigVerify` / `PoWValid` (instantiated separately in `PowInstantiated.lean`) |
