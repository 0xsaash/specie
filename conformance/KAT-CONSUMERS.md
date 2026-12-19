# KAT consumer map

This map names the consumers of each top-level JSON conformance family. The
[consumer check](../ci/check_kat_independence.sh) confirms that every family is
listed and that the C++ checkers cited in the first table exist and appear in
the default `make check` target. It does not run the tests, inspect individual
cases, or establish implementation independence. Runtime results come from the
Rust, C++, fold and node test gates.

The aggregate proof fixtures are separate, under `mainnet/aggregate_kats/` and
`regtest/aggregate_kats/`. A test that calls the same helper that generated a
vector does not compare independent implementations. The rows name consumers
that recompute or parse the stated values through another path. Each KAT covers
its listed cases, not all inputs or whole-block validity.

## Reference consumers

| Family | Consumer and checked boundary |
|---|---|
| `bridge_mint_kats` | `check_bridge_mint_kats.cpp` and `check_bridge_coin_kats.cpp`: nullifier, salt, released coin and materialization samples. |
| `bridge_release_kats` | `check_bridge_release_kats.cpp`: release composition and roots. |
| `coinbase_kats` | `check_coinbase_kats.cpp`: coinbase salt. |
| `execution_kats` | `check_exec.cpp` (hardcoded digest vectors via `execution_digest_postramp`/`execution_digest`) and `block_transition_tests.cpp` (production `BuildBlockOps` → `ComputeExecutionRoot` path against `execution_kats.json`); `pq_w24_exec_digest_vs_circuit.rs` compares native `exec_digest_12_txbound` against host-side `public_inputs_msgs_active` on a synthetic 3-op block (does not read the JSON or run AIR constraints). |
| `fee_model_kats` | `check_fee_model_kats.cpp` plus wallet consumer: fee progression and arithmetic. The functional tests' specification model `spec_fee_model.py` checks itself against these vectors before use. |
| `history_accumulator_kats` | `check_history_kats.cpp`: frontier, roots, receipts, and boundary append. |
| `nullifier_kats` | `check_nullifier_kats.cpp`: indexed tree splice and roots. |
| `occupancy_kats` | `check_occupancy_kats.cpp` plus `occupancy_equivalence.rs`: payload size, load, and host-side `block_occupancy()` (not AIR trace constraints). `spec_fee_model.py` checks its occupancy against these vectors before use. |
| `payload_kats` | `check_payload.cpp`: body leaves and RFC-6962 root. |
| `placement_kats` | `check_placement_kats.cpp`: placed ledger roots and named rejects. |
| `registration_kats` | `check_registration_kats.cpp`: envelope, roots, and rejects. |
| `registry_kats` | `check_registry_kats.cpp`: registry roots and updates. |
| `state_kats` | `check_state_kats.cpp`: genesis and applied ledger roots. |
| `wallet_kats` | `check_wallet_kats.cpp` and `check_recover_kats.cpp`: signer/address outputs and six recovery paths; full root match requires the slow keygen path. |
| `xmss_signature_kats` | `check_xmss_signature_kats.cpp`, `check_xmss_bds.cpp`, `check_wots.cpp`, and `check_xmss_kats.cpp`: full signature, WOTS leaf, and owner-root construction. |

## Node byte and parser consumers

| Family | Consumer and limit |
|---|---|
| `difficulty_kats` | `asert_kat_tests.cpp` checks ASERT and compact decoding against configured PoW ceilings. |
| `header_kats` | `header_kat_tests.cpp` checks header bytes, identifier, PoW digest, target, and noncanonical rejection. |
| `parse_boundary_kats` | `parse_boundary_kat_tests.cpp` checks every parser vector and accepted-body round-trip. |
| `producer_body_kats` | `producer_body_kat_tests.cpp` checks producer-body framing and emitter fields; whole-block acceptance is separate. |
| `tx_kats` | `transaction_tests.cpp` checks transaction bytes, txid, and effects; signed bridge paths have additional integration tests. |
| `witness_bundle_v1` | `witness_bundle_tests.cpp` and fold codec tests check hand-authored bytes and `bridge_v3` cases; parity with the production emitter is not checked here. |
