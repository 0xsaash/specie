# Conformance artifacts

Shared test inputs for the prover, the node, the wallet and the validation gates. The numeric values
in `consensus_constants.json` are normative. Each KAT is normative for the checks it states, not a
claim of whole-block validity or a complete network definition. The role of each artifact in the
specification bundle is recorded in [`docs/spec/spec-artifacts.json`](../docs/spec/spec-artifacts.json).

| Artifacts | Role |
|---|---|
| `VERSION` | Export revision, specification version and header rules version |
| `consensus_constants.json` | Consensus numeric values |
| `*_kats.json`, `witness_bundle_v1.json` | Conformance cases shared by the prover, node and wallet |
| `mainnet/fold_vk.*`, `regtest/fold_vk.*` | Fold verification keys and metadata per network (ring depth 7 on mainnet, 3 on regtest) |
| `mainnet/aggregate_kats/`, `regtest/aggregate_kats/` | Aggregate proof fixtures per network |

The [KAT consumer map](KAT-CONSUMERS.md) lists the tests that read each KAT family, and the limits
of the check that keeps it complete.

## Regenerating

The top-level JSON files are produced by `gen_conformance`:

```sh
(cd prover/validity && cargo run --release --bin gen_conformance)
```

`VERSION` is generated from the reference source. It is a revision label, not a digest of the
directory; the bundle and vendor manifests carry the file hashes. The fold keys and aggregate
fixtures have their own producers.

`ci/conformance.sh` checks the generated export, `ci/vendor_integrity.sh` checks the pinned file
hashes, and the KAT consumer gates check that every family has a consumer. Integration fixtures are
in `node/test/fixtures/`.

## Reading the vectors

The JSON files contain case inputs and expected results only. The
[consensus specification](../docs/spec/specie-data-structures-spec.tex) and the
[wallet specification](../docs/spec/specie-wallet-spec.tex) define the encodings and validity rules.

- `header_kats.json` does not designate a network genesis.
- `payload_kats.json` checks release-leaf serialization with sample witness bytes, not the validity
  of a release proof.
- In `xmss_signature_kats.json`, a WOTS leaf's `owner` is the leaf public key; a coin owner is an
  XMSS root.
- The `output_salt` in `wallet_kats.json` is a KDF vector. Outputs created by a wallet use the
  indexed `recipient_salt` rule in the wallet specification.
