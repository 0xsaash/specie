# Shared integration fixtures

These JSON fixtures are shared by Rust and C++ tests. The release source digest
includes them through the `node/` tree.

| File | Test boundary |
|---|---|
| `basefee_parents.json` | Parents mined by a regtest node, with their base fee, occupancy and the child fee the node wrote; written by `feature_basefee_parent_correspondence.py` and checked by the prover's `basefee_parent_correspondence` test. Regenerate it after a change to the body format or the fee rule: `SPECIE_FEE_PARENT_DUMP=node/test/fixtures/basefee_parents.json python3 node/test/functional/test_runner.py feature_basefee_parent_correspondence.py` (about 11 minutes). |
| `bridge_release_e2e.json` | Fold-produced register, lock, release and spend bodies checked by the node release test. |
| `journal.json` | Apply and revert journal encoding checked by the node engine test. |
| `release_accept.json` | Stateless release verifier verdicts checked through the fold and node C ABI. |
