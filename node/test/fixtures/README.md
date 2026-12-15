# Shared integration fixtures

These JSON fixtures are shared by Rust and C++ tests. The release source digest
includes them through the `node/` tree.

| File | Test boundary |
|---|---|
| `bridge_release_e2e.json` | Fold-produced register, lock, release and spend bodies checked by the node release test. |
| `journal.json` | Apply and revert journal encoding checked by the node engine test. |
| `release_accept.json` | Stateless release verifier verdicts checked through the fold and node C ABI. |
