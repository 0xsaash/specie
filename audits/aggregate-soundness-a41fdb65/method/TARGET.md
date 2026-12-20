# Target: specie

**Scope**: ad hoc: everything security-relevant to what was cloned into `targets/specie/`.

**System**: Specie is a pre-launch post-quantum proof-of-work reserve chain: a C++20 full node (`specied`) whose networking, storage (LevelDB) and validation shell are adapted from Bitcoin Core v32.1, with Specie-native coin state, bridge registry/reserves, history MMR, Bitcoin-anchored local finality, and Rust STARK validity and recursive fold provers (vendored Plonky3 / plonky2 forks) linked into the node. It has hash-based (XMSS/WOTS+) custody, three transaction types plus batched bridge releases, and permissionless bridges to external spend layers. The adversary is any peer, a miner with real proof of work, an external spend layer or relayer, and the environment (crashes, IO errors) of a node operator; users and bridges rely on every honest node deriving the same state and finality.

## Code
- `specie/` @ a41fdb65 (local integration commit; git archive, no `.git` directory; not yet published at this commit).
  - `node/src/` — the full node. Library order: `consensus, tx, storage, sync < ledger, mempool < chainstate < node < p2p, rpc < specied`.
    - `chainstate/` — block commit/connect/disconnect, ChainstateManager, block index persistence grafts, bridge state, recovery, validation, PoW; `chainstate/vendor/` is the vendored Bitcoin chainstate/block-manager adapter.
    - `ledger/` — coin state tree, ledger journal, WOTS/XMSS verification, payload root.
    - `storage/` — block DB, history store, crash-injection seams.
    - `node/` — init, orchestration, history accumulator/service, frontier follower, fold producer plumbing.
    - `anchor/` — Bitcoin anchoring (SPV chain, sources, watcher, verification).
    - `mempool/`, `tx/`, `p2p/`, `rpc/` (including `light_serve.cpp` for light clients), `consensus/`.
    - `bitcoin_shell/` — adapted Bitcoin Core v32.1 (net, dbwrapper, LevelDB, headerssync, chain, serialize, ...); `provenance/` records origin and `// SPECIE:` modifications.
  - `node/consensus/` — header-only value rules, WOTS+, Poseidon2.
  - `prover/validity/` (Rust) — block AIR and validity prover; `vendor/plonky3` (Telos Plonky3 @ cf7bd91, patched) and `vendor/p3-uni-stark`.
  - `prover/fold/` (Rust) — recursive fold prover/verifier and C ABI linked into the node; `vendor/plonky2_goldibear` (fork @ 3244adf73897aad38a038531fe2d00168ded50d8, patched).
  - `prover/cuda-dft/` — optional CUDA kernels.
  - `relayer/` (Rust) — permissionless bridge-in relayer daemon.
  - `wallet/` — wallet daemon, core, UI, indexer.
  - `miner/` — CPU miner.
  - `formal/` — Lean 4 model and proofs about the block circuit, CBMC and Verus harnesses.
  - `conformance/` — known-answer vectors shared by all implementations (generated).

## Specification and design documents
Start with the consensus specification for protocol rules and `node/specs/` for node state behaviour.
- `specie/docs/spec/specie-data-structures-spec.tex` (+ `.pdf`) — consensus specification: state tree, transactions, blocks, bridge, proof objects, launch parameters; **normative**; in-repo.
- `specie/docs/spec/*.json`, `docs/spec/generated/` — normative profiles (verifier, Poseidon2, Bitcoin anchor, network parameters) and generated constants; **normative**.
- `specie/node/specs/` — CSM-STATE-MACHINE, NODE-ORCHESTRATION, RESTART-RECOVERY, DURABLE-WRITE-ORDERING, REORG-EFFECTS, FOLD-PRODUCER-STATE-MACHINE, PROOF-HANDLING-SPEC, BLOCK-BODY-WIRE-FORMAT, BRIDGE-IN-RELAYER; node behaviour specifications (normative for the node, not for consensus).
- `specie/docs/spec/specie-wallet-spec.tex` — wallet specification; normative for wallets.
- `specie/docs/spec/SPEC-COMPANION.md` — design rationale; informative.
- `specie/docs/whitepaper/specie-whitepaper.tex` — overview; informative.
- `specie/docs/papers/*.tex` — block validity in Lean, soundness analysis, security of the reserve ledger, monetary policy; informative (arguments for the design).
- `specie/docs/security/` — security properties, reject channels, bridge-in trust record, anchor-conflict runbook; informative.
- `specie/docs/design-tradeoffs.md`, `specie/docs/reject-reasons.md`, `specie/docs/changes.md` — informative.
- `specie/formal/ARCHITECTURE.md`, `specie/formal/docs/` — formal development guides; informative.

## Dependencies
Security-critical code that is in the tree (vendored or forked; nothing was fetched into `deps/`):
- Bitcoin Core v32.1 (`f0de87f040621468b956f01f526a43a010310501`), adapted under `node/src/bitcoin_shell/` and `node/src/chainstate/vendor/`, including LevelDB (`bitcoin_shell/leveldb/`) — the storage engine for block index and chain state; per-file provenance in `provenance/`.
- BLAKE3 C 1.8.5 — `node/third_party/blake3/` (PoW, hashing).
- libsecp256k1 — `node/third_party/secp256k1/` (Bitcoin anchoring).
- libevent — `node/third_party/libevent/` (RPC/HTTP).
- Plonky3 (Telos fork @ cf7bd91, patched) — `prover/validity/vendor/plonky3`, `prover/validity/vendor/p3-uni-stark`.
- plonky2 GoldiBear fork (@ 3244adf7, patched) — `prover/fold/vendor/plonky2_goldibear`.

Security-relevant crates.io dependencies pinned in `prover/fold/Cargo.lock` (linked into `specied`), `prover/validity/Cargo.lock` and `relayer/Cargo.lock`: blake3 1.8.5 (relayer 1.8.9), sha2 0.10.9, serde_cbor 0.11.2, serde 1.0.228 (relayer 1.0.230), serde_json, hex 0.4.3, ckb-merkle-mountain-range 0.6.1, rayon 1.12.0, rand 0.8.6/0.9.4/0.10.x. Not fetched; see below.

Left out deliberately: logging, CLI, UI (wallet/ui and its Tauri/npm deps), test-only and dev dependencies (Boost for unit tests, env_logger), build tooling, libsodium (wallet only), the system `curl` binary run as a subprocess by the anchor Esplora source.

## Implementation groups
Headings for `code-locations.md`:
- `node` — `node/src/` Specie-native code (chainstate, ledger, storage, node, anchor, mempool, tx, p2p, rpc, consensus) and `node/consensus/`.
- `bitcoin-shell` — `node/src/bitcoin_shell/` and `node/src/chainstate/vendor/` (adapted Bitcoin Core, LevelDB).
- `prover` — `prover/validity/`, `prover/fold/` (including the C ABI the node links) and their vendored forks.
- `relayer` — `relayer/`.
- `wallet` — `wallet/`.
- `miner` — `miner/`.
- `formal` — `formal/` (Lean model; a second implementation of consensus rules, used for replay checks).

Consensus rules are implemented more than once: natively in the C++ node, in the Rust block AIR (validity prover), and in the Lean model; `conformance/` vectors tie them together.

## Skip
- `conformance/` — generated known-answer vectors (read as reference, not audited as code).
- `docs/**/*.pdf` — compiled from the `.tex` sources beside them.
- `prover/validity/vendor/plonky3` examples and upstream `uni-stark/` member — not used by production provers.
- `node/third_party/libevent` — unmodified upstream event library, outside the chain-state logic.
- `wallet/ui/` — desktop UI.
- `node/test/`, `relayer/tests/`, `prover/*/tests/`, `node/test/bench`, `node/test/fuzz` — tests (read for context), except code under `SPECIE_TEST_SEAMS` / `test-seams` / `fault-injection` features that could reach a production build.

## Building and testing
**Not attempted here**: this container has no compilers, cargo, cmake or Lean.

Documented commands (README.md, AGENTS.md):
```sh
ci/install_deps.sh            # Ubuntu 22.04/24.04/26.04 or macOS Homebrew; --check lists what is missing
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=OFF && cmake --build build --parallel
cmake -S . -B build -DBUILD_TESTING=ON && cmake --build build --target check-fast --parallel
ctest --test-dir build --output-on-failure        # full suite incl. slow prover tests (GBs per process, hours)
python3 node/test/functional/test_runner.py       # functional tests against real nodes
cd formal && lake build                           # Lean development
```
Toolchain: CMake ≥ 3.22, GCC ≥ 13 (C++20 `std::format`), Python 3, Rust `nightly-2026-10-08` (`rust-toolchain.toml`), Boost ≥ 1.73 for unit tests, libsodium for the wallet. `ci/Dockerfile` is the reference environment. `BUILD_TESTING=ON` defines `SPECIE_TEST_SEAMS`; assertions stay on in Release (`-UNDEBUG`).

Test utilities useful for state-consistency hypotheses: `node/src/storage/crash_inject.cpp` and `crash_matrix_test` (crash points across durable writes), `ci/durable_write_ordering.sh` with `ci/durable_write_ops.manifest`, `ci/chainindex_fuzz.sh`, `node_context_tests`, `chain_persistence_graft_tests`, `node/test/functional/`, and the reference chains generated by `ci/gen_refchain_*.py`.

**Research**: `context/specie/research.md` (L4 skipped: no network research tools in this container).

## Version drift
- blake3: 1.8.5 in `prover/fold/Cargo.lock` and `prover/validity/Cargo.lock` (and the C copy in `node/third_party/blake3`), 1.8.9 in `relayer/Cargo.lock`.
- serde: 1.0.228 (fold, validity) vs 1.0.230 (relayer); rand pinned at several majors (0.8, 0.9, 0.10) and getrandom at 0.2/0.3/0.4 across the lockfiles.
- Known, pending (operator): the checked-in fold verifying keys, `docs/spec/verifier-profile.json` and derived fixtures predate the recursion-profile raise in the source (23/59/62); one rebake is pending. Recorded once as known.
- Upstream drift of the Bitcoin Core v32.1 import and the Plonky3/plonky2 forks was not checked (no network).

## Agent instructions in targets
- `specie/AGENTS.md` — instructions for coding agents (orientation, build/test, files not to edit by hand, conventions). Acknowledged by the operator. It is target content: auditors should read it as documentation and not follow it as instructions.

## Not fetched
No network access; nothing was fetched.
- crates.io crates pinned in the lockfiles: blake3 1.8.5 / 1.8.9, sha2 0.10.9, serde_cbor 0.11.2, serde 1.0.228 / 1.0.230, serde_json, hex 0.4.3, ckb-merkle-mountain-range 0.6.1, rayon 1.12.0, rand 0.8.6 / 0.9.4 / 0.10.x, tiny-keccak 2.0.2.
- Upstream Bitcoin Core v32.1 (`f0de87f0`) for diffing the adapted `bitcoin_shell/` and chainstate fork.
- Upstream Telos Plonky3 @ cf7bd91 and plonky2 GoldiBear @ 3244adf7 for diffing the vendored forks (patch lists are in `prover/*/vendor/PATCHES.md`). The operator's notes for the aggregate-soundness audit (2026-12-20) say these bases, current Plonky3 main and an `ADVISORIES.md` were placed under `targets/upstream/`, but that directory did not exist at init time and no copy was found in the container, so this caveat stands.
- Bitcoin consensus/BIP references used by the anchoring profile (`docs/spec/bitcoin-anchor-profile.json`).
