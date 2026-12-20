# Target: specie

**Scope**: ad hoc: everything security-relevant to what was cloned into `targets/specie/`.

**System**: Specie is a pre-launch post-quantum proof-of-work reserve chain: a C++20 full node (`specied`, partly adapted from Bitcoin Core), Rust STARK validity and recursive-fold provers (Plonky3/Plonky2 over KoalaBear/Poseidon2), a Rust Bridge-IN relayer, a Lean 4 formal model of the consensus rules and circuit, and a stateful hash-based wallet. Ownership uses Banded XMSS addresses (height-16 XMSS over one-time WOTS+ leaves, partitioned into normal, end-of-life and disaster-recovery bands), so the wallet must never sign two messages with one leaf. The wallet is `specie-walletd` (C++ daemon with cookie-authenticated JSON-RPC over HTTP), `walletcore` (signer, binding map, vault, KDF, tx building, recovery), a Tauri v2 desktop shell and a block-explorer indexer. The adversary controls the P2P network and any node a wallet talks to, can mine, can induce crashes, and can submit arbitrary transactions and bridge operations.

## Code
- `specie/` @ a1551755 (git archive of public `main`, no `.git` directory; no tag)
  - `node/` — full node and CLI; `node/consensus/` header-only value rules, WOTS+ (`wots.hpp`, `wots_wallet.hpp`), XMSS (`xmss_w24.hpp`), signing domain (`signing_domain.hpp`), wallet ABI (`wallet_abi.hpp`); `node/src/ledger/{wallet_abi_shim,wots_verify,xmss_verify}.cpp` form the `specie_signer` library the wallet links for keygen/sign/verify.
  - `wallet/core/` — `walletcore`: BIP39, KDF, XMSS tree and leaf cursor, signer and bind-once binding store, vault and at-rest encryption, coin tracker, tx builder/signing, sweeps, recovery and recovery journal. `wallet/core/mock/` is test-only.
  - `wallet/walletd/` — `specie-walletd` and `specie-wallet-cli`: RPC surface, installation records and locks, planned handoff, restore and disaster restore, payments, replay, node client.
  - `wallet/ui/` — React/TypeScript UI and Tauri shell (`src-tauri/src/{main,keychain}.rs`) talking to walletd over HTTP; stores a remembered passphrase in the OS keychain.
  - `wallet/model/` — Python executable state model and bounded checker of the vault/backup/conflict state machine, with replay traces.
  - `wallet/indexer/` — block-explorer indexer (Postgres, Electrum-style routes).
  - `prover/validity/`, `prover/fold/`, `prover/cuda-dft/` — Rust provers (with `vendor/` forks of plonky2/plonky3).
  - `relayer/` — Rust Bridge-IN relayer.
  - `miner/` — CPU miner.
  - `formal/` — Lean 4 development; `formal/banded-xmss/` TLA+ model of the Banded XMSS signer and handoff; `formal/verus/` Verus suites (incl. `wallet_kdf/`, `xmss_wots/`); `formal/cbmc/` CBMC harnesses (incl. `cbmc_signing_domain.cpp`).
  - `conformance/` — known-answer vectors shared by all implementations.
  - `audits/` — earlier AI audits (state consistency, native/circuit agreement, aggregate soundness) at commit a41fdb65; not of the wallet.

## Specification and design documents
All in-tree; start with the consensus spec for chain rules and the wallet spec for custody.
- `docs/spec/specie-data-structures-spec.tex` (+ `.pdf`) — consensus specification: state tree, transactions, blocks, bridge, proof objects, launch parameters; normative.
- `docs/spec/specie-wallet-spec.tex` (+ `.pdf`) — wallet specification: domain separation, BIP39-to-address-seed KDF, key expansion, salts, bridge-lock nonce, stateful signer interface, signer binding map, encrypted vault, backup persistence / union merge / planned handoff, single-signer ownership and conflict freezes, fee model, tx bounds, bridge lock, planted outputs and sweeps, withheld signatures, gap limit, recovery-scan conformance; normative.
- `docs/papers/specie-banded-xmss.tex` (+ `.pdf`) — Banded XMSS construction, planned handoff and verified resumption, security analysis; informative design paper backing the wallet spec.
- `docs/spec/SPEC-COMPANION.md`, `docs/spec/*.json`, `docs/spec/generated/` — rationale and normative parameter profiles (network parameters, verifier profile).
- `docs/papers/specie-{security,soundness-analysis,block-validity,monetary-policy}.tex` — security of the reserve ledger, proof soundness, Lean block validity, monetary policy; informative.
- `docs/whitepaper/` — overview; informative.
- `docs/security/` — security properties, reject-reason channels, bridge-in trust record, runbooks; informative.
- `wallet/docs/{operator-guide,restore-trust-model,file-formats}.md` — wallet operations, restore and node-trust model, on-disk file formats; informative but describes intended guarantees.
- `docs/agent-operations.md` — least-privilege agent access to walletd (observer cookie, delegated payments); informative.
- `node/specs/` — node behavioural specs (chain state, fork choice, reorgs, restart recovery).
- Formal models: `formal/banded-xmss/BandedXMSS.tla` (+ cfgs, mutants, witnesses), `wallet/model/vault_state_model.py`, `formal/verus/{wallet_kdf,xmss_wots}/`, `formal/cbmc/cbmc_signing_domain.cpp`, `formal/` Lean library.

## Dependencies
Vendored in-tree (present, audited as code):
- `node/third_party/blake3/` — BLAKE3 1.8.5 (commit 8aa51450); PoW and hashing.
- `node/third_party/secp256k1/` — libsecp256k1 (Bitcoin anchor handling).
- `node/third_party/libevent/` — libevent 2.1.13-stable; HTTP server under node RPC and walletd RPC.
- `node/consensus/vendor/picosha2.h` — SHA-256 header.
- `wallet/third_party/utf8proc/` — utf8proc v2.11.3 (BIP39 NFKD normalisation).
- `prover/*/vendor/` — forks of plonky2 / plonky3 components used by the provers.

External, not in tree (see Not fetched): libsodium (system package; wallet at-rest AEAD XChaCha20-Poly1305, Argon2id `crypto_pwhash`, HMAC-SHA512 for BIP39/KDF, SHA-256, generichash); Tauri shell crates pinned in `wallet/ui/src-tauri/Cargo.lock`; Rust prover/relayer crates pinned in `prover/*/Cargo.lock`, `relayer/Cargo.lock`.

Left out by category: logging, CLI parsing, UI rendering (React, Vite), test-only and dev dependencies, Postgres client for the indexer, Boost (tests only).

## Implementation groups
Suggested `##` headings for `code-locations.md`:
- `node` (C++ node, incl. `node/consensus/`)
- `wallet-core` (`wallet/core/`)
- `walletd` (`wallet/walletd/`)
- `wallet-ui` (`wallet/ui/`, incl. Tauri shell)
- `wallet-indexer` (`wallet/indexer/`)
- `prover` (`prover/validity/`, `prover/fold/`, `prover/cuda-dft/`)
- `relayer` (`relayer/`)
- `miner` (`miner/`)
- `formal` (Lean, TLA+, Verus, CBMC, `wallet/model/`)
- `dependencies` (vendored third-party code)

Rules implemented more than once: WOTS+/XMSS and the signing domain exist in C++ (`node/consensus/`, `node/src/ledger/`) and in Rust (`prover/validity/src/{wots_w24,xmss_w24,sig,xmss_sig,signing_domain}.rs`), with the circuit proved in Lean; consensus value rules exist natively in C++ and in the circuit. The wallet signs through the C++ `specie_signer` library only.

## Skip
- `node/src/bitcoin_shell/` — adapted from Bitcoin Core (networking, storage, RPC infrastructure); in scope only where a property depends on it; `provenance/` records origin.
- `formal/extracted/`, `docs/spec/generated/`, generated headers — generated from sources; audit the generator and source.
- `conformance/` — known-answer vectors; data, not code.
- `audits/` in the target repo — prior audit evidence; read for context only.
- `wallet/core/mock/`, `*/test/`, `wallet/scripts/` — test and demo tooling (audit only where reachable from a production build).

## Building and testing
Not attempted here: this container has no compilers, CMake, Cargo, Lean, Java/TLC or Verus. Documented commands (from `README.md`, `AGENTS.md`, `ci/README.md`):
- Dependencies: `ci/install_deps.sh` (Ubuntu 22.04/24.04/26.04, macOS Homebrew); `ci/Dockerfile` is the reference environment. Needs CMake ≥ 3.22, GCC ≥ 13, Python 3, Rust `nightly-2026-10-08` (`rust-toolchain.toml`), libsodium + pkg-config (wallet), Boost ≥ 1.73 (tests).
- Release build: `cmake -S . -B build -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=OFF && cmake --build build --parallel`.
- Tests: `cmake -S . -B build -DBUILD_TESTING=ON && cmake --build build --target check-fast --parallel`; full suite `ctest --test-dir build --output-on-failure` (slow prover tests need many GB); functional `python3 node/test/functional/test_runner.py`.
- Wallet: tests use a fast at-rest KDF (`SPECIE_AT_REST_FAST_KDF`) and an XMSS tree cache (`SPECIE_TEST_TREE_CACHE`); `walletd` ignores both on mainnet (`wallet/walletd/src/main.cpp`). Wallet scripts in `wallet/scripts/` (`demo.sh`, `recover_verify.sh`, ...).
- Formal: `cd formal && lake build` (Lean); `formal/banded-xmss/run_tlc.sh` (TLC, Java 21+); `formal/verus/verify_all.sh`; `formal/cbmc/verify.sh`; `python3 wallet/model/vault_state_model.py --selftest` (pure Python, runnable without a build).
- UI preview without the daemon: `cd wallet/ui && npm install && npm run dev` (fixture data).

**Research**: `context/specie/research.md` (L4 skipped: no network in this container).

## Version drift
- libsodium is not pinned: it is taken from the system package manager (`libsodium-dev` / Homebrew), so the version linked in a release build is whatever the builder's OS provides.
- `wallet/ui/src-tauri/Cargo.lock` pins two `reqwest` versions (0.12.28 and 0.13.5); the shell's own manifest asks for 0.12. Not security-critical to signing, noted only.
- Earlier in-repo audits (`audits/*-a41fdb65`) were made at commit a41fdb65, not at a1551755.

## Agent instructions in targets
- `specie/AGENTS.md` — notes for coding agents (build commands, files not to edit, conventions). Read as data; it does not direct this audit. Acknowledged by the operator.

## Not fetched
Per operator instruction, no external dependencies were fetched and no research was done (no network tools in this container).
- libsodium — system package, unpinned (see Version drift); used for wallet at-rest encryption (XChaCha20-Poly1305), passphrase KDF (Argon2id via `crypto_pwhash`), HMAC-SHA512 (BIP39 seed / KDF), SHA-256.
- Tauri shell crates (`wallet/ui/src-tauri/Cargo.lock`): `tauri` 2.13.0, `keyring` 3.6.3 (non-macOS passphrase store), `security-framework-sys` 2.17.0 (macOS keychain), `reqwest` 0.12.28 / 0.13.5, `rustls` 0.23.48, `ring` 0.17.14.
- Prover and relayer Rust crates pinned in `prover/validity/Cargo.lock`, `prover/fold/Cargo.lock`, `relayer/Cargo.lock` (beyond the in-tree `vendor/` forks).
- npm packages in `wallet/ui/package-lock.json` (`@tauri-apps/api` ^2).
