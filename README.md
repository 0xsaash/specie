# Specie

[![License: MIT](https://img.shields.io/badge/License-MIT-2c4a6e.svg)](COPYING)
![Status: Pre-Launch](https://img.shields.io/badge/Status-Pre--Launch-b5651d.svg)
[![Whitepaper: PDF](https://img.shields.io/badge/Whitepaper-PDF-2c4a6e.svg)](docs/whitepaper/specie-whitepaper.pdf)
[![Lean 4: Formal Model](https://img.shields.io/badge/Lean%204-Formal%20Model-4c7a96.svg)](formal/ARCHITECTURE.md)
![Cryptography: Post-Quantum](https://img.shields.io/badge/Crypto-Post--Quantum%20(XMSS%2FWOTS%2B)-2c4a6e.svg)
![Proofs: Recursive STARKs](https://img.shields.io/badge/Proofs-Recursive%20STARKs-2c4a6e.svg)
![Stack: C++20 | Rust | Lean 4](https://img.shields.io/badge/Stack-C%2B%2B20%20%7C%20Rust%20%7C%20Lean%204-555555.svg)

[Documentation](#documentation) · [Building](#building) · [Testing](#testing) · [Running a node](#running-a-node) · [Formal verification](#formal-verification) · [Security](#security) · [Contributing](#contributing)

Specie is a minimal, STARK-proven proof-of-work reserve chain built with **consensus-native,
permissionless, segregated bridges** to external payment systems. Rather than forcing retail
throughput and payment privacy onto a global public ledger—or settling for custodial wrappers and
federated pegs—Specie keeps Layer 1 simple and auditable so independent *spend layers* can lock
reserves, redeem burns with cryptographic proofs and deliver **private, censorship-resistant digital
bearer cash** without custodians or gatekeepers.

Underneath, Specie pairs a fixed 21-million supply (zero premine, no treasury, no admin keys and no
general scripting surface) with a self-funding ad-valorem security fee, recursive validity proofs
with a Lean 4 formal model, Bitcoin-anchored local finality and hash-only post-quantum custody from genesis.

> [!IMPORTANT]
> **Mainnet has not launched.** Its genesis block in this repository is provisional, and `specied`
> refuses to start on mainnet; use `-testnet` or `-regtest`. The mainnet genesis will commit to a
> recent Bitcoin block hash and a dated newspaper headline, both announced at launch. No mainnet seed
> nodes are configured.

## Design highlights

- **Permissionless, quarantined bridges for digital bearer cash.** Any external spend layer can
  register without whitelists, accept locks into an isolated reserve pool and redeem batched burn
  proofs enforced directly by L1 consensus, with no custodian, federation or wrapped token at the bridge.
  Each layer draws only on its own locked pool: a broken spend layer cannot inflate Specie or touch
  another layer's funds, enabling off-ledger private digital bearer cash above a sound reserve.
- **Succinct chain proofs without GPUs or proving farms.** Every block fits a bounded proving
  class (128, 256 or 512 spends) that a single CPU server proves within the 10-minute block
  interval (under five minutes per block measured on a 64-core machine), and folds into a single
  recursive STARK proof from genesis. Full nodes also enforce every rule natively.
- **21M PoW monetary base, self-funding fees.** Proof-of-work uses a BLAKE3 combiner over a
  292-byte header with a 10-minute ASERT difficulty target, starting at 50 coins per block and
  halving every 210,000 blocks. Base congestion fees are burned; an automatic 0.04%–0.20%
  ad-valorem security fee (2× on bridge releases) funds miners permanently as the block subsidy
  declines.
- **Designed for ossification, no governance.** There is no scripting language or smart-contract VM—only
  three transaction types (spend, lock, register) plus batched bridge releases. New features live on
  external spend layers so base consensus rules can ossify without ongoing protocol governance.
- **Formally verified in Lean 4.** The deployed block circuit's constraints are extracted directly
  from the Rust prover into Lean 4, with conditional soundness and completeness proofs and
  end-to-end replay checks against mined chains.
- **Property-driven AI security audits.** Alongside Lean 4 formal verification, the code is
  audited with [Fourfold](https://github.com/defuse/fourfold) for state consistency,
  native/circuit agreement and aggregate proof soundness. These are AI static reviews, run without a
  human in the loop and with no finding confirmed by running it, not external human audits. Every
  finding, method note and raw audit record is published in [`audits/`](audits/README.md).
- **Post-quantum from genesis, with Banded XMSS recovery.** Custody keys use hash-only height-16
  XMSS addresses over one-time WOTS+ leaves (65,536 leaves per address), and chain proofs use no
  elliptic curves, pairings or trusted setup. Wallets partition each address into disjoint normal
  (`0–48,127`), end-of-life sweep (`48,128–49,151`) and disaster-recovery (`49,152–65,535`) leaf
  bands for safe seed-only evacuation after device loss.
- **Bitcoin-anchored finality.** Validating nodes can enforce a durable local finality floor from
  compact Bitcoin anchor commitments (6 Bitcoin confirmations and 6 Specie blocks deep) with no
  federation or governance override.

<p align="center">
  <img src="docs/whitepaper/figures/fig-architecture.svg" alt="Specie reserve chain and isolated spend layers" width="680">
</p>

## Protocol at a glance

| Property | Specification |
|---|---|
| **Bridges** | Permissionless registration, segregated per-layer reserves, up to 32 bridge ops/block |
| **Proof system** | Plonky3 STARK + recursive fold over KoalaBear / Poseidon2; 128, 256 and 512 spend classes |
| **Supply & issuance** | ~21M cap, zero premine; 50 coins/block halving every 210,000 blocks; 10-minute ASERT target |
| **Fees** | Burned base congestion fee + 0.04%–0.20% ad-valorem security fee (2× on bridge releases) |
| **Proof-of-work** | BLAKE3 combiner over a 292-byte header |
| **Ownership** | Hash-based Banded XMSS addresses over WOTS+ leaves (height 16: 48,128 normal, 1,024 EOL, 16,384 recovery) |
| **Finality** | Proof-of-work + optional Bitcoin-anchored local finality floor (6 BTC + 6 Specie blocks) |

This repository contains the full node, the wallet, the provers, the Lean development and the
specifications.

## Documentation

Start with the [Whitepaper](docs/whitepaper/specie-whitepaper.pdf) for the overall architecture;
see the specifications for normative rules and the five technical papers for formal verification,
soundness, security, monetary policy and Banded XMSS wallet recovery.

| Document | Contents |
|---|---|
| [Whitepaper](docs/whitepaper/specie-whitepaper.pdf) | Overview of the design: the reserve chain, its proofs, custody, fees and bridges |
| [Design trade-offs](docs/design-tradeoffs.md) | Summary of key architectural, monetary, custody and cryptographic trade-offs |
| [Consensus specification](docs/spec/specie-data-structures-spec.pdf) | Normative data structures and rules: state tree, transactions, blocks, bridge, proof objects, launch parameters |
| [Wallet specification](docs/spec/specie-wallet-spec.pdf) | Key derivation, addresses, the one-time-key discipline, transaction construction and recovery |
| [Wallet operator guide](wallet/docs/operator-guide.md) | Day-to-day wallet custody, backups, delegated agent spending limits, handoffs and recovery |
| [Wallet restore & trust model](wallet/docs/restore-trust-model.md) | Backup guarantees, idempotent payments, agent credentials, planned handoff and disaster recovery |
| [Agent operations](docs/agent-operations.md) | Least-privilege agent access across `specie-walletd`, `specied` and `specie-miner` |
| [Block validity in Lean](docs/papers/specie-block-validity.pdf) | Soundness and completeness of the block circuit against the formal ledger |
| [Soundness analysis](docs/papers/specie-soundness-analysis.pdf) | Concrete soundness of the recursive proof system against classical and quantum adversaries |
| [Security of the reserve ledger](docs/papers/specie-security.pdf) | Trust assumptions, custody, proof soundness, bridge isolation and anchoring |
| [Banded XMSS wallet recovery](docs/papers/specie-banded-xmss.pdf) | Disjoint leaf partitioning, write-ahead recovery and single-signer device handoff |
| [Monetary policy](docs/papers/specie-monetary-policy.pdf) | Issuance, fees and fee burning, with worked examples |
| [Security documentation](docs/security/README.md) | Security properties, reject channels, the bridge-in trust record and operator runbooks |
| [Node specifications](node/specs/README.md) | Chain state, fork choice, reorgs, restart recovery and proof handling in the node |
| [Formal development](formal/ARCHITECTURE.md) | Structure of the Lean library |

## Repository layout

| Path | Contents |
|---|---|
| `node/` | The C++ full node `specied` and the CLI `specie-cli` |
| `node/consensus/` | Header-only value rules, WOTS+ and Poseidon2 shared by the node and its tests |
| `node/specs/` | Behavioural specifications of the node |
| `miner/` | Standalone multi-threaded CPU miner `specie-miner` |
| `wallet/` | Wallet daemon `specie-walletd`, wallet core, desktop UI and block-explorer indexer |
| `relayer/` | Permissionless Bridge-IN relayer daemon `specie-relayer` (Rust) |
| `prover/validity/` | Block AIR and validity prover (Rust) |
| `prover/fold/` | Recursive fold prover and verifier (Rust), linked into the node |
| `prover/cuda-dft/` | Optional CUDA kernels for the prover |
| `formal/` | Lean model of the consensus rules and block circuit, plus the TLA+ model of Banded XMSS (`formal/banded-xmss/`) |
| `conformance/` | Known-answer test vectors shared by the C++, Rust, wallet and Lean implementations |
| `docs/` | Specifications and papers |
| `audits/` | AI security audit evidence: findings, method and full auditor output |
| `provenance/` | Records of code derived from Bitcoin Core |
| `ci/` | Build gates and consistency checks |
| `cmake/` | Build helpers and generated-header rules |

Inside `node/src/`, the libraries form a one-way dependency order:

```
consensus, tx, storage, sync  <  ledger, mempool  <  chainstate  <  node  <  p2p, rpc  <  specied
```

Networking, storage and RPC infrastructure under `node/src/bitcoin_shell/` is adapted from Bitcoin
Core; `provenance/` records the origin of each file.

## Building

Requirements:

- CMake 3.22 or newer, and C and C++20 compilers (on Linux, GCC 13 or newer for `std::format`)
- Python 3
- Rust via rustup; `rust-toolchain.toml` pins the nightly compiler, and rustup installs it on first use
- For the wallet: libsodium and pkg-config
- For the node unit tests: Boost 1.73 or newer

Cargo uses the committed lockfiles and downloads dependencies on the first build.

`ci/install_deps.sh` installs all of these on Ubuntu 22.04, 24.04 or 26.04 and on macOS with
Homebrew; `ci/install_deps.sh --check` lists what is missing. It also takes `docs`, `ui` and
`formal` for the documentation, wallet UI and formal-verification tools. `ci/Dockerfile` is the
reference build environment. A missing library stops the CMake configure step with a list of
everything missing.

Release build of the node and wallet, without tests:

```sh
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=OFF
cmake --build build --parallel
./build/specied --version
```

On Linux with an older default compiler, prefix the configure command with
`CC=gcc-13 CXX=g++-13`.

### Build options

| Option | Effect |
|---|---|
| `-DSPECIE_BUILD_WALLET=OFF` | Build the node only |
| `-DSPECIE_BUILD_TOOLS=ON` | Also build the Bitcoin-anchor maintenance tools |
| `-DSPECIE_FOLD_CPU_PROFILE=avx2` | Build the fold prover for x86-64 CPUs with AVX2 (default: `baseline`) |
| `-DSPECIE_FOLD_CPU_PROFILE=avx512` | Build the fold prover for x86-64 CPUs with AVX-512 (x86-64-v4) |
| `-DSPECIE_PROVERD_PROFILES="baseline;avx2;avx512"` | Also build `specie-proverd` for these profiles; the node picks one per machine |

The fold build produces the verifier library and the prover daemon `specie-proverd`. The `baseline`
profile targets the portable baseline of the build architecture; `avx2` artifacts run only on CPUs
with AVX2, and `avx512` artifacts only on CPUs with AVX-512 (F, BW, CD, DQ and VL). Every profile
computes the same proofs; they differ in speed, and AVX-512 is not faster on every CPU, so measure
before choosing it. Use a separate build directory for each profile:

```sh
cmake -S . -B build-avx2 -DSPECIE_FOLD_CPU_PROFILE=avx2
cmake --build build-avx2 --target specie_fold_build --parallel
./prover/fold/target/avx2/release/specie-proverd --build-info
```

`--build-info` reports the compiled field-packing implementation without building a circuit.

With several daemon profiles built, the node chooses at start-up: never a profile the CPU cannot
run, then the one measured fastest for that CPU (AVX-512 on AMD Zen 5, AVX2 on other x86-64 CPUs
with AVX2), then the best one built. It logs the choice. `SPECIE_PROVERD_PROFILE=<profile>` forces
a profile and fails if that build is missing or cannot run on the CPU; `SPECIE_PROVERD=<path>` runs
a specific binary.

Baseline artifacts are written to `prover/fold/target/release`, AVX2 artifacts to
`prover/fold/target/avx2/release` and AVX-512 artifacts to `prover/fold/target/avx512/release`.

To run Cargo directly from `prover/fold/`, go through the profile wrapper, which sets explicit CPU
flags and rejects ambient `RUSTFLAGS`:

```sh
bash ../../cmake/with-cpu-profile.sh baseline cargo build --release
```

Neither CMake nor the wrapper uses `target-cpu=native`. When building both profiles with Cargo,
give each its own `--target-dir`.

Configuring checks the generated consensus headers and the embedded verifier key against their
sources, and an incremental build repeats the check when any of them changes.

## Testing

```sh
cmake -S . -B build -DBUILD_TESTING=ON
cmake --build build --target check-fast --parallel
ctest --test-dir build --output-on-failure      # the full suite, including slow tests
```

`check-fast` builds and runs every test not labelled `slow`. The Python functional tests drive
real nodes:

```sh
python3 node/test/functional/test_runner.py
```

The checks, how to run them and the tools they need are described in [ci/README.md](ci/README.md);
the release procedure and release verification steps are in [RELEASING.md](RELEASING.md).

## Running a node

Start a local regression-test node and query it with `specie-cli`:

```sh
./build/specied -regtest -daemon
./build/specie-cli -regtest getblockchaininfo
./build/specie-miner -regtest -owner=<96-hex-owner> -threads=4
./build/specie-cli -regtest stop
```

`specie-miner` mines against `specied` over JSON-RPC. Payout addresses, rotation, options and its
output are described in [miner/README.md](miner/README.md).

The node ships with no built-in seed addresses. To join `-testnet`, give it at least one peer with
`-seednode=<ip:port>` (used to learn other addresses) or `-addnode=<ip:port>` (kept connected). It
remembers the peers it learns across restarts.

For payments, backups and recovery, see the [wallet operator guide](wallet/docs/operator-guide.md).
For implementation details, see [wallet/core/README.md](wallet/core/README.md) and
[wallet/ui/README.md](wallet/ui/README.md) (desktop shell backed by `specie-walletd`). To preview
the desktop wallet UI in a browser without compiling the node or daemon, run
`cd wallet/ui && npm install && npm run dev` (uses built-in fixture data).

## Creating a wallet

A wallet is created by the wallet daemon, `specie-walletd` (built by default with the node). The
daemon serves a JSON-RPC interface over cookie-authenticated HTTP and stores the seed encrypted
under a passphrase. Start it with a chain, a data directory and `--await-setup`, which boots it
with no wallet so one can be created or restored over RPC. Without the flag, regtest boots an
unlocked wallet from the compiled-in public demo seed, and testnet or mainnet refuse to start:

```sh
./build/wallet/walletd/specie-walletd --chain=regtest --datadir=$HOME/.specie-walletd --await-setup
```

The daemon writes its RPC cookie to `<datadir>/.cookie` and listens on `127.0.0.1:18645`; `--chain`
accepts `mainnet`, `testnet` or `regtest`. To reach a node, add `--node-cookie=<path to specied's
.cookie>` (the node RPC endpoint defaults to `127.0.0.1:29591`); without it, node-backed calls such
as balance and send fail authentication. In a second terminal, create the wallet with
`specie-wallet-cli`. It reads the cookie from `--datadir` (default `~/.specie-walletd`) and prompts
for the passphrase; it never takes a passphrase or mnemonic on the command line.

```sh
./build/wallet/walletd/specie-wallet-cli createwallet 24
```

Write the recovery phrase down when it is shown. It recovers the addresses. Back up the encrypted
vault as well to preserve the record of prior signatures. The daemon stores the encrypted seed in
`<datadir>/seed.enc`. The optional argument selects a 12- or 24-word phrase and defaults to 24.
Restarting the daemon locks the wallet. Unlock it again with `specie-wallet-cli walletunlock`.
To move an active wallet to another machine, use the planned handoff workflow (`stagehandoff`,
`retirehandoff`, `activatehandoff`); use `specie-wallet-cli importmnemonic` for phrase restore or
preparing a handoff receiver. See [Wallet restore and node trust](wallet/docs/restore-trust-model.md).
`specie-wallet-cli help` and `specie-wallet-cli help <method>` list the daemon's RPC methods. The
desktop wallet uses the same create/unlock/handoff/restore flows.

For automated clients or AI agents, start `specie-walletd` with `--observer-cookie` for read-only
access or `--delegated-payments=<per_payment>,<per_window>,<window_seconds>` for a fee-inclusive
spending allowance, and keep the operator cookie and recovery phrase out of agent access. See
[docs/agent-operations.md](docs/agent-operations.md) and
[wallet/docs/operator-guide.md](wallet/docs/operator-guide.md).

## Formal verification

To check the Lean 4 development locally, install the formal toolchain and build the `Specie`
library:

```sh
bash ci/install_deps.sh formal
cd formal && lake build
```

See [formal/ARCHITECTURE.md](formal/ARCHITECTURE.md) and [formal/docs/README.md](formal/docs/README.md)
for the library layout, theorem index and circuit-change runbook. The Banded XMSS signer and
handoff state machine is modeled separately in TLA+ under
[formal/banded-xmss/](formal/banded-xmss/README.md).

## Security

Do not report security issues in public issues, pull requests or discussions. Report vulnerabilities
privately through GitHub's **Security** tab (**Report a vulnerability**); see
[SECURITY.md](SECURITY.md) for scope and disclosure policy.

### AI security audits

The code is audited with [Fourfold](https://github.com/defuse/fourfold): property-driven AI audits
by static code reading, run without a human in the loop and with no finding confirmed by running
it. Full audit records—every security property checked, every finding as written, the audit
instructions and raw run logs—are published in [audits/](audits/README.md).

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md) for the pull-request workflow, consensus-change checklist,
comment conventions and pinned C/C++ formatting (`ci/check_format.sh`).

## License

Specie is released under the MIT license; see [COPYING](COPYING). Code adapted from Bitcoin Core
keeps its original copyright notices. Third-party code under `node/third_party/`,
`wallet/third_party/` and the `vendor/` directories of the provers carries its own license files.
