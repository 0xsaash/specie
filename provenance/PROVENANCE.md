# Source provenance

This directory records imported source origins and the checks on current files.
An upstream blob hash identifies imported content. An in-tree integrity pin
identifies expected local content. Generated artifacts have separate producers
and freshness checks.

## Bitcoin Core imports

The Bitcoin Core source pin is
[`v32.1` (`f0de87f040621468b956f01f526a43a010310501`)](https://github.com/bitcoin/bitcoin/tree/f0de87f040621468b956f01f526a43a010310501).
The manifests record the source path and Git blob hash for each import.

| Local source | Manifest | Verification |
| --- | --- | --- |
| `node/src/bitcoin_shell/` | [PROVENANCE-bitcoin-shell.tsv](PROVENANCE-bitcoin-shell.tsv) | Complete file coverage, local bytes, upstream/local equality for `identical` rows, and declared modifications. |
| `node/src/rpc/vendored/net.cpp` | [PROVENANCE-rpc-net.tsv](PROVENANCE-rpc-net.tsv) | Local bytes and equality with the upstream blob recorded at the Bitcoin Core pin. |

Run both checks from the repository root:

```sh
python3 provenance/tools/verify_provenance.py check provenance/PROVENANCE-bitcoin-shell.tsv node/src/bitcoin_shell
python3 provenance/tools/verify_provenance.py check provenance/PROVENANCE-rpc-net.tsv . --subset
```

Both run in `ci/node-gate.sh`. They need no external checkout. The subset mode
checks every listed file but does not inventory the rest of the destination.
Neither mode downloads upstream content: the recorded upstream blobs must be
verified against the pinned repository when importing or updating a manifest.

Bitcoin-shell files marked `MODIFIED` must carry the existing `// SPECIE:` marker
and belong to `MODIFIED_FILES` in
[verify_provenance.py](tools/verify_provenance.py). That set is the maintained
patch inventory; counts are reported by the checker. The import helper preserves
those files and follows their local includes. Review the patches when changing
the upstream pin. Preserve upstream copyright and license notices.

## Maintained forks and consensus source

[PROVENANCE-chainstate.tsv](PROVENANCE-chainstate.tsv) and
[PROVENANCE-net_processing.tsv](PROVENANCE-net_processing.tsv) retain Bitcoin Core
fork origins. Their blob and status columns describe import snapshots; they are
not current file-integrity checks or claims of present byte identity.

The headers in `node/consensus/`, the Rust validity code in `prover/validity/`, and
the fold implementation in `prover/fold/` are first-party code maintained in this repository.

Current consensus artifacts are checked by:

- `ci/vendor_integrity.sh`: the consensus headers listed in
  `ci/consensus_pin_surface.txt`, conformance files, both networks' fold keys and
  aggregate fixtures against `ci/vendor_pin.manifest`.
- `ci/surface_closure.sh`: every vendored Bitcoin Core file has a provenance row,
  and every provenance row names an existing file.

These checks detect changed or missing local bytes. They do not establish
agreement with an external upstream revision or regenerate a circuit.

## Generated artifacts

The [conformance README](../conformance/README.md) describes artifact roles and
regeneration commands. `conformance/VERSION` supplies the current export stamp;
`prover/validity/src/bin/gen_conformance.rs` produces the reference export.
`ci/conformance.sh` regenerates and compares that export.

The generated native headers are `node/src/consensus/consensus_constants.h` and
`node/src/consensus/fold/fold_vk.gen.h`. Their producers are
[gen_consensus_constants.py](../cmake/gen_consensus_constants.py) and
[gen_fold_vk.py](../cmake/gen_fold_vk.py). CMake and the node gate compare them
with the committed inputs. Production fold-key reproduction is a separate,
expensive check; see the [check commands](../ci/README.md).

## Other bundled libraries

| Source | Version | Use | License file |
| --- | --- | --- | --- |
| `node/third_party/blake3/` | `1.8.5` | Native PoW hashing | [LICENSE](../node/third_party/blake3/LICENSE) |
| `node/third_party/libevent/` | `2.1.13-stable` | HTTP RPC event loop ([VENDOR.txt](../node/third_party/libevent/VENDOR.txt)) | [LICENSE](../node/third_party/libevent/LICENSE) |
| `node/third_party/secp256k1/` | `7262adb` (unreleased 0.7.2 development) | Dormant link dependency of vendored `bitcoin_shell/net.cpp` (unadvertised BIP324 v2 P2P transport); never used for custody, wallet keys, or consensus | [COPYING](../node/third_party/secp256k1/COPYING) |
| `wallet/third_party/utf8proc/` | `2.11.3` | Unicode normalization for wallet mnemonics | [LICENSE.md](../wallet/third_party/utf8proc/LICENSE.md) |
| `prover/validity/vendor/plonky3/`, `p3-uni-stark/` | Cargo-pinned | STARK proving components, with local patches listed in [PATCHES.md](../prover/validity/vendor/PATCHES.md) | [LICENSE-MIT](../prover/validity/vendor/plonky3/LICENSE-MIT), [LICENSE-APACHE](../prover/validity/vendor/plonky3/LICENSE-APACHE) |
| `prover/fold/vendor/plonky2_goldibear/` | Cargo-pinned | Recursive proving, with local patches listed in [PATCHES.md](../prover/fold/vendor/PATCHES.md) | [LICENSE-MIT](../prover/fold/vendor/plonky2_goldibear/LICENSE-MIT), [LICENSE-APACHE](../prover/fold/vendor/plonky2_goldibear/LICENSE-APACHE) |

The four C/C++ third-party trees (`blake3`, `libevent`, `secp256k1`, `utf8proc`) are pinned by blob hash in [PROVENANCE-third-party.tsv](PROVENANCE-third-party.tsv) and checked in `ci/node-gate.sh`:

```sh
python3 provenance/tools/verify_provenance.py check provenance/PROVENANCE-third-party.tsv . --subset
```

Rust dependency revisions are recorded in the component Cargo manifests and lockfiles.

## Updating imported source

Use an explicit Bitcoin Core checkout at the intended pin. Verify its revision,
review upstream changes and declared local patches, then regenerate a candidate
manifest for comparison:

```sh
python3 provenance/tools/verify_provenance.py regen /path/to/bitcoin node/src/bitcoin_shell PIN /tmp/bitcoin-shell-candidate.tsv
```

This command records the current destination against `PIN`; it does not update
source files. `provenance/tools/vendor_closure.py` copies the configured include
closure when an import is required. It preserves declared patches and is not a
normal build step. Review the resulting source and manifest diffs together.

For current fork differences, check out the pin in a Bitcoin Core checkout and run:

```sh
UPSTREAM=/path/to/bitcoin UPSTREAM_MANIFEST=provenance/PROVENANCE-net_processing.tsv bash provenance/tools/upstream_diff.sh --stat
```

Keep import operations separate from first-party artifact regeneration. Change
in-tree pins only after checking the affected source and consumers.
