# Verifier snapshot

[`../verifier-profile.json`](../verifier-profile.json) designates the verifier: the prover source trees it was built from, the production runtime mode, the release common data, the aggregate keys for capacity classes 128, 256 and 512, and a Linux x86-64 reference binary. The maximum proving load is 512 and the derived fee target is 256.

## Files

| File | Contents |
|---|---|
| `release-common.bin` | The `CommonCircuitData<KoalaBear, 8, 8>` encoding, serialized with `SpecieGateSerializer`. The exporter builds it twice at production FRI, compares the bytes and checks a deserialize/serialize round trip. |
| `export-metadata.json` | The degree, public-input count and FRI parameters of that circuit. |
| `reference-verifier-linux-x86_64.so.gz` | The reference `libspecie_fold.so`. The profile records its compressed and decompressed hashes. |
| `acceptance.json` | 23 C-ABI cases run against the reference binary: six aggregate cases and a live-genesis case for each ring depth, and nine release cases. |
| `validation-record.json`, `validation-logs.zip` | The summary and logs of the export and validation run. |

The aggregate keys bind the testnet and regtest genesis blocks.

## Export

Build and export on Linux x86-64, in the base image the profile records. Set `CARGO_HOME` and `CARGO_TARGET_DIR` as recorded in the profile, then from `prover/fold`:

```sh
RUSTFLAGS='-C target-cpu=x86-64 -C linker=gcc-13 --remap-path-prefix=/build/cargo=/cargo' cargo +nightly-2026-10-08 build --locked --release -p specie-fold --lib --bin export_verifier_profile
SPECIE_FOLD_PROD=1 RAYON_NUM_THREADS=32 "$CARGO_TARGET_DIR/release/export_verifier_profile" ../.. <output-dir>
```

## Checks

- `python3 docs/spec/tools/check_release_profile.py` checks the files against the profile and the current source.
- `python3 docs/spec/tools/check_verifier_binary.py --library <uncompressed-so> --report <output-json>` replays the acceptance cases against a binary on Linux.

A verifier initializes production mode before its first verification and does not change it afterwards.
