# Evidence: pinned common data carries no lookup tables (today)

Static only; no build. `find_lookup_counts.py` scans each pinned key/common-data file for the
serialized tail written by `write_common_circuit_data`
(`prover/fold/vendor/plonky2_goldibear/plonky2/src/util/serialization/mod.rs`):
`num_partial_products, num_lookup_polys, num_lookup_selectors, luts.len(), gates.len()` (five u64 LE).

Run from `targets/specie/specie`:

    python3 -I find_lookup_counts.py docs/spec/verifier-profile/release-common.bin \
        conformance/mainnet/fold_vk.bin conformance/regtest/fold_vk.bin

Output (`output.txt`): one hit per file, with lookup polys, lookup selectors and `luts.len()` all 0, and
10 gates (release common) or 16 gates (fold VKs). So GHSA-hj49 is unreachable under the current pins.
This is a byte-pattern heuristic, not a full decode. The pinned fold VKs predate the 23/59/62
recursion-profile raise (known, pending rebake). Nothing in the tree asserts `luts.is_empty()` on these
artifacts or on the circuits that regenerate them; the only check is in the dev sample cache
(`specie-fold/src/sample_cache.rs:169`).
