# Pinned fold VK / release common parameter readout

Static evidence for `issues/plausible/stale-fold-vk-pin-accepted-at-startup-refusal-only-via-release-pin.md`.

- `parse_vk.py <VerifierCircuitData bytes>`: stand-alone decoder following plonky2's
  `write_verifier_circuit_data` (`plonky2/src/util/serialization/mod.rs`): cap height, cap, circuit digest,
  then CommonCircuitData (config, fri_params, selectors, counts, gate tags as raw hex).
- `parse_common.py <CommonCircuitData bytes>`: same, without the verifier-only prefix.

Reproduce (from `targets/specie/specie`):

    python3 -I <this dir>/parse_vk.py conformance/mainnet/fold_vk.bin
    python3 -I <this dir>/parse_common.py docs/spec/verifier-profile/release-common.bin

`output.txt` holds the result: every pinned key carries num_challenges 21 and 54 outer query rounds, while
source has SPECIE_NUM_CHALLENGES = 23 and SPECIE_OUTER_NUM_QUERY_ROUNDS = 59. This is a model of the decoder,
not the real code path; the confirming test with the real node is in the issue's Reproduction section.
