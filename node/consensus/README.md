# Native consensus reference headers

This directory contains the C++ value rules, state-tree primitives, signature checks, and Poseidon2 implementation used by the node. Source files include these headers as `<consensus/name.hpp>`; the CMake include root is `node/`.

The standalone C++ reference and differential programs live in `node/test/consensus/reference/`. Run them with `make -C node/consensus check`. The separate Boost suites use `make -C node/consensus test`, and the LevelDB engine checks use `make -C node/consensus check-engines`.

`poseidon2_constants.hpp` is generated from `prover/validity/vendor/koalabear_poseidon2_v3_truth.json`. The `check-constants-fresh` target compares a fresh generation with the committed header. `ci/vendor_integrity.sh` pins the headers listed in `ci/consensus_pin_surface.txt` against `ci/vendor_pin.manifest`.
