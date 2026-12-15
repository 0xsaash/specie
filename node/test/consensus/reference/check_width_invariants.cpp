// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Compile-time width invariants for the 12-limb digest type W12.
// W12 is declared once (poseidon2_w24.hpp) and the wots, wallet ABI and exec namespaces alias it.
// These modules pass digests through raw .data() pointers, so a partial change of width would not be
// a compile error and would read past the end of an array. The static_asserts here require that every
// module's W12 is the canonical type, that limb and byte counts agree, that the durable node-record
// sizes follow from the width, and that MAX_DEPTH derives from the limb count.
// A same-width re-declaration is invisible to is_same; the Makefile target check-width-invariants
// covers that with a textual single-declaration grep.
// If the file compiles, the invariants hold.
#include <cstdio>
#include <type_traits>

#include "exec_root.hpp"
#include "state_engine.hpp"
#include "state_tree.hpp"
#include "wallet_abi.hpp"
#include "wots.hpp"

static_assert(std::is_same_v<specie_core::W12, specie_wots::W12>,
              "specie_wots::W12 resolves to a DIFFERENT width than canonical specie_core::W12 (partial widen?)");
static_assert(std::is_same_v<specie_core::W12, specie_wallet_abi::W12>,
              "specie_wallet_abi::W12 resolves to a DIFFERENT width than canonical specie_core::W12 (partial widen?)");
static_assert(std::is_same_v<specie_core::W12, specie_exec::W12>,
              "specie_exec::W12 resolves to a DIFFERENT width than canonical specie_core::W12 (partial widen?)");

static_assert(specie_core::W12_LIMBS == specie_wots::W12_LIMBS, "limb count diverged: v3 vs wots");
static_assert(specie_core::W12_LIMBS == specie_wallet_abi::W12_LIMBS, "limb count diverged: v3 vs wallet_abi");
static_assert(specie_core::W12_LIMBS == specie_exec::W12_LIMBS, "limb count diverged: v3 vs exec");

static_assert(specie_core::W12_BYTES == specie_core::W12_LIMBS * sizeof(uint32_t),
              "W12 is not a packed array of 4-byte limbs — the hand-rolled LE codecs would misparse");

static_assert(specie_core::NODE_ID_BYTES == 2 + specie_core::W12_BYTES, "NodeId = height(2, LE) ‖ prefix");
static_assert(specie_core::NODE_KEY_BYTES == 1 + specie_core::NODE_ID_BYTES, "node key = 'n' ‖ node_id");
static_assert(specie_core::LEAF_BYTES == 3 + 2 * specie_core::W12_BYTES,
              "leaf = flags(1) ‖ height(2, LE) ‖ key ‖ hash");
static_assert(specie_core::INTERNAL_BYTES == specie_core::LEAF_BYTES + 2 * specie_core::NODE_ID_BYTES,
              "internal = leaf ‖ lo ‖ hi");

static_assert(specie_core::MAX_DEPTH == (int)specie_core::W12_LIMBS * specie_core::LIMB_BITS,
              "MAX_DEPTH must be derived from the limb count, not hardcoded");

int main() {
  printf("==== width invariants: %zu limbs / %zu bytes agree across specie_core, specie_wots, "
         "specie_wallet_abi, specie_exec; node-record layout derived | PASS ====\n",
         specie_core::W12_LIMBS,
         specie_core::W12_BYTES);
  return 0;
}
