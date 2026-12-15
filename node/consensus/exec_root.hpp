// executionRoot producer: the boundary-aware op-digest fold, not a Merkle tree.
// Byte-identical to the Rust exec_digest_12_txbound; validate_block recomputes it from the decoded
// payload and rejects ExecRootMismatch before proof verification (binding proof to payload).
// Uses the width-24 Poseidon2 (hash_two_n12 / permute24 from poseidon2_w24.hpp).
//
//   A_i  = [op_type, tx_index, idx_lo, idx_hi, 0^8]; op-4 puts gross in limbs 4/5 instead of zeros
//   leaf = h2(A_i, right)   right = C for ops 0/1/2, h2(commitment, mint) for ops 3/4/5
//   root = fold: d := ZERO12; for each op in canonical order d := h2(d, leaf); empty gives ZERO12
// op_type: 0 input-delete, 1 output-insert, 2 matured-coinbase-insert,
// 3/4/5 bridge lock/release/register.
#pragma once
#include <array>
#include <vector>
#include <cstdint>
#include "poseidon2_w24.hpp"
#include "ledger.hpp"

namespace specie_exec {

using specie_core::W12;
using specie_core::AGG_LAG;

using specie_core::W12_BYTES;
using specie_core::W12_LIMBS;

constexpr uint32_t OP_INPUT_DELETE = 0, OP_OUTPUT_INSERT = 1, OP_COINBASE_INSERT = 2;
constexpr uint32_t OP_BRIDGE_LOCK_RESERVE = 3;
constexpr uint32_t OP_BRIDGE_RELEASE_INSERT = 4;
constexpr uint32_t OP_BRIDGE_REGISTER_INSERT = 5;

// One execution-stream op; index is the slot for ops 0/1/2/4; amount is the release gross for op 4.
struct ExecOp {
  uint32_t op_type;
  uint32_t tx_index;
  uint64_t amount;
  W12 commitment;
  W12 mint_commitment{};
  uint32_t index = 0;
};

inline W12 h2(const W12& a, const W12& b) {
  W12 o;
  specie_core::hash_two_n12(a.data(), b.data(), o.data());
  return o;
}

// spec: def:execroot
inline W12 op_word(const ExecOp& o) {
  W12 a{};
  a[0] = o.op_type % specie_core::KB::P;
  a[1] = o.tx_index % specie_core::KB::P;
  const uint32_t idx = (o.op_type == OP_BRIDGE_LOCK_RESERVE || o.op_type == OP_BRIDGE_REGISTER_INSERT) ? 0u : o.index;
  a[2] = idx & 0xFFFFu;
  a[3] = idx >> 16;
  if (o.op_type == OP_BRIDGE_RELEASE_INSERT) {
    a[4] = static_cast<uint32_t>(o.amount & 0xFFFFu);
    a[5] = static_cast<uint32_t>((o.amount >> 16) & 0xFFFFu);
  }
  return a;
}
inline W12 op_leaf(const ExecOp& o) {
  if (o.op_type == OP_BRIDGE_LOCK_RESERVE || o.op_type == OP_BRIDGE_RELEASE_INSERT ||
      o.op_type == OP_BRIDGE_REGISTER_INSERT)
    return h2(op_word(o), h2(o.commitment, o.mint_commitment));
  return h2(op_word(o), o.commitment);
}

// spec: def:execroot
// Height-free digest that always folds releases; for tests and post-ramp use, never block connect.
inline W12 execution_digest_postramp(const std::vector<ExecOp>& ops) {
  W12 d{};
  for (const auto& o : ops)
    d = h2(d, op_leaf(o));
  return d;
}

// spec: rule:releaseheight
// Consensus executionRoot recompute; skips op-4 releases at height <= AGG_LAG.
inline W12 execution_digest(const std::vector<ExecOp>& ops, uint64_t height) {
  W12 d{};
  for (const auto& o : ops) {
    // Must match the fold witness builder exactly: it empties the release section at this height.
    if (o.op_type == OP_BRIDGE_RELEASE_INSERT && height <= AGG_LAG)
      continue;
    d = h2(d, op_leaf(o));
  }
  return d;
}

}
