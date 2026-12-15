// Copyright (c) 2026 The Specie developers
// The per-block tally of transaction shape that the capacity class, the block load and the
// payload size are computed from. Every caller counts through here so the template, receipt,
// connect, fold and fee paths cannot drift apart.
#ifndef SPECIE_CONSENSUS_BLOCK_SHAPE_HPP
#define SPECIE_CONSENSUS_BLOCK_SHAPE_HPP

#include <consensus/consensus_constants.h>
#include <ledger/ledger_abi.h>
#include <tx/transaction.hpp>

#include <cstdint>
#include <vector>

namespace specie::consensus {

struct TxShape {
  uint64_t inputs = 0;
  uint64_t outputs = 0;
  uint64_t locks = 0;
  uint64_t registers = 0;
  uint64_t vsize = 0;
};

inline void AddTxShape(TxShape& s, const specie::tx::SpecieTransaction& t) {
  s.inputs += t.inputs.size();
  s.outputs += t.outputs.size();
  if (t.version == TX_VERSION_BRIDGE_LOCK)
    ++s.locks;
  else if (t.version == TX_VERSION_BRIDGE_REGISTER)
    ++s.registers;
  s.vsize +=
      specie_tx_vsize(t.version, static_cast<uint32_t>(t.inputs.size()), static_cast<uint32_t>(t.outputs.size()));
}

inline TxShape TallyTxShape(const std::vector<specie::tx::SpecieTransaction>& txs) {
  TxShape s;
  for (const auto& t : txs)
    AddTxShape(s, t);
  return s;
}

// Capacity class of a block with this tx shape; 0 if no class fits.
inline uint64_t BlockCapacityClass(const TxShape& s,
                                   uint64_t n_coinbase_outputs,
                                   uint64_t n_matured,
                                   uint64_t n_releases) {
  return specie_block_capacity_class(n_coinbase_outputs,
                                     s.inputs,
                                     s.outputs,
                                     s.locks,
                                     s.registers,
                                     n_matured,
                                     n_releases);
}

inline uint64_t BlockLoad(const TxShape& s, uint64_t n_coinbase_outputs, uint64_t n_releases) {
  return specie_block_load(n_coinbase_outputs, s.inputs, s.outputs, s.locks, s.registers, n_releases);
}

inline uint64_t BlockPayloadVbytes(const TxShape& s, uint64_t n_coinbase_outputs, uint64_t n_releases) {
  return specie_payload_vbytes(n_coinbase_outputs, s.vsize, n_releases);
}

}  // namespace specie::consensus

#endif
