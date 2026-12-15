// Copyright (c) 2026 The Specie developers
// LedgerBlockView: the single mapping from a parsed block body to the SpecieBlockView the ledger
// ABI validates. Kept apart from BlockCommit so tests and fuzzers can build the exact view the
// node validates without linking the block store, database and bridge state.

#ifndef SPECIE_CHAINSTATE_LEDGER_BLOCK_VIEW_H
#define SPECIE_CHAINSTATE_LEDGER_BLOCK_VIEW_H

#include <ledger/ledger_abi.h>
#include <tx/transaction.hpp>

#include <cstdint>
#include <vector>

namespace specie::chainstate {

// Owns the POD arrays for one block and exposes them as the SpecieBlockView the ledger ABI reads.
struct LedgerBlockView {
  std::vector<SpecieOutputView> coinbase;
  std::vector<SpecieTxView> txs;
  std::vector<std::vector<SpecieOutputView>> ins;
  std::vector<std::vector<SpecieOutputView>> outs;
  LedgerBlockView() = default;
  LedgerBlockView(const LedgerBlockView&) = delete;
  LedgerBlockView& operator=(const LedgerBlockView&) = delete;
  SpecieBlockView view() const { return SpecieBlockView{coinbase.data(), coinbase.size(), txs.data(), txs.size()}; }
};

// Maps a parsed block body to the ledger value view; the single body-to-ledger field mapping.
void BuildLedgerBlockView(const tx::BlockBody& bb, uint64_t height, LedgerBlockView& out);

}

#endif
