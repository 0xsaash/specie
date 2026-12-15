// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Shim of primitives/block.h that gives net_processing Specie's 292-byte block header.
// The vendored shell's primitives/block.h defines Bitcoin's 80-byte CBlockHeader and CBlock, but
// net_processing must speak the chain's canonical ::CBlockHeader (chainstate/block.hpp).
// This shim sits before bitcoin_shell on the include path, so <primitives/block.h> resolves to the
// 292-byte header plus a CBlock that is header followed by an opaque body. The 80-byte bitcoin_shell
// object is never linked, so the two definitions cannot clash.

#ifndef SPECIE_P2P_SHIM_PRIMITIVES_BLOCK_H
#define SPECIE_P2P_SHIM_PRIMITIVES_BLOCK_H

#include <chainstate/block.hpp>
#include <primitives/transaction.h>
#include <serialize.h>

#include <array>
#include <memory>
#include <string>
#include <vector>

// A 292-byte Specie header followed by the opaque body; the inherited vtx is always empty.
class CBlock : public CBlockHeader {
public:
  std::vector<CTransactionRef> vtx;

  // Every byte after the 292-byte header. A Specie block body is not a vector of CTransaction,
  // so vtx stays empty and the body travels here.
  std::vector<uint8_t> m_specie_body;

  mutable bool fChecked{false};
  mutable bool m_checked_witness_commitment{false};
  mutable bool m_checked_merkle_root{false};

  CBlock() { SetNull(); }
  CBlock(const CBlockHeader& header) {
    SetNull();
    *(static_cast<CBlockHeader*>(this)) = header;
  }

  SERIALIZE_METHODS(CBlock, obj) {
    // Delegates to the canonical header serializer; a hand-copied field list would frame P2P blocks
    // at the wrong size if the header changes.
    READWRITE(AsBase<CBlockHeader>(obj));
    READWRITE(obj.m_specie_body);
  }

  void SetNull() {
    CBlockHeader::SetNull();
    vtx.clear();
    m_specie_body.clear();
    fChecked = false;
    m_checked_witness_commitment = false;
    m_checked_merkle_root = false;
  }

  CBlockHeader GetBlockHeader() const { return *(static_cast<const CBlockHeader*>(this)); }

  std::string ToString() const { return CBlockHeader::ToString(); }
};

#endif
