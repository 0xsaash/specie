// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Shim for node::BlockManager as used by net_processing.
// Bridges the block reads that peer code performs to the live chainstate index and the body store.
// A block at rest is a header (from the index) plus an opaque body (from the store).
// ReadBlock rebuilds a CBlock from those two parts, with vtx left empty because a Specie body
// is not a Bitcoin transaction list.

#include <node/blockstorage.h>
#include <primitives/block.h>
#include <chain.h>
#include <flatfile.h>
#include <kernel/cs_main.h>
#include <sync.h>

#include <chainstate/chainstate_manager.hpp>
#include <chainstate/body_store.hpp>
#include <ledger/payload_root.hpp>

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <vector>

namespace node {

CBlockIndex* BlockManager::LookupBlockIndex(const uint256& hash) {
  return m_live ? const_cast<CBlockIndex*>(m_live->LookupBlockIndex(hash)) : nullptr;
}

const CBlockIndex* BlockManager::LookupBlockIndex(const uint256& hash) const {
  return m_live ? m_live->LookupBlockIndex(hash) : nullptr;
}

bool BlockManager::ReadBlock(CBlock& block, const FlatFilePos& pos, const std::optional<uint256>& expected_hash) const {
  if (!m_bodies || !m_live || !expected_hash)
    return false;
  CBlockHeader hdr;
  {
    LOCK(::cs_main);
    const CBlockIndex* idx = m_live->LookupBlockIndex(*expected_hash);
    if (!idx)
      return false;
    hdr = idx->GetBlockHeader();
  }
  std::vector<uint8_t> body;
  specie::tx::BlockBody parsed;
  if (!m_bodies->ReadBody(pos, body) || !specie::tx::DeserializeBlockBody(body, parsed) ||
      !std::ranges::equal(specie::ledger::ComputePayloadRoot(parsed), hdr.payloadRoot))
    return false;
  block.SetNull();
  static_cast<CBlockHeader&>(block) = hdr;
  block.m_specie_body = std::move(body);
  return true;
}

bool BlockManager::ReadBlock(CBlock& block, const CBlockIndex& index) const {
  FlatFilePos pos;
  {
    LOCK(::cs_main);
    pos = index.GetBlockPos();
  }
  return ReadBlock(block, pos, index.GetBlockHash());
}

std::optional<std::vector<std::byte>> BlockManager::ReadRawBlock(const FlatFilePos& pos,
                                                                 std::optional<std::pair<size_t, size_t>>) const {
  if (!m_bodies)
    return std::nullopt;
  std::vector<uint8_t> raw;
  if (!m_bodies->ReadBody(pos, raw))
    return std::nullopt;
  std::vector<std::byte> out(raw.size());
  if (!raw.empty())
    std::memcpy(out.data(), raw.data(), raw.size());
  return out;
}

}
