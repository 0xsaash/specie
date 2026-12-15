// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Bitcoin header-chain tracker (SPV) used to validate anchor headers.
// Starting from a checkpoint on a retarget boundary, it admits a header only if its bits match the
// expected difficulty and its proof of work is valid, and it follows the most-work tip, keeping an
// index of the active chain by height.
// Validation scope: timestamp rules (median-time-past, future limit) and testnet's min-difficulty
// exception are not enforced.

#include "anchor/spv_chain.h"

#include <stdexcept>

namespace specie::spv {

SpvHeaderChain::SpvHeaderChain(const BtcHeader& checkpoint, int64_t checkpoint_height, SpvChainParams params)
    : m_params(std::move(params)), m_pow_limit(UintToArith256(m_params.pow_limit)),
      m_checkpoint_height(checkpoint_height) {
  if (m_params.retarget_interval <= 0)
    throw std::invalid_argument("SpvHeaderChain: retarget_interval must be positive");
  // The checkpoint must sit on a retarget boundary so every later boundary has its full period present.
  if (checkpoint_height % m_params.retarget_interval != 0)
    throw std::invalid_argument("SpvHeaderChain: checkpoint_height must be a retarget-boundary height");
  if (!CheckHeaderPoW(checkpoint, m_params.pow_limit))
    throw std::invalid_argument("SpvHeaderChain: checkpoint header fails PoW");

  Node root;
  root.header = checkpoint;
  root.hash = checkpoint.Hash();
  root.parent = checkpoint.hashPrev;
  root.height = checkpoint_height;
  root.chain_work = GetBlockProof(checkpoint.bits);
  m_tip = root.hash;
  m_index.emplace(root.hash, root);
  m_active.assign(1, root.hash);
}

const SpvHeaderChain::Node* SpvHeaderChain::Find(const uint256& hash) const {
  auto it = m_index.find(hash);
  return it == m_index.end() ? nullptr : &it->second;
}

const SpvHeaderChain::Node* SpvHeaderChain::Ancestor(const Node* n, int64_t target_height) const {
  while (n && n->height > target_height)
    n = Find(n->parent);
  return (n && n->height == target_height) ? n : nullptr;
}

uint32_t SpvHeaderChain::ExpectedBits(const Node& parent) const {
  const int64_t child_height = parent.height + 1;
  if (m_params.no_retargeting || child_height % m_params.retarget_interval != 0) {
    return parent.header.bits;
  }
  const Node* first = Ancestor(&parent, child_height - m_params.retarget_interval);
  if (!first)
    return parent.header.bits;
  return CalcNextWorkRequired(parent.header.bits, parent.header.time, first->header.time, m_params.pow_limit);
}

SpvHeaderChain::Accept SpvHeaderChain::AddHeader(const BtcHeader& h) {
  const uint256 hash = h.Hash();
  if (m_index.find(hash) != m_index.end())
    return Accept::Duplicate;

  const Node* parent = Find(h.hashPrev);
  if (!parent)
    return Accept::NoParent;

  if (h.bits != ExpectedBits(*parent))
    return Accept::BadBits;
  if (!CheckHeaderPoW(h, m_params.pow_limit))
    return Accept::BadPoW;

  Node n;
  n.header = h;
  n.hash = hash;
  n.parent = h.hashPrev;
  n.height = parent->height + 1;
  n.chain_work = parent->chain_work + GetBlockProof(h.bits);
  const arith_uint256 new_work = n.chain_work;
  m_index.emplace(hash, std::move(n));

  if (new_work > TipWork())
    SetTip(hash);
  return Accept::Accepted;
}

void SpvHeaderChain::SetTip(const uint256& new_tip) {
  m_tip = new_tip;
  const Node* n = Find(new_tip);
  m_active.resize(static_cast<size_t>(n->height - m_checkpoint_height) + 1);
  for (; n && n->height >= m_checkpoint_height; n = Find(n->parent)) {
    const size_t idx = static_cast<size_t>(n->height - m_checkpoint_height);
    if (m_active[idx] == n->hash)
      break;
    m_active[idx] = n->hash;
    if (n->height == m_checkpoint_height)
      break;
  }
}

int64_t SpvHeaderChain::TipHeight() const {
  return Find(m_tip)->height;
}

arith_uint256 SpvHeaderChain::TipWork() const {
  return Find(m_tip)->chain_work;
}

std::optional<int64_t> SpvHeaderChain::HeightOf(const uint256& hash) const {
  const Node* n = Find(hash);
  if (!n)
    return std::nullopt;
  return n->height;
}

std::optional<BtcHeader> SpvHeaderChain::GetHeader(const uint256& hash) const {
  const Node* n = Find(hash);
  if (!n)
    return std::nullopt;
  return n->header;
}

bool SpvHeaderChain::OnActiveChain(const uint256& hash) const {
  const Node* n = Find(hash);
  if (!n || n->height < m_checkpoint_height)
    return false;
  const size_t idx = static_cast<size_t>(n->height - m_checkpoint_height);
  return idx < m_active.size() && m_active[idx] == hash;
}

std::optional<uint256> SpvHeaderChain::ActiveHashAt(int64_t height) const {
  if (height < m_checkpoint_height)
    return std::nullopt;
  const size_t idx = static_cast<size_t>(height - m_checkpoint_height);
  if (idx >= m_active.size())
    return std::nullopt;
  return m_active[idx];
}

std::optional<int64_t> SpvHeaderChain::Depth(const uint256& hash) const {
  if (!OnActiveChain(hash))
    return std::nullopt;
  return TipHeight() - Find(hash)->height + 1;
}

bool SpvHeaderChain::IsBuried(const uint256& hash, int64_t min_depth) const {
  const auto d = Depth(hash);
  return d.has_value() && *d >= min_depth;
}

}
