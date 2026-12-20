// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Bitcoin header-chain tracker (SPV) used to validate anchor headers.
// Starting from a checkpoint on a retarget boundary, it admits a header only if its version,
// timestamp (strictly above median-time-past and within the 2-hour future limit), expected
// difficulty bits, and proof of work are valid. It follows the
// most-work tip and keeps an index of the active chain by height.
// Validation scope: Bitcoin testnet's min-difficulty exception and signet challenges are not
// enforced; value-bearing Specie networks accept Bitcoin mainnet parameters only.

#include "anchor/spv_chain.h"

#include <util/fs_helpers.h>

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <span>
#include <stdexcept>

namespace specie::spv {

namespace {
int64_t CurrentSystemSeconds() {
  return std::chrono::duration_cast<std::chrono::seconds>(std::chrono::system_clock::now().time_since_epoch()).count();
}

constexpr uint8_t kSpvFileMagic[4] = {'S', 'P', 'V', 'H'};
constexpr uint32_t kSpvFileVersion = 1;
}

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
  m_checkpoint_hash = root.hash;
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

int64_t SpvHeaderChain::MedianTimePast(const Node& n) const {
  std::array<int64_t, 11> times{};
  size_t count = 0;
  const Node* cur = &n;
  while (cur && count < times.size()) {
    times[count++] = static_cast<int64_t>(cur->header.time);
    if (cur->height == m_checkpoint_height)
      break;
    cur = Find(cur->parent);
  }
  std::sort(times.begin(), times.begin() + static_cast<std::ptrdiff_t>(count));
  return times[count / 2];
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

SpvHeaderChain::Accept SpvHeaderChain::AddHeader(const BtcHeader& h, std::optional<int64_t> now_secs) {
  return AddHeader(h, now_secs, nullptr);
}

SpvHeaderChain::Accept SpvHeaderChain::AddHeader(const BtcHeader& h,
                                                 std::optional<int64_t> now_secs,
                                                 std::vector<NewHeader>* added) {
  const uint256 hash = h.Hash();
  if (m_index.find(hash) != m_index.end())
    return Accept::Duplicate;

  const Node* parent = Find(h.hashPrev);
  if (!parent)
    return Accept::NoParent;

  if (h.version < m_params.min_version)
    return Accept::BadVersion;

  const int64_t h_time = static_cast<int64_t>(h.time);
  if (h_time <= MedianTimePast(*parent))
    return Accept::BadTime;
  if (m_params.max_future_drift > 0) {
    const int64_t now = now_secs.value_or(CurrentSystemSeconds());
    if (h_time > now + m_params.max_future_drift)
      return Accept::BadTime;
  }
  const int64_t child_height = parent->height + 1;

  if (h.bits != ExpectedBits(*parent))
    return Accept::BadBits;
  if (!CheckHeaderPoW(h, m_params.pow_limit))
    return Accept::BadPoW;

  Node n;
  n.header = h;
  n.hash = hash;
  n.parent = h.hashPrev;
  n.height = child_height;
  n.chain_work = parent->chain_work + GetBlockProof(h.bits);
  const arith_uint256 new_work = n.chain_work;
  if (added)
    added->push_back({h, hash, child_height});
  m_index.emplace(hash, std::move(n));

  if (new_work > TipWork())
    SetTip(hash);
  return Accept::Accepted;
}

size_t SpvHeaderChain::AddHeaders(std::span<const BtcHeader> headers,
                                  int64_t now_secs,
                                  const std::function<void(std::span<const NewHeader>)>& persist) {
  const uint256 prior_tip = m_tip;
  std::vector<NewHeader> added;
  size_t accepted = 0;
  try {
    for (const auto& header : headers) {
      const auto result = AddHeader(header, now_secs, &added);
      if (result != Accept::Accepted && result != Accept::Duplicate)
        break;
      ++accepted;
    }
    if (!added.empty())
      persist(added);
  } catch (...) {
    SetTip(prior_tip);
    for (const auto& entry : added)
      m_index.erase(entry.hash);
    throw;
  }
  return accepted;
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

uint32_t SpvHeaderChain::TipTime() const {
  return Find(m_tip)->header.time;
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

std::vector<std::pair<int64_t, BtcHeader>> SpvHeaderChain::ExportHeadersAfterCheckpoint() const {
  std::vector<std::pair<int64_t, BtcHeader>> out;
  out.reserve(m_index.size() > 0 ? m_index.size() - 1 : 0);
  for (const auto& [hash, node] : m_index) {
    if (node.height > m_checkpoint_height)
      out.emplace_back(node.height, node.header);
  }
  std::sort(out.begin(), out.end(), [](const auto& a, const auto& b) { return a.first < b.first; });
  return out;
}

bool SaveSpvChainToFile(const SpvHeaderChain& chain, const std::filesystem::path& path) {
  std::error_code ec;
  if (path.has_parent_path())
    std::filesystem::create_directories(path.parent_path(), ec);
  std::filesystem::path tmp = path;
  tmp += ".tmp";

  std::ofstream out(tmp, std::ios::binary | std::ios::trunc);
  if (!out)
    return false;

  uint8_t preamble[4 + 4 + 32 + 8]{};
  std::memcpy(preamble, kSpvFileMagic, 4);
  for (int i = 0; i < 4; ++i)
    preamble[4 + i] = static_cast<uint8_t>((kSpvFileVersion >> (8 * i)) & 0xff);
  const uint256 cp_hash = chain.CheckpointHash();
  std::memcpy(preamble + 8, cp_hash.begin(), 32);
  const uint64_t cp_h = static_cast<uint64_t>(chain.CheckpointHeight());
  for (int i = 0; i < 8; ++i)
    preamble[40 + i] = static_cast<uint8_t>((cp_h >> (8 * i)) & 0xff);
  out.write(reinterpret_cast<const char*>(preamble), sizeof(preamble));

  for (const auto& [h, hdr] : chain.ExportHeadersAfterCheckpoint()) {
    (void)h;
    const auto bytes = BtcHeaderToBytes(hdr);
    out.write(reinterpret_cast<const char*>(bytes.data()), static_cast<std::streamsize>(bytes.size()));
  }
  out.flush();
  if (!out.good())
    return false;
  out.close();

  {
    FILE* fp = std::fopen(tmp.string().c_str(), "rb");
    if (!fp)
      return false;
    const bool committed = FileCommit(fp);
    std::fclose(fp);
    if (!committed)
      return false;
  }

  std::filesystem::rename(tmp, path, ec);
  if (ec)
    return false;
  if (path.has_parent_path())
    DirectoryCommit(path.parent_path());
  return true;
}

size_t LoadSpvChainFromFile(SpvHeaderChain& chain, const std::filesystem::path& path, std::optional<int64_t> now_secs) {
  std::ifstream in(path, std::ios::binary);
  if (!in)
    return 0;

  uint8_t preamble[4 + 4 + 32 + 8]{};
  in.read(reinterpret_cast<char*>(preamble), sizeof(preamble));
  if (in.gcount() != static_cast<std::streamsize>(sizeof(preamble)))
    return 0;
  if (std::memcmp(preamble, kSpvFileMagic, 4) != 0)
    return 0;
  uint32_t ver = 0;
  for (int i = 0; i < 4; ++i)
    ver |= static_cast<uint32_t>(preamble[4 + i]) << (8 * i);
  if (ver != kSpvFileVersion)
    return 0;
  uint256 cp_hash;
  std::memcpy(cp_hash.begin(), preamble + 8, 32);
  uint64_t cp_h = 0;
  for (int i = 0; i < 8; ++i)
    cp_h |= static_cast<uint64_t>(preamble[40 + i]) << (8 * i);
  if (cp_hash != chain.CheckpointHash() || static_cast<int64_t>(cp_h) != chain.CheckpointHeight())
    return 0;

  size_t replayed = 0;
  uint8_t buf[80]{};
  while (in.read(reinterpret_cast<char*>(buf), sizeof(buf))) {
    const auto hdr = BtcHeaderFromBytes(std::span<const uint8_t>(buf, sizeof(buf)));
    if (!hdr)
      break;
    if (chain.AddHeader(*hdr, now_secs) == SpvHeaderChain::Accept::Accepted)
      ++replayed;
  }
  return replayed;
}

}
