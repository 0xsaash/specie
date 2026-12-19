// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implementation of BridgeState: the registry and nullifier engines behind the header's bridgeRoot.
// It applies a block's bridge operations (registration, lock credit, release), checks them against the
// registration and release gates, and persists the state in bridge.dat bound to the block it
// describes.
// Per-block snapshots serve disconnects across restarts; Mark/RevertTo serves in-block rollback.

#include <chainstate/bridge_state.hpp>

#include <ledger/word_codec.h>
#include <consensus/bridge_register_gate.hpp>
#include <consensus/bridge_release_gate.hpp>
#include <consensus/consensus_constants.h>
#include <tx/release_batch.hpp>
#include <storage/crash_inject.hpp>
#include <util/fs_helpers.h>

#include <cstdio>
#include <cstring>
#include <fstream>
#include <sstream>
#include <iterator>
#include <system_error>
#include <vector>

namespace specie::chainstate {

using specie_core::W12;

namespace {

constexpr uint32_t kMagic = 0x42524753u;
constexpr uint32_t kVersion = 4u;
constexpr uint32_t kFileMagic = 0x42524744u;
constexpr uint32_t kFileVersion = 1u;
constexpr char kFile[] = "bridge.dat";

specie::tx::Word ToWord(const W12& w) {
  specie::tx::Word out{};
  specie::ledger::WordToBytes(w.data(), out.data());
  return out;
}

W12 ToLimbs(const specie::tx::Word& w) {
  W12 out{};
  specie::ledger::WordFromBytes(w.data(), out.data());
  return out;
}

void PutU32(std::ostream& o, uint32_t v) {
  for (int i = 0; i < 4; ++i)
    o.put(static_cast<char>((v >> (8 * i)) & 0xff));
}
void PutU64(std::ostream& o, uint64_t v) {
  for (int i = 0; i < 8; ++i)
    o.put(static_cast<char>((v >> (8 * i)) & 0xff));
}
void PutW(std::ostream& o, const W12& w) {
  for (uint32_t limb : w)
    PutU32(o, limb);
}

bool GetU32(std::istream& i, uint32_t& v) {
  v = 0;
  for (int k = 0; k < 4; ++k) {
    const int c = i.get();
    if (c < 0)
      return false;
    v |= static_cast<uint32_t>(c & 0xff) << (8 * k);
  }
  return true;
}
bool GetU64(std::istream& i, uint64_t& v) {
  v = 0;
  for (int k = 0; k < 8; ++k) {
    const int c = i.get();
    if (c < 0)
      return false;
    v |= static_cast<uint64_t>(c & 0xff) << (8 * k);
  }
  return true;
}
bool GetW(std::istream& i, W12& w) {
  for (auto& limb : w) {
    if (!GetU32(i, limb) || limb >= specie_core::KB::P)
      return false;
  }
  return true;
}

}

BridgeState::BridgeState(std::filesystem::path dir) : m_dir(std::move(dir)) {
  std::error_code ec;
  std::filesystem::create_directories(*m_dir, ec);
  LoadBound(m_binding);
}

const specie_core::W12& BridgeState::CachedRegistryRoot() const {
  if (!m_reg_root_cache) {
    m_reg_root_cache = m_registry.root();
#ifdef SPECIE_TEST_SEAMS
    ++m_reg_root_computes;
#endif
  }
  return *m_reg_root_cache;
}

const specie_core::W12& BridgeState::CachedNullifierRoot() const {
  if (!m_null_root_cache) {
    m_null_root_cache = m_nullifier.root();
#ifdef SPECIE_TEST_SEAMS
    ++m_null_root_computes;
#endif
  }
  return *m_null_root_cache;
}

std::shared_ptr<const std::vector<uint8_t>> BridgeState::EncodedCurrent() const {
  if (m_encoded_cache && m_encoded_gen == m_state_gen)
    return m_encoded_cache;
  auto blob = std::make_shared<std::vector<uint8_t>>(Encode());
  m_encoded_cache = blob;
  m_encoded_gen = m_state_gen;
  return blob;
}

specie::tx::Word BridgeState::RegistryRoot() const {
  return ToWord(CachedRegistryRoot());
}
specie::tx::Word BridgeState::NullifierRoot() const {
  return ToWord(CachedNullifierRoot());
}

specie::tx::Word BridgeState::BridgeStateRoot() const {
  specie_core::W12 dom = specie_core::W12ZERO;
  dom[0] = specie_core::DOM_BRIDGE_ROOT;
  return ToWord(specie_core::h2(specie_core::h2(CachedRegistryRoot(), CachedNullifierRoot()), dom));
}

specie::tx::Word BridgeState::BridgeRoot(const specie::tx::Word& bridge_op_digest) const {
  return ToWord(specie_core::bridge_root(CachedRegistryRoot(), CachedNullifierRoot(), ToLimbs(bridge_op_digest)));
}

bool BridgeState::RegisterChain(const Word& chain_id, const Word& anchor_genesis) {
  if (m_registry.register_chain(ToLimbs(chain_id), ToLimbs(anchor_genesis)) == UINT64_MAX)
    return false;
  InvalidateRegistry();
  return true;
}

bool BridgeState::CreditReserve(const Word& chain_id, uint64_t amount) {
  if (m_registry.credit(ToLimbs(chain_id), amount) != specie_core::RegistryTree::Err::Ok)
    return false;
  InvalidateRegistry();
  return true;
}

uint64_t BridgeState::Balance(const Word& chain_id) const {
  return m_registry.balance(ToLimbs(chain_id));
}
bool BridgeState::IsRegistered(const Word& chain_id) const {
  return m_registry.contains(ToLimbs(chain_id));
}

bool BridgeState::IsNullifierSpent(const Word& chain_id, const Word& nf) const {
  if (!specie::tx::IsCanonicalWord(chain_id) || !specie::tx::IsCanonicalWord(nf))
    return false;
  const auto key = specie_core::NullifierTree::nf_key(ToLimbs(chain_id), ToLimbs(nf));
  return m_nullifier_keys.count(ToWord(key)) != 0;
}

void BridgeState::RebuildNullifierKeyIndex() {
  m_nullifier_keys.clear();
  m_nullifier_keys.reserve(m_nullifier.leaves.size());
  for (const auto& kv : m_nullifier.leaves) {
    if (kv.first == 0)
      continue;
    m_nullifier_keys.insert(ToWord(kv.second.v));
  }
}

void BridgeState::Reset() {
  m_registry = specie_core::RegistryTree{};
  m_nullifier = specie_core::NullifierTree{};
  m_nullifier_keys.clear();
  m_reg_words.clear();
  m_snapshots.clear();
  m_binding = Binding{};
  m_encoded_cache.reset();
  m_encoded_gen = 0;
  InvalidateAll();
}

BridgeState::Mark BridgeState::Checkpoint() const {
  return Mark{m_registry.checkpoint(), m_nullifier.checkpoint()};
}

void BridgeState::RevertTo(const Mark& m) {
  const bool reg_changed = (m_registry.checkpoint() != m.registry);
  const bool null_changed = (m_nullifier.checkpoint() != m.nullifier);
  if (!reg_changed && !null_changed)
    return;
  if (reg_changed) {
    m_registry.revert_to(m.registry);
    for (auto it = m_reg_words.begin(); it != m_reg_words.end();)
      it = m_registry.contains(ToLimbs(it->first)) ? std::next(it) : m_reg_words.erase(it);
    InvalidateRegistry();
  }
  if (null_changed) {
    m_nullifier.revert_to(m.nullifier);
    RebuildNullifierKeyIndex();
    InvalidateNullifier();
  }
}

std::vector<uint8_t> BridgeState::Encode() const {
#ifdef SPECIE_TEST_SEAMS
  ++m_encode_calls;
#endif
  std::ostringstream f(std::ios::binary);
  PutU32(f, kMagic);
  PutU32(f, kVersion);
  PutU64(f, m_registry.H);
  PutU64(f, static_cast<uint64_t>(m_registry.leaves.size()));
  for (const auto& kv : m_registry.leaves) {
    PutU64(f, kv.first);
    PutW(f, kv.second.chain_id);
    PutW(f, kv.second.anchor_state);
    PutU32(f, kv.second.mono);
    PutU64(f, kv.second.balance);
    PutU64(f, kv.second.next_index);
    PutW(f, kv.second.next_value);
  }
  PutU64(f, m_nullifier.H);
  PutU64(f, static_cast<uint64_t>(m_nullifier.leaves.size()));
  for (const auto& kv : m_nullifier.leaves) {
    PutU64(f, kv.first);
    PutW(f, kv.second.v);
    PutU64(f, kv.second.next_index);
    PutW(f, kv.second.next_value);
  }
  // REORG-EFFECT-CELL: reg-words
  PutU64(f, static_cast<uint64_t>(m_reg_words.size()));
  for (const auto& kv : m_reg_words) {
    PutW(f, ToLimbs(kv.first));
    const auto& p = kv.second;
    PutW(f, ToLimbs(p.burn_contract));
    PutW(f, ToLimbs(p.anchor_genesis));
    PutW(f, ToLimbs(p.recovery_rule));
    PutW(f, ToLimbs(p.release_vk_commit));
    PutU32(f, p.envelope_version);
    PutU32(f, p.staleness_window);
  }
  const std::string str = f.str();
  return std::vector<uint8_t>(str.begin(), str.end());
}

bool BridgeState::SnapshotFor(const Word& block_hash, bool cap) {
  auto blob = EncodedCurrent();
  for (auto& e : m_snapshots)
    if (e.block_hash == block_hash) {
      e.state_gen = m_state_gen;
      e.blob = std::move(blob);
      return true;
    }
  m_snapshots.push_back(SnapshotEntry{block_hash, m_state_gen, std::move(blob)});
  if (cap)
    while (m_snapshots.size() > kSnapshotDepth)
      m_snapshots.pop_front();
  return true;
}

void BridgeState::RemoveSnapshot(const Word& block_hash) {
  for (auto it = m_snapshots.begin(); it != m_snapshots.end(); ++it)
    if (it->block_hash == block_hash) {
      m_snapshots.erase(it);
      return;
    }
}

bool BridgeState::HasSnapshot(const Word& block_hash) const {
  for (const auto& e : m_snapshots)
    if (e.block_hash == block_hash)
      return true;
  return false;
}

std::optional<std::vector<uint8_t>> BridgeState::SnapshotBlobFor(const Word& block_hash) const {
  for (auto it = m_snapshots.rbegin(); it != m_snapshots.rend(); ++it)
    if (it->block_hash == block_hash && it->blob)
      return *it->blob;
  return std::nullopt;
}

bool BridgeState::LoadSnapshotBlob(std::span<const uint8_t> blob) {
  return Decode(blob);
}

#ifdef SPECIE_TEST_SEAMS
bool BridgeState::ReplaceSnapshotForTest(const Word& block_hash, std::vector<uint8_t> blob) {
  for (auto it = m_snapshots.rbegin(); it != m_snapshots.rend(); ++it) {
    if (it->block_hash == block_hash) {
      it->state_gen = 0;
      it->blob = std::make_shared<std::vector<uint8_t>>(std::move(blob));
      return true;
    }
  }
  return false;
}
#endif

bool BridgeState::RestoreTo(const Word& block_hash) {
  for (auto it = m_snapshots.rbegin(); it != m_snapshots.rend(); ++it) {
    if (!(it->block_hash == block_hash))
      continue;
    if (it->state_gen == 0 || it->state_gen != m_state_gen) {
      if (!it->blob || !Decode(*it->blob))
        return false;
      if (it->state_gen != 0) {
        m_state_gen = it->state_gen;
        m_encoded_gen = it->state_gen;
        m_encoded_cache = it->blob;
      }
    }
    while (!m_snapshots.empty() && !(m_snapshots.back().block_hash == block_hash))
      m_snapshots.pop_back();
    return true;
  }
  return false;
}

bool BridgeState::Persist(uint64_t height, std::span<const uint8_t> block_hash32) const {
  if (!m_dir)
    return true;
  if (block_hash32.size() != 32)
    return false;

  try {
    const std::filesystem::path final_path = *m_dir / kFile;
    const std::filesystem::path tmp_path = *m_dir / (std::string(kFile) + ".tmp");
    {
      std::ofstream f(tmp_path, std::ios::binary | std::ios::trunc);
      if (!f)
        return false;

      std::ostringstream h(std::ios::binary);
      PutU32(h, kFileMagic);
      PutU32(h, kFileVersion);
      PutU64(h, height);
      h.write(reinterpret_cast<const char*>(block_hash32.data()), 32);
      const specie::tx::Word root = BridgeStateRoot();
      h.write(reinterpret_cast<const char*>(root.data()), static_cast<std::streamsize>(root.size()));
      const std::string hdr = h.str();
      f.write(hdr.data(), static_cast<std::streamsize>(hdr.size()));

      const auto blob = EncodedCurrent();
      f.write(reinterpret_cast<const char*>(blob->data()), static_cast<std::streamsize>(blob->size()));
      f.flush();
      if (!f)
        return false;
    }
    {
      FILE* fp = std::fopen(tmp_path.c_str(), "rb");
      if (!fp)
        return false;
      if (!FileCommit(fp)) {
        std::fclose(fp);
        return false;
      }
      std::fclose(fp);
    }
    specie::storage::MaybeKill("bridge_persist_pre_rename");

    std::error_code ec;
    std::filesystem::rename(tmp_path, final_path, ec);
    specie::storage::MaybeKill("bridge_persist_post_rename");
    if (ec)
      return false;
    DirectoryCommit(*m_dir);
    return true;
  } catch (...) {
    return false;
  }
}

bool BridgeState::LoadBound(Binding& out) {
  out = Binding{};
  if (!m_dir)
    return false;
  std::ifstream f(*m_dir / kFile, std::ios::binary);
  if (!f)
    return true;

  const std::vector<uint8_t> raw{std::istreambuf_iterator<char>(f), std::istreambuf_iterator<char>()};
  constexpr size_t kHdr = 4 + 4 + 8 + 32 + 48;
  if (raw.size() < kHdr)
    return false;

  size_t o = 0;
  const auto rd_u32 = [&raw, &o] {
    uint32_t v = 0;
    for (int i = 0; i < 4; ++i)
      v |= uint32_t(raw[o + i]) << (8 * i);
    o += 4;
    return v;
  };
  const auto rd_u64 = [&raw, &o] {
    uint64_t v = 0;
    for (int i = 0; i < 8; ++i)
      v |= uint64_t(raw[o + i]) << (8 * i);
    o += 8;
    return v;
  };

  if (rd_u32() != kFileMagic)
    return false;
  if (rd_u32() != kFileVersion)
    return false;
  out.height = rd_u64();
  std::copy(raw.begin() + o, raw.begin() + o + 32, out.block_hash.begin());
  o += 32;
  std::copy(raw.begin() + o, raw.begin() + o + 48, out.bridge_root.begin());
  o += 48;

  if (!Decode(std::span<const uint8_t>(raw.data() + o, raw.size() - o)))
    return false;

  if (BridgeStateRoot() != out.bridge_root || !HasCompleteRegWords()) {
    Reset();
    out = Binding{};
    return false;
  }

  out.present = true;
  return true;
}

bool BridgeState::Decode(std::span<const uint8_t> blob) {
#ifdef SPECIE_TEST_SEAMS
  ++m_decode_calls;
#endif
  std::string str(reinterpret_cast<const char*>(blob.data()), blob.size());
  std::istringstream f(str, std::ios::binary);

  uint32_t magic = 0, version = 0;
  if (!GetU32(f, magic) || !GetU32(f, version) || magic != kMagic || version != kVersion)
    return false;

  specie_core::RegistryTree reg;
  specie_core::NullifierTree nul;
  reg.leaves.clear();
  nul.leaves.clear();

  static constexpr uint64_t kMaxRegistryLeaves = 1ULL << specie_core::RegistryTree::DEPTH;
  static constexpr uint64_t kMaxNullifierLeaves = 1ULL << specie_core::NullifierTree::DEPTH;

  uint64_t n = 0;
  if (!GetU64(f, reg.H) || !GetU64(f, n))
    return false;
  if (reg.H < 1 || reg.H > kMaxRegistryLeaves || n != reg.H)
    return false;
  for (uint64_t k = 0; k < n; ++k) {
    uint64_t idx = 0;
    specie_core::RegistryTree::Entry e;
    if (!GetU64(f, idx) || !GetW(f, e.chain_id) || !GetW(f, e.anchor_state))
      return false;
    if (!GetU32(f, e.mono) || !GetU64(f, e.balance) || !GetU64(f, e.next_index) || !GetW(f, e.next_value))
      return false;
    if (idx >= reg.H || e.next_index >= reg.H || reg.leaves.count(idx) != 0)
      return false;
    reg.leaves[idx] = e;
  }
  if (reg.leaves.size() != reg.H)
    return false;
  const auto& sentinel = reg.leaves.at(0);
  if (sentinel.chain_id != specie_core::W12ZERO || sentinel.anchor_state != specie_core::W12ZERO ||
      sentinel.mono != 0 || sentinel.balance != 0)
    return false;

  if (!GetU64(f, nul.H) || !GetU64(f, n))
    return false;
  if (nul.H < 1 || nul.H > kMaxNullifierLeaves || n != nul.H)
    return false;
  for (uint64_t k = 0; k < n; ++k) {
    uint64_t idx = 0;
    specie_core::NullifierTree::Leaf l;
    if (!GetU64(f, idx) || !GetW(f, l.v) || !GetU64(f, l.next_index) || !GetW(f, l.next_value))
      return false;
    if (idx >= nul.H || l.next_index >= nul.H || nul.leaves.count(idx) != 0)
      return false;
    nul.leaves[idx] = l;
  }
  if (nul.leaves.size() != nul.H || nul.leaves.at(0).v != specie_core::W12ZERO)
    return false;

  std::map<Word, RegParams> rw;
  uint64_t nrw = 0;
  if (!GetU64(f, nrw))
    return false;
  for (uint64_t k = 0; k < nrw; ++k) {
    specie_core::W12 cid{}, c{}, d{}, e{}, g{};
    if (!GetW(f, cid) || !GetW(f, c) || !GetW(f, d) || !GetW(f, e) || !GetW(f, g))
      return false;
    RegParams p{};
    p.burn_contract = ToWord(c);
    p.anchor_genesis = ToWord(d);
    p.recovery_rule = ToWord(e);
    p.release_vk_commit = ToWord(g);
    if (!GetU32(f, p.envelope_version) || !GetU32(f, p.staleness_window))
      return false;
    if (p.envelope_version >= specie::tx::FIELD_MODULUS || p.staleness_window >= specie::tx::FIELD_MODULUS)
      return false;
    const Word key = ToWord(cid);
    if (specie::tx::RegParamsChainId(p) != key)
      return false;
    rw[key] = p;
  }
  if (rw.size() != nrw)
    return false;
  if (f.peek() != std::char_traits<char>::eof())
    return false;
  for (const auto& kv : rw) {
    const uint64_t i = reg.index_of(ToLimbs(kv.first));
    if (i == UINT64_MAX || i == 0)
      return false;
  }

  m_registry = std::move(reg);
  m_nullifier = std::move(nul);
  RebuildNullifierKeyIndex();
  m_reg_words = std::move(rw);
  m_encoded_cache.reset();
  m_encoded_gen = 0;
  InvalidateAll();
  return true;
}

std::optional<BridgeState::RegWords> BridgeState::RegWordsFor(const Word& chain_id) const {
  const auto it = m_reg_words.find(chain_id);
  if (it == m_reg_words.end())
    return std::nullopt;
  return RegWords{it->second.release_vk_commit, it->second.burn_contract};
}

bool BridgeState::HasCompleteRegWords() const {
  if (m_registry.leaves.size() < 1)
    return false;
  if (m_reg_words.size() + 1 != m_registry.leaves.size())
    return false;
  for (const auto& [idx, entry] : m_registry.leaves) {
    if (idx == 0)
      continue;
    if (m_reg_words.find(ToWord(entry.chain_id)) == m_reg_words.end())
      return false;
  }
  return true;
}

std::optional<BridgeState::Word> BridgeState::AnchorFor(const Word& chain_id) const {
  const uint64_t i = m_registry.index_of(ToLimbs(chain_id));
  if (i == UINT64_MAX)
    return std::nullopt;
  return ToWord(m_registry.leaves.at(i).anchor_state);
}

namespace {
specie_core::W12 ToW12(const specie::tx::Word& w) {
  specie_core::W12 o{};
  specie::ledger::WordFromBytes(w.data(), o.data());
  return o;
}
}

BridgeState::ApplyError BridgeState::ApplyBlock(const specie::tx::BlockBody& bb,
                                                const FeeBurnedFn& fee_burned_for,
                                                uint64_t height,
                                                specie::consensus::fold::ReleaseVerifier* verifier,
                                                bool require_verify,
                                                uint32_t network_id) {
  const Mark mark = Checkpoint();
  ApplyError err = ApplyError::Ok;

  for (const auto& t : bb.txs) {
    if (t.version == specie::consensus::TX_VERSION_BRIDGE_REGISTER) {
      const specie::tx::Word chain_id = specie::tx::RegParamsChainId(t.reg_params);
      const auto r = specie::consensus::CheckRegistration(t.reg_params, fee_burned_for(t), IsRegistered(chain_id));
      if (r != specie::consensus::RegistrationError::Ok) {
        err = (r == specie::consensus::RegistrationError::EnvelopeViolation) ? ApplyError::EnvelopeViolation
              : (r == specie::consensus::RegistrationError::Duplicate)       ? ApplyError::Duplicate
                                                                             : ApplyError::FeeInsufficient;
        break;
      }
      if (!RegisterChain(chain_id, t.reg_params.anchor_genesis)) {
        err = ApplyError::Internal;
        break;
      }
      m_reg_words[chain_id] = t.reg_params;
    } else if (t.version == specie::consensus::TX_VERSION_BRIDGE_LOCK) {
      if (!CreditReserve(t.chain_id, t.a_lock)) {
        err = ApplyError::NotRegistered;
        break;
      }
    }
  }

  if (err == ApplyError::Ok && height > static_cast<uint64_t>(specie::consensus::AGG_LAG) && !bb.releases.empty()) {
    if (bb.witnesses.empty() || bb.witnesses.size() > static_cast<size_t>(specie::consensus::MAX_RELEASE_BATCHES)) {
      err = ApplyError::BadReleaseProof;
    } else {
      uint64_t covered = 0;
      for (const auto& w : bb.witnesses) {
        if (w.b_cnt == 0 || w.b_cnt > static_cast<uint32_t>(specie::consensus::MAX_BRIDGE_PROOFS)) {
          err = ApplyError::BadReleaseProof;
          break;
        }
        covered += w.b_cnt;
      }
      if (err == ApplyError::Ok && covered != bb.releases.size()) {
        err = ApplyError::BadReleaseProof;
      }
    }

    if (err == ApplyError::Ok && !verifier && require_verify) {
      err = ApplyError::VerifierUnavailable;
    }

    std::vector<specie_core::Release> rs;
    rs.reserve(bb.releases.size());

    size_t cursor = 0;
    for (size_t bi = 0; err == ApplyError::Ok && bi < bb.witnesses.size(); ++bi) {
      const auto& w = bb.witnesses[bi];
      const std::span<const specie::tx::BlockRelease> slice(bb.releases.data() + cursor, w.b_cnt);
      cursor += w.b_cnt;

      const specie::tx::Word& cid = slice[0].chain_id;
      for (const auto& r : slice) {
        if (r.chain_id != cid) {
          err = ApplyError::BadReleaseProof;
          break;
        }
      }
      if (err != ApplyError::Ok)
        break;

      if (!IsRegistered(cid)) {
        err = ApplyError::NotRegistered;
        break;
      }

      if (verifier || require_verify) {
        bool witness_shape_ok = !w.proof.empty() && !w.vk.empty();
        for (size_t k = 0; witness_shape_ok && k < specie::tx::pw::COUNT; ++k) {
          if (!specie::tx::IsCanonicalWord(w.params[k]))
            witness_shape_ok = false;
        }
        for (const auto& r : slice) {
          if (!witness_shape_ok)
            break;
          if (!specie::tx::IsCanonicalWord(r.chain_id) || !specie::tx::IsCanonicalWord(r.dest) ||
              !specie::tx::IsCanonicalWord(r.nf)) {
            witness_shape_ok = false;
          }
        }
        if (!witness_shape_ok) {
          err = ApplyError::BadReleaseProof;
          break;
        }
        const auto rw = RegWordsFor(cid);
        const auto anc = AnchorFor(cid);
        if (!rw || !anc) {
          err = ApplyError::LocalStateMissing;
          break;
        }
        if (verifier) {
          const auto abi_releases = specie::tx::EncodePlacedAbiReleases(slice);
          std::array<uint8_t, specie::tx::pw::COUNT * 48> params{};
          for (size_t k = 0; k < specie::tx::pw::COUNT; ++k) {
            std::memcpy(params.data() + k * 48, w.params[k].data(), 48);
          }
          const int32_t rc = verifier->VerifyBatch(network_id,
                                                   height,
                                                   abi_releases,
                                                   w.proof,
                                                   w.vk,
                                                   params,
                                                   rw->vk_commit,
                                                   rw->burn_contract,
                                                   *anc);
          if (rc < 0) {
            if (rc == specie::consensus::fold::RELEASE_VERIFIER_UNAVAILABLE && !require_verify) {
            } else {
              err = ApplyError::VerifierUnavailable;
              break;
            }
          } else if (rc > 0) {
            err = ApplyError::BadReleaseProof;
            break;
          }
        }
      }

      for (const auto& r : slice) {
        specie::consensus::ReleaseEffect eff;
        const auto gate = specie::consensus::CheckRelease(r, height, eff);
        if (gate != specie::consensus::ReleaseGateError::Ok) {
          switch (gate) {
          case specie::consensus::ReleaseGateError::BelowFee:
            err = ApplyError::BelowFee;
            break;
          case specie::consensus::ReleaseGateError::AmountRange:
            err = ApplyError::AmountRange;
            break;
          case specie::consensus::ReleaseGateError::AmountLimitExceeded:
            err = ApplyError::AmountLimitExceeded;
            break;
          case specie::consensus::ReleaseGateError::Ok:
            break;
          }
          break;
        }
        rs.push_back({ToW12(r.chain_id), eff.gross, ToW12(r.nf)});
      }
    }

    if (err == ApplyError::Ok) {
      const auto map_rel = [](specie_core::ReleaseError e) -> ApplyError {
        switch (e) {
        case specie_core::ReleaseError::Ok:
          return ApplyError::Ok;
        case specie_core::ReleaseError::NotRegistered:
          return ApplyError::NotRegistered;
        case specie_core::ReleaseError::InactivePool:
          return ApplyError::InactivePool;
        case specie_core::ReleaseError::ReserveUnderflow:
          return ApplyError::ReserveUnderflow;
        case specie_core::ReleaseError::ReplayedNullifier:
          return ApplyError::ReplayedNullifier;
        }
        return ApplyError::Internal;
      };
      // Releases apply to the running trees, after this block's registrations and locks, so a lock
      // earlier in the block can fund a release.
      err = map_rel(specie_core::apply_releases(m_registry, m_nullifier, rs, height));
      if (err == ApplyError::Ok && !rs.empty()) {
        for (const auto& r : rs) {
          const auto key = specie_core::NullifierTree::nf_key(r.chain_id, r.nf);
          m_nullifier_keys.insert(ToWord(key));
        }
        InvalidateAll();
      }
    }
  }

  if (err != ApplyError::Ok)
    RevertTo(mark);
  return err;
}

BridgeState BridgeState::ProjectionScratch() const {
  BridgeState scratch;
  scratch.m_registry = m_registry;
  scratch.m_nullifier = m_nullifier;
  scratch.m_nullifier_keys = m_nullifier_keys;
  scratch.m_reg_words = m_reg_words;
  scratch.m_reg_root_cache = m_reg_root_cache;
  scratch.m_null_root_cache = m_null_root_cache;
  return scratch;
}

std::optional<BridgeState::Word> BridgeState::ProjectOnto(const specie::tx::BlockBody& bb,
                                                          const FeeBurnedFn& fee_burned_for,
                                                          const Word& bridge_op_digest,
                                                          uint64_t height) {
  const Mark mark = Checkpoint();
  std::optional<Word> out;
  if (ApplyBlock(bb, fee_burned_for, height) == ApplyError::Ok)
    out = BridgeRoot(bridge_op_digest);
  RevertTo(mark);
  return out;
}

std::optional<BridgeState::Word> BridgeState::ProjectedRootFor(const specie::tx::BlockBody& bb,
                                                               const FeeBurnedFn& fee_burned_for,
                                                               const Word& bridge_op_digest,
                                                               uint64_t height) const {
  BridgeState scratch = ProjectionScratch();
  return scratch.ProjectOnto(bb, fee_burned_for, bridge_op_digest, height);
}

}
