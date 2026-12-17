// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Mempool implementation: the accept pipeline, eviction, and template selection.
// Accept runs cheap checks before expensive ones: structure, conservation/floor/fee bounds,
// membership in the confirmed coin state, then signatures last. Admission mirrors the block gate,
// plus a minimum expiry headroom (MIN_ADMISSION_EXPIRY_BLOCKS) so short-lived txs cannot churn the
// pool every block, and a minimum-fee floor so dust spends are not pooled unminable. Equal input
// commitments are admitted when the confirmed state holds at least that many live instances
// (def:placement P2). Conflicts are first-seen-wins; the pool is byte-capped and evicts lowest
// sec_fee per tx_load.

#include <mempool/mempool.hpp>

#include <consensus/consensus_constants.h>
#include <consensus/bridge_register_gate.hpp>
#include <consensus/signing_domain.hpp>
#include <ledger/ledger_abi.h>

#include <util/time.h>

#include <algorithm>
#include <crypto/sha256.h>
#include <cstring>
#include <chrono>
#include <map>
#include <set>

namespace specie::mempool {

using tx::Word;

namespace {

std::string VerifiedKey(const specie::tx::Word& txid, const specie::tx::SpecieTransaction& t) {
  CSHA256 h;
  h.Write(txid.data(), txid.size());
  for (const auto& in : t.inputs)
    h.Write(in.sig.data(), in.sig.size());
  unsigned char out[CSHA256::OUTPUT_SIZE];
  h.Finalize(out);
  return std::string(reinterpret_cast<const char*>(out), sizeof out);
}

}

AcceptResult Mempool::Accept(const tx::SpecieTransaction& t, bool test_only) {
  AssertLockHeld(::cs_main);
  const int n_in = static_cast<int>(t.inputs.size());
  const int n_out = static_cast<int>(t.outputs.size());
  const int n_out_min = (t.version == specie::consensus::TX_VERSION_BRIDGE_LOCK ||
                         t.version == specie::consensus::TX_VERSION_BRIDGE_REGISTER)
                            ? 0
                            : 1;
  if (n_in < 1 || n_in > tx::MAX_INPUTS || n_out < n_out_min || n_out > tx::MAX_OUTPUTS)
    return AcceptResult::REJECT_STRUCTURE;

  if (!specie::tx::IsKnownTxVersion(static_cast<uint8_t>(t.version)))
    return AcceptResult::REJECT_STRUCTURE;

  // spec: def:txexpiry
  if (m_tip_height) {
    const int64_t tip = m_tip_height();
    if (t.expiry_height == 0 ||
        (tip >= 0 && t.expiry_height < static_cast<uint64_t>(tip) + MIN_ADMISSION_EXPIRY_BLOCKS))
      return AcceptResult::REJECT_EXPIRED;
  }

  {
    // spec: def:bridgelock
    if (t.version == specie::consensus::TX_VERSION_BRIDGE_LOCK &&
        t.a_lock < static_cast<uint64_t>(specie::consensus::MIN_LOCK_AMOUNT_UNITS))
      return AcceptResult::REJECT_FLOOR;
  }

  // spec: rule:bridgeregister
  if (t.version == specie::consensus::TX_VERSION_BRIDGE_REGISTER &&
      specie::consensus::CheckRegistrationEnvelope(t.reg_params) != specie::consensus::RegistrationError::Ok)
    return AcceptResult::REJECT_STRUCTURE;

  if ((t.version == specie::consensus::TX_VERSION_BRIDGE_LOCK ||
       t.version == specie::consensus::TX_VERSION_BRIDGE_REGISTER) &&
      t.outputs.size() != 1)
    return AcceptResult::REJECT_STRUCTURE;

  uint64_t sin = 0, sout = 0;
  for (const auto& in : t.inputs) {
    if (in.amount > tx::A_MAX)
      return AcceptResult::REJECT_CONSERVATION;
    sin += in.amount;
  }
  for (const auto& o : t.outputs) {
    if (o.amount > tx::A_MAX)
      return AcceptResult::REJECT_CONSERVATION;
    sout += o.amount;
  }
  if (sin < sout)
    return AcceptResult::REJECT_CONSERVATION;
  const uint64_t fee = t.fee_max;
  const uint64_t rank = sin;
  if (fee > static_cast<uint64_t>(tx::A_MAX))
    return AcceptResult::REJECT_CONSERVATION;
  if (fee < static_cast<uint64_t>(specie::consensus::F_FEE_UNITS))
    return AcceptResult::REJECT_FEE;
  const uint64_t cand_h = m_tip_height ? static_cast<uint64_t>(m_tip_height()) + 1 : 0;
  const uint64_t sec_fee = static_cast<uint64_t>(specie_sec_fee(cand_h, sin));
  const uint64_t tx_load = TxLoad(t);
  {
    const uint64_t min_realized =
        static_cast<uint64_t>(specie_realized_fee(static_cast<uint64_t>(specie::consensus::F_FEE_UNITS),
                                                  t.version,
                                                  static_cast<uint32_t>(t.inputs.size()),
                                                  static_cast<uint32_t>(t.outputs.size())));
    if (min_realized + sec_fee > fee)
      return AcceptResult::REJECT_FEE;
    // The fee actually paid at mine time is sin - sout - extra_out <= sin. If the inputs
    // cannot cover the minimum fee, block-time conservation can never hold (realized only
    // grows with the base fee), so reject the dust spends the ceiling check alone admits.
    if (sin < min_realized + sec_fee)
      return AcceptResult::REJECT_FEE;
  }
  if (t.outputs.size() >= 2)
    for (const auto& o : t.outputs)
      if (o.amount < static_cast<uint64_t>(specie::consensus::FLOOR_UNITS))
        return AcceptResult::REJECT_FLOOR;

  const bool is_bridge = (t.version == specie::consensus::TX_VERSION_BRIDGE_LOCK ||
                          t.version == specie::consensus::TX_VERSION_BRIDGE_REGISTER);
  if (t.outputs.size() >= 2 || (is_bridge && t.outputs.size() <= 1)) {
    const int64_t h_now = m_tip_height ? m_tip_height() : 0;
    const uint64_t sec_min = specie_sec_fee(h_now > 0 ? static_cast<uint64_t>(h_now) : 0, sin);
    const uint64_t realized_min = specie_realized_fee(static_cast<uint64_t>(specie::consensus::F_FEE_UNITS),
                                                      t.version,
                                                      static_cast<uint32_t>(t.inputs.size()),
                                                      static_cast<uint32_t>(t.outputs.size()));
    uint64_t fixed = 0;
    for (size_t i = 0; i + 1 < t.outputs.size(); ++i)
      fixed += t.outputs[i].amount;
    // spec: def:register
    const uint64_t extra_out = (t.version == specie::consensus::TX_VERSION_BRIDGE_LOCK) ? t.a_lock
                               : (t.version == specie::consensus::TX_VERSION_BRIDGE_REGISTER)
                                   ? static_cast<uint64_t>(specie::consensus::REGISTRATION_FEE_UNITS)
                                   : 0;
    const uint64_t leaves = realized_min + sec_min + extra_out + fixed;
    const bool floor_applies = (t.outputs.size() >= 2) || (t.version == specie::consensus::TX_VERSION_BRIDGE_LOCK);
    if (sin < leaves || (floor_applies && (sin - leaves) < static_cast<uint64_t>(specie::consensus::FLOOR_UNITS)))
      return AcceptResult::REJECT_CHANGE_FLOOR;
  }

  std::vector<Word> commits(n_in);
  for (int i = 0; i < n_in; ++i)
    if (!tx::Commitment(t.inputs[i].amount, t.inputs[i].owner, t.inputs[i].salt, commits[i]))
      return AcceptResult::REJECT_STRUCTURE;

  for (const auto& o : t.outputs) {
    Word oc{};
    if (!tx::Commitment(o.amount, o.owner, o.salt, oc))
      return AcceptResult::REJECT_STRUCTURE;
  }

  const std::chrono::seconds now_s = GetTime<std::chrono::seconds>();
  const std::chrono::seconds ttl_cutoff = now_s - m_expiry;

  const uint64_t next_h = NextBlockHeight();
  const uint32_t fork_id = ForkIdAt(next_h);
  uint32_t domain[4];
  specie_core::domain_limbs_for(m_network_id, fork_id, domain);

  Word txid{};
  if (!tx::TxidWithDomain(t, domain, txid))
    return AcceptResult::REJECT_STRUCTURE;
  if (!test_only) {
    auto it = m_entries.find(txid);
    if (it != m_entries.end() && it->second.entry_time < ttl_cutoff)
      Erase(txid);
  }
  if (m_entries.count(txid))
    return AcceptResult::REJECT_DUPLICATE;

  if (!test_only)
    for (const auto& c : commits) {
      auto s = m_spends.find(c);
      if (s == m_spends.end())
        continue;
      auto e = m_entries.find(s->second);
      if (e != m_entries.end() && e->second.entry_time < ttl_cutoff)
        Erase(s->second);
    }
  for (const auto& c : commits)
    if (m_spends.find(c) != m_spends.end())
      return AcceptResult::REJECT_CONFLICT;

  {
    std::map<Word, int> need;
    for (const auto& c : commits)
      ++need[c];
    for (const auto& [c, n] : need) {
      const int live = m_is_live(c.data());
      if (live < 0)
        return AcceptResult::COINSTATE_UNAVAILABLE;
      if (live < n)
        return AcceptResult::REJECT_MEMBERSHIP;
    }
  }

  const size_t new_bytes = tx::Serialize(t).size();
  if (!test_only) {
    if (now_s < m_last_ttl_prune || now_s - m_last_ttl_prune >= kTtlPruneInterval) {
      ExpireOlderThan(ttl_cutoff);
      m_last_ttl_prune = now_s;
    }
    if (WouldSelfEvict(sec_fee, tx_load, new_bytes))
      return AcceptResult::REJECT_FULL;
  }

  const std::string vkey = VerifiedKey(txid, t);
  if (!m_verified.count(vkey)) {
    if (!(m_verify ? m_verify(t) : tx::VerifyTxSignaturesWithDomain(t, domain)))
      return AcceptResult::REJECT_SIGNATURE;
    if (m_verified.insert(vkey).second) {
      m_verified_fifo.push_back(vkey);
      while (m_verified_fifo.size() > kVerifiedCacheMax) {
        m_verified.erase(m_verified_fifo.front());
        m_verified_fifo.pop_front();
      }
    }
  }

  if (test_only)
    return AcceptResult::ACCEPTED;

  MempoolEntry e;
  e.tx = t;
  e.txid = txid;
  e.fee = fee;
  e.rank = rank;
  e.sec_fee = sec_fee;
  e.tx_load = tx_load;
  e.bytes = new_bytes;
  e.input_commitments = commits;
  e.entry_time = GetTime<std::chrono::seconds>();
  e.admitted_fork_id = fork_id;
  Insert(std::move(e));

  EvictLowestFeeWhileOver();
  if (!m_entries.count(txid))
    return AcceptResult::REJECT_FULL;

  return AcceptResult::ACCEPTED;
}

void Mempool::Insert(MempoolEntry&& e) {
  m_bytes += e.bytes;
  e.seq = m_next_seq++;
  for (const auto& c : e.input_commitments)
    m_spends[c] = e.txid;
  {
    std::array<uint8_t, 32> p{};
    std::memcpy(p.data(), e.txid.data(), 32);
    m_by_prefix.emplace(p, e.txid);
  }
  m_entries.emplace(e.txid, std::move(e));
}

void Mempool::Erase(Word txid) {
  auto it = m_entries.find(txid);
  if (it == m_entries.end())
    return;
  m_bytes -= it->second.bytes;
  for (const auto& c : it->second.input_commitments) {
    auto s = m_spends.find(c);
    if (s != m_spends.end() && s->second == txid)
      m_spends.erase(s);
  }
  {
    std::array<uint8_t, 32> p{};
    std::memcpy(p.data(), txid.data(), 32);
    auto pit = m_by_prefix.find(p);
    if (pit != m_by_prefix.end() && pit->second == txid)
      m_by_prefix.erase(pit);
  }
  m_entries.erase(it);
}

bool Mempool::FindByPrefix32(const uint8_t* prefix32, Word& out) const {
  AssertLockHeld(::cs_main);
  std::array<uint8_t, 32> p{};
  std::memcpy(p.data(), prefix32, 32);
  auto it = m_by_prefix.find(p);
  if (it == m_by_prefix.end())
    return false;
  out = it->second;
  return true;
}

int Mempool::ExpireOlderThan(std::chrono::seconds cutoff) {
  std::vector<Word> stale;
  for (const auto& [id, e] : m_entries)
    if (e.entry_time < cutoff)
      stale.push_back(id);
  for (const auto& id : stale)
    Erase(id);
  return static_cast<int>(stale.size());
}

int Mempool::EvictExpired() {
  if (!m_tip_height)
    return 0;
  const int64_t tip = m_tip_height();
  if (tip < 0)
    return 0;
  std::vector<Word> expired;
  for (const auto& [id, e] : m_entries)
    if (e.tx.expiry_height == 0 || static_cast<int64_t>(e.tx.expiry_height) <= tip)
      expired.push_back(id);
  for (const auto& id : expired)
    Erase(id);
  return static_cast<int>(expired.size());
}

int Mempool::EvictNonLive() {
  AssertLockHeld(::cs_main);
  if (!m_is_live)
    return 0;
  std::vector<Word> stale;
  for (const auto& [id, e] : m_entries) {
    std::map<Word, int> need;
    for (const auto& c : e.input_commitments)
      ++need[c];
    bool drop = false;
    bool oracle_error = false;
    for (const auto& [c, n] : need) {
      const int live = m_is_live(c.data());
      if (live < 0) {
        oracle_error = true;
        break;
      }
      if (live < n) {
        drop = true;
        break;
      }
    }
    if (oracle_error)
      continue;
    if (drop)
      stale.push_back(id);
  }
  for (const auto& id : stale)
    Erase(id);
  return static_cast<int>(stale.size());
}

void Mempool::EvictLowestFeeWhileOver() {
  while (m_bytes > m_max_bytes && !m_entries.empty()) {
    const Word* lowest = nullptr;
    const MempoolEntry* le = nullptr;
    for (const auto& [id, e] : m_entries) {
      if (!le) {
        lowest = &id;
        le = &e;
        continue;
      }
      if (FeerateLess(e.sec_fee, e.tx_load, le->sec_fee, le->tx_load)) {
        lowest = &id;
        le = &e;
        continue;
      }
      if (FeerateLess(le->sec_fee, le->tx_load, e.sec_fee, e.tx_load))
        continue;
      if (e.seq > le->seq) {
        lowest = &id;
        le = &e;
      }
    }
    Erase(*lowest);
  }
}

bool Mempool::Get(const Word& txid, tx::SpecieTransaction& out) const {
  AssertLockHeld(::cs_main);
  auto it = m_entries.find(txid);
  if (it == m_entries.end())
    return false;
  out = it->second.tx;
  return true;
}

bool Mempool::EntryInfo(const Word& txid, uint64_t& fee, bool& replaceable) const {
  AssertLockHeld(::cs_main);
  auto it = m_entries.find(txid);
  if (it == m_entries.end())
    return false;
  fee = it->second.fee;
  replaceable = false;
  return true;
}

std::vector<Word> Mempool::Txids() const {
  AssertLockHeld(::cs_main);
  std::vector<Word> ids;
  ids.reserve(m_entries.size());
  for (const auto& [id, e] : m_entries)
    ids.push_back(id);
  return ids;
}

uint32_t Mempool::ForkIdAt(uint64_t height) const {
  return m_fork_id_fn ? m_fork_id_fn(height) : specie_core::fork_id_at(m_network_id, height);
}

int Mempool::RevalidateForForkChange() {
  AssertLockHeld(::cs_main);
  if (m_entries.empty())
    return 0;
  const uint32_t cur_fork = ForkIdAt(NextBlockHeight());
  bool any_stale = false;
  for (const auto& [_, e] : m_entries) {
    if (e.admitted_fork_id != cur_fork) {
      any_stale = true;
      break;
    }
  }
  if (!any_stale)
    return 0;

  uint32_t domain[4];
  specie_core::domain_limbs_for(m_network_id, cur_fork, domain);

  std::vector<MempoolEntry> existing;
  existing.reserve(m_entries.size());
  for (auto& [_, e] : m_entries)
    existing.push_back(std::move(e));
  std::sort(existing.begin(), existing.end(), [](const MempoolEntry& a, const MempoolEntry& b) {
    return a.seq < b.seq;
  });

  m_entries.clear();
  m_spends.clear();
  m_by_prefix.clear();
  m_verified.clear();
  m_verified_fifo.clear();
  m_bytes = 0;

  int evicted = 0;
  for (auto& e : existing) {
    Word new_id{};
    if (!tx::TxidWithDomain(e.tx, domain, new_id)) {
      ++evicted;
      continue;
    }
    const bool sig_ok = m_verify ? m_verify(e.tx) : tx::VerifyTxSignaturesWithDomain(e.tx, domain);
    if (!sig_ok) {
      ++evicted;
      continue;
    }
    e.txid = new_id;
    e.admitted_fork_id = cur_fork;
    Insert(std::move(e));
  }
  return evicted;
}

void Mempool::RemoveForBlock(const std::vector<tx::SpecieTransaction>& block_txs) {
  AssertLockHeld(::cs_main);
  std::set<Word> spent;
  std::set<Word> block_txids;
  const uint64_t next_h = NextBlockHeight();
  uint32_t domain[4];
  specie_core::domain_limbs_for(m_network_id, ForkIdAt(next_h), domain);
  for (const auto& bt : block_txs) {
    Word id{};
    if (tx::TxidWithDomain(bt, domain, id))
      block_txids.insert(id);
    for (const auto& in : bt.inputs) {
      Word c{};
      if (tx::Commitment(in.amount, in.owner, in.salt, c))
        spent.insert(c);
    }
  }
  std::vector<Word> to_remove;
  for (const auto& [id, e] : m_entries) {
    if (block_txids.count(id)) {
      to_remove.push_back(id);
      continue;
    }
    for (const auto& c : e.input_commitments)
      if (spent.count(c)) {
        to_remove.push_back(id);
        break;
      }
  }
  for (const auto& id : to_remove)
    Erase(id);
  EvictExpired();
  RevalidateForForkChange();
}

std::vector<const MempoolEntry*> Mempool::RankedSelection(size_t max_bytes) const {
  AssertLockHeld(::cs_main);
  const uint32_t cur_fork = ForkIdAt(NextBlockHeight());
  std::vector<const MempoolEntry*> ranked;
  ranked.reserve(m_entries.size());
  for (const auto& [id, e] : m_entries) {
    if (e.admitted_fork_id != cur_fork)
      continue;
    ranked.push_back(&e);
  }
  std::sort(ranked.begin(), ranked.end(), [](const MempoolEntry* a, const MempoolEntry* b) {
    if (FeerateLess(a->sec_fee, a->tx_load, b->sec_fee, b->tx_load))
      return false;
    if (FeerateLess(b->sec_fee, b->tx_load, a->sec_fee, a->tx_load))
      return true;
    if (a->seq != b->seq)
      return a->seq < b->seq;
    return a->txid < b->txid;
  });
  std::vector<const MempoolEntry*> selected;
  selected.reserve(ranked.size());
  size_t used = 0;
  for (const MempoolEntry* e : ranked) {
    if (used + e->bytes > max_bytes)
      continue;
    used += e->bytes;
    selected.push_back(e);
  }
  return selected;
}

std::vector<MempoolEntry> Mempool::CollectForTemplate(size_t max_bytes) const {
  AssertLockHeld(::cs_main);
  std::vector<MempoolEntry> picked;
  for (const MempoolEntry* e : RankedSelection(max_bytes))
    picked.push_back(*e);
  return picked;
}

std::vector<MempoolMeta> Mempool::CollectMetaRanked(size_t max_bytes) const {
  AssertLockHeld(::cs_main);
  std::vector<MempoolMeta> out;
  const auto selected = RankedSelection(max_bytes);
  out.reserve(selected.size());
  for (const MempoolEntry* e : selected)
    out.push_back(MempoolMeta{e->txid, e->fee, e->bytes});
  return out;
}

}
