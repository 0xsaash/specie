// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Mempool: a small pool of independent transactions, not Bitcoin's CTxMemPool (no ancestor,
// descendant, CPFP or package machinery). Chained spends are a consensus rejection, and admission
// consults only the confirmed state R, so pooled entries never depend on each other.
// Acceptance runs cheap checks first: shape, then conservation/floor/fee, then membership of each
// input in R, then the XMSS-root signatures last. A tx conflicting with a pooled one is rejected
// (first seen wins). The pool is byte-capped and evicts the lowest sec_fee/tx_load first.
// There is no replace-by-fee, by protocol (spec rule wr:rbf): re-signing the same inputs with a
// one-time key would let the key be recovered and the funds stolen. A replacement would need an
// identical input set and fee, so a switch for it could only disable the conflict fast path that
// bounds signature-verify CPU cost.

#ifndef SPECIE_MEMPOOL_MEMPOOL_HPP
#define SPECIE_MEMPOOL_MEMPOOL_HPP

#include <deque>
#include <string>
#include <unordered_set>
#include <tx/transaction.hpp>

#include <sync.h>
#include <kernel/cs_main.h>

#include <chrono>
#include <cstddef>
#include <array>
#include <cstdint>
#include <functional>
#include <map>
#include <vector>

namespace specie::mempool {

enum class AcceptResult {
  ACCEPTED,
  REJECT_STRUCTURE,
  REJECT_CONSERVATION,
  REJECT_FEE,
  REJECT_FLOOR,
  REJECT_CHANGE_FLOOR,
  REJECT_MEMBERSHIP,
  REJECT_SIGNATURE,
  REJECT_CONFLICT,
  REJECT_DUPLICATE,
  REJECT_FULL,
  REJECT_EXPIRED,  // spec: def:txexpiry
  COINSTATE_UNAVAILABLE,
};

// Maps a reject to 0 accepted, 1 invalid (punish) or 2 policy/view-dependent (no penalty).
inline int RejectPeerPenaltyCategory(AcceptResult r) {
  switch (r) {
  case AcceptResult::ACCEPTED:
    return 0;
  case AcceptResult::REJECT_STRUCTURE:
  case AcceptResult::REJECT_CONSERVATION:
  case AcceptResult::REJECT_FLOOR:
  case AcceptResult::REJECT_SIGNATURE:
    return 1;
  case AcceptResult::REJECT_FEE:
  case AcceptResult::REJECT_MEMBERSHIP:
  case AcceptResult::REJECT_CONFLICT:
  case AcceptResult::REJECT_DUPLICATE:
  case AcceptResult::REJECT_FULL:
  case AcceptResult::COINSTATE_UNAVAILABLE:
  case AcceptResult::REJECT_CHANGE_FLOOR:
  case AcceptResult::REJECT_EXPIRED:
    return 2;
  }
  return 2;
}

// True if a peer-mutable byte outside the txid could cause the reject.
inline bool RejectIsByteSpecific(AcceptResult r) {
  return r == AcceptResult::REJECT_SIGNATURE || r == AcceptResult::REJECT_CONSERVATION ||
         r == AcceptResult::REJECT_FLOOR;
}

// Download category: the penalty category, with byte-specific invalid rejects mapped to 3.
inline int RejectNetCategory(AcceptResult r) {
  const int cat = RejectPeerPenaltyCategory(r);
  return (cat == 1 && RejectIsByteSpecific(r)) ? 3 : cat;
}

// A pooled transaction with its txid, declared fee, security fee, load, order and size.
struct MempoolEntry {
  tx::SpecieTransaction tx;
  tx::Word txid{};
  uint64_t fee{0};
  uint64_t rank{0};
  uint64_t sec_fee{0};
  uint64_t tx_load{1};
  uint64_t seq{0};
  size_t bytes{0};
  std::vector<tx::Word> input_commitments;
  std::chrono::seconds entry_time{0};
  uint32_t admitted_fork_id{0};
};
// The txid, fee and size fields that getrawmempool verbose reports, without the full tx.
struct MempoolMeta {
  tx::Word txid{};
  uint64_t fee{0};
  size_t bytes{0};
};

// The transaction pool; it does not self-lock, so callers hold cs_main.
class Mempool {
public:
  // Confirmed-state membership oracle: N live instances, 0 absent, negative on error.
  using LivenessFn = std::function<int(const uint8_t* commitment48)>;
  // Returns the current tip height, so admission can reject txs that cannot be mined.
  using HeightFn = std::function<int64_t()>;
  // Signature-verification oracle; null selects the real XMSS-root verifier.
  using VerifierFn = std::function<bool(const tx::SpecieTransaction&)>;
  // Fork-id schedule lookup for a block height; null uses specie_core::fork_id_at(m_network_id, h).
  using ForkIdFn = std::function<uint32_t(uint64_t height)>;

  // Default time-to-live of a pooled tx, in hours.
  static constexpr unsigned int DEFAULT_MEMPOOL_EXPIRY_HOURS{336};
  static constexpr std::chrono::seconds DEFAULT_EXPIRY{std::chrono::hours{DEFAULT_MEMPOOL_EXPIRY_HOURS}};

  // Minimum block headroom required on admission (expiry_height >= tip + k) to block 1-block churn;
  // already-admitted txs remain minable in the pool until tip reaches expiry_height.
  static constexpr uint64_t MIN_ADMISSION_EXPIRY_BLOCKS{6};

  // Default pool byte cap in decimal megabytes (1e6 bytes).
  static constexpr unsigned int DEFAULT_MAX_MEMPOOL_SIZE_MB{300};
  static constexpr int64_t DEFAULT_MAX_SIZE_BYTES{int64_t{DEFAULT_MAX_MEMPOOL_SIZE_MB} * 1'000'000};

  Mempool(size_t max_bytes,
          LivenessFn is_live,
          std::chrono::seconds expiry = DEFAULT_EXPIRY,
          HeightFn tip_height = nullptr,
          VerifierFn verify = nullptr,
          uint32_t network_id = 3u,
          ForkIdFn fork_id_fn = nullptr)
      : m_max_bytes(max_bytes), m_is_live(std::move(is_live)), m_expiry(expiry), m_tip_height(std::move(tip_height)),
        m_verify(std::move(verify)), m_network_id(network_id), m_fork_id_fn(std::move(fork_id_fn)) {}

  // The signing-domain network this pool verifies signatures under.
  uint32_t NetworkId() const { return m_network_id; }

  // Runs the full accept pipeline; test_only runs every check but changes nothing.
  AcceptResult Accept(const tx::SpecieTransaction& tx, bool test_only = false) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  bool Exists(const tx::Word& txid) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
    AssertLockHeld(::cs_main);
    return m_entries.count(txid) != 0;
  }
  bool Get(const tx::Word& txid, tx::SpecieTransaction& out) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  // Returns the entry's fee; replaceable is always false since there is no RBF.
  bool EntryInfo(const tx::Word& txid, uint64_t& fee, bool& replaceable) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  std::vector<tx::Word> Txids() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  // Resolves a 32-byte wire handle to the full txid in O(log n); a miss is authoritative.
  [[nodiscard]] bool FindByPrefix32(const uint8_t* prefix32, tx::Word& out) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  size_t Size() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
    AssertLockHeld(::cs_main);
    return m_entries.size();
  }
  size_t Bytes() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
    AssertLockHeld(::cs_main);
    return m_bytes;
  }
  // Monotonic count of txs ever admitted, never decremented on eviction.
  uint64_t TransactionsAdmitted() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
    AssertLockHeld(::cs_main);
    return m_next_seq;
  }
  // Sum of all pooled txs' fees.
  uint64_t TotalFee() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
    AssertLockHeld(::cs_main);
    uint64_t s = 0;
    for (const auto& [_, e] : m_entries)
      s += e.fee;
    return s;
  }

  // Drops a connected block's txs and any pooled tx conflicting with them.
  void RemoveForBlock(const std::vector<tx::SpecieTransaction>& block_txs) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  // Drops pooled txs that cannot be mined at the tip; returns the count.
  int EvictExpired() EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  // Drops pooled txs whose live instance count is below their input multiplicity; keeps them
  // on oracle error.
  int EvictNonLive() EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  // Re-checks pooled entries when the next-block fork_id changes (activation or reorg across one):
  // re-verifies signatures under the active domain, evicts wrong-domain entries, and re-keys any
  // surviving entries under their new txid. Returns the number of evicted entries.
  int RevalidateForForkChange() EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  // The configured byte cap this pool enforces.
  size_t MaxBytes() const { return m_max_bytes; }

  // Selects txs by sec_fee per tx_load within max_bytes, oldest first on ties.
  std::vector<MempoolEntry> CollectForTemplate(size_t max_bytes) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  // Same ranking and budget as CollectForTemplate, copying only the metadata.
  std::vector<MempoolMeta> CollectMetaRanked(size_t max_bytes) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  static constexpr uint64_t SEG_PER_SIG_EQUIV{8};
  // Signature-equivalent load: max(n_inputs, ceil((n_in + n_out + is_bridge) / 8)), at least 1.
  static uint64_t TxLoad(const tx::SpecieTransaction& t) noexcept {
    const uint64_t n_in = static_cast<uint64_t>(t.inputs.size());
    const uint64_t n_out = static_cast<uint64_t>(t.outputs.size());
    const uint64_t is_bridge = (t.version == specie::consensus::TX_VERSION_BRIDGE_LOCK ||
                                t.version == specie::consensus::TX_VERSION_BRIDGE_REGISTER)
                                   ? 1ULL
                                   : 0ULL;
    const uint64_t segs = n_in + n_out + is_bridge;
    const uint64_t seg_load = (segs + SEG_PER_SIG_EQUIV - 1ULL) / SEG_PER_SIG_EQUIV;
    const uint64_t load = (n_in > seg_load) ? n_in : seg_load;
    return load > 0 ? load : 1ULL;
  }

  // True if val_a/den_a is a strictly lower fee rate than val_b/den_b.
  static bool FeerateLess(uint64_t val_a, size_t den_a, uint64_t val_b, size_t den_b) {
    return static_cast<unsigned __int128>(val_a) * static_cast<unsigned __int128>(den_b) <
           static_cast<unsigned __int128>(val_b) * static_cast<unsigned __int128>(den_a);
  }

  // True if admitting this tx would evict it again under the pool's byte cap.
  bool WouldSelfEvict(uint64_t sec_fee, uint64_t tx_load, size_t new_bytes) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
    if (m_bytes + new_bytes <= m_max_bytes)
      return false;
    const size_t overage = m_bytes + new_bytes - m_max_bytes;
    size_t lower_bytes = 0;
    for (const auto& [id, e] : m_entries)
      if (FeerateLess(e.sec_fee, e.tx_load, sec_fee, tx_load))
        lower_bytes += e.bytes;
    return lower_bytes < overage;
  }

private:
  std::vector<const MempoolEntry*> RankedSelection(size_t max_bytes) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  static constexpr std::chrono::seconds kTtlPruneInterval{1};
  std::chrono::seconds m_last_ttl_prune GUARDED_BY(::cs_main){0};

  static constexpr size_t kVerifiedCacheMax{200000};
  // Keyed by a hash of the txid and every input signature. The txid excludes signatures, so a
  // txid-only key would admit resubmitted bytes with bad signatures unverified.
  std::unordered_set<std::string> m_verified GUARDED_BY(::cs_main);
  std::deque<std::string> m_verified_fifo GUARDED_BY(::cs_main);

  const size_t m_max_bytes;
  const LivenessFn m_is_live;
  const std::chrono::seconds m_expiry;
  const HeightFn m_tip_height;
  const VerifierFn m_verify;
  const uint32_t m_network_id;
  const ForkIdFn m_fork_id_fn;
  size_t m_bytes GUARDED_BY(::cs_main){0};
  uint64_t m_next_seq GUARDED_BY(::cs_main){0};
  std::map<tx::Word, MempoolEntry> m_entries GUARDED_BY(::cs_main);
  std::map<tx::Word, tx::Word> m_spends GUARDED_BY(::cs_main);
  std::map<std::array<uint8_t, 32>, tx::Word> m_by_prefix GUARDED_BY(::cs_main);

  uint64_t NextBlockHeight() const { return static_cast<uint64_t>(m_tip_height ? m_tip_height() + 1 : 0); }
  uint32_t ForkIdAt(uint64_t height) const;
  void Insert(MempoolEntry&& e) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  void Erase(tx::Word txid) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  void EvictLowestFeeWhileOver() EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  int ExpireOlderThan(std::chrono::seconds cutoff) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
};

}

#endif
