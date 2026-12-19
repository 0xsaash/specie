// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// ReleaseAdmission: ordered admission of unplaced bridge-in ReleaseBatch objects.
// Screens decode, registration, amounts, nullifiers, reserve and pool headroom first,
// then verifies the batch proof on one dedicated FRI worker (32 P2P slots, 4 RPC),
// then commits atomically under the tip lock. DryRunVerify runs the same checks
// read-only for the verifyreleasebatch RPC. See BRIDGE-IN-RELAYER.md.

#ifndef SPECIE_MEMPOOL_RELEASE_ADMISSION_HPP
#define SPECIE_MEMPOOL_RELEASE_ADMISSION_HPP

#include <chainstate/bridge_state.hpp>
#include <consensus/fold/release_verifier.hpp>
#include <mempool/release_mempool.hpp>
#include <tx/release_batch.hpp>
#include <uint256.h>

#include <chrono>
#include <condition_variable>
#include <cstddef>
#include <cstdint>
#include <deque>
#include <functional>
#include <list>
#include <map>
#include <memory>
#include <mutex>
#include <optional>
#include <span>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

namespace specie::mempool {

inline constexpr std::size_t MAX_P2P_VERIFY_QUEUE = 32;
inline constexpr std::size_t MAX_RPC_VERIFY_QUEUE = 4;
inline constexpr std::size_t MAX_REJECT_CACHE_SIZE = 1024;
inline constexpr int RPC_INFLIGHT_WAIT_MS = 5000;
inline constexpr int RPC_FRESH_VERIFY_WAIT_MS = 30000;

struct ReleaseAdmissionResult {
  bool accepted{false};
  bool already_in_pool{false};
  bool permanent_reject{false};
  bool tip_reject{false};
  bool local_fault{false};
  int peer_penalty{0};
  int32_t abi_rc{0};
  std::string stage;
  std::string verdict;
  tx::BatchId batch_id{};
  tx::Word chain_id{};
  uint32_t b_cnt{0};
  uint64_t total_gross{0};
  uint64_t total_fee{0};
  uint256 tip_hash{};
  uint64_t height{0};

  struct ItemDetail {
    uint64_t gross{0};
    uint64_t fee{0};
    uint64_t net{0};
    tx::Word dest{};
    tx::Word nf{};
  };
  std::vector<ItemDetail> items;
};

// LRU cache of admission results keyed by batch id, used for reject lookups.
class BoundedRejectCache {
public:
  explicit BoundedRejectCache(std::size_t cap = MAX_REJECT_CACHE_SIZE) : m_cap(cap) {}

  bool Lookup(const tx::BatchId& id, ReleaseAdmissionResult* out = nullptr);
  void Insert(const tx::BatchId& id, const ReleaseAdmissionResult& res);
  bool Contains(const tx::BatchId& id) const { return m_map.count(id) != 0; }
  std::size_t Size() const { return m_map.size(); }
  void Clear() {
    m_order.clear();
    m_map.clear();
  }

private:
  struct Entry {
    tx::BatchId id;
    ReleaseAdmissionResult res;
  };
  std::size_t m_cap;
  std::list<Entry> m_order;
  std::map<tx::BatchId, std::list<Entry>::iterator> m_map;
};

// Callbacks to the tip lock, verifier, clock, relay and peer-penalty paths.
struct ReleaseAdmissionEnv {
  // Work to run while holding the exclusive tip and pool lock.
  using TipLockCallback = std::function<
      void(const uint256& tip_hash, uint64_t tip_height, const chainstate::BridgeState& bridge, ReleaseMempool& pool)>;
  std::function<bool(const TipLockCallback&)> with_tip_lock;

  // Returns the active ReleaseVerifier, or null if none is installed.
  std::function<consensus::fold::ReleaseVerifier*()> get_verifier;

  // Unix time in seconds; injectable so tests can drive admission.
  std::function<int64_t()> now_unix;

  // Fired outside locks on a new admit; source peer is -1 for local submit.
  std::function<void(const tx::BatchId& id, int64_t source_peer_id)> on_admitted;

  // Fired outside locks when a P2P batch earns a misbehavior penalty.
  std::function<void(int64_t peer_id, int penalty, const std::string& reason)> on_peer_penalty;

  // Fired when a P2P job leaves the verify queue, releasing its reserved slot.
  std::function<void(const tx::BatchId& id, bool admitted)> on_p2p_finished;

  // Signing-domain network id (1 mainnet, 2 testnet, 3 regtest). Default is regtest.
  uint32_t network_id{3u};
};

class ReleaseAdmission {
public:
  ReleaseAdmission(ReleaseAdmissionEnv env, uint64_t min_release_batch_fee = 0);
  ~ReleaseAdmission();

  ReleaseAdmission(const ReleaseAdmission&) = delete;
  ReleaseAdmission& operator=(const ReleaseAdmission&) = delete;

  void Start();
  void Stop();

  void SetMinReleaseBatchFee(uint64_t fee);
  uint64_t MinReleaseBatchFee() const;

  // Clears the tip-dependent reject cache on connect and disconnect.
  void OnTipChanged();

  // INV filter: true if the batch is pending verify or in a reject cache.
  bool IsKnownRejectedOrPending(const tx::BatchId& id) const;
  bool IsPendingVerify(const tx::BatchId& id) const;
  bool IsPermanentRejected(const tx::BatchId& id) const;
  bool IsTipRejected(const tx::BatchId& id) const;
  std::size_t P2pQueueSize() const;
  std::size_t RpcQueueSize() const;

  // Screens a P2P batch and enqueues it; false if dropped, rejected, or the queue is full.
  bool SubmitFromP2p(std::span<const uint8_t> raw_bytes,
                     int64_t peer_id,
                     ReleaseAdmissionResult* phase_a_out = nullptr);

  // RPC submit: returns if already pooled, else screens, enqueues, and waits for verify.
  ReleaseAdmissionResult SubmitFromRpc(
      std::span<const uint8_t> raw_bytes,
      std::chrono::milliseconds wait_timeout = std::chrono::milliseconds(RPC_FRESH_VERIFY_WAIT_MS));

  // Non-blocking re-admit of a disconnected batch onto the RPC queue, else P2P.
  bool SubmitFromReorg(const tx::ReleaseBatch& batch);

  // Read-only screening plus proof verify against the tip; does not mutate pool or caches.
  ReleaseAdmissionResult DryRunVerify(std::span<const uint8_t> raw_bytes) const;

private:
  struct PendingJob {
    tx::BatchId batch_id{};
    std::vector<uint8_t> raw_bytes;
    tx::ReleaseBatch batch;
    tx::Word chain_id{};
    uint64_t total_gross{0};
    uint64_t total_fee{0};
    uint256 snap_tip_hash{};
    uint64_t snap_tip_height{0};
    chainstate::BridgeState::RegWords reg_words{};
    tx::Word live_anchor{};
    int64_t source_peer_id{-1};
    bool is_p2p{false};
  };

  struct RpcWaiter {
    std::mutex mu;
    std::condition_variable cv;
    bool done{false};
    ReleaseAdmissionResult result;
  };

  ReleaseAdmissionResult RunPhaseA(std::span<const uint8_t> raw_bytes, bool dry_run, PendingJob& out_job) const;

  static int32_t RunPhaseB(consensus::fold::ReleaseVerifier& verifier,
                           uint32_t network_id,
                           uint64_t next_height,
                           const tx::ReleaseBatch& batch,
                           const chainstate::BridgeState::RegWords& reg_words,
                           const tx::Word& live_anchor);

  void WorkerLoop();
  void ProcessJob(PendingJob job);
  void CompleteWaitersLocked(const tx::BatchId& id, const ReleaseAdmissionResult& res);

  ReleaseAdmissionEnv m_env;

  mutable std::mutex m_mu;
  std::condition_variable m_cv;
  bool m_running{false};
  bool m_stop{false};
  uint64_t m_min_fee{0};

  std::deque<PendingJob> m_rpc_queue;
  std::deque<PendingJob> m_p2p_queue;
  std::map<tx::BatchId, std::vector<std::shared_ptr<RpcWaiter>>> m_pending;

  BoundedRejectCache m_perm_reject{MAX_REJECT_CACHE_SIZE};
  BoundedRejectCache m_tip_reject{MAX_REJECT_CACHE_SIZE};

  std::thread m_worker;
};

}

#endif
