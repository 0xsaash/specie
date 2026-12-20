// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// NodeContext, the node assembly.
//
// It owns the storage substrate, the coin state, the bridge state (registry and nullifier engines),
// the commit path, the chainstate manager, the ordinary mempool and the release-batch pool.
// It also holds the injectable seams: the aggregate producer and verifier (rule:aggproof), the
// frontier follower (-servemembership) and the P2P relay hooks that a peer stack binds.
//
// Startup rebuilds the main chain from the substrate on restart or initializes genesis on a fresh
// datadir; durable state across restarts follows the committed-tip pointer.
//

#ifndef SPECIE_NODE_NODE_CONTEXT_HPP
#define SPECIE_NODE_NODE_CONTEXT_HPP

#include <mempool/mempool.hpp>
#include <chainstate/block.hpp>
#include <ledger/i_coin_state.hpp>
#include <consensus/fold/prover_client.hpp>
#include <consensus/fold/witness_bundle.hpp>
#include <consensus/consensus_constants.h>
#include <anchor/anchor.h>

#include <array>
#include <chrono>
#include <deque>
#include <filesystem>
#include <map>
#include <memory>
#include <mutex>
#include <set>
#include <thread>
#include <condition_variable>
#include <atomic>
#include <limits>
#include <optional>
#include <functional>
#include <string>
#include <utility>
#include <vector>

#include <chainstate/kernel_notifications.hpp>
#include <chainstate/block_submit_outcome.h>
#include <chainstate/state_commit_sink.hpp>
#include <chainstate/payload_outcome.h>
#include <chainstate/aggregate_relay.h>
#include <chainstate/release_batch_relay.h>
#include <mempool/release_mempool.hpp>
#include <mempool/release_admission.hpp>
#include <node/fee_assembly.hpp>
#include <node/frontier_follower.hpp>

#include <span>

namespace specie {
namespace chainstate {
class ChainParams;
}
}
namespace specie::storage {
class BlockDB;
}
namespace specie::chainstate {
class BodyStore;
class ChainstateManager;
class CoinStateCommitSink;
class BridgeState;
}
namespace specie::chainstate {
class BlockCommit;
class AggregateStore;
}
namespace specie::ledger {
class ICoinState;
class CoinState;
}
namespace specie::node {
class FrontierFollower;
}
namespace specie::node {
class HistoryService;
class HistoryWorker;
enum class DriveResult;
}
namespace specie::node {
class NodeProducerEnv;
}
namespace specie::consensus::fold {
struct IStatelessFold;
}
namespace specie::consensus::fold {
struct AggregateVerifier;
}  // spec: rule:aggproof
namespace specie::consensus::fold {
struct ReleaseVerifier;
}
namespace specie::consensus::fold {
struct HistoryReceiptVerifier;
}
namespace specie::spv {
struct BtcHeader;
struct SpvChainParams;
class SpvHeaderChain;
}

namespace specie::node {

// True when enforcement blocks a known chain that extends past the connectable height.
inline bool AggproofHalted(bool enforce, bool in_ibd, int64_t best_header_height, int64_t connectable_height) {
  return enforce && !in_ibd && best_header_height > connectable_height;
}

// `now` must come from a monotonic clock; progress means the blocking branch's coverage advanced,
// and a branch switch does not reset the timer.
// Updates the latches and returns seconds blocked while halted, resetting on progress.
inline int64_t AggproofBlockedSeconds(bool halted,
                                      uint64_t episode,
                                      int64_t now,
                                      uint64_t& prev_episode,
                                      int64_t& blocked_since) {
  const bool progressed = episode != prev_episode;
  prev_episode = episode;
  if (!halted) {
    blocked_since = 0;
    return 0;
  }
  if (blocked_since == 0 || progressed || now < blocked_since)
    blocked_since = now;
  return now - blocked_since;
}

// True iff a scratch bridge replay at the parent reproduces its committed bridgeRoot.
bool BridgeReplayMatchesParentCommit(const specie::chainstate::BridgeState& scratch,
                                     const specie::tx::BlockBody* parent_body,
                                     uint64_t parent_height,
                                     const specie::tx::Word& parent_committed_bridge_root);

// Per-node services: chain, mempool, P2P, and aggregate/release-batch relay.
class NodeContext : public specie::chainstate::IAggregateRelay, public specie::chainstate::IReleaseBatchRelay {
public:
  NodeContext(const specie::chainstate::ChainParams& params, std::filesystem::path datadir);
  ~NodeContext();

  // spec: rule:aggproof
  struct AggVerdict {
    bool exempt{false};
    bool present{false};
    std::int32_t rc{0};
    std::int64_t height{0}, a_height{0};
  };
  enum class AggCoverage {
    Exempt,
    Covered,
    Pending,
    Invalid,
    TransientUnavailable,
    ConfigUnavailable,
  };
  // Maps an aggregate verdict to its single coverage class.
  static AggCoverage ClassifyAggCoverage(const AggVerdict& v);
  // True when the verdict is Exempt or Covered, the accept predicate every gate shares.
  static bool AggCovered(const AggVerdict& v) {
    const AggCoverage c = ClassifyAggCoverage(v);
    return c == AggCoverage::Exempt || c == AggCoverage::Covered;
  }

  // Builds a node owning its ChainParams for net: regtest, testnet or mainnet.
  static std::unique_ptr<NodeContext> Create(const std::string& net, std::filesystem::path datadir);
  NodeContext(const NodeContext&) = delete;
  NodeContext& operator=(const NodeContext&) = delete;

  // Opens state, then rebuilds the chain or initializes genesis; false on a fatal error.
  bool Startup();

  void SetShutdownRequest(std::function<void()> fn) { m_kernel_notifications.SetShutdownRequest(std::move(fn)); }
  bool HadFatalError() const;
  void SetFatalForTest(bool f) { m_kernel_notifications.TestSetFatal(f); }

  void SetBodyReadFailForTest(bool fail);

  void RequestShutdown() const { m_kernel_notifications.RequestShutdown(); }

  void SetTxRelay(std::function<void(const specie::tx::Word&)> fn) {
    std::lock_guard<std::mutex> lk(m_tx_relay_mtx);
    m_tx_relay = std::move(fn);
  }
  void RelayTx(const specie::tx::Word& txid) const {
    std::function<void(const specie::tx::Word&)> fn;
    {
      std::lock_guard<std::mutex> lk(m_tx_relay_mtx);
      fn = m_tx_relay;
    }
    if (fn)
      fn(txid);
  }

  void SetAggRelay(std::function<void(const uint256&)> fn) {
    std::lock_guard<std::mutex> lk(m_agg_relay_mtx);
    m_agg_relay = std::move(fn);
  }
  void RelayAgg(const uint256& ancestor) const {
    std::function<void(const uint256&)> fn;
    {
      std::lock_guard<std::mutex> lk(m_agg_relay_mtx);
      fn = m_agg_relay;
    }
    if (fn)
      fn(ancestor);
  }

  void SetReleaseBatchRelay(std::function<void(const uint256&, int64_t)> fn) {
    std::lock_guard<std::mutex> lk(m_relbatch_hooks_mtx);
    m_relbatch_relay = std::move(fn);
  }
  void SetReleaseBatchP2pFinished(std::function<void(const uint256&)> fn) {
    std::lock_guard<std::mutex> lk(m_relbatch_hooks_mtx);
    m_relbatch_p2p_finished = std::move(fn);
  }
  void SetReleaseBatchPeerPenalty(std::function<void(int64_t, int, const std::string&)> fn) {
    std::lock_guard<std::mutex> lk(m_relbatch_hooks_mtx);
    m_relbatch_peer_penalty = std::move(fn);
  }

  bool ReleaseRelayEnabled() const override;
  bool ShouldSkipReleaseBatch(const uint256& batch_id) const override;
  bool ReadReleaseBatch(const uint256& batch_id, std::vector<uint8_t>& out) const override;
  bool SubmitRelayedReleaseBatch(int64_t peer_id, std::span<const uint8_t> raw_bytes) override;

  void SetMinReleaseBatchFee(uint64_t min_fee);
  uint64_t MinReleaseBatchFee() const { return m_min_release_batch_fee.load(); }

  struct BridgeEligibility {
    std::string chain;
    std::string tip_hash;
    int64_t tip_height{0};
    int64_t finality_floor{0};
    uint64_t next_height{0};
    bool release_height_eligible{false};
    bool registered{false};
    std::string vk_commit;
    std::string burn_contract;
    std::string anchor;
    uint64_t balance{0};
    uint64_t release_fee_bps{0};
    std::vector<bool> nullifiers_spent;
  };
  BridgeEligibility GetBridgeEligibility(const specie::tx::Word& chain_id,
                                         const std::vector<specie::tx::Word>& nfs) const;

  struct BridgeRegistrationDetails {
    std::string tip_hash;
    int64_t tip_height{0};
    bool registered{false};
    std::string vk_commit;
    std::string burn_contract;
    std::string anchor;
    uint64_t balance{0};
  };
  BridgeRegistrationDetails GetBridgeRegistrationDetails(const specie::tx::Word& chain_id) const;

  specie::mempool::ReleaseAdmissionResult SubmitReleaseBatchRpc(std::span<const uint8_t> raw_bytes);
  specie::mempool::ReleaseAdmissionResult VerifyReleaseBatchRpc(std::span<const uint8_t> raw_bytes);

  struct ReleaseMempoolSnapshot {
    std::string tip_hash;
    std::size_t size{0};
    std::size_t max_size{specie::mempool::MAX_RELEASE_MEMPOOL_BATCHES};
    std::size_t bytes{0};
    std::vector<specie::mempool::ReleaseMempoolEntry> batches;
  };
  ReleaseMempoolSnapshot GetReleaseMempoolSnapshot() const;

  bool AggregateRelayEnabled() const override;
  bool HasAggregate(const uint256& ancestor) const override;
  bool ReadAggregate(const uint256& ancestor, std::vector<uint8_t>& out) const override;
  bool ActiveAggregate(uint256& ancestor, std::vector<uint8_t>& out) const override;
  int64_t CoverageHeight() const override;
  int64_t CoverageForAnnouncement(const uint256& block_hash) const override;
  bool AggPullTarget(uint256& out_target, int64_t& out_coverage) const override;
  int32_t VerifyAndStoreAggregate(const uint256& ancestor, std::span<const uint8_t> agg) override;
  int32_t VerifyStoreAndNoteAggRound(const uint256& ancestor,
                                     std::span<const uint8_t> agg,
                                     uint64_t epoch,
                                     const uint256& request_target,
                                     int64_t request_target_cov) override;
  uint64_t CurrentAggEpoch() const override;
  void NoteAggRoundOutcome(uint64_t epoch, specie::chainstate::AggRoundOutcome kind) override;

  bool MineTo(int target_height);

  void SetCheckBlockIndex(bool b) { m_check_block_index = b; }
  void SetCheckStateDb(bool b) { m_check_statedb = b; }

  void SetMempoolExpiry(std::chrono::seconds e) { m_mempool_expiry = e; }

  void SetMempoolMaxBytes(size_t b) { m_mempool_max_bytes = b; }

  // spec: rule:aggproof
  void SetAggproofEnforce(bool v) { m_aggproof_enforce = v; }
  void SetProve(bool v) { m_prove = v; }
  bool Proving() const { return m_prove; }
  void SetServeMembership(bool v) { m_serve_membership = v; }
  FrontierFollower* Frontier() { return m_frontier.get(); }
  // Serves a frontier membership proof and the active-chain block hash at that height under one
  // cs_main acquisition (outer cs_main -> inner FrontierFollower::m_mtx, matching DriveFrontier),
  // so a concurrent reorg cannot pair a proof from one branch with a blockhash from another.
  bool ServeMembershipProof(const uint8_t* commitment48,
                            FrontierFollower::ProofOutcome& outcome_out,
                            specie::ledger::MembershipProof& proof_out,
                            int64_t& height_out,
                            std::string& blockhash_hex_out) const;
  void SetServeHistory(bool v) { m_serve_history = v; }
  HistoryService* History() { return m_history.get(); }
  int32_t VerifyHistoryReceiptForTip(specie::consensus::fold::HistoryReceiptVerifier& v,
                                     const std::string& tip_hex,
                                     uint64_t claim_height,
                                     std::span<const uint8_t> claim_header,
                                     const std::vector<std::array<uint32_t, 12>>& path,
                                     uint8_t out_id32[32]);
  int32_t VerifyServedHistoryReceipt(specie::consensus::fold::HistoryReceiptVerifier& v,
                                     uint64_t claim_height,
                                     const std::optional<std::string>& explicit_tip_hex,
                                     uint8_t out_id32[32]);
  void SetProveFriMode(uint32_t m) { m_prove_fri_mode = m; }
  uint32_t ProveFriMode() const { return m_prove_fri_mode; }

  bool EnableMockProof();
  bool EnableMockProducer();
  bool EnableMockVerifier();

  void SetMiningOwner(const specie::tx::Word& owner) { m_mining_owner = owner; }

  void SetMiningOwnerFixed(const specie::tx::Word& owner) {
    m_mining_owner = owner;
    m_coinbase_owner_fixed = true;
  }

  specie::tx::Word CoinbaseOwnerForHeight(int height) const;

  void SetShutdownCheck(std::function<bool()> fn) { m_shutdown_requested = std::move(fn); }
  bool ShutdownWasRequested() const { return m_shutdown_requested && m_shutdown_requested(); }

  void SetProducerWaitTimeoutMs(int ms) { m_producer_wait_timeout_ms = ms; }

  void SetMineRefreshMsForTest(int ms) { m_mine_refresh_ms = ms; }

  void SetMineRefreshProbeForTest(std::function<bool()> fn) { m_mine_refresh_probe = std::move(fn); }
  void SetSuppressActivationForTest(bool v) { m_suppress_activation_for_test = v; }

  void SetHistoryServeMidHookForTest(std::function<void()> fn) { m_history_serve_mid_hook = std::move(fn); }

  int Height() const;
  uint32_t RingDepth() const;
  uint32_t SigningNetworkId() const;
  int BestHeaderHeight() const;

  uint64_t BridgeRebuildCountForTest() const { return m_bridge_rebuild_count; }
  uint64_t BridgePrimedCountForTest() const { return m_last_prime_count; }

  struct HeaderInfo {
    bool found{false};
    std::string header_hex;
    std::string hash, previousblockhash, nextblockhash, chainwork;
    std::string payloadroot, stateroot, ringroot, executionroot, hashpow;
    int height{0}, confirmations{0}, ntx{0};
    uint64_t chain_tx_count{0};
    int64_t version{0}, time{0}, mediantime{0}, nonce{0}, bits{0}, rulesversion{0};
    uint64_t extranonce{0};
    uint64_t base_fee{0};
    double difficulty{0};
    bool on_active_chain{false};
  };
  HeaderInfo GetBlockHeaderInfo(const std::string& hash_hex) const;

  struct BridgeMembership {
    bool found{false};
    bool serveable{false};
    std::string reason;
    std::string hash;
    std::string header;
    bool on_active_chain{false};
    int height{0};
    std::string bridge_root;
    std::string bridge_state_root;
    std::string bridge_op_digest;
    struct Leaf {
      uint32_t op_type{0};
      uint32_t tx_index{0};
      uint32_t index{0};
      uint64_t gross{0};
      std::string pair;
      std::string leaf;
      std::string chain_id;
      uint64_t release_fee{0};
      uint64_t net{0};
      std::string dest_owner;
      std::string nf;
      uint32_t slot{0};
    };
    std::vector<Leaf> leaves;
  };
  BridgeMembership GetBridgeMembership(const std::string& block_hash_hex) const;

  struct HeldAggregate {
    std::string hash_hex;
    int height{-1};
    std::vector<uint8_t> bytes;
  };
  std::optional<uint64_t> AggregateSizeForBlockHex(const std::string& hash_hex) const;
  // Held aggregate and its block coordinates (hash, height) for a specific block hash, or nullopt.
  std::optional<HeldAggregate> HeldAggregateForBlockHex(const std::string& hash_hex) const;
  // Highest held aggregate on the active chain (at CoverageHeight()), or nullopt if none is held.
  std::optional<HeldAggregate> ActiveAggregateBytes() const;

  struct ChainTipInfo {
    std::string hash;
    int height{0};
    int branchlen{0};
    std::string status;
  };
  std::vector<ChainTipInfo> GetChainTips() const;

  struct ChainInfo {
    std::string chain, bestblockhash, chainwork;
    int blocks{0}, headers{0};
    int64_t time{0}, mediantime{0};
    double difficulty{0};
    bool initialblockdownload{false};
    uint64_t size_on_disk{0};
    uint64_t disk_blockdb{0};
    uint64_t disk_state{0};
    uint64_t disk_total{0};
  };
  ChainInfo GetBlockchainInfo(bool with_disk = false) const;

  struct AggproofStatus {
    bool enforce{false};  // spec: rule:aggproof
    bool proving{false};
    bool relay{false};
    bool initialblockdownload{false};
    int64_t agg_lag{0};
    int64_t tip_height{-1};
    int64_t best_header_height{-1};
    int64_t coverage_height{-1};
    int64_t blocking_coverage_height{-1};
    int64_t max_connectable_height{-1};
    bool halted{false};
    int64_t blocked_seconds{0};
    int64_t failed_rounds{0};
    int64_t own_production_height{-1};
    int64_t folds_this_session{0};
    int64_t last_prove_ms{-1};
    int64_t avg_prove_ms{-1};
    int64_t frontier_aggregate_bytes{-1};
  };
  AggproofStatus GetAggproofStatus() const;

  specie::chainstate::ChainstateManager& Chainstate();
  specie::mempool::Mempool& Mempool();

  void BuildMempool();
  specie::chainstate::BodyStore& Bodies();
  specie::storage::BlockDB& Db();
  const specie::storage::BlockDB& Db() const;

  // spec: rule:aggproof
  void SetAggregateVerifier(specie::consensus::fold::AggregateVerifier* v);
  // spec: rule:aggproof
  void SetOwnedAggregateVerifier(std::unique_ptr<specie::consensus::fold::AggregateVerifier> v);
  void SetReleaseVerifier(specie::consensus::fold::ReleaseVerifier* v);
  void SetOwnedReleaseVerifier(std::unique_ptr<specie::consensus::fold::ReleaseVerifier> v);
  void SetHistoryReceiptVerifier(specie::consensus::fold::HistoryReceiptVerifier* v);
  void SetOwnedHistoryReceiptVerifier(std::unique_ptr<specie::consensus::fold::HistoryReceiptVerifier> v);
  specie::consensus::fold::HistoryReceiptVerifier* GetHistoryReceiptVerifier() const { return m_history_verifier; }
  void SetRequireReleaseVerifyForTest(bool require);
  void BuildProducerEnv();
  void SetFoldClient(std::unique_ptr<specie::consensus::fold::IStatelessFold> fc);
  void KickProducerToTip();
  bool NoteProducerCoveredIfActive(int64_t h, const uint256& expect);
  void NoteProveSample(int64_t h, int64_t fold_ms);

  static constexpr int64_t kNoProducerReorg = std::numeric_limits<int64_t>::max();
  void SignalProducerReorg(int64_t lca_height);
  int64_t TakePendingProducerReorg();
  int64_t ProducerTrailingHeightForTest() const;
  void DriveProducerOnceForTest();
  int64_t ProducerCoverageForTest();
  specie::ledger::Word ProducerTrailingRootForTest() const;
  bool CoverageRetryArmedForTest() const { return m_coverage_retry_armed.load(); }
  bool RetryWithheldCoverageOnceForTest() { return RetryWithheldCoverageIfArmed(); }
  specie::chainstate::AggregateStore* AggStore() { return m_agg_store.get(); }
  uint64_t AggStoreEpoch() const { return m_agg_store_epoch.load(std::memory_order_relaxed); }
  uint64_t AggGapEpoch() const { return m_agg_gap_epoch.load(std::memory_order_relaxed); }
  bool CommitAggregate(const uint256& id, std::span<const uint8_t> agg);
  void WaitForProducerIdle(int timeout_ms = 120000);
  bool WaitForProducerHeight(int target_h, int timeout_ms = 120000);
  void StopProducerThread();
  bool ProducerStopRequested() const { return m_producer_stop.load(); }
  // Per-height recovery budget for DriveToTarget; must cover a full IPC prove timeout plus respawn.
  static constexpr int64_t kProducerRetryBudgetSecs =
      (static_cast<int64_t>(specie::consensus::AGG_LAG) *
           static_cast<int64_t>(specie::consensus::BLOCK_INTERVAL_SECONDS) >
       static_cast<int64_t>(specie::consensus::fold::kProveTimeoutSecs) + 600)
          ? (static_cast<int64_t>(specie::consensus::AGG_LAG) *
             static_cast<int64_t>(specie::consensus::BLOCK_INTERVAL_SECONDS))
          : (static_cast<int64_t>(specie::consensus::fold::kProveTimeoutSecs) + 600);
  static_assert(kProducerRetryBudgetSecs >= specie::consensus::fold::kProveTimeoutSecs,
                "per-height producer retry budget must cover at least one full IPC prove timeout");

  void SetProducerErrorRetryBaseForTest(std::chrono::milliseconds base) {
    std::lock_guard<std::mutex> lk(m_producer_wake_mtx);
    m_producer_error_retry_base = base;
    m_producer_error_backoff = base;
  }

  int ProducerFailedHeightForTest() const { return m_producer_failed_height.load(); }
  int ProducerCursorHeightForTest() const { return m_producer_cursor_height.load(); }
  uint64_t FrontierRootReplayCountForTest() const { return m_frontier_root_replays; }
  size_t LastBridgeWitnessReplayBlocksForTest() const {
    return m_last_bridge_witness_replayed.load(std::memory_order_relaxed);
  }
#ifdef SPECIE_TEST_SEAMS
  bool ReplaceBridgeSnapshotForTest(int64_t height, std::vector<uint8_t> blob);
#endif
  int64_t AggActiveHeightForTest() const;
  void SetMonotonicNowForTest(int64_t secs) { m_mono_now_for_test = secs; }

  uint64_t RequiredBaseFeeForTest(const ::CBlockIndex* parent, uint64_t target, bool* io_err) const;
#ifdef SPECIE_TEST_SEAMS
  // Test-only seam: throw std::bad_alloc inside ProjectPlacedStateRoot after ApplyPlaced succeeds.
  void TestThrowAfterProjectionApplyForTest(bool enable) { m_test_throw_after_projection_apply = enable; }
  specie::ledger::Word EngineLiveRootForTest() const {
    LOCK(::cs_main);
    return m_state->Root();
  }
#endif
  const std::filesystem::path& Datadir() const;

  specie::tx::Word BridgeRoot() const;

#ifdef SPECIE_TEST_SEAMS
  // spec: rule:aggproof
  void SeedBridgeForTest(const specie::tx::Word& chain_id, const specie::tx::Word& anchor_genesis, uint64_t balance);
  specie::tx::Word SeedBridgeParamsForTest(const specie::chainstate::BridgeState::RegParams& p, uint64_t balance);
  void SeedRegWordsForTest(const specie::tx::Word& chain_id,
                           const specie::tx::Word& vk_commit,
                           const specie::tx::Word& burn_contract);
#endif

  bool RebuildBridgeFromChain() EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  bool RebuildBridgeTo(const ::CBlockIndex* target, bool prime_full_path = false) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  bool BridgeMatchesCommittedRoot(const ::CBlockIndex* target) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  std::optional<specie::tx::Word> ProjectedBridgeRoot(const specie::tx::BlockBody& bb,
                                                      uint64_t base_fee,
                                                      uint64_t height) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  std::optional<specie::tx::Word> ProjectedBridgeRootOn(specie::chainstate::BridgeState& scratch,
                                                        const specie::tx::BlockBody& bb,
                                                        uint64_t base_fee,
                                                        uint64_t height) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  bool PruneUnappliableBridgeTxs(specie::tx::BlockBody& bb, uint64_t base_fee, uint64_t height) const
      EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  void ApplyAutoTemplatePolicy(specie::tx::BlockBody& bb,
                               uint64_t base_fee,
                               uint64_t height,
                               size_t template_bytes,
                               uint64_t min_coinbase_outputs = 1) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  bool ConnectMempoolBlock(const specie::tx::Word& owner);

  bool ConnectCoinbaseBlock(const std::vector<std::pair<uint64_t, specie::tx::Word>>& outputs);

  // spec: rule:aggproof
  enum class MintOutcome { Connected, StaleTip, AggPending, Failed };
  MintOutcome GenerateBlock(const specie::tx::Word& owner,
                            const std::vector<specie::tx::Word>& txids,
                            std::string& block_hash_hex);

  bool DisconnectTip();

  bool InvalidateBlock(const uint256& hash);

  bool ReconsiderBlock(const uint256& hash);

  struct BlockTemplate {
    std::string prev_hash_hex;
    int height{0};
    uint32_t bits{0};
    uint32_t curtime{0};
    std::string stateroot_hex;
    std::string payloadroot_hex;
    std::string ringroot_hex;
    std::string executionroot_hex;
    std::string bridgeroot_hex;
    std::vector<std::string> tx_hex;
    std::string body_hex;
    uint64_t coinbase_value{0};
    uint64_t base_fee{0};
    bool split_applied{false};
    uint32_t nonce_min{0}, nonce_max{0xffffffffu};
    uint64_t extranonce_min{0}, extranonce_max{0xffffffffffffffffull};
  };
  std::optional<BlockTemplate> GetBlockTemplate(const specie::tx::Word& owner, const CoinbaseSplit& split = {});
  std::optional<std::vector<uint8_t>> AssembleTemplateBlockBytes(const specie::tx::Word& owner);

  std::optional<std::vector<uint8_t>> AssembleTemplateBlockBytesWithReleases(
      const specie::tx::Word& owner,
      const std::vector<specie::tx::BlockRelease>& releases,
      const std::vector<specie::tx::ReleaseWitness>& witnesses,
      bool allow_ramp_for_test = false);

  specie::chainstate::BlockSubmitOutcome GrindAndSubmitTemplate(const std::vector<uint8_t>& template_bytes);

  bool StageRelease(const specie::tx::Word& owner,
                    const std::vector<specie::tx::BlockRelease>& releases,
                    const std::vector<specie::tx::ReleaseWitness>& witnesses);

  size_t StagedReleaseCount() const;

  size_t ClearStagedReleases();

  static constexpr int32_t RELEASE_CHAIN_UNREGISTERED = -200;
  int32_t VerifyReleaseBundle(const specie::tx::BlockRelease& r,
                              const specie::tx::ReleaseWitness& w,
                              std::string& reason) const;

  bool GetBridgeRegistration(const specie::tx::Word& chain_id,
                             specie::tx::Word& vk_commit,
                             specie::tx::Word& burn_contract,
                             specie::tx::Word& anchor) const;

  uint64_t BridgeBalanceForTest(const specie::tx::Word& chain_id) const;
  specie::chainstate::BlockSubmitOutcome SubmitBlock(const std::vector<uint8_t>& block_bytes,
                                                     bool min_pow_checked = true,
                                                     bool force_processing = true);

  // Activates the best chain under cs_main and runs UpdateForReorg whenever the tip moves.
  bool ActivateBestChain();

  std::size_t PendingPayloadCount() const;

  uint64_t BodyReadCount() const;
  uint64_t BodyWriteCount() const;
  uint64_t SubmitSigVerifyCount() const { return m_submit_sig_verify_count.load(std::memory_order_relaxed); }

  std::size_t IndexedBlockCount() const;

  size_t IndexWindow() const;

  struct ConfirmedTx {
    specie::tx::SpecieTransaction tx;
    std::string block_hash_hex;
    int height{0};
  };
  enum class LookupResult { Found, NotFound, StorageError };
  LookupResult GetConfirmedTx(const specie::tx::Word& txid, ConfirmedTx& out) const;
  LookupResult GetBlockBodyForServing(const std::string& block_hash_hex, specie::tx::BlockBody& out, int& height) const;
  int CoinIsLive(const uint8_t* commitment48) const;
  specie::ledger::Word EnginePersistedRoot() const;
  bool GetBlockBody(const std::string& block_hash_hex, specie::tx::BlockBody& out, int& height) const;

  bool GetConfirmedEffects(int64_t height, std::vector<uint8_t>& out) const;
  bool GetConfirmedPlacedEffects(int64_t height, std::vector<uint8_t>& effects, std::vector<uint64_t>& indices) const;
  bool GetConfirmedStateRoot(int64_t height, specie::ledger::Word& out) const;
  bool GetConfirmedEffectsByHash(const uint256& hash, std::vector<uint8_t>& out) const;
  bool GetConfirmedPlacedBlockByHash(const uint256& hash, specie::ledger::PlacedBlock& out) const;
  bool GetConfirmedStateRootByHash(const uint256& hash, specie::ledger::Word& out) const;
  bool GetConfirmedPlacedEffectsByHash(const uint256& hash,
                                       std::vector<uint8_t>& effects,
                                       std::vector<uint64_t>& indices) const;
  bool ParentHashOf(const uint256& hash, uint256& out) const;

  specie::chainstate::AdmissionVerdict VerifyBlockRootsForAdmission(const ::CBlockIndex& index) const
      EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  bool GetConfirmedRingWitness(int64_t height,
                               specie::consensus::fold::RingSlot& ring_slot,
                               std::vector<specie::consensus::fold::CoinbasePreimage>& matured) const;
  bool GetConfirmedRingWitnessByHash(const uint256& hash,
                                     specie::consensus::fold::RingSlot& ring_slot,
                                     std::vector<specie::consensus::fold::CoinbasePreimage>& matured) const;
  bool GetConfirmedRingRoot(int64_t height, specie::ledger::Word& out) const;

  bool GetConfirmedBridgeWitness(int64_t height, std::vector<specie::consensus::fold::BridgeWitness>& out) const;
  bool GetConfirmedBridgeWitnessByHash(const uint256& hash,
                                       std::vector<specie::consensus::fold::BridgeWitness>& out) const;

  bool ActiveBlockId(int64_t height, uint256& out) const;
  bool ActiveBlockWire(int64_t height, std::vector<uint8_t>& out) const;
  bool BlockWireByHash(const uint256& hash, std::vector<uint8_t>& out) const;

  std::string BestBlockHashHex() const;
  std::optional<std::string> BlockHashAtHeightHex(int height) const;
  std::optional<std::string> AncestorHashHex(const std::string& tip_hash_hex, uint64_t height) const;
  std::optional<std::pair<std::string, uint64_t>> LatestAggregateTip();
  std::optional<uint64_t> HeightOfBlockHex(const std::string& hash_hex) const;
  std::optional<std::string> HeadersBytesRange(int start_height, int count) const;
  bool IsRegtest() const;
  bool IsTestnet() const;

  std::optional<specie::anchor::AnchorRoot> RootAtHeight(uint64_t height) const;
  std::optional<specie::anchor::AnchorRoot> FrontierRootAt(uint64_t height) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  std::optional<specie::anchor::AnchorRoot> FrontierRootOfAncestry(const ::CBlockIndex* top, uint64_t height) const
      EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  // spec: def:btcanchor, def:hdrid
  std::optional<specie::anchor::AnchorId> HeaderIdAtHeight(uint64_t height) const;
  std::optional<std::string> AnchorIdHexAt(uint64_t height) const;
  struct AnchorSnapshot {
    int tip{0};
    int64_t height{0};
    std::string id_hex;
    specie::anchor::AnchorMagic magic{};
  };
  std::optional<AnchorSnapshot> GetAnchorSnapshot(int confs, std::string* err_out = nullptr) const;
  uint64_t FinalityFloor() const;

  enum class FloorRaiseResult {
    Raised,
    AlreadyFinal,
    RacedOrIneligible,
    AwaitingSync,
    StorageError,
  };
  FloorRaiseResult RaiseFinalityFloorEx(uint64_t height, const specie::anchor::AnchorId& expected_id);
  bool RaiseFinalityFloor(uint64_t height, const specie::anchor::AnchorId& expected_id);

  FloorRaiseResult RaiseFinalityFloorForBtcAnchorEx(uint64_t height,
                                                    const specie::anchor::AnchorId& expected_id,
                                                    const uint256& btc_block_hash,
                                                    const uint256& btc_txid,
                                                    int min_confs);
  bool RaiseFinalityFloorForBtcAnchor(uint64_t height,
                                      const specie::anchor::AnchorId& expected_id,
                                      const uint256& btc_block_hash,
                                      int min_confs);

  struct AnchorConflict {
    uint64_t height{0};
    std::array<uint8_t, 32> our_id{};
    std::array<uint8_t, 32> anchored_id{};
    std::array<uint8_t, 32> btc_txid{};
  };
  enum class ConflictRecordResult {
    Recorded,
    Duplicate,
    PersistFailed,
    CapacityFull,
    NotConflicting,
  };
  struct ClearOutcome {
    bool cleared{false};
    bool had_conflict{false};
    uint64_t latched_height{0};
    bool storage_error{false};
    size_t remaining{0};
    bool multiple_conflicts{false};
  };
  ConflictRecordResult RecordAnchorConflict(const AnchorConflict& c);
  ConflictRecordResult RecordAnchorConflictIfStillConflicting(uint64_t height,
                                                              const specie::anchor::AnchorId& anchored_id,
                                                              const uint256& btc_txid,
                                                              const uint256& btc_block_hash,
                                                              int min_confs);
  bool HasUnpersistedAnchorConflict() const;
  std::optional<AnchorConflict> GetAnchorConflict() const;
  std::vector<AnchorConflict> GetAnchorConflicts() const;
  ClearOutcome ClearAnchorConflict(std::optional<uint64_t> only_if_height = std::nullopt,
                                   std::optional<std::array<uint8_t, 32>> only_if_btc_txid = std::nullopt,
                                   std::optional<std::array<uint8_t, 32>> only_if_anchored_id = std::nullopt);

  void ConfigureBtcAnchorChain(const specie::spv::BtcHeader& checkpoint,
                               int64_t checkpoint_height,
                               const specie::spv::SpvChainParams& params);
  bool BtcAnchorChainConfigured() const { return m_btc_spv != nullptr; }
  // Returns the accepted prefix length, or -1 if unconfigured. A database write failure throws
  // dbwrapper_error and leaves the tracked chain unchanged.
  int64_t SubmitBtcHeaders(const std::vector<specie::spv::BtcHeader>& headers);
  std::optional<int64_t> BtcAnchorDepth(const uint256& btc_block_hash) const;
  int64_t BtcAnchorTipHeight() const;
  uint32_t BtcAnchorTipTime() const;
  uint256 BtcAnchorTipHash() const;
  int64_t BtcAnchorCheckpointHeight() const;
  uint256 BtcAnchorCheckpointHash() const;
  bool BtcAnchorCaughtUp() const;
  uint256 BtcAnchorPowLimit() const;
  specie::anchor::AnchorMagic AnchorMagic() const;
  std::string BtcFloorBackingStatus() const;
  bool IsFloorUnbacked() const;
  struct FloorRefusedInfo {
    std::string tip_hex;
    int tip_height{0};
    int fork_height{0};
  };
  std::optional<FloorRefusedInfo> GetFloorRefusedBranch() const;

  void SetMockTime(int64_t t);

private:
  friend struct BridgePositionTestAccess;

  uint64_t BaseFeeTarget() const;
  bool RestorePersistedBtcSpvLocked() EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  void UpdateFloorBackingLocked();
  FloorRaiseResult RaiseFinalityFloorLocked(uint64_t height,
                                            const specie::anchor::AnchorId& expected_id,
                                            const std::optional<int64_t>& btc_block_height,
                                            const std::optional<uint256>& btc_block_hash,
                                            const std::optional<uint256>& btc_txid,
                                            int min_confs) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  std::unique_ptr<specie::chainstate::ChainParams> m_owned_params;
  const specie::chainstate::ChainParams& m_params;
  std::filesystem::path m_datadir;
  std::string m_state_dir;
  std::optional<bool> m_check_block_index;
  bool m_check_statedb{false};
  std::chrono::seconds m_mempool_expiry{specie::mempool::Mempool::DEFAULT_EXPIRY};
  size_t m_mempool_max_bytes{static_cast<size_t>(specie::mempool::Mempool::DEFAULT_MAX_SIZE_BYTES)};

  std::unique_ptr<specie::chainstate::BridgeState> m_bridge GUARDED_BY(::cs_main);
  uint64_t m_bridge_rebuild_count{0};
  uint64_t m_last_prime_count{0};
  std::unique_ptr<specie::spv::SpvHeaderChain> m_btc_spv;
  uint256 m_btc_anchor_powlimit;

  std::unique_ptr<specie::chainstate::BodyStore> m_bodies;
  // spec: rule:aggproof
  std::unique_ptr<specie::chainstate::AggregateStore> m_agg_store;

  std::atomic<uint64_t> m_agg_store_epoch{0};
  std::atomic<uint64_t> m_agg_gap_epoch{0};
  std::atomic<uint64_t> m_submit_sig_verify_count{0};
  mutable uint256 m_agg_active_neg_tip{};
  mutable uint64_t m_agg_active_neg_epoch{0};
  mutable bool m_agg_active_neg_valid{false};
  mutable uint256 m_cov_memo_tip{};
  mutable uint64_t m_cov_memo_epoch{0};
  mutable int64_t m_cov_memo_value{-1};
  mutable bool m_cov_memo_valid{false};
  static constexpr size_t kFrontierRootCacheMax = 256;
  mutable std::map<std::string, specie::anchor::AnchorRoot> m_frontier_root_cache;
  mutable std::deque<std::string> m_frontier_root_cache_fifo;
  mutable uint64_t m_frontier_root_replays{0};
  mutable int64_t m_agg_blocked_since{0};
  mutable uint64_t m_agg_prev_episode{0};
  int64_t m_mono_now_for_test{-1};
  mutable int64_t m_agg_failed_rounds{0};
  mutable uint64_t m_agg_fr_episode{0};
  mutable const ::CBlockIndex* m_agg_fr_target_idx{nullptr};
  mutable int64_t m_agg_fr_cov{std::numeric_limits<int64_t>::min()};
  int64_t m_agg_local_faults{0};
  std::set<const ::CBlockIndex*> m_agg_verified_ancestors GUARDED_BY(::cs_main);
  mutable uint256 m_bridge_unapp_tip GUARDED_BY(::cs_main){};
  mutable std::set<specie::tx::Word> m_bridge_unapp GUARDED_BY(::cs_main);
  mutable std::deque<specie::tx::Word> m_bridge_unapp_order GUARDED_BY(::cs_main);
  std::unique_ptr<specie::consensus::fold::AggregateVerifier> m_null_verifier;
  std::unique_ptr<specie::consensus::fold::AggregateVerifier> m_owned_verifier;
  specie::consensus::fold::AggregateVerifier* m_agg_verifier{nullptr};
  std::unique_ptr<specie::consensus::fold::ReleaseVerifier> m_owned_release_verifier;
  specie::consensus::fold::ReleaseVerifier* m_release_verifier{nullptr};
  std::unique_ptr<specie::consensus::fold::HistoryReceiptVerifier> m_owned_history_verifier;
  specie::consensus::fold::HistoryReceiptVerifier* m_history_verifier{nullptr};
  bool m_require_release_verify{false};
  // spec: rule:aggproof
  bool m_aggproof_enforce{false};
  // spec: rule:aggproof
  std::unique_ptr<specie::consensus::fold::AggregateVerifier> m_mock_verifier;
  bool m_prove{false};
  uint32_t m_prove_fri_mode{0};
  bool m_serve_membership{false};
  std::unique_ptr<FrontierFollower> m_frontier;
  bool m_serve_history{false};
  std::unique_ptr<HistoryService> m_history;
  std::unique_ptr<HistoryWorker> m_history_worker;
  std::mutex m_history_cap_mtx;
  const ::CBlockIndex* m_history_target{nullptr};

  std::unique_ptr<specie::ledger::CoinState> m_producer_trailing;
  std::unique_ptr<specie::consensus::fold::IStatelessFold> m_fold_client;
  std::unique_ptr<NodeProducerEnv> m_producer_env;
  std::atomic<int> m_producer_cursor_height{0};
  mutable std::atomic<size_t> m_last_bridge_witness_replayed{0};
  struct ProveStats {
    int64_t own_height{-1};
    int64_t folds{0};
    int64_t sum_ms{0};
    int64_t last_ms{-1};
  };
  mutable std::mutex m_prove_stats_mu;
  ProveStats m_prove_stats;
  // spec: rule:aggproof
  std::thread m_producer_thread;
  std::mutex m_producer_wake_mtx;
  std::condition_variable m_producer_wake_cv;
  uint256 m_producer_target_hash;
  bool m_producer_target_set{false};
  std::atomic<bool> m_producer_stop{false};
  std::atomic<int64_t> m_producer_reorg_lca{kNoProducerReorg};
  std::atomic<int> m_producer_failed_height{-1};
  std::atomic<bool> m_producer_idle{true};
  std::atomic<bool> m_coverage_retry_armed{false};
  std::chrono::milliseconds m_coverage_retry_backoff{2000};
  static constexpr std::chrono::milliseconds kCoverageRetryBase{2000};
  static constexpr std::chrono::milliseconds kCoverageRetryMax{60000};
  bool m_producer_retry_scheduled{false};
  std::chrono::steady_clock::time_point m_producer_retry_at{};
  std::chrono::milliseconds m_producer_error_retry_base{5000};
  std::chrono::milliseconds m_producer_error_backoff{5000};
  static constexpr std::chrono::milliseconds kProducerErrorRetryMax{300000};
  void ArmCoverageRetry();
  bool RetryWithheldCoverageIfArmed();
  void StartProducerThread();
  void ProducerThreadLoop();
  void ProduceBundleUpTo();
  int m_producer_wait_timeout_ms{120000};
  int m_mine_refresh_ms{15000};
  std::function<bool()> m_mine_refresh_probe;
  bool m_suppress_activation_for_test{false};
  std::function<void()> m_history_serve_mid_hook;
  std::function<bool()> m_shutdown_requested;
  std::unique_ptr<specie::storage::BlockDB> m_db;
  mutable std::mutex m_anchor_conflict_mu;
  std::vector<AnchorConflict> m_anchor_conflicts;
  bool m_anchor_conflict_unpersisted{false};
  bool m_floor_has_btc_anchor{false};
  int64_t m_floor_btc_block_height{0};
  uint256 m_floor_btc_block_hash{};
  uint256 m_floor_btc_txid{};
  int m_floor_btc_min_confs{6};
  bool m_floor_unbacked{false};
  std::unique_ptr<specie::ledger::ICoinState> m_state;
  std::unique_ptr<specie::chainstate::BlockCommit> m_commit;
  std::unique_ptr<specie::chainstate::CoinStateCommitSink> m_sink;
  std::unique_ptr<specie::chainstate::ChainstateManager> m_chainstate;
  KernelNotifications m_kernel_notifications;
  std::unique_ptr<specie::mempool::Mempool> m_mempool;
  specie::tx::Word m_mining_owner{0x01};
  bool m_coinbase_owner_fixed{false};
  std::vector<specie::tx::BlockRelease> m_staged_releases GUARDED_BY(::cs_main);
  std::vector<specie::tx::ReleaseWitness> m_staged_witnesses GUARDED_BY(::cs_main);
  uint64_t m_staged_gen GUARDED_BY(::cs_main){0};
  std::function<void(const specie::tx::Word&)> m_tx_relay;
  mutable std::mutex m_tx_relay_mtx;
  std::function<void(const uint256&)> m_agg_relay;
  mutable std::mutex m_agg_relay_mtx;

  specie::mempool::ReleaseMempool m_release_mempool GUARDED_BY(::cs_main);
  std::unique_ptr<specie::mempool::ReleaseAdmission> m_release_admission;
  std::atomic<uint64_t> m_min_release_batch_fee{0};
  std::function<void(const uint256&, int64_t)> m_relbatch_relay;
  std::function<void(const uint256&)> m_relbatch_p2p_finished;
  std::function<void(int64_t, int, const std::string&)> m_relbatch_peer_penalty;
  mutable std::mutex m_relbatch_hooks_mtx;

  void PackReleaseMempoolBatches(specie::tx::BlockBody& bb,
                                 uint64_t base_fee,
                                 uint64_t height,
                                 uint64_t min_cb_outputs = 1) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  // Projects pblk onto live coin state under an RAII revert guard and writes out_applied.
  // Any exception or revert failure restores live state (or falls back to Reopen/EmitFatalError).
  bool ProjectPlacedStateRoot(const specie::ledger::PlacedBlock& pblk,
                              specie::ledger::Word& out_applied,
                              const char* context) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
#ifdef SPECIE_TEST_SEAMS
  bool m_test_throw_after_projection_apply{false};
#endif

  bool ConnectAssembledBlock(specie::tx::BlockBody body);

  void IndexConfirmedBlock(const std::string& block_hash_hex, int height, const std::vector<uint8_t>& body_bytes);
  void IndexConfirmedBlock(const std::string& block_hash_hex, int height, const specie::tx::BlockBody& bb);
  void UnindexBlock(const std::string& block_hash_hex);
  void TrackIndexed(const std::string& block_hash_hex);
  void EraseIndexed(const std::string& block_hash_hex);
  void PersistTxLocations(const std::string& block_hash_hex,
                          const specie::tx::BlockBody& bb,
                          uint64_t block_height,
                          bool erase);

  void UpdateForReorg(const ::CBlockIndex* old_tip, const ::CBlockIndex* new_tip) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  std::set<std::pair<uint256, uint256>> m_reorg_failed_payloads GUARDED_BY(::cs_main);
  bool AutoTemplateReproducesReorgFailed(const uint256& tip_hash,
                                         const specie::tx::Word& owner,
                                         uint64_t height,
                                         const std::vector<specie::tx::SpecieTransaction>& txs,
                                         const CoinbaseSplit& split = {}) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  // spec: rule:aggproof
  AggVerdict AggproofVerdict(const ::CBlockIndex* block, bool erase_bad = false, bool adopt = true)
      EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  const ::CBlockIndex* m_agg_active GUARDED_BY(::cs_main){nullptr};
  const ::CBlockIndex* m_agg_acquiring GUARDED_BY(::cs_main){nullptr};

  bool NoteAggregateAdopted(const ::CBlockIndex* A) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  static bool OnSameBranch(const ::CBlockIndex* a, const ::CBlockIndex* b);
  int64_t CoverageForBranch(const ::CBlockIndex* block) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  int64_t BranchCoverage(const ::CBlockIndex* branch) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  int64_t BlockingBranchCoverage() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  const ::CBlockIndex* BlockingBranchRef() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  void RefreshAggEpisode() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  int32_t VerifyStoreAggImpl(const uint256& ancestor, std::span<const uint8_t> agg, bool* out_local_unavail);
  struct AggVerifyInputs {
    CBlockHeader::HeaderBytes header{};
    uint32_t rules_version{0};
    uint64_t height{0};
    std::array<uint8_t, 32> cum_work{};
    std::array<uint8_t, 48> groot{};
    std::array<uint8_t, 32> gid{};
  };
  AggVerifyInputs DeriveAggVerifyInputs(const ::CBlockIndex* A) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  int32_t VerifyAggregateWithInputs(const AggVerifyInputs& in, std::span<const uint8_t> agg);
  int32_t VerifyAggregateForAncestor(const ::CBlockIndex* A, std::span<const uint8_t> agg)
      EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  void ObserveAggregate(const ::CBlockIndex* block) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  bool AggproofAccept(const ::CBlockIndex* block, AggVerdict* out = nullptr) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  bool EraseProvablyBadAggregateAt(const ::CBlockIndex* a) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  // spec: rule:aggproof
  void DriveProducer(const ::CBlockIndex* new_tip) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  void DriveFrontier(const ::CBlockIndex* fork) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  void NotifyHistory(const ::CBlockIndex* new_tip) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  specie::node::DriveResult DriveHistoryOnce(const std::atomic<bool>& cancel);

  bool ComputeRingTransition(const ::CBlockIndex* parent,
                             uint64_t height,
                             const std::vector<specie::tx::Word>& this_cb,
                             std::vector<specie::tx::Word>& matured_out,
                             uint384& ringroot_out,
                             bool* io_error = nullptr) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  bool AssignPlacementForMint(specie::tx::BlockBody& bb, const ::CBlockIndex* parent, uint64_t height) const
      EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  bool DeriveV9Transition(const ::CBlockIndex* parent,
                          uint64_t height,
                          const specie::tx::BlockBody& bb,
                          std::vector<uint8_t>& effects,
                          uint384& ringRoot,
                          uint384& executionRoot,
                          bool* io_error = nullptr,
                          specie::ledger::PlacedBlock* out_placed = nullptr,
                          std::vector<uint64_t>* out_effect_indices = nullptr) const
      EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  specie::chainstate::PayloadOutcome ReconstructConnectPayload(const ::CBlockIndex& index,
                                                               std::vector<uint8_t>& body,
                                                               std::vector<uint8_t>& effects)
      EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  specie::chainstate::PayloadOutcome DeriveCheckedEffects(const ::CBlockIndex& index,
                                                          const specie::tx::BlockBody& bb,
                                                          std::vector<uint8_t>& effects)
      EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  specie::chainstate::PayloadOutcome VerifyPendingPayload(const ::CBlockIndex& index,
                                                          const std::vector<uint8_t>& pending_body,
                                                          std::vector<uint8_t>& effects)
      EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  void EmitFatalError(const std::string& msg);

  std::map<std::string, std::pair<int, specie::tx::BlockBody>> m_blockindex;
  std::deque<std::string> m_index_order;
};

}

#endif
