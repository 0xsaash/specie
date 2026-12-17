// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Shim for <validation.h>, which net_processing.cpp includes. Bitcoin's version brings in the whole
// UTXO and coins validation engine; this one declares only the surface net_processing uses.
// That is a ChainstateManager and Chainstate with the member layout net reads (m_blockman,
// m_best_header, ActiveChain, GetMutex, ProcessNewBlock, ProcessNewBlockHeaders, ProcessTransaction,
// GetParams, MinimumChainWork, IsInitialBlockDownload and so on). They are bridged in
// validation_shim.cpp to specie::chainstate::ChainstateManager. The chain types are the 292-byte
// ::CBlockIndex and ::CChain from <chain.h>. The mempool-accept result structs are kept verbatim;
// the coins engine is omitted.

#ifndef SPECIE_P2P_SHIM_VALIDATION_H
#define SPECIE_P2P_SHIM_VALIDATION_H

#include <chain.h>
#include <chainparams.h>
#include <consensus/validation.h>
#include <chainstate/block_submit_outcome.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <policy/feerate.h>
#include <consensus/amount.h>
#include <sync.h>
#include <txmempool.h>
#include <deploymentstatus.h>
#include <policy/packages.h>
#include <arith_uint256.h>
#include <uint256.h>

#include <cstdint>
#include <functional>
#include <list>
#include <map>
#include <memory>
#include <optional>
#include <span>
#include <vector>

namespace node {
class BlockManager;
}
class CScheduler;
class ValidationSignals;

namespace specie::chainstate {
class ChainstateManager;
}
namespace specie::chainstate {
class ChainParams;
}

// Builds shell chain params carrying Specie's wire magic and default port from the live consensus.
std::unique_ptr<CChainParams> MakeSpecieChainParams(const specie::chainstate::ChainParams& live,
                                                    std::optional<MessageStartChars> magic_override = std::nullopt);

static const unsigned int MIN_BLOCKS_TO_KEEP = 288;

// Snapshot state; Specie never uses snapshots, so the chainstate is always VALIDATED.
enum class Assumeutxo { VALIDATED, UNVALIDATED };

struct MempoolAcceptResult {
  enum class ResultType { VALID, INVALID, MEMPOOL_ENTRY, DIFFERENT_WITNESS };
  const ResultType m_result_type;
  const TxValidationState m_state;
  const std::list<CTransactionRef> m_replaced_transactions{};
  const std::optional<int64_t> m_vsize{};
  const std::optional<CAmount> m_base_fees{};
  const std::optional<CFeeRate> m_effective_feerate{};
  const std::optional<std::vector<Wtxid>> m_wtxids_fee_calculations{};
  const std::optional<Wtxid> m_other_wtxid{};

  static MempoolAcceptResult Failure(TxValidationState state) { return MempoolAcceptResult(state); }
  static MempoolAcceptResult MempoolTx(int64_t vsize, CAmount fees) { return MempoolAcceptResult(vsize, fees); }
  static MempoolAcceptResult MempoolTxDifferentWitness(const Wtxid& w) { return MempoolAcceptResult(w); }

private:
  explicit MempoolAcceptResult(TxValidationState state)
      : m_result_type(ResultType::INVALID), m_state(std::move(state)) {}
  explicit MempoolAcceptResult(int64_t vsize, CAmount fees)
      : m_result_type(ResultType::MEMPOOL_ENTRY), m_state(), m_vsize{vsize}, m_base_fees(fees) {}
  explicit MempoolAcceptResult(const Wtxid& w)
      : m_result_type(ResultType::DIFFERENT_WITNESS), m_state(), m_other_wtxid(w) {}
};

struct PackageMempoolAcceptResult {
  PackageValidationState m_state;
  std::map<Wtxid, MempoolAcceptResult> m_tx_results;
  explicit PackageMempoolAcceptResult(PackageValidationState state, std::map<Wtxid, MempoolAcceptResult> r)
      : m_state(std::move(state)), m_tx_results(std::move(r)) {}
};

class ChainstateManager;

// Chainstate adapter exposing only what net_processing touches; no coins view.
class Chainstate {
public:
  CChain& m_chain;
  ChainstateManager& m_chainman;
  Chainstate(ChainstateManager& cm, CChain& chain) : m_chain(chain), m_chainman(cm) {}

  CTxMemPool* GetMempool() { return m_mempool; }
  const CBlockIndex* FindForkInGlobalIndex(const CBlockLocator& locator) const;
  bool ActivateBestChain(BlockValidationState& state, std::shared_ptr<const CBlock> pblock = nullptr);

  Assumeutxo m_assumeutxo{Assumeutxo::VALIDATED};
  const CBlockIndex* SnapshotBase() { return nullptr; }

  CTxMemPool* m_mempool{nullptr};
};

// ChainstateManager shim with Bitcoin's member layout, bridged to the live chainstate manager.
class ChainstateManager {
public:
  node::BlockManager& m_blockman;
  CBlockIndex* m_best_header{nullptr};
  mutable VersionBitsCache m_versionbitscache;

  ChainstateManager(specie::chainstate::ChainstateManager& live, node::BlockManager& blockman);
  ~ChainstateManager();

  RecursiveMutex& GetMutex() const;
  const CChainParams& GetParams() const;
  const Consensus::Params& GetConsensus() const;
  const arith_uint256& MinimumChainWork() const;
  bool IsInitialBlockDownload() const;
  void JumpOutOfIbd();
  void ResetIbd();

  Chainstate& ActiveChainstate() const { return *m_active; }
  Chainstate& CurrentChainstate() const { return *m_active; }
  CChain& ActiveChain() const { return ActiveChainstate().m_chain; }
  int ActiveHeight() const { return ActiveChain().Height(); }
  CBlockIndex* ActiveTip() const { return ActiveChain().Tip(); }

  bool ProcessNewBlock(const std::shared_ptr<const CBlock>& block,
                       bool force_processing,
                       bool min_pow_checked,
                       bool* new_block);
  bool ProcessNewBlockHeaders(std::span<const CBlockHeader> headers,
                              bool min_pow_checked,
                              BlockValidationState& state,
                              const CBlockIndex** ppindex = nullptr);
  [[nodiscard]] MempoolAcceptResult ProcessTransaction(const CTransactionRef& tx, bool test_accept = false);

  void ReportHeadersPresync(int64_t height, int64_t timestamp);
  std::optional<std::pair<const CBlockIndex*, const CBlockIndex*>> GetHistoricalBlockRange() const;

  // Sets the callback that feeds a peer block's bytes to the live connect path.
  void SetBlockSubmitter(
      std::function<specie::chainstate::BlockSubmitOutcome(const std::vector<uint8_t>&, bool, bool)> fn) {
    m_block_submitter = std::move(fn);
  }

  // Sets the callback that activates the best chain and runs node-level reorg effects.
  void SetChainActivator(std::function<bool()> fn) { m_chain_activator = std::move(fn); }

  // Sets the signal bus through which ProcessNewBlock fires BlockChecked; unset means none.
  void SetValidationSignals(ValidationSignals* signals) { m_signals = signals; }

private:
  friend class Chainstate;
  specie::chainstate::ChainstateManager* m_live{nullptr};
  std::function<specie::chainstate::BlockSubmitOutcome(const std::vector<uint8_t>&, bool, bool)> m_block_submitter;
  std::function<bool()> m_chain_activator;
  ValidationSignals* m_signals{nullptr};
  std::unique_ptr<Chainstate> m_active;
  std::unique_ptr<CChainParams> m_params_shell;
  arith_uint256 m_min_chain_work;
  // The destructor restores these saved globals, so nested in-process stacks unwind in LIFO order and a
  // stray HasValidProofOfWork after the last stack hits nullptr, not a freed manager.
  const specie::chainstate::ChainParams* m_prev_live_params{nullptr};
  specie::chainstate::ChainstateManager* m_prev_live_manager{nullptr};
};

bool HasValidProofOfWork(std::span<const CBlockHeader> headers, const Consensus::Params& consensusParams);
bool IsBlockMutated(const CBlock& block, bool check_witness_root);
arith_uint256 CalculateClaimedHeadersWork(std::span<const CBlockHeader> headers);

PackageMempoolAcceptResult ProcessNewPackage(Chainstate& active_chainstate,
                                             CTxMemPool& pool,
                                             const Package& txns,
                                             bool test_accept,
                                             const std::optional<CFeeRate>& client_maxfeerate);

template <typename DEP>
bool DeploymentActiveAfter(const CBlockIndex* pindexPrev, const ChainstateManager& chainman, DEP dep) {
  return DeploymentActiveAfter(pindexPrev, chainman.GetConsensus(), dep, chainman.m_versionbitscache);
}
template <typename DEP> bool DeploymentActiveAt(const CBlockIndex& index, const ChainstateManager& chainman, DEP dep) {
  return DeploymentActiveAt(index, chainman.GetConsensus(), dep, chainman.m_versionbitscache);
}

#endif
