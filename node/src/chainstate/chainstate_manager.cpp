// Copyright (c) 2009-2022 The Bitcoin Core developers
// Copyright (c) 2025 The Specie developers
// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license
// Implementation of ChainstateManager: header acceptance, candidate-tip selection and reorgs.
//
// Contains connect and disconnect of tips through the state-commit sink, invalidate and reconsider,
// the coverage and checkpoint gates, the initial-block-download latch, network expiry, the
// block-index invariant sweep, and dispatch of tip notifications. All chain operations run under
// ::cs_main, and notifications are queued while it is held.

#include "chainstate_manager.hpp"

#include <sync.h>
#include <kernel/cs_main.h>
#include "consensus_graft.hpp"
#include "chainstate/chainparams.hpp"
#include "chainstate/pow.hpp"
#include "chainstate/validation.hpp"
#include <arith_uint256.h>
#include <util/translation.h>
#include "util/logging.hpp"
#include <util/time.h>

#include <algorithm>
#include <cmath>
#include <deque>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

namespace specie::chainstate {

namespace {

namespace uc = specie::chainstate;

constexpr int64_t IBD_STALE_TIP_SECONDS = 24 * 60 * 60;

bool IdxFailed(const ::CBlockIndex* pi) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) { return (pi->nStatus & (BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD)) != 0; }

// spec: rule:aggproof
bool IdxValidTree(const ::CBlockIndex* pi) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
  return !IdxFailed(pi) && (pi->nStatus & BLOCK_VALID_MASK) >= BLOCK_VALID_TREE;
}

bool IdxRaiseTree(::CBlockIndex* pi) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
  if (IdxFailed(pi)) return false;
  if ((pi->nStatus & BLOCK_VALID_MASK) < BLOCK_VALID_TREE) {
    pi->nStatus = (pi->nStatus & ~BLOCK_VALID_MASK) | BLOCK_VALID_TREE;
    return true;
  }
  return false;
}

bool IdxRaiseFullyValid(::CBlockIndex* pi) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
  if (IdxFailed(pi)) return false;
  if ((pi->nStatus & BLOCK_VALID_MASK) < BLOCK_VALID_SCRIPTS) {
    pi->nStatus = (pi->nStatus & ~BLOCK_VALID_MASK) | BLOCK_VALID_SCRIPTS;
    return true;
  }
  return false;
}

void IdxMarkFailed(::CBlockIndex* pi) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) { pi->nStatus |= BLOCK_FAILED_VALID; }

std::string LogBlock(const ::CBlockIndex* block) {
  if (!block) return "null";
  return fmt::format("{} @ {}", block->GetBlockHash().ToString().substr(0, 16), block->nHeight);
}

}

ChainstateManager::ChainstateManager(const uc::ChainParams& params)
    : block_manager_(), params_(params) {}

::CBlockIndex* ChainstateManager::AcceptBlockHeader(const ::CBlockHeader& header,
                                                    specie::validation::ValidationState& state) {
  AssertLockHeld(::cs_main);

  uint256 hash = header.GetHash();
  LOG_CHAIN_TRACE("AcceptBlockHeader: hash={} prev={}", hash.ToString().substr(0, 16),
                  header.hashPrevBlock.ToString().substr(0, 16));

  using RC = specie::validation::ValidationState::RejectClass;
  if (hash.IsNull()) {
    state.Invalid(RC::CONSENSUS, "high-hash", "non-canonical header (null id)");
    return nullptr;
  }
  ::CBlockIndex* pindex = block_manager_.LookupBlockIndex(hash);
  if (pindex) {
    if (IdxFailed(pindex)) {
      LOG_CHAIN_DEBUG("AcceptBlockHeader: block {} is marked invalid", hash.ToString());
      state.Invalid(RC::CACHED_INVALID, "duplicate", "known invalid header re-announced");
      return nullptr;
    }
    LOG_CHAIN_TRACE("block header {} already exists and is valid, returning existing", hash.ToString().substr(0, 16));
    return pindex;
  }

  if (IsPreIndexRejected(hash)) {
    LOG_CHAIN_DEBUG("AcceptBlockHeader: block {} is cached as structurally invalid", hash.ToString());
    state.Invalid(RC::CACHED_INVALID, "duplicate", "known invalid header re-announced");
    return nullptr;
  }

  if (!CheckProofOfWork(header, specie::crypto::POWVerifyMode::VERIFY)) {
    state.Invalid(RC::CONSENSUS, "high-hash", "proof of work failed");
    LOG_CHAIN_ERROR("block header {} failed POW check", hash.ToString().substr(0, 16));
    return nullptr;
  }

  if (header.hashPrevBlock.IsNull()) {
    if (hash != params_.GetConsensus().hashGenesisBlock) {
      state.Invalid(RC::CONSENSUS, "bad-genesis", "genesis block hash mismatch");
      LOG_CHAIN_ERROR("rejected fake genesis block: {} (expected: {})", hash.ToString(),
                      params_.GetConsensus().hashGenesisBlock.ToString());
      return nullptr;
    }
    state.Invalid(RC::CONSENSUS, "genesis-via-accept", "genesis block must be added via Initialize()");
    return nullptr;
  }

  ::CBlockIndex* pindexPrev = block_manager_.LookupBlockIndex(header.hashPrevBlock);
  if (!pindexPrev) {
    LOG_CHAIN_DEBUG("AcceptBlockHeader: header {} has prev block not found: {}", hash.ToString(),
                    header.hashPrevBlock.ToString());
    state.Invalid(RC::MISSING_PREV, "prev-blk-not-found", "parent block not found");
    return nullptr;
  }

  if (IdxFailed(pindexPrev)) {
    LOG_CHAIN_DEBUG("AcceptBlockHeader: header {} has prev block invalid: {}", hash.ToString(),
                    header.hashPrevBlock.ToString());
    state.Invalid(RC::CONSENSUS, "bad-prevblk", "previous block is invalid");
    return nullptr;
  }

  assert(IdxValidTree(pindexPrev) && "Parent passed IsFailed check but is not validated");

  int64_t adjusted_time = GetTime<std::chrono::seconds>().count();
  if (!test_skip_contextual_checks_.load(std::memory_order_acquire) &&
      !ContextualCheckBlockHeaderWrapper(header, pindexPrev, adjusted_time, state)) {
    LOG_CHAIN_ERROR("contextual check failed for {}: {} - {}", hash.ToString().substr(0, 16), state.GetRejectReason(),
                    state.GetDebugMessage());
    return nullptr;
  }

  if (!CheckBlockHeaderWrapper(header, state)) {
    LOG_CHAIN_ERROR("full PoW check failed for {}: {} - {}", hash.ToString().substr(0, 16), state.GetRejectReason(),
                    state.GetDebugMessage());
    return nullptr;
  }

  pindex = block_manager_.AddToBlockIndex(header);
  if (!pindex) {
    state.Error("failed to add block to index");
    return nullptr;
  }

  bool changed = IdxRaiseTree(pindex);
  assert(changed && "IdxRaiseTree failed for newly added block");
  (void)changed;

  std::vector<::CBlockIndex*> restored;
  block_manager_.RestoreFailedChildren(hash, restored);
  for (size_t i = 0; i < restored.size(); ++i) {
    ::CBlockIndex* failed = restored[i];
    if (failed->nTx && !failed->HaveNumChainTxs())
      m_blocks_unlinked.emplace(failed->pprev, failed);
    InvalidChainFound(failed);
    block_manager_.RestoreFailedChildren(failed->GetBlockHash(), restored);
  }

  if (!m_best_header || pindex->nChainWork > m_best_header->nChainWork) m_best_header = pindex;

  LOG_CHAIN_TRACE("accepted new block header: hash={}, height={}, log2_work={:.6f}", hash.ToString().substr(0, 16),
                  pindex->nHeight, std::log(pindex->nChainWork.getdouble()) / std::log(2.0));
  return pindex;
}

bool ChainstateManager::ProcessNewBlockHeader(const ::CBlockHeader& header,
                                              specie::validation::ValidationState& state) {
  if (HadFatalError()) {
    state.Error("chainstate halted after fatal error");
    return false;
  }
  ::CBlockIndex* pindex = AcceptBlockHeader(header, state);
  if (!pindex) return false;
  TryAddBlockIndexCandidate(pindex);
  return ActivateBestChain(nullptr);
}

bool ChainstateManager::IsNetworkExpired() {
  uint32_t expiration = params_.GetConsensus().nNetworkExpirationInterval;
  if (expiration == 0) return false;

  const auto* tip = block_manager_.GetTip();
  if (!tip) return false;

  int32_t height = tip->nHeight;

  int32_t grace = params_.GetConsensus().nNetworkExpirationGracePeriod;
  if (grace > 0) {
    int32_t warning_start = static_cast<int32_t>(expiration) - grace;
    if (height >= warning_start && height < static_cast<int32_t>(expiration) &&
        height != last_expiration_warning_height_) {
      int32_t remaining = static_cast<int32_t>(expiration) - height;
      LOG_CHAIN_ERROR("WARNING: Network expires in {} block{}. Please update to the latest version.", remaining,
                      remaining == 1 ? "" : "s");
      last_expiration_warning_height_ = height;
    }
  }

  if (height >= static_cast<int>(expiration)) {
    LOG_CHAIN_ERROR("Network expiration block {} reached. Please update to the latest version.", expiration);
    m_network_expired.store(true, std::memory_order_release);
    EmitFatalError(fmt::format("Network expiration block {} reached", expiration),
                                              "Please update to the latest version.");
    return true;
  }
  return false;
}

void ChainstateManager::EmitFatalError(const std::string& debug_message, const std::string& user_action) {
  LatchFatalError();
  if (m_notifications) {
    m_notifications->fatalError(Untranslated(debug_message + " — " + user_action));
  }
}

void ChainstateManager::DispatchNotifications(const std::vector<PendingNotification>& events) {
  IChainSignalSink* sink = m_signal_sink.load(std::memory_order_acquire);
  if (!sink) return;
  for (const auto& ev : events) {
    switch (ev.type) {
    case NotifyType::BlockConnected:
      if (ev.index) sink->OnBlockConnected(*ev.index);
      break;
    case NotifyType::BlockDisconnected:
      if (ev.index) sink->OnBlockDisconnected(*ev.index);
      break;
    case NotifyType::UpdatedBlockTip:
      if (ev.index) sink->OnUpdatedBlockTip(*ev.index, ev.fork, ev.is_initial_download);
      break;
    }
  }
}

bool ChainstateManager::ShouldCheckBlockIndex() const {
  return m_check_block_index_override.value_or(params_.GetChainType() == uc::ChainType::REGTEST);
}

void ChainstateManager::CheckBlockIndex() const {
  if (!ShouldCheckBlockIndex()) return;
  AssertLockHeld(::cs_main);

  const std::map<uint256, ::CBlockIndex>& bmap = block_manager_.GetBlockIndex();
  if (block_manager_.ActiveChain().Height() < 0) {
    assert(bmap.size() <= 1);
    return;
  }
  assert(m_best_header);
  assert(!(m_best_header->nStatus & BLOCK_FAILED_VALID));

  std::multimap<const ::CBlockIndex*, const ::CBlockIndex*> forward;
  const ::CBlockIndex* genesis = nullptr;
  for (const auto& entry : bmap) {
    const ::CBlockIndex* bi = &entry.second;
    if (bi->pprev) {
      forward.emplace(bi->pprev, bi);
    } else {
      assert(!genesis && "multiple parentless blocks in the index");
      genesis = bi;
    }
  }
  assert(genesis && "no genesis in the index");
  assert(forward.size() + 1 == bmap.size());

  const ::CChain& chain = block_manager_.ActiveChain();
  const ActiveTipCandidates::Set& cands = active_tip_candidates_.All();

  const ::CBlockIndex* pindex = genesis;
  size_t nNodes = 0;
  int nHeight = 0;
  const ::CBlockIndex* pindexFirstInvalid = nullptr;
  const ::CBlockIndex* pindexFirstNotTreeValid = nullptr;
  const ::CBlockIndex* pindexFirstMissingData = nullptr;
  const ::CBlockIndex* pindexFirstUncovered = nullptr;     // spec: rule:aggproof
  const ::CBlockIndex* pindexFirstReconstructFailed = nullptr;
  const ::CBlockIndex* pindexFirstCoverageStalled = nullptr;

  while (pindex) {
    nNodes++;
    if (!pindexFirstInvalid && (pindex->nStatus & BLOCK_FAILED_VALID)) pindexFirstInvalid = pindex;
    if (pindex->pprev && !pindexFirstNotTreeValid && (pindex->nStatus & BLOCK_VALID_MASK) < BLOCK_VALID_TREE)
      pindexFirstNotTreeValid = pindex;
    if (!pindexFirstMissingData && m_commit_sink && !m_commit_sink->HasConnectableBody(*pindex))
      pindexFirstMissingData = pindex;
    if (!pindexFirstUncovered && !PassesCoverageGate(*pindex))
      pindexFirstUncovered = pindex;
    if (!pindexFirstReconstructFailed && m_reconstruct_failed.count(pindex))
      pindexFirstReconstructFailed = pindex;
    if (!pindexFirstCoverageStalled && m_coverage_stalled.count(pindex))
      pindexFirstCoverageStalled = pindex;

    if (!pindex->pprev) {
      assert(pindex == chain.Genesis());
    }
    assert(pindex->nHeight == nHeight);
    if (pindex->pprev) {
      assert(pindex->nChainWork == pindex->pprev->nChainWork + GetBlockProof(*pindex));
    }
    assert(pindex->nTimeMax == (pindex->pprev ? std::max(pindex->pprev->nTimeMax, pindex->nTime) : pindex->nTime));
    assert(nHeight < 2 || (pindex->pskip && pindex->pskip->nHeight < nHeight));
    assert(pindexFirstNotTreeValid == nullptr);
    if (!pindexFirstInvalid) {
      assert((pindex->nStatus & BLOCK_FAILED_VALID) == 0);
    } else {
      assert(pindex->nStatus & BLOCK_FAILED_VALID);
    }
    assert((pindex->nStatus & BLOCK_FAILED_VALID) || pindex->nChainWork <= m_best_header->nChainWork);

    if (pindex->pprev && (pindex->nStatus & BLOCK_HAVE_DATA)) {
      assert(pindex->nTx > 0);
    }
    assert(CumulativeCountIsConsistent(pindex));

    if (chain.Contains(*pindex)) {
      assert((pindex->nStatus & BLOCK_FAILED_VALID) == 0);
      assert(chain[pindex->nHeight] == pindex);
    }

    if (cands.count(const_cast<::CBlockIndex*>(pindex))) {
      assert((pindex->nStatus & BLOCK_FAILED_VALID) == 0);
      assert(pindex->nChainWork > arith_uint256(0));
    }

    {
      const ::CBlockIndex* const tip = block_manager_.GetTip();
      bool below_floor = false;
      if (tip && m_finality_floor > 0 && tip->nHeight >= m_finality_floor) {
        const ::CBlockIndex* f = ::LastCommonAncestor(const_cast<::CBlockIndex*>(pindex),
                                                      const_cast<::CBlockIndex*>(tip));
        below_floor = f && f->nHeight < m_finality_floor;
      }
      if (tip && pindex != tip && !chain.Contains(*pindex) &&
          pindexFirstInvalid == nullptr && pindexFirstMissingData == nullptr &&
          pindexFirstUncovered == nullptr && pindexFirstReconstructFailed == nullptr &&
          pindexFirstCoverageStalled == nullptr && !below_floor &&
          !CBlockIndexWorkComparator()(const_cast<::CBlockIndex*>(pindex), const_cast<::CBlockIndex*>(tip))) {
        assert(cands.count(const_cast<::CBlockIndex*>(pindex)) &&
               "fully-connectable block sorting >= tip is missing from the candidate set (fork-choice stall)");
      }
    }

    auto range = forward.equal_range(pindex);
    if (range.first != range.second) {
      pindex = range.first->second;
      nHeight++;
      continue;
    }
    while (pindex) {
      if (pindex == pindexFirstInvalid) pindexFirstInvalid = nullptr;
      if (pindex == pindexFirstNotTreeValid) pindexFirstNotTreeValid = nullptr;
      if (pindex == pindexFirstMissingData) pindexFirstMissingData = nullptr;
      if (pindex == pindexFirstUncovered) pindexFirstUncovered = nullptr;
      if (pindex == pindexFirstReconstructFailed) pindexFirstReconstructFailed = nullptr;
      if (pindex == pindexFirstCoverageStalled) pindexFirstCoverageStalled = nullptr;
      const ::CBlockIndex* par = pindex->pprev;
      if (!par) { pindex = nullptr; break; }
      auto rpar = forward.equal_range(par);
      while (rpar.first != rpar.second && rpar.first->second != pindex) ++rpar.first;
      assert(rpar.first != rpar.second);
      ++rpar.first;
      if (rpar.first != rpar.second) { pindex = rpar.first->second; break; }
      pindex = par;
      nHeight--;
    }
  }
  assert(nNodes == bmap.size());

  for (const auto& [parent, child] : m_blocks_unlinked) {
    assert(child && child->pprev == parent);
    assert(parent && !parent->HaveNumChainTxs());
  }
  for (const auto& [parent, child] : m_counted_bodyless_strand) {
    assert(child && child->pprev == parent);
    assert(parent && parent->HaveNumChainTxs());
  }
}

bool ChainstateManager::ActivateBestChain(::CBlockIndex* pindexMostWork, const ::CBlockIndex* old_tip_override) {
  AssertLockHeld(::cs_main);
  if (HadFatalError()) {
    LOG_CHAIN_ERROR("ActivateBestChain: refusing activation after a latched fatal error");
    return false;
  }
  std::vector<PendingNotification> pending_events;

  const bool is_initial_download = IsInitialBlockDownload();

  const ::CBlockIndex* const pindexEntryTip = block_manager_.GetTip();
  for (const ::CBlockIndex* b : m_coverage_stalled) TryAddBlockIndexCandidate(const_cast<::CBlockIndex*>(b));
  m_coverage_stalled.clear();

  while (block_manager_.GetTip() && IdxFailed(block_manager_.GetTip()) && block_manager_.GetTip()->pprev) {
    ::CBlockIndex* failed_tip = block_manager_.GetTip();
    if (m_finality_floor > 0 && failed_tip->nHeight <= m_finality_floor) {
      LOG_CHAIN_ERROR("CRITICAL: refusing to roll back FAILED tip {} at height {} <= finality floor {}",
                      failed_tip->GetBlockHash().ToString().substr(0, 16), failed_tip->nHeight, m_finality_floor);
      EmitFatalError(fmt::format("ActivateBestChain: FAILED tip at height {} is at/below finality floor {}",
                                 failed_tip->nHeight, m_finality_floor),
                     "Cannot disconnect a block at or below the Bitcoin-final floor. Node must shut down.");
      return false;
    }
    LOG_CHAIN_INFO("ActivateBestChain: rolling back a FAILED committed tip {} at height {} (completing an "
                   "interrupted invalidate across restart)",
                   failed_tip->GetBlockHash().ToString().substr(0, 16), failed_tip->nHeight);
    if (!DisconnectTip(pending_events, is_initial_download)) {
      LOG_CHAIN_ERROR("CRITICAL: could not roll back a FAILED tip at height {}", failed_tip->nHeight);
      EmitFatalError(fmt::format("ActivateBestChain: rollback of a FAILED tip failed at height {}",
                                 failed_tip->nHeight),
                     "Failed to roll back an invalidated tip. Node must shut down.");
      return false;
    }
    active_tip_candidates_.Remove(failed_tip);
    if (failed_tip->pprev) AddTipCandidate(failed_tip->pprev);
  }


  ::CBlockIndex* candidate = pindexMostWork;
  while (true) {
    if (!candidate) candidate = FindMostWorkCandidate();
    if (!candidate || block_manager_.GetTip() == candidate) break;

    const ActivateResult r = TrySwitchToNewTip(candidate, pending_events, is_initial_download);
    if (r == ActivateResult::SYSTEM_ERROR) return false;
    if (r == ActivateResult::INVALID_RETRY) {
      candidate = nullptr;
      continue;
    }
    if (r == ActivateResult::RECONSTRUCT_RETRY) {
      candidate = nullptr;
      continue;
    }
    if (r == ActivateResult::COVERAGE_STALLED_RETRY) {
      candidate = nullptr;
      continue;
    }
    if (r == ActivateResult::FLOOR_REFUSED) {
      active_tip_candidates_.Remove(candidate);
      candidate = nullptr;
      continue;
    }
    break;
  }

  if (IsNetworkExpired()) return false;

  const ::CBlockIndex* const pindexNewTip = block_manager_.GetTip();
  if (m_floor_refused_branch && pindexNewTip && pindexNewTip->nChainWork >= m_floor_refused_branch->work) {
    m_floor_refused_branch.reset();
  }
  const ::CBlockIndex* const pindexBeforeTip = old_tip_override ? old_tip_override : pindexEntryTip;
  if (pindexNewTip && pindexNewTip != pindexBeforeTip) {
    const ::CBlockIndex* const fork = pindexBeforeTip ? ::LastCommonAncestor(pindexBeforeTip, pindexNewTip) : nullptr;
    pending_events.push_back(PendingNotification{NotifyType::UpdatedBlockTip, pindexNewTip, fork,
                                                 IsInitialBlockDownload()});
  }

  DispatchNotifications(pending_events);
  CheckBlockIndex();
  return true;
}

std::optional<ChainstateManager::ActivateResult> ChainstateManager::ValidateReorg(const ::CBlockIndex* oldTip,
                                                                                  const ::CBlockIndex* newTip,
                                                                                  const ::CBlockIndex* fork) {
  if (!fork && oldTip) {
    LOG_CHAIN_ERROR("CRITICAL: No common ancestor - tip {} vs candidate {}", LogBlock(oldTip), LogBlock(newTip));
    EmitFatalError("No common ancestor between chains (database corruption)",
                                              "Node halted. Delete blockchain data and resync.");
    return ActivateResult::SYSTEM_ERROR;
  }


  // spec: rule:btcfinality
  if (m_finality_floor > 0 && fork && fork->nHeight < m_finality_floor
      && oldTip && oldTip->nHeight >= m_finality_floor) {
    if (newTip && newTip->nChainWork > oldTip->nChainWork &&
        (!m_floor_refused_branch || newTip->nChainWork > m_floor_refused_branch->work)) {
      m_floor_refused_branch = FloorRefusedBranch{
          newTip->GetBlockHash(),
          newTip->nHeight,
          fork->nHeight,
          newTip->nChainWork,
      };
    }
    LOG_CHAIN_ERROR("Refusing reorg below the Bitcoin-final floor: fork @ {} < floor {} — keeping tip {} over "
                    "candidate {}", fork->nHeight, m_finality_floor, LogBlock(oldTip), LogBlock(newTip));
    return ActivateResult::FLOOR_REFUSED;
  }
  return std::nullopt;
}

std::optional<ChainstateManager::ActivateResult> ChainstateManager::DisconnectToFork(
    const ::CBlockIndex* fork, std::vector<PendingNotification>& events, bool is_initial_download) {
  while (block_manager_.GetTip() && block_manager_.GetTip() != fork) {
    const ::CBlockIndex* tip = block_manager_.GetTip();
    if (!DisconnectTip(events, is_initial_download)) {
      LOG_CHAIN_ERROR("CRITICAL: DisconnectTip failed at height {}", tip->nHeight);
      EmitFatalError(fmt::format("DisconnectTip failed at height {}", tip->nHeight),
                                                "Failed to disconnect block. Node must shut down.");
      return ActivateResult::SYSTEM_ERROR;
    }
  }
  return std::nullopt;
}

std::optional<ChainstateManager::ActivateResult> ChainstateManager::ConnectFromFork(
    const ::CBlockIndex* fork, ::CBlockIndex* newTip, bool was_reorg,
    std::vector<PendingNotification>& events, bool is_initial_download) {
  std::vector<::CBlockIndex*> path;
  for (::CBlockIndex* p = newTip; p && p != fork; p = p->pprev) path.push_back(p);

  for (auto it = path.rbegin(); it != path.rend(); ++it) {
    const ConnectStatus cs = ConnectTip(*it, events, is_initial_download);
    if (cs == ConnectStatus::CONNECTED) continue;
    if (cs == ConnectStatus::ABORT_UNCOVERED) {
      m_coverage_pending.insert(*it);
      m_coverage_pending.insert(newTip);
      if (!was_reorg) return std::nullopt;
      m_coverage_stalled.insert(*it);
      m_coverage_stalled.insert(newTip);
      return ActivateResult::COVERAGE_STALLED_RETRY;
    }
    if (cs == ConnectStatus::ABORT_BODY_MISMATCH) {
      return ActivateResult::RECONSTRUCT_RETRY;
    }
    if (cs == ConnectStatus::INVALID) {
      if (!InvalidBlockFound(*it)) return ActivateResult::SYSTEM_ERROR;
      return ActivateResult::INVALID_RETRY;
    }
    LOG_CHAIN_ERROR("CRITICAL: ConnectTip failed (system) at height {}", (*it)->nHeight);
    EmitFatalError(fmt::format("ConnectTip failed at height {}", (*it)->nHeight),
                   "Failed to connect block. Node must shut down.");
    return ActivateResult::SYSTEM_ERROR;
  }
  return std::nullopt;
}

bool ChainstateManager::IsPreIndexRejected(const uint256& block_hash) const {
  AssertLockHeld(::cs_main);
  return m_preindex_rejects.count(block_hash) != 0;
}

void ChainstateManager::RememberPreIndexReject(const uint256& block_hash) {
  AssertLockHeld(::cs_main);
  if (block_hash.IsNull()) return;
  if (!m_preindex_rejects.insert(block_hash).second) return;
  m_preindex_reject_order.push_back(block_hash);
  while (m_preindex_reject_order.size() > kMaxPreIndexRejects) {
    m_preindex_rejects.erase(m_preindex_reject_order.front());
    m_preindex_reject_order.pop_front();
  }
}

void ChainstateManager::ForgetPreIndexReject(const uint256& block_hash) {
  AssertLockHeld(::cs_main);
  if (m_preindex_rejects.erase(block_hash) == 0) return;
  m_preindex_reject_order.erase(
      std::remove(m_preindex_reject_order.begin(), m_preindex_reject_order.end(), block_hash),
      m_preindex_reject_order.end());
}

bool ChainstateManager::MarkHeaderFailedOnStructuralReject(const uint256& block_hash) {
  if (HadFatalError()) {
    LOG_CHAIN_ERROR("MarkHeaderFailedOnStructuralReject: refusing after a latched fatal error");
    return false;
  }
  ::CBlockIndex* pindex = block_manager_.LookupBlockIndex(block_hash);
  if (!pindex) {
    RememberPreIndexReject(block_hash);
    return true;
  }
  return InvalidBlockFound(pindex);
}

bool ChainstateManager::InvalidBlockFound(::CBlockIndex* pindex) {
  if (!pindex) return true;
  IdxMarkFailed(pindex);
  active_tip_candidates_.Remove(pindex);
  LOG_CHAIN_ERROR("InvalidBlockFound: block {} marked invalid", LogBlock(pindex));

  ::CBlockIndex* heaviest_invalid = pindex;
  for (auto& [block_hash, block] : block_manager_.GetMutableBlockIndex()) {
    if (&block != pindex && block.GetAncestor(pindex->nHeight) == pindex) {
      if (!(block.nStatus & BLOCK_FAILED_VALID)) block.nStatus |= BLOCK_FAILED_VALID;
      active_tip_candidates_.Remove(&block);
      if (block.nChainWork > heaviest_invalid->nChainWork) heaviest_invalid = &block;
    }
  }
  if (pindex->pprev) TryAddBlockIndexCandidate(pindex->pprev);
  RecalculateBestHeader();
  InvalidChainFound(heaviest_invalid);

  const bool persisted = m_commit_sink->OnInvalidBlock(*pindex);
  if (!persisted) {
    LatchFatalError();
    LOG_CHAIN_ERROR("CRITICAL: InvalidBlockFound could not persist the FAILED mark for {} — aborting invalidation",
                    LogBlock(pindex));
  }
  return persisted;
}

void ChainstateManager::InvalidChainFound(::CBlockIndex* pindexNew) {
  AssertLockHeld(::cs_main);
  if (!pindexNew) return;
  if (!m_best_invalid || pindexNew->nChainWork > m_best_invalid->nChainWork) m_best_invalid = pindexNew;

  const ::CBlockIndex* tip = block_manager_.GetTip();
  LOG_CHAIN_ERROR("InvalidChainFound: invalid block={} height={} log2_work={:.6f}",
                  pindexNew->GetBlockHash().ToString().substr(0, 16), pindexNew->nHeight,
                  std::log(pindexNew->nChainWork.getdouble()) / std::log(2.0));
  if (HasLargeWorkInvalidFork()) {
    LOG_CHAIN_ERROR("WARNING: invalid chain (height={}, log2_work={:.6f}) is more than 6 blocks longer than "
                    "our best chain (height={}). Possible attack, DB corruption, or consensus incompatibility "
                    "with peers.", m_best_invalid->nHeight,
                    std::log(m_best_invalid->nChainWork.getdouble()) / std::log(2.0),
                    tip ? tip->nHeight : -1);
  }
}

bool ChainstateManager::HasLargeWorkInvalidFork() const {
  AssertLockHeld(::cs_main);
  const ::CBlockIndex* tip = block_manager_.GetTip();
  if (!m_best_invalid || !tip) return false;
  return m_best_invalid->nChainWork > tip->nChainWork + (GetBlockProof(*tip) * 6);
}

ChainstateManager::ActivateResult ChainstateManager::TrySwitchToNewTip(::CBlockIndex* pindexMostWork,
                                                                       std::vector<PendingNotification>& events,
                                                                       bool is_initial_download) {
  if (!pindexMostWork) return ActivateResult::OK;

  const ::CBlockIndex* pindexOldTip = block_manager_.GetTip();

  if (pindexOldTip == pindexMostWork) return ActivateResult::OK;
  if (pindexOldTip && pindexMostWork->nChainWork <= pindexOldTip->nChainWork) {
    LOG_CHAIN_TRACE("candidate {} has less or equal work than tip; skipping", LogBlock(pindexMostWork));
    return ActivateResult::OK;
  }

  const ::CBlockIndex* pindexFork = pindexOldTip ? ::LastCommonAncestor(pindexOldTip, pindexMostWork) : nullptr;
  if (auto err = ValidateReorg(pindexOldTip, pindexMostWork, pindexFork)) return *err;

  const bool is_reorg = pindexOldTip && pindexFork && pindexOldTip != pindexFork;
  const int disconnect_count = is_reorg ? (pindexOldTip->nHeight - pindexFork->nHeight) : 0;
  const int connect_count = pindexMostWork->nHeight - (pindexFork ? pindexFork->nHeight : -1);

  if (is_reorg) AddTipCandidate(const_cast<::CBlockIndex*>(pindexOldTip));

  if (auto err = DisconnectToFork(pindexFork, events, is_initial_download)) return *err;
  if (auto err = ConnectFromFork(pindexFork, pindexMostWork, is_reorg, events, is_initial_download)) return *err;

  UpdateIsInitialBlockDownload();

  if (is_reorg) {
    LOG_CHAIN_INFO("REORGANIZE: {} blocks disconnected, {} connected - old tip {}, new tip {}, fork @ {}",
                   disconnect_count, connect_count, LogBlock(pindexOldTip), LogBlock(pindexMostWork),
                   pindexFork->nHeight);
  } else {
    LOG_CHAIN_INFO("New best chain activated! Height: {}, Hash: {}, log2_work: {:.6f}", pindexMostWork->nHeight,
                   pindexMostWork->GetBlockHash().ToString().substr(0, 16),
                   std::log(pindexMostWork->nChainWork.getdouble()) / std::log(2.0));
  }

  PruneCandidates();
  return ActivateResult::OK;
}

const ::CBlockIndex* ChainstateManager::GetTip() const {
  AssertLockHeld(::cs_main);
  return block_manager_.GetTip();
}

int ChainstateManager::CoinIsLive(const uint8_t* commitment48) const {
  AssertLockHeld(::cs_main);
  assert(m_commit_sink && "ChainstateManager requires a commit sink (header-index-only mode retired)");
  return m_commit_sink->IsLive(commitment48);
}

const ::CBlockIndex* ChainstateManager::GetBestHeader() const {
  AssertLockHeld(::cs_main);
  return m_best_header;
}

void ChainstateManager::RecalculateBestHeader() {
  AssertLockHeld(::cs_main);
  m_best_header = nullptr;
  for (auto& [hash, pindex] : block_manager_.GetMutableBlockIndex()) {
    if (IdxFailed(&pindex)) continue;
    if (!m_best_header || pindex.nChainWork > m_best_header->nChainWork) m_best_header = &pindex;
  }
}

void ChainstateManager::SeedCandidatesAfterRecovery() {
  AssertLockHeld(::cs_main);
  active_tip_candidates_.Clear();
  m_coverage_latched.clear();
  const ::CChain& active = block_manager_.ActiveChain();
  for (int h = 0; h <= active.Height(); ++h) {
    const ::CBlockIndex* b = active[h];
    if (b && !IdxFailed(b)) m_coverage_latched.insert(b);
  }
  std::set<const ::CBlockIndex*> has_children;
  for (const auto& [hash, block] : block_manager_.GetBlockIndex())
    if (block.pprev && !IdxFailed(&block)) has_children.insert(block.pprev);
  for (auto& [hash, block] : block_manager_.GetMutableBlockIndex()) {
    if (has_children.find(&block) == has_children.end() && !IdxFailed(&block))
      AddTipCandidate(&block);
  }
  RecalculateBestHeader();
}

const ::CBlockIndex* ChainstateManager::LookupBlockIndex(const uint256& hash) const {
  AssertLockHeld(::cs_main);
  return block_manager_.LookupBlockIndex(hash);
}

CBlockLocator ChainstateManager::GetLocator(const ::CBlockIndex* pindex) const {
  AssertLockHeld(::cs_main);
  return pindex ? ::GetLocator(pindex) : ::GetLocator(block_manager_.ActiveChain().Tip());
}

bool ChainstateManager::IsOnActiveChain(const ::CBlockIndex* pindex) const {
  AssertLockHeld(::cs_main);
  return pindex && block_manager_.ActiveChain().Contains(*pindex);
}

const ::CBlockIndex* ChainstateManager::GetBlockAtHeight(int height) const {
  AssertLockHeld(::cs_main);
  if (height < 0 || height > block_manager_.ActiveChain().Height()) return nullptr;
  return block_manager_.ActiveChain()[height];
}

bool ChainstateManager::PassesCoverageGate(const ::CBlockIndex& pindex) const {
  AssertLockHeld(::cs_main);
  if (!coverage_gate_) return true;
  if (m_coverage_latched.count(&pindex) != 0) return true;
  return coverage_gate_(pindex);
}

ChainstateManager::ConnectStatus ChainstateManager::ConnectTip(::CBlockIndex* pindexNew,
                                                               std::vector<PendingNotification>& events,
                                                               bool is_initial_download) {
  if (HadFatalError()) {
    LOG_CHAIN_ERROR("ConnectTip: refusing connect after a latched fatal error");
    return ConnectStatus::FATAL;
  }
  if (!pindexNew) {
    LOG_CHAIN_ERROR("ConnectTip: null block index");
    return ConnectStatus::FATAL;
  }
  assert(pindexNew->pprev == block_manager_.GetTip());

  LOG_CHAIN_TRACE("ConnectTip: connecting block height={} hash={}", pindexNew->nHeight,
                  pindexNew->GetBlockHash().ToString().substr(0, 16));

  assert(m_commit_sink && "ChainstateManager requires a commit sink (header-index-only mode retired)");
  try {
    assert(m_commit_sink->HasConnectableBody(*pindexNew) &&
           "ConnectTip on a candidate with no staged/persisted body — see TryAddBlockIndexCandidate contract");
    if (!m_commit_sink->HasConnectableBody(*pindexNew)) {
      LOG_CHAIN_ERROR("ConnectTip: body-less candidate reached connect at height {} — broken admission invariant, "
                      "HALTING rather than condemning a possibly-valid block as empty-payload STATE_MISMATCH",
                      pindexNew->nHeight);
      return ConnectStatus::FATAL;
    }
    // spec: rule:aggproof
    if (!PassesCoverageGate(*pindexNew)) {
      LOG_CHAIN_DEBUG("ConnectTip: block {} at height {} not yet covered by an aggregate — withholding "
                      "(halt, NOT invalid)", pindexNew->GetBlockHash().ToString().substr(0, 16), pindexNew->nHeight);
      return ConnectStatus::ABORT_UNCOVERED;
    }
    if (anchor_checkpoint_gate_ && !anchor_checkpoint_gate_(*pindexNew)) {
      LOG_CHAIN_ERROR("ConnectTip: block at height {} fails the weak-subjectivity checkpoint "
                      "(root_at(the checkpoint height) != the checkpoint root) hash {} — refusing this chain", pindexNew->nHeight,
                      pindexNew->GetBlockHash().ToString().substr(0, 16));
      return ConnectStatus::INVALID;
    }
    const auto cr = m_commit_sink->OnConnect(*pindexNew);
    // EXHAUSTIVE: no default case, so -Wswitch flags any new IStateCommitSink::Result value.
    switch (cr) {
    case IStateCommitSink::Result::COMMITTED:
      break;
    case IStateCommitSink::Result::REJECT_INVALID:
      LOG_CHAIN_ERROR("ConnectTip: block invalid (state-root/signature) at height {} hash {}",
                      pindexNew->nHeight, pindexNew->GetBlockHash().ToString().substr(0, 16));
      return ConnectStatus::INVALID;
    case IStateCommitSink::Result::ENGINE_POISONED:
      LOG_CHAIN_ERROR("ConnectTip: coin state poisoned at height {} hash {}",
                      pindexNew->nHeight, pindexNew->GetBlockHash().ToString().substr(0, 16));
      return ConnectStatus::FATAL;
    case IStateCommitSink::Result::BODY_MISMATCH:
      LOG_CHAIN_ERROR("ConnectTip: stored body does not reproduce header at height {} hash {} — PARKING "
                      "(not condemning: the body may be tampered/wrong; the header is PoW-valid). CS-H2.",
                      pindexNew->nHeight, pindexNew->GetBlockHash().ToString().substr(0, 16));
      m_reconstruct_failed.insert(pindexNew);
      return ConnectStatus::ABORT_BODY_MISMATCH;
    }
    if (cr != IStateCommitSink::Result::COMMITTED) {
      LOG_CHAIN_ERROR("ConnectTip: unexpected commit sink result ({}) at height {} hash {} — HALTING",
                      static_cast<int>(cr), pindexNew->nHeight, pindexNew->GetBlockHash().ToString().substr(0, 16));
      return ConnectStatus::FATAL;
    }
    IdxRaiseFullyValid(pindexNew);
    m_coverage_latched.insert(pindexNew);
    m_coverage_pending.erase(pindexNew);
  } catch (const std::exception& e) {
    LOG_CHAIN_ERROR("ConnectTip: uncaught exception at height {} hash {} ({}) — HALTING",
                    pindexNew->nHeight, pindexNew->GetBlockHash().ToString().substr(0, 16), e.what());
    return ConnectStatus::FATAL;
  } catch (...) {
    LOG_CHAIN_ERROR("ConnectTip: uncaught unknown exception at height {} hash {} — HALTING",
                    pindexNew->nHeight, pindexNew->GetBlockHash().ToString().substr(0, 16));
    return ConnectStatus::FATAL;
  }

  block_manager_.SetActiveTip(*pindexNew);

  const std::string best_hash = pindexNew->GetBlockHash().ToString().substr(0, 16);
  const double log2_work = std::log(pindexNew->nChainWork.getdouble()) / std::log(2.0);
  const std::string date_str = FormatISO8601DateTime(pindexNew->GetBlockTime());
  const uint32_t version = static_cast<uint32_t>(pindexNew->nVersion);
  LOG_CHAIN_INFO("UpdateTip: new best={} height={} version=0x{:08x} log2_work={:.6f} date='{}' (in IBD={})", best_hash,
                 pindexNew->nHeight, version, log2_work, date_str, is_initial_download ? "true" : "false");

  events.push_back(PendingNotification{NotifyType::BlockConnected, pindexNew, nullptr, is_initial_download});
  return ConnectStatus::CONNECTED;
}

bool ChainstateManager::DisconnectTip(std::vector<PendingNotification>& events, bool is_initial_download) {
  if (HadFatalError()) {
    LOG_CHAIN_ERROR("DisconnectTip: refusing disconnect after a latched fatal error");
    return false;
  }
  ::CBlockIndex* pindexDelete = block_manager_.GetTip();
  assert(pindexDelete);
  assert(pindexDelete->pprev);
  if (!pindexDelete || !pindexDelete->pprev) {
    LOG_CHAIN_ERROR("DisconnectTip: invalid tip state (no tip, or attempt to disconnect genesis)");
    return false;
  }

  LOG_CHAIN_TRACE("DisconnectTip: disconnecting block height={} hash={}", pindexDelete->nHeight,
                  pindexDelete->GetBlockHash().ToString().substr(0, 16));

  assert(m_commit_sink && "ChainstateManager requires a commit sink (header-index-only mode retired)");
  try {
    const auto cr = m_commit_sink->OnDisconnect(*pindexDelete);
    if (cr != IStateCommitSink::Result::COMMITTED) {
      LOG_CHAIN_ERROR("DisconnectTip: state revert refused (result={}) at height {} hash {}", static_cast<int>(cr),
                      pindexDelete->nHeight, pindexDelete->GetBlockHash().ToString().substr(0, 16));
      return false;
    }
  } catch (const std::exception& e) {
    LOG_CHAIN_ERROR("DisconnectTip: uncaught exception at height {} hash {} ({}) — HALTING",
                    pindexDelete->nHeight, pindexDelete->GetBlockHash().ToString().substr(0, 16), e.what());
    return false;
  } catch (...) {
    LOG_CHAIN_ERROR("DisconnectTip: uncaught unknown exception at height {} hash {} — HALTING",
                    pindexDelete->nHeight, pindexDelete->GetBlockHash().ToString().substr(0, 16));
    return false;
  }

  block_manager_.SetActiveTip(*pindexDelete->pprev);
  events.push_back(PendingNotification{NotifyType::BlockDisconnected, pindexDelete, nullptr, is_initial_download});
  return true;
}

void ChainstateManager::ReconsiderCoverage() {
  AssertLockHeld(::cs_main);
  m_reconsider_coverage_calls.fetch_add(1, std::memory_order_relaxed);
  if (!coverage_gate_) return;
  std::vector<::CBlockIndex*> pending;
  pending.reserve(m_coverage_pending.size() + m_coverage_stalled.size());
  for (::CBlockIndex* p : m_coverage_pending) pending.push_back(p);
  for (const ::CBlockIndex* p : m_coverage_stalled) pending.push_back(const_cast<::CBlockIndex*>(p));
  m_coverage_pending.clear();
  for (::CBlockIndex* p : pending) {
    TryAddBlockIndexCandidate(p);
  }
}

void ChainstateManager::TryAddBlockIndexCandidate(::CBlockIndex* pindex) {
  AssertLockHeld(::cs_main);
  if (!pindex || !IdxValidTree(pindex) || pindex->nChainWork == arith_uint256(0)) return;
  if (m_commit_sink && !m_commit_sink->HasConnectableBody(*pindex)) return;
  const ::CBlockIndex* tip = block_manager_.GetTip();
  if (tip && CBlockIndexWorkComparator()(pindex, const_cast<::CBlockIndex*>(tip))) return;
  // spec: rule:aggproof
  if (!PassesCoverageGate(*pindex)) {
    m_coverage_pending.insert(pindex);
    return;
  }
  m_coverage_pending.erase(pindex);
  AddTipCandidate(pindex);
}

void ChainstateManager::AddTipCandidate(::CBlockIndex* pindex) {
  AssertLockHeld(::cs_main);
  if (!pindex) return;
  active_tip_candidates_.Add(pindex);
}

void ChainstateManager::ReceivedBlockTransactions(::CBlockIndex* pindexNew, unsigned int nTx) {
  AssertLockHeld(::cs_main);
  if (!pindexNew) return;
  pindexNew->nTx = nTx;
  assert(ArrivingCountIsUnsetOrCorrect(pindexNew));

  if (pindexNew->pprev == nullptr || pindexNew->pprev->HaveNumChainTxs()) {
    std::deque<::CBlockIndex*> queue;
    queue.push_back(pindexNew);
    while (!queue.empty()) {
      ::CBlockIndex* pindex = queue.front();
      queue.pop_front();
      assert(ArrivingCountIsUnsetOrCorrect(pindex));
      pindex->m_chain_tx_count = (pindex->pprev ? pindex->pprev->m_chain_tx_count : 0) + pindex->nTx;
      TryAddBlockIndexCandidate(pindex);
      std::pair<std::multimap<::CBlockIndex*, ::CBlockIndex*>::iterator,
                std::multimap<::CBlockIndex*, ::CBlockIndex*>::iterator>
          range = m_blocks_unlinked.equal_range(pindex);
      while (range.first != range.second) {
        std::multimap<::CBlockIndex*, ::CBlockIndex*>::iterator it = range.first;
        queue.push_back(it->second);
        ++range.first;
        m_blocks_unlinked.erase(it);
      }
      auto srange = m_counted_bodyless_strand.equal_range(pindex);
      while (srange.first != srange.second) {
        std::multimap<::CBlockIndex*, ::CBlockIndex*>::iterator it = srange.first;
        queue.push_back(it->second);
        ++srange.first;
        m_counted_bodyless_strand.erase(it);
      }
    }
  } else if (IdxValidTree(pindexNew->pprev)) {
    m_blocks_unlinked.insert(std::make_pair(pindexNew->pprev, pindexNew));
  }
}

bool ChainstateManager::IsInitialBlockDownload() const {
  return !m_cached_finished_ibd.load(std::memory_order_acquire);
}

void ChainstateManager::UpdateIsInitialBlockDownload() {
  AssertLockHeld(::cs_main);
  if (m_cached_finished_ibd.load(std::memory_order_acquire)) return;

  const ::CBlockIndex* tip = GetTip();
  if (!tip || tip->nHeight == 0) return;
  const int64_t now = GetTime<std::chrono::seconds>().count();
  if (tip->nTime < now - IBD_STALE_TIP_SECONDS) return;
  if (tip->nChainWork < UintToArith256(params_.GetConsensus().nMinimumChainWork)) return;

  LOG_CHAIN_INFO("leaving IBD (latching to false)");
  m_cached_finished_ibd.store(true, std::memory_order_release);
}

bool ChainstateManager::Initialize(const ::CBlockHeader& genesis_header) {
  AssertLockHeld(::cs_main);

  if (!block_manager_.Initialize(genesis_header)) return false;

  ::CBlockIndex* genesis = block_manager_.GetTip();
  if (genesis) {
    [[maybe_unused]] bool changed = IdxRaiseTree(genesis);
    m_coverage_latched.insert(genesis);
    AddTipCandidate(genesis);
    m_best_header = genesis;
    LOG_CHAIN_TRACE("initialized with genesis as candidate: height={}, hash={}", genesis->nHeight,
                    genesis->GetBlockHash().ToString().substr(0, 16));
  }
  return true;
}

size_t ChainstateManager::GetBlockCount() const {
  AssertLockHeld(::cs_main);
  return block_manager_.GetBlockCount();
}

int ChainstateManager::GetChainHeight() const {
  AssertLockHeld(::cs_main);
  return block_manager_.ActiveChain().Height();
}

std::vector<ChainstateManager::ChainTip> ChainstateManager::GetChainTips() const {
  AssertLockHeld(::cs_main);

  std::vector<ChainTip> tips;
  const auto& active_chain = block_manager_.ActiveChain();
  const auto* active_tip = active_chain.Tip();
  if (!active_tip) return tips;

  std::set<const ::CBlockIndex*> stale_blocks;
  std::set<const ::CBlockIndex*> has_children;

  for (const auto& [hash, block_index] : block_manager_.GetBlockIndex()) {
    if (!active_chain.Contains(block_index)) {
      stale_blocks.insert(&block_index);
      if (block_index.pprev) has_children.insert(block_index.pprev);
    }
  }

  std::vector<const ::CBlockIndex*> tip_indices;
  for (const auto* block : stale_blocks) {
    if (has_children.find(block) == has_children.end()) tip_indices.push_back(block);
  }
  tip_indices.push_back(active_tip);

  std::sort(tip_indices.begin(), tip_indices.end(),
            [](const ::CBlockIndex* a, const ::CBlockIndex* b) { return a->nHeight > b->nHeight; });

  for (const auto* pindex : tip_indices) {
    ChainTip tip;
    tip.height = pindex->nHeight;
    tip.hash = pindex->GetBlockHash();

    if (active_chain.Contains(*pindex)) {
      tip.branchlen = 0;
      tip.status = ChainTip::Status::ACTIVE;
    } else {
      const auto* fork = active_chain.FindFork(*pindex);
      tip.branchlen = fork ? (pindex->nHeight - fork->nHeight) : pindex->nHeight;
      if (IdxFailed(pindex)) {
        tip.status = ChainTip::Status::INVALID;
      } else if (!pindex->HaveNumChainTxs()) {
        tip.status = ChainTip::Status::HEADERS_ONLY;
      } else if (pindex->IsValid(BLOCK_VALID_SCRIPTS)) {
        tip.status = ChainTip::Status::VALID_FORK;
      } else if (pindex->IsValid(BLOCK_VALID_TREE)) {
        tip.status = ChainTip::Status::VALID_HEADERS;
      } else {
        tip.status = ChainTip::Status::UNKNOWN;
      }
    }
    tips.push_back(tip);
  }
  return tips;
}

bool ChainstateManager::CheckHeadersPoW(const std::vector<::CBlockHeader>& headers) const {
  if (test_skip_pow_checks_.load(std::memory_order_acquire)) return true;
  return specie::validation::CheckHeadersPoW(headers, params_);
}

bool ChainstateManager::CheckProofOfWork(const ::CBlockHeader& header, specie::crypto::POWVerifyMode mode) const {
  if (test_skip_pow_checks_.load(std::memory_order_acquire)) return true;
  return specie::consensus::CheckProofOfWork(header, header.nBits, params_, mode);
}

bool ChainstateManager::CheckBlockHeaderWrapper(const ::CBlockHeader& header,
                                                specie::validation::ValidationState& state) const {
  if (test_skip_pow_checks_.load(std::memory_order_acquire)) return specie::validation::CheckBlockHeaderFields(header, params_, state);
  return specie::validation::CheckBlockHeader(header, params_, state);
}

bool ChainstateManager::ContextualCheckBlockHeaderWrapper(const ::CBlockHeader& header,
                                                          const ::CBlockIndex* pindexPrev, int64_t adjusted_time,
                                                          specie::validation::ValidationState& state) const {
  return specie::chainstate::ContextualCheckBlockHeader(header, pindexPrev, params_, adjusted_time, state);
}

bool ChainstateManager::InvalidateBlock(const uint256& hash) {
  AssertLockHeld(::cs_main);
  if (HadFatalError()) {
    LOG_CHAIN_ERROR("InvalidateBlock: refusing invalidation after a latched fatal error");
    return false;
  }
  std::vector<PendingNotification> events;
  const bool is_initial_download = IsInitialBlockDownload();

  ::CBlockIndex* pindex = block_manager_.LookupBlockIndex(hash);
  if (!pindex) {
    LOG_CHAIN_ERROR("InvalidateBlock: block {} not found", hash.ToString());
    return false;
  }
  if (pindex->nHeight == 0) {
    LOG_CHAIN_ERROR("InvalidateBlock: cannot invalidate genesis block");
    return false;
  }
  if (m_finality_floor > 0 && pindex->nHeight <= m_finality_floor) {
    LOG_CHAIN_ERROR("InvalidateBlock: REFUSING to invalidate {} at height {} — at/below the Bitcoin-final "
                    "floor {} (that history is anchor-final; invalidating it would wedge this node off the "
                    "chain it claims finality against)",
                    hash.ToString().substr(0, 16), pindex->nHeight, m_finality_floor);
    return false;
  }

  LOG_CHAIN_INFO("InvalidateBlock: {} at height {}", hash.ToString().substr(0, 16), pindex->nHeight);

  std::vector<::CBlockIndex*> fork_candidates;
  for (auto& [block_hash, block] : block_manager_.GetMutableBlockIndex()) {
    if (!block_manager_.ActiveChain().Contains(block) && pindex->pprev &&
        block.nChainWork >= pindex->pprev->nChainWork && IdxValidTree(&block)) {
      fork_candidates.push_back(&block);
    }
  }

  IdxMarkFailed(pindex);
  if (!m_commit_sink->OnInvalidBlock(*pindex)) {
    LatchFatalError();
    LOG_CHAIN_ERROR("CRITICAL: InvalidateBlock could not persist the FAILED mark for {} — halting before any tip move",
                    hash.ToString());
    return false;
  }

  while (block_manager_.ActiveChain().Contains(*pindex)) {
    ::CBlockIndex* tip = block_manager_.GetTip();
    if (!tip) break;
    if (!DisconnectTip(events, is_initial_download)) {
      LOG_CHAIN_ERROR("CRITICAL: InvalidateBlock DisconnectTip failed at height {}", tip->nHeight);
      EmitFatalError(fmt::format("InvalidateBlock: DisconnectTip failed at height {}", tip->nHeight),
                                 "Failed to disconnect block. Node must shut down.");
      return false;
    }
    active_tip_candidates_.Remove(tip);
    if (tip->pprev) AddTipCandidate(tip->pprev);
  }

  if (block_manager_.ActiveChain().Contains(*pindex)) {
    LOG_CHAIN_ERROR("InvalidateBlock: block still in active chain after disconnect");
    return false;
  }

  active_tip_candidates_.Remove(pindex);

  size_t descendant_count = 0;
  ::CBlockIndex* heaviest_invalid = pindex;
  for (auto& [block_hash, block] : block_manager_.GetMutableBlockIndex()) {
    if (&block != pindex && block.GetAncestor(pindex->nHeight) == pindex) {
      IdxMarkFailed(&block);
      active_tip_candidates_.Remove(&block);
      if (block.nChainWork > heaviest_invalid->nChainWork) heaviest_invalid = &block;
      descendant_count++;
    }
  }
  InvalidChainFound(heaviest_invalid);

  for (::CBlockIndex* candidate : fork_candidates) TryAddBlockIndexCandidate(candidate);

  LOG_CHAIN_INFO("InvalidateBlock: invalidated {} descendants, {} fork candidates", descendant_count,
                 fork_candidates.size());

  RecalculateBestHeader();

  DispatchNotifications(events);
  CheckBlockIndex();
  return true;
}

bool ChainstateManager::TestDisconnectToHeightNoReactivate(int height) {
  AssertLockHeld(::cs_main);
  std::vector<PendingNotification> events;
  while (block_manager_.GetTip() && block_manager_.GetTip()->nHeight > height) {
    ::CBlockIndex* leaving = block_manager_.GetTip();
    if (!DisconnectTip(events, false)) return false;
    AddTipCandidate(leaving);
  }
  DispatchNotifications(events);
  return true;
}

bool ChainstateManager::TestPersistFailedNoDisconnect(const uint256& hash) {
  AssertLockHeld(::cs_main);
  ::CBlockIndex* pindex = block_manager_.LookupBlockIndex(hash);
  if (!pindex) return false;
  IdxMarkFailed(pindex);
  if (m_commit_sink) (void)m_commit_sink->OnInvalidBlock(*pindex);
  return true;
}

bool ChainstateManager::ReconsiderBlock(const uint256& hash) {
  AssertLockHeld(::cs_main);
  if (HadFatalError()) {
    LOG_CHAIN_ERROR("ReconsiderBlock: refusing reconsider after a latched fatal error");
    return false;
  }
  ForgetPreIndexReject(hash);
  ::CBlockIndex* pindex = block_manager_.LookupBlockIndex(hash);
  if (!pindex) {
    LOG_CHAIN_ERROR("ReconsiderBlock: block {} not found", hash.ToString());
    return false;
  }
  const int nHeight = pindex->nHeight;
  assert(m_commit_sink && "ChainstateManager requires a commit sink (header-index-only mode retired)");

  size_t reconsidered = 0;
  for (auto& [block_hash, block] : block_manager_.GetMutableBlockIndex()) {
    if (IdxFailed(&block) && block.GetAncestor(nHeight) == pindex) {
      block.nStatus &= ~(BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD);
      if (!m_commit_sink->OnReconsiderBlock(block)) {
        LatchFatalError();
        return false;
      }
      TryAddBlockIndexCandidate(&block);
      if (&block == m_best_invalid) m_best_invalid = nullptr;
      reconsidered++;
    }
  }
  for (::CBlockIndex* p = pindex; p != nullptr; p = p->pprev) {
    if (IdxFailed(p)) {
      p->nStatus &= ~(BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD);
      if (!m_commit_sink->OnReconsiderBlock(*p)) {
        LatchFatalError();
        return false;
      }
      TryAddBlockIndexCandidate(p);
      if (p == m_best_invalid) m_best_invalid = nullptr;
    }
  }

  for (auto& [block_hash, block] : block_manager_.GetMutableBlockIndex()) {
    if (block.GetAncestor(nHeight) != pindex) continue;
    const bool was_parked = m_reconstruct_failed.erase(&block) > 0;
    TryAddBlockIndexCandidate(&block);
    if (was_parked) reconsidered++;
  }
  ::CBlockIndex* shallowest_unparked = nullptr;
  for (::CBlockIndex* p = pindex; p != nullptr; p = p->pprev) {
    const bool was_parked = m_reconstruct_failed.erase(p) > 0;
    TryAddBlockIndexCandidate(p);
    if (was_parked) { reconsidered++; shallowest_unparked = p; }
  }
  if (shallowest_unparked) {
    const int h0 = shallowest_unparked->nHeight;
    for (auto& [block_hash, block] : block_manager_.GetMutableBlockIndex()) {
      if (block.GetAncestor(h0) == shallowest_unparked) TryAddBlockIndexCandidate(&block);
    }
  }

  LOG_CHAIN_INFO("ReconsiderBlock: {} at height {} — cleared {} blocks", hash.ToString().substr(0, 16),
                 nHeight, reconsidered);
  RecalculateBestHeader();
  CheckBlockIndex();
  return true;
}

void ChainstateManager::TestSetSkipPoWChecks(bool enabled) {
  if (params_.GetChainType() != uc::ChainType::REGTEST) {
    throw std::runtime_error("PoW skip is only allowed in regtest mode");
  }
  test_skip_pow_checks_.store(enabled, std::memory_order_release);
}

bool ChainstateManager::TestGetSkipPoWChecks() const {
  return test_skip_pow_checks_.load(std::memory_order_acquire);
}

void ChainstateManager::TestSetSkipContextualChecks(bool enabled) {
  if (params_.GetChainType() != uc::ChainType::REGTEST) {
    throw std::runtime_error("contextual-check skip is only allowed in regtest mode");
  }
  test_skip_contextual_checks_.store(enabled, std::memory_order_release);
}

void ChainstateManager::TestJumpOutOfIbd() {
  if (params_.GetChainType() != uc::ChainType::REGTEST) {
    throw std::runtime_error("forcing the IBD latch is only allowed in regtest mode");
  }
  m_cached_finished_ibd.store(true, std::memory_order_release);
}

void ChainstateManager::TestResetIbd() {
  if (params_.GetChainType() != uc::ChainType::REGTEST) {
    throw std::runtime_error("resetting the IBD latch is only allowed in regtest mode");
  }
  m_cached_finished_ibd.store(false, std::memory_order_release);
}

size_t ChainstateManager::DebugCandidateCount() const {
  AssertLockHeld(::cs_main);
  return active_tip_candidates_.Size();
}

std::vector<uint256> ChainstateManager::DebugCandidateHashes() const {
  AssertLockHeld(::cs_main);
  std::vector<uint256> result;
  result.reserve(active_tip_candidates_.Size());
  for (const ::CBlockIndex* pindex : active_tip_candidates_.All()) result.push_back(pindex->GetBlockHash());
  return result;
}

specie::chainstate::AdmissionVerdict ChainstateManager::AdmissionVerdictFor(const ::CBlockIndex* pindex) {
  AssertLockHeld(::cs_main);
  using V = specie::chainstate::AdmissionVerdict;
  if (!m_commit_sink) return V::MATCH;
  if (m_admission_matched.count(pindex)) return V::MATCH;
  const V v = m_commit_sink->VerifyRootsForAdmission(*const_cast<::CBlockIndex*>(pindex));
  if (v == V::MATCH) m_admission_matched.insert(pindex);
  return v;
}

::CBlockIndex* ChainstateManager::FindMostWorkCandidate() {
  AssertLockHeld(::cs_main);
  // spec: rule:btcfinality, rule:forkchoice
  const ::CBlockIndex* const tip = block_manager_.GetTip();
  std::set<const ::CBlockIndex*> skipped_deferred;
  std::set<const ::CBlockIndex*> stripped;
  const auto reoffer_interior = [&](::CBlockIndex* start) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
    for (::CBlockIndex* anc = start; anc && !block_manager_.ActiveChain().Contains(*anc); anc = anc->pprev) {
      if (tip && anc->nChainWork <= tip->nChainWork) break;
      if (stripped.count(anc) || skipped_deferred.count(anc)) break;
      if (!IdxValidTree(anc) || anc->nChainWork == arith_uint256(0)) continue;
      if (m_commit_sink && !m_commit_sink->HasConnectableBody(*anc)) continue;
      if (!PassesCoverageGate(*anc)) {
        m_coverage_pending.insert(anc);
        continue;
      }
      if (m_reconstruct_failed.count(anc) != 0) {
        stripped.insert(anc);
        continue;
      }
      if (m_coverage_stalled.count(anc) != 0) {
        m_coverage_pending.insert(anc);
        stripped.insert(anc);
        continue;
      }
      TryAddBlockIndexCandidate(anc);
      break;
    }
  };
  do {
    ::CBlockIndex* pindexNew = nullptr;
    for (auto it = active_tip_candidates_.All().rbegin(); it != active_tip_candidates_.All().rend(); ++it) {
      if (skipped_deferred.count(*it)) continue;
      pindexNew = *it;
      break;
    }
    if (!pindexNew) return nullptr;
    bool fInvalidAncestor = false;
    bool fDeferBranch = false;
    for (::CBlockIndex* pindexTest = pindexNew;
         pindexTest && !block_manager_.ActiveChain().Contains(*pindexTest);
         pindexTest = pindexTest->pprev) {
      const bool fFailedChain = (pindexTest->nStatus & BLOCK_FAILED_VALID) != 0;
      const bool fMissingData = m_commit_sink && !m_commit_sink->HasConnectableBody(*pindexTest);
      // spec: rule:aggproof
      const bool fUncovered   = !PassesCoverageGate(*pindexTest);
      const bool fReconstructFailed = m_reconstruct_failed.count(pindexTest) != 0;
      const bool fCoverageStalled = m_coverage_stalled.count(pindexTest) != 0;
      if (!fFailedChain && !fMissingData && !fUncovered && !fReconstructFailed && !fCoverageStalled
          && AdmissionVerdictFor(pindexTest) != specie::chainstate::AdmissionVerdict::MATCH) {
        skipped_deferred.insert(pindexNew);
        if (pindexTest != pindexNew) skipped_deferred.insert(pindexTest);
        reoffer_interior(pindexTest->pprev);
        fDeferBranch = true;
        break;
      }
      if (fFailedChain || fMissingData || fUncovered || fReconstructFailed || fCoverageStalled) {
        if (fFailedChain && (!m_best_invalid || pindexNew->nChainWork > m_best_invalid->nChainWork))
          m_best_invalid = pindexNew;
        const bool record_coverage_pending = (fUncovered || fCoverageStalled) && !fFailedChain && !fMissingData;
        for (::CBlockIndex* pindexFailed = pindexNew; pindexFailed != pindexTest; pindexFailed = pindexFailed->pprev) {
          if ((fMissingData || fUncovered) && !fFailedChain && pindexFailed->pprev) {
            if (!pindexFailed->pprev->HaveNumChainTxs())
              m_blocks_unlinked.insert(std::make_pair(pindexFailed->pprev, pindexFailed));
            else if (m_commit_sink && !m_commit_sink->HasConnectableBody(*pindexFailed->pprev))
              m_counted_bodyless_strand.insert(std::make_pair(pindexFailed->pprev, pindexFailed));
          }
          if (record_coverage_pending) m_coverage_pending.insert(pindexFailed);
          stripped.insert(pindexFailed);
          active_tip_candidates_.Remove(pindexFailed);
        }
        if (record_coverage_pending) m_coverage_pending.insert(pindexTest);
        stripped.insert(pindexTest);
        active_tip_candidates_.Remove(pindexTest);
        reoffer_interior(pindexTest->pprev);
        fInvalidAncestor = true;
        break;
      }
    }
    if (fDeferBranch) continue;
    if (!fInvalidAncestor) return pindexNew;
  } while (true);
}

void ChainstateManager::PruneCandidates() {
  const ::CBlockIndex* tip = block_manager_.GetTip();
  active_tip_candidates_.RemoveWorseThan(tip);
  std::vector<::CBlockIndex*> failed;
  for (::CBlockIndex* pindex : active_tip_candidates_.All())
    if (IdxFailed(pindex)) failed.push_back(pindex);
  for (::CBlockIndex* pindex : failed) active_tip_candidates_.Remove(pindex);
  for (auto it = m_coverage_pending.begin(); it != m_coverage_pending.end();) {
    ::CBlockIndex* p = *it;
    if (IdxFailed(p) || (tip && CBlockIndexWorkComparator()(p, const_cast<::CBlockIndex*>(tip))))
      it = m_coverage_pending.erase(it);
    else
      ++it;
  }
}


}
