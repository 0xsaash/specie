// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Defines the shim ChainstateManager and Chainstate that net_processing.cpp links against, bridging
// them to the live specie::chainstate::ChainstateManager and the node's BlockManager shim.
// This is the only translation unit where the shim types (292-byte-CBlock view) and the live
// chainstate types meet; net_processing sees only a forward declaration of the live manager.
// ProcessNewBlock rebuilds the Specie block bytes (292-byte header followed by the opaque body) and
// feeds the live connect path through the block submitter. ProcessTransaction and ProcessNewPackage
// are unused stubs, since Specie tx relay goes through the txmempool SpecieBridge.

#include <validation.h>
#include <validationinterface.h>
#include <node/blockstorage.h>
#include <kernel/cs_main.h>
#include <chain.h>
#include <arith_uint256.h>

#include <chainstate/chainstate_manager.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/validation.hpp>

#include <limits>
#include <span>
#include <utility>
#include <vector>

namespace {
const specie::chainstate::ChainParams* g_live_params = nullptr;
specie::chainstate::ChainstateManager* g_live_manager = nullptr;

struct SpecieChainParams final : public CChainParams {
  explicit SpecieChainParams(const specie::chainstate::ChainParams& live,
                             std::optional<MessageStartChars> magic_override = std::nullopt) {
    const auto& lc = live.GetConsensus();
    consensus.nPowTargetSpacing = lc.nPowTargetSpacing;
    consensus.SegwitHeight = std::numeric_limits<int>::max();
    m_headers_sync_params.commitment_period = 600;
    m_headers_sync_params.redownload_buffer_size = 14308;
    switch (live.GetChainType()) {
    case specie::chainstate::ChainType::MAIN:
      m_chain_type = ChainType::MAIN;
      break;
    case specie::chainstate::ChainType::TESTNET:
      m_chain_type = ChainType::TESTNET;
      break;
    case specie::chainstate::ChainType::REGTEST:
      m_chain_type = ChainType::REGTEST;
      break;
    }
    nDefaultPort = live.GetDefaultPort();
    if (magic_override) {
      pchMessageStart = *magic_override;
    } else {
      const uint32_t magic = live.GetNetworkMagic();
      pchMessageStart = {static_cast<uint8_t>(magic >> 24),
                         static_cast<uint8_t>(magic >> 16),
                         static_cast<uint8_t>(magic >> 8),
                         static_cast<uint8_t>(magic)};
    }
  }
};
}

// Builds the shell CChainParams (wire magic, port, headers-sync bounds) from the live params.
std::unique_ptr<CChainParams> MakeSpecieChainParams(const specie::chainstate::ChainParams& live,
                                                    std::optional<MessageStartChars> magic_override) {
  return std::unique_ptr<CChainParams>(new SpecieChainParams(live, magic_override));
}

ChainstateManager::ChainstateManager(specie::chainstate::ChainstateManager& live, node::BlockManager& blockman)
    : m_blockman(blockman), m_live(&live) {
  m_prev_live_manager = g_live_manager;
  m_prev_live_params = g_live_params;
  g_live_manager = &live;
  g_live_params = &live.GetParams();
  m_params_shell = MakeSpecieChainParams(live.GetParams());
  m_min_chain_work = UintToArith256(live.GetParams().GetConsensus().nMinimumChainWork);
  LOCK(::cs_main);
  m_best_header = const_cast<CBlockIndex*>(live.GetBestHeader());
  m_active = std::make_unique<Chainstate>(*this, const_cast<CChain&>(live.ActiveChain()));
}

ChainstateManager::~ChainstateManager() {
  if (g_live_manager == m_live) {
    g_live_manager = m_prev_live_manager;
    g_live_params = m_prev_live_params;
  }
}

RecursiveMutex& ChainstateManager::GetMutex() const {
  return ::cs_main;
}
const CChainParams& ChainstateManager::GetParams() const {
  return *m_params_shell;
}
const Consensus::Params& ChainstateManager::GetConsensus() const {
  return m_params_shell->GetConsensus();
}
const arith_uint256& ChainstateManager::MinimumChainWork() const {
  return m_min_chain_work;
}
bool ChainstateManager::IsInitialBlockDownload() const {
  return m_live->IsInitialBlockDownload();
}
void ChainstateManager::JumpOutOfIbd() {
  m_live->TestJumpOutOfIbd();
}
void ChainstateManager::ResetIbd() {
  m_live->TestResetIbd();
}

// Accepts peer headers into the live block index; refuses when min_pow_checked is false.
bool ChainstateManager::ProcessNewBlockHeaders(std::span<const CBlockHeader> headers,
                                               bool min_pow_checked,
                                               BlockValidationState& state,
                                               const CBlockIndex** ppindex) {
  // A header chain the anti-DoS gate has not approved must not be stored; refusing keeps a peer from
  // filling the block index with a low-work fork.
  if (!min_pow_checked) {
    state.Invalid(BlockValidationResult::BLOCK_HEADER_LOW_WORK, "too-little-chainwork");
    return false;
  }
  LOCK(::cs_main);
  const CBlockIndex* last = nullptr;
  for (const CBlockHeader& h : headers) {
    specie::validation::ValidationState vstate;
    ::CBlockIndex* idx = m_live->AcceptBlockHeader(h, vstate);
    if (idx == nullptr) {
      using RC = specie::validation::ValidationState::RejectClass;
      BlockValidationResult result = BlockValidationResult::BLOCK_RESULT_UNSET;
      switch (vstate.GetRejectClass()) {
      case RC::TIME_FUTURE:
        result = BlockValidationResult::BLOCK_TIME_FUTURE;
        break;
      case RC::CACHED_INVALID:
        result = BlockValidationResult::BLOCK_CACHED_INVALID;
        break;
      case RC::MISSING_PREV:
        result = BlockValidationResult::BLOCK_MISSING_PREV;
        break;
      case RC::STORAGE:
        result = BlockValidationResult::BLOCK_RESULT_UNSET;
        break;
      case RC::CONSENSUS:
        result = BlockValidationResult::BLOCK_INVALID_HEADER;
        break;
      }
      state.Invalid(result, vstate.GetRejectReason(), vstate.GetDebugMessage());
      m_best_header = const_cast<CBlockIndex*>(m_live->GetBestHeader());
      return false;
    }
    last = idx;
  }
  if (ppindex)
    *ppindex = last;
  m_best_header = const_cast<CBlockIndex*>(m_live->GetBestHeader());
  return true;
}

// Submits a peer block to the live connect path and fires BlockChecked with the mapped verdict.
bool ChainstateManager::ProcessNewBlock(const std::shared_ptr<const CBlock>& block,
                                        bool force_processing,
                                        bool min_pow_checked,
                                        bool* new_block) {
  if (new_block)
    *new_block = false;
  if (!block)
    return false;

  if (m_block_submitter) {
    const auto hdr = static_cast<const CBlockHeader&>(*block).Serialize();
    std::vector<uint8_t> bytes(hdr.begin(), hdr.end());
    bytes.insert(bytes.end(), block->m_specie_body.begin(), block->m_specie_body.end());
    const specie::chainstate::BlockSubmitOutcome outcome = m_block_submitter(bytes, min_pow_checked, force_processing);
    using BO = specie::chainstate::BlockSubmitOutcome;
    const bool have_it = (outcome == BO::CONNECTED || outcome == BO::ALREADY_HAVE || outcome == BO::STORED);
    // Only a fresh connect counts as new; a re-delivered or parked block must not refresh the last-block
    // time, or a peer replaying known blocks would look productive.
    if (new_block)
      *new_block = (outcome == BO::CONNECTED);
    {
      LOCK(::cs_main);
      m_best_header = const_cast<CBlockIndex*>(m_live->GetBestHeader());
    }

    using SD = specie::chainstate::SubmitDisposition;
    const SD disp = specie::chainstate::DispositionOf(outcome);
    if (m_signals && disp != SD::OUR_FAULT) {
      BlockValidationState state;
      switch (disp) {
      case SD::VALID:
        break;
      case SD::CONSENSUS_INVALID:
        state.Invalid(BlockValidationResult::BLOCK_CONSENSUS, "block-consensus-invalid");
        break;
      case SD::MISSING_PREV:
        state.Invalid(BlockValidationResult::BLOCK_MISSING_PREV, "prev-blk-not-found");
        break;
      case SD::TIME_FUTURE:
        state.Invalid(BlockValidationResult::BLOCK_TIME_FUTURE, "time-too-new");
        break;
      case SD::COVERAGE_PENDING:
        state.Invalid(BlockValidationResult::BLOCK_RESULT_UNSET, "aggproof-coverage-pending");
        break;
      case SD::DEFERRED:
        state.Invalid(BlockValidationResult::BLOCK_RESULT_UNSET, "body-deferred-parent-missing");
        break;
      case SD::CACHED_INVALID:
        state.Invalid(BlockValidationResult::BLOCK_CACHED_INVALID, "duplicate-invalid");
        break;
      case SD::LOW_WORK:
        state.Invalid(BlockValidationResult::BLOCK_HEADER_LOW_WORK, "too-little-chainwork");
        break;
      case SD::OUR_FAULT:
        break;
      }
      m_signals->BlockChecked(block, state);
    }
    return have_it;
  }

  LOCK(::cs_main);
  specie::validation::ValidationState vstate;
  ::CBlockIndex* idx = m_live->AcceptBlockHeader(*block, vstate);
  if (idx == nullptr)
    return false;
  m_best_header = const_cast<CBlockIndex*>(m_live->GetBestHeader());
  return true;
}

MempoolAcceptResult ChainstateManager::ProcessTransaction(const CTransactionRef&, bool) {
  TxValidationState st;
  st.Invalid(TxValidationResult::TX_NO_MEMPOOL, "tx-relay-not-wired");
  return MempoolAcceptResult::Failure(std::move(st));
}

void ChainstateManager::ReportHeadersPresync(int64_t, int64_t) {}

std::optional<std::pair<const CBlockIndex*, const CBlockIndex*>> ChainstateManager::GetHistoricalBlockRange() const {
  return std::nullopt;
}

const CBlockIndex* Chainstate::FindForkInGlobalIndex(const CBlockLocator& locator) const {
  for (const uint256& hash : locator.vHave) {
    const CBlockIndex* pindex = m_chainman.m_blockman.LookupBlockIndex(hash);
    if (pindex) {
      if (m_chain.Contains(*pindex))
        return pindex;
      if (pindex->GetAncestor(m_chain.Height()) == m_chain.Tip())
        return m_chain.Tip();
    }
  }
  return m_chain.Genesis();
}

bool Chainstate::ActivateBestChain(BlockValidationState&, std::shared_ptr<const CBlock>) {
  if (m_chainman.m_chain_activator)
    return m_chainman.m_chain_activator();
  LOCK(::cs_main);
  // The live activate path asserts cs_main is held, but net calls this with it released; the LOCK above
  // is required.
  return m_chainman.m_live->ActivateBestChain(nullptr);
}

// Recomputes each header's real proof of work against its target; skipped on regtest.
bool HasValidProofOfWork(std::span<const CBlockHeader> headers, const Consensus::Params&) {
  if (g_live_manager && g_live_manager->TestGetSkipPoWChecks())
    return true;
  if (!g_live_params)
    return false;
  return specie::validation::CheckHeadersPoW(std::vector<CBlockHeader>(headers.begin(), headers.end()), *g_live_params);
}

bool IsBlockMutated(const CBlock&, bool) {
  return false;
}

arith_uint256 CalculateClaimedHeadersWork(std::span<const CBlockHeader> headers) {
  arith_uint256 total;
  for (const CBlockHeader& h : headers)
    total += GetBlockProof(h);
  return total;
}

PackageMempoolAcceptResult ProcessNewPackage(Chainstate&,
                                             CTxMemPool&,
                                             const Package&,
                                             bool,
                                             const std::optional<CFeeRate>&) {
  PackageValidationState st;
  st.Invalid(PackageValidationResult::PCKG_TX, "package-relay-not-wired");
  return PackageMempoolAcceptResult(st, {});
}
