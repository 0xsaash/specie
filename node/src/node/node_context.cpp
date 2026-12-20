// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implementation of NodeContext, the node assembly declared in node_context.hpp.
//
// It opens the storage substrate and coin state, rebuilds the chain on restart or commits genesis on a
// fresh datadir, and connects blocks through the chainstate under cs_main. It also builds block
// templates (mining and external-miner serving), checks aggregate-proof coverage (rule:aggproof),
// drives the aggregate producer, admits and relays release batches, and answers status queries.

#include <node/node_context.hpp>
#include <chainstate/bridge_state.hpp>

#include <util/translation.h>
#include <chainstate/block_commit.hpp>
#include <anchor/spv_chain.h>
#include <anchor/anchor.h>
#include <util/strencodings.h>
#include <chainstate/block_transition.hpp>
#include <chainstate/coinbase_ring.hpp>
#include <chainstate/coin_state_commit_sink_graft.hpp>
#include <chainstate/chain_persistence_graft.hpp>
#include <chainstate/recovery.hpp>
#include <chainstate/state_recovery.hpp>
#include <ledger/i_coin_state.hpp>
#include <ledger/coin_state.hpp>
#include <node/frontier_follower.hpp>
#include <node/history_service.hpp>
#include <node/history_worker.hpp>
#include <consensus/fold/history_receipt_verifier.hpp>
#include <consensus/fold/fold_vk.hpp>
#include <node/node_durable_blocks.hpp>
#include <cstdlib>
#include <cstdio>
#include <chainstate/body_store.hpp>
#include <chainstate/chainstate_manager.hpp>
#include <chainstate/consensus_graft.hpp>
#include <chainstate/disk_index_codec.hpp>
#include <chain.h>
#include <arith_uint256.h>
#include <kernel/cs_main.h>
#include <sync.h>
#include <storage/block_db.hpp>
#include <dbwrapper.h>

#include <chainstate/chainparams.hpp>
#include <chainstate/pow.hpp>
#include <chainstate/validation.hpp>
#include <tx/transaction.hpp>
#include <tx/release_batch.hpp>
#include <consensus/block_shape.hpp>
#include <consensus/bridge_release_gate.hpp>
#include <ledger/ledger_abi.h>
#include <chainstate/aggregate_store.hpp>         // spec: rule:aggproof
#include <consensus/fold/aggregate_verifier.hpp>  // spec: rule:aggproof
#include <consensus/fold/release_verifier.hpp>
#include <consensus/fold/mock_aggregate.hpp>
#include <consensus/fold/cum_work.hpp>
#include <consensus/fold/witness_emitter.hpp>
#include <consensus/ring.hpp>
#include <consensus/genesis_roots.h>
#include <util/logging.hpp>
#include <ledger/payload_root.hpp>
#include <consensus/mmr.hpp>  // spec: rule:mmr
#include <consensus/base_fee.h>
#include <consensus/bridge_op_ceiling.hpp>
#include <node/fee_assembly.hpp>
#include <node/producer_body.hpp>
#include <tx/release_batch.hpp>
#include <node/node_producer_env.hpp>
#include <node/producer_pointer.hpp>
#include <consensus/fold/stateless_fold.hpp>
#include <consensus/fold/producer_driver.hpp>
#include <ledger/coin_state.hpp>
#include <mempool/mempool.hpp>
#include <util/time.h>

#include <algorithm>
#include <array>
#include <filesystem>
#include <chrono>
#include <cstring>
#include <map>
#include <optional>
#include <atomic>
#include <condition_variable>
#include <mutex>
#include <span>
#include <string>
#include <thread>
#include <vector>

namespace {
// Byte cap on every block template, shared by the miner and the template RPC.
constexpr size_t MAX_BLOCK_TEMPLATE_BYTES = size_t{5} << 20;

// Over-selection budget so includable txs can backfill before the template is trimmed.
constexpr size_t TEMPLATE_SELECT_BYTES = 8 * MAX_BLOCK_TEMPLATE_BYTES;

std::string ToHex(const uint8_t* p, size_t n) {
  static const char* k = "0123456789abcdef";
  std::string s;
  s.reserve(n * 2);
  for (size_t i = 0; i < n; ++i) {
    s.push_back(k[p[i] >> 4]);
    s.push_back(k[p[i] & 0xf]);
  }
  return s;
}
std::string ToHex(const std::vector<uint8_t>& b) {
  return ToHex(b.data(), b.size());
}

struct DatadirBreakdown {
  uint64_t blocks{0}, blockdb{0}, coinstate{0}, total{0};
};
// Sizes the datadir and its blocks, blockdb and coinstate subtrees in one walk; 0 if absent.
DatadirBreakdown DiskBreakdown(const std::filesystem::path& datadir) {
  DatadirBreakdown d;
  std::error_code ec;
  for (std::filesystem::recursive_directory_iterator it(datadir, ec), end; !ec && it != end; it.increment(ec)) {
    std::error_code fec;
    if (!it->is_regular_file(fec) || fec)
      continue;
    const uint64_t sz = it->file_size(fec);
    if (fec)
      continue;
    d.total += sz;
    const std::filesystem::path rel = it->path().lexically_relative(datadir);
    if (rel.empty())
      continue;
    const std::string top = rel.begin()->string();
    if (top == "blocks")
      d.blocks += sz;
    else if (top == "blockdb")
      d.blockdb += sz;
    else if (top == "coinstate")
      d.coinstate += sz;
  }
  return d;
}

// Decodes compact nBits into the 32-byte big-endian difficulty target.
static specie_mmr::Hash TargetBeFromBits(uint32_t nBits) {
  arith_uint256 t;
  t.SetCompact(nBits);
  const uint256 le = ArithToUint256(t);
  specie_mmr::Hash be{};
  for (int i = 0; i < 32; ++i)
    be[i] = le.begin()[31 - i];
  return be;
}

// Required header baseFee for a child of parent; needs the parent's stored body.
uint64_t RequiredBaseFee(specie::chainstate::BodyStore& bodies,
                         const ::CBlockIndex* parent,
                         uint64_t target,
                         bool* io_err = nullptr) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
  // Only valid for a parent with its body present: a header-only parent yields a different fee,
  // so callers must defer to the connect path instead of using this as a receipt-time check.
  if (io_err)
    *io_err = false;
  if (!parent)
    return static_cast<uint64_t>(specie::consensus::BASE_FEE_GENESIS);
  uint64_t parent_payload_len = 0, parent_load = 0;
  if (parent->nStatus & BLOCK_HAVE_DATA) {
    const FlatFilePos pos = parent->GetBlockPos();
    std::vector<uint8_t> body;
    if (pos.IsNull() || !bodies.ReadBody(pos, body)) {
      if (io_err)
        *io_err = true;
      return static_cast<uint64_t>(specie::consensus::BASE_FEE_GENESIS);
    }
    specie::tx::BlockBody bb;
    if (!specie::tx::DeserializeBlockBody(body, bb)) {
      if (io_err)
        *io_err = true;
      return static_cast<uint64_t>(specie::consensus::BASE_FEE_GENESIS);
    }
    const auto got_pr = specie::ledger::ComputePayloadRoot(bb);
    if (std::memcmp(got_pr.data(), parent->payloadRoot.begin(), 32) != 0) {
      if (io_err)
        *io_err = true;
      return static_cast<uint64_t>(specie::consensus::BASE_FEE_GENESIS);
    }
    const auto shape = specie::consensus::TallyTxShape(bb.txs);
    parent_payload_len = specie::consensus::BlockPayloadVbytes(shape, bb.coinbase.size(), bb.releases.size());
    parent_load = specie::consensus::BlockLoad(shape, bb.coinbase.size(), bb.releases.size());
  } else if (parent->nHeight > 0) {
    if (io_err)
      *io_err = true;
    return static_cast<uint64_t>(specie::consensus::BASE_FEE_GENESIS);
  }
  if (target == static_cast<uint64_t>(specie::consensus::TARGET_PAYLOAD_BYTES))
    return specie_base_fee_next(parent->baseFee, parent_payload_len, parent_load);
  return specie::consensus::BaseFeeNext(parent->baseFee, parent_payload_len, parent_load, target);
}

// spec: def:btcanchor, rule:mmr
}

namespace specie::node {

static constexpr uint32_t kExtraNonceRounds = 64;

NodeContext::NodeContext(const specie::chainstate::ChainParams& params, std::filesystem::path datadir)
    : m_params(params), m_datadir(std::move(datadir)), m_state_dir((m_datadir / "coinstate").string()),
      m_bridge(std::make_unique<specie::chainstate::BridgeState>(m_datadir / "bridge")) {}

specie::tx::Word NodeContext::BridgeRoot() const {
  LOCK(::cs_main);
  return m_bridge->BridgeRoot(specie::tx::Word{});
}

bool NodeContext::HadFatalError() const {
  return m_kernel_notifications.HadFatalError() || (m_chainstate && m_chainstate->HadFatalError());
}

void NodeContext::EmitFatalError(const std::string& msg) {
  if (m_chainstate)
    m_chainstate->LatchFatalError();
  m_kernel_notifications.fatalError(Untranslated(msg));
}

uint64_t NodeContext::BridgeBalanceForTest(const specie::tx::Word& chain_id) const {
  LOCK(::cs_main);
  return m_bridge->Balance(chain_id);
}

#ifdef SPECIE_TEST_SEAMS
void NodeContext::SeedBridgeForTest(const specie::tx::Word& chain_id,
                                    const specie::tx::Word& anchor_genesis,
                                    uint64_t balance) {
  LOCK(::cs_main);
  m_bridge->RegisterChain(chain_id, anchor_genesis);
  m_bridge->CreditReserve(chain_id, balance);
}

specie::tx::Word NodeContext::SeedBridgeParamsForTest(const specie::chainstate::BridgeState::RegParams& p,
                                                      uint64_t balance) {
  LOCK(::cs_main);
  const specie::tx::Word cid = m_bridge->SeedRegParamsForTest(p);
  if (balance > 0)
    m_bridge->CreditReserve(cid, balance);
  return cid;
}

void NodeContext::SeedRegWordsForTest(const specie::tx::Word& chain_id,
                                      const specie::tx::Word& vk_commit,
                                      const specie::tx::Word& burn_contract) {
  LOCK(::cs_main);
  m_bridge->SeedRegWordsForTest(chain_id, vk_commit, burn_contract);
}
#endif

bool NodeContext::PruneUnappliableBridgeTxs(specie::tx::BlockBody& bb, uint64_t base_fee, uint64_t height) const {
  bool has_bridge_tx = false;
  for (const auto& t : bb.txs) {
    if (specie::consensus::BridgeOpsInTx(t) > 0) {
      has_bridge_tx = true;
      break;
    }
  }
  if (!has_bridge_tx)
    return false;

  auto scratch = m_bridge->ProjectionScratch();
  {
    specie::tx::BlockBody ordered = bb;
    MoveBridgeTxLast(ordered.txs);
    if (ProjectedBridgeRootOn(scratch, ordered, base_fee, height))
      return false;
  }

  constexpr size_t kMaxTrials = 32;
  constexpr size_t kMaxUnappCache = 4096;
  constexpr size_t kRevalPerTip = 4;
  const uint256 tip = m_chainstate->GetTip() ? m_chainstate->GetTip()->GetBlockHash() : uint256{};
  if (tip != m_bridge_unapp_tip) {
    m_bridge_unapp_tip = tip;
    for (size_t i = 0; i < kRevalPerTip && !m_bridge_unapp_order.empty(); ++i) {
      m_bridge_unapp.erase(m_bridge_unapp_order.front());
      m_bridge_unapp_order.pop_front();
    }
  }

  specie::tx::BlockBody probe = bb;
  probe.txs.clear();
  std::vector<uint8_t> keep_mask(bb.txs.size(), 0);
  std::vector<size_t> v3_idx, v2_idx;
  for (size_t i = 0; i < bb.txs.size(); ++i) {
    const auto& t = bb.txs[i];
    if (t.version == specie::consensus::TX_VERSION_BRIDGE_REGISTER)
      v3_idx.push_back(i);
    else if (t.version == specie::consensus::TX_VERSION_BRIDGE_LOCK)
      v2_idx.push_back(i);
    else {
      keep_mask[i] = 1;
      probe.txs.push_back(t);
    }
  }

  size_t trials = 0, dropped = 0, unexamined = 0;
  auto try_idx = [&](size_t i) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
    const auto& t = bb.txs[i];
    specie::tx::Word txid{};
    const bool have_id =
        specie::tx::Txid(t,
                         specie::chainstate::SigningNetworkId(m_params.GetChainType()),
                         (m_chainstate ? static_cast<uint64_t>(m_chainstate->GetChainHeight()) + 1 : 0),
                         txid);
    if (have_id && m_bridge_unapp.count(txid)) {
      ++dropped;
      return;
    }
    if (trials >= kMaxTrials) {
      ++unexamined;
      return;
    }
    ++trials;
    probe.txs.push_back(t);
    if (!ProjectedBridgeRootOn(scratch, probe, base_fee, height)) {
      probe.txs.pop_back();
      ++dropped;
      if (have_id && m_bridge_unapp.insert(txid).second) {
        m_bridge_unapp_order.push_back(txid);
        if (m_bridge_unapp.size() > kMaxUnappCache) {
          m_bridge_unapp.erase(m_bridge_unapp_order.front());
          m_bridge_unapp_order.pop_front();
        }
      }
      return;
    }
    keep_mask[i] = 1;
  };
  for (size_t i : v3_idx)
    try_idx(i);
  for (size_t i : v2_idx)
    try_idx(i);

  if (!dropped && !unexamined)
    return false;

  std::vector<specie::tx::SpecieTransaction> keep;
  keep.reserve(bb.txs.size() - dropped - unexamined);
  for (size_t i = 0; i < bb.txs.size(); ++i) {
    if (keep_mask[i])
      keep.push_back(std::move(bb.txs[i]));
  }
  LOG_WARN("assembly: %zu pooled bridge tx(es) do not apply against this tip (%zu more left unexamined at "
           "the trial budget) — assembling without them rather than mining nothing",
           dropped,
           unexamined);
  bb.txs = std::move(keep);
  return true;
}

std::optional<specie::tx::Word> NodeContext::ProjectedBridgeRootOn(specie::chainstate::BridgeState& scratch,
                                                                   const specie::tx::BlockBody& bb,
                                                                   uint64_t base_fee,
                                                                   uint64_t height) const {
  std::vector<specie::chainstate::TransitionOp> bd_ops;
  specie::tx::Word bd{};
  if (specie::chainstate::BuildBridgeOps(bb, height, bd_ops))
    bd = specie::chainstate::ComputeBridgeOpDigest(bd_ops);
  return scratch.ProjectOnto(bb, specie::chainstate::BridgeState::BurnedFeeAt(base_fee, height), bd, height);
}

std::optional<specie::tx::Word> NodeContext::ProjectedBridgeRoot(const specie::tx::BlockBody& bb,
                                                                 uint64_t base_fee,
                                                                 uint64_t height) const {
  auto scratch = m_bridge->ProjectionScratch();
  return ProjectedBridgeRootOn(scratch, bb, base_fee, height);
}

void NodeContext::ApplyAutoTemplatePolicy(specie::tx::BlockBody& bb,
                                          uint64_t base_fee,
                                          uint64_t height,
                                          size_t template_bytes,
                                          uint64_t min_coinbase_outputs) const {
  PruneUnappliableBridgeTxs(bb, base_fee, height);
  EnforceBridgeOpCeiling(bb.txs, bb.releases.size());
  TruncateToTemplateBytes(bb.txs, template_bytes);
  EnforceLoadCeiling(bb.txs,
                     std::max(min_coinbase_outputs, CoinbaseOutputCount(CoinbaseReward(bb.txs, bb.releases, height))),
                     specie_core::MAXCB,
                     bb.releases.size());
  MoveBridgeTxLast(bb.txs);
  PruneUnappliableBridgeTxs(bb, base_fee, height);
  MoveBridgeTxLast(bb.txs);
}

NodeContext::~NodeContext() {
  if (m_release_admission)
    m_release_admission->Stop();
  if (m_history_worker)
    m_history_worker->Stop();
  StopProducerThread();
}

uint64_t NodeContext::BaseFeeTarget() const {
  return static_cast<uint64_t>(m_params.GetConsensus().nBaseFeeTargetPayload);
}

std::unique_ptr<NodeContext> NodeContext::Create(const std::string& net, std::filesystem::path datadir) {
  std::unique_ptr<specie::chainstate::ChainParams> params =
      (net == "mainnet")   ? specie::chainstate::ChainParams::CreateMainNet()
      : (net == "testnet") ? specie::chainstate::ChainParams::CreateTestNet()
                           : specie::chainstate::ChainParams::CreateRegTest();
  const specie::chainstate::ChainParams* praw = params.get();
  auto node = std::unique_ptr<NodeContext>(new NodeContext(*praw, std::move(datadir)));
  node->m_owned_params = std::move(params);
  return node;
}

static constexpr int kServeWalkLimit = 256;

bool NodeContext::Startup() {
  LOCK(::cs_main);
  std::error_code ec;
  std::filesystem::create_directories(m_datadir, ec);

  m_bodies = std::make_unique<specie::chainstate::BodyStore>(m_datadir / "blocks");
  if (m_bodies->FailedOpen()) {
    LOG_ERROR("Refusing startup: the block-body store (blocks/) could not be ENUMERATED — a stat/I-O error while "
              "discovering the blk*.dat sequence (EIO/EACCES/...), which is NOT proof of an empty store. Resuming "
              "would truncate the file sequence and defer the halt. This is a LOCAL storage fault, not a peer "
              "problem. Fix the device/permissions and restart; if blocks/ is damaged, resync: {}",
              "rm -rf <datadir>/{blockdb,blocks,coinstate,bridge,frontierstate,aggregates}");
    return false;
  }
  // spec: rule:aggproof
  m_agg_store = std::make_unique<specie::chainstate::AggregateStore>(m_datadir / "aggregates");
  m_null_verifier = std::make_unique<specie::consensus::fold::NullVerifier>();
  if (!m_agg_verifier)
    m_agg_verifier = m_null_verifier.get();
  m_db = std::make_unique<specie::storage::BlockDB>(m_datadir / "blockdb", false, false);
  {
    using FS = specie::storage::BlockDB::FormatStatus;
    const char* reset = "Stop the node and delete the derived stores, then restart to resync: "
                        "rm -rf <datadir>/{blockdb,blocks,coinstate,bridge,frontierstate,aggregates}";
    switch (m_db->CheckFormatVersion()) {
    case FS::Ok:
    case FS::Stamped:
      break;
    case FS::UnversionedData:
      LOG_ERROR("Refusing startup: the blockdb is POPULATED but carries no format-version marker — it "
                "predates the version gate (a pre-gate development datadir). Pre-launch policy is "
                "reset-not-migrate; this database will NOT be migrated, stamped or deleted automatically. {}",
                reset);
      return false;
    case FS::MalformedMarker:
      LOG_ERROR("Refusing startup: the blockdb format-version marker is present but MALFORMED (corrupt "
                "metadata). {}",
                reset);
      return false;
    case FS::UnsupportedVersion:
      LOG_ERROR("Refusing startup: the blockdb is an UNSUPPORTED on-disk format version (this build "
                "supports version {}). Pre-launch policy is reset-not-migrate. {}",
                specie::storage::BlockDB::kFormatVersion,
                reset);
      return false;
    case FS::StorageError:
      LOG_ERROR("Refusing startup: a storage / iterator error prevented verifying the blockdb format "
                "version — the database could NOT be proven fresh, and an error must never be treated "
                "as an empty database. This is a LOCAL storage fault, not a peer problem. {}",
                reset);
      return false;
    case FS::StampFailed:
      LOG_ERROR("Refusing startup: failed to persist the initial blockdb format-version marker on a "
                "fresh database (disk full / I/O?). This is a LOCAL storage fault.");
      return false;
    }
  }
  if (m_db->HasCoinStateTorn()) {
    std::string torn_reason;
    (void)m_db->ReadCoinStateTorn(torn_reason);
    LOG_ERROR("FATAL: coin-state store was previously marked TORN ({}) — refusing to resume on a "
              "known-corrupt store; delete the derived stores and resync: "
              "<datadir>/{{coinstate,blockdb,blocks,bridge,frontierstate}}.",
              torn_reason.empty() ? "runtime self-check" : torn_reason);
    return false;
  }
  m_state = std::make_unique<specie::ledger::CoinState>(m_state_dir);
  m_commit = std::make_unique<specie::chainstate::BlockCommit>(*m_bodies, *m_db, *m_state);
  m_commit->SetBridge(m_bridge.get());
  m_commit->SetReleaseVerifier(m_release_verifier);
  m_require_release_verify = (m_params.GetChainType() != specie::chainstate::ChainType::REGTEST);
  m_commit->SetRequireReleaseVerify(m_require_release_verify);
  m_commit->SetSigningNetworkId(specie::chainstate::SigningNetworkId(m_params.GetChainType()));
  if (m_require_release_verify && !m_release_verifier) {
    LOG_ERROR("FATAL: value-bearing network requires the hand-off B release verifier, but none is installed "
              "(fold-free build, or the verifier failed to construct). Refusing to start rather than "
              "boot-loop on the first bridge-release block. Use the fold build (specied), or run on regtest.");
    return false;
  }
  m_sink = std::make_unique<specie::chainstate::CoinStateCommitSink>(*m_commit, *m_state);
  m_sink->SetBridge(m_bridge.get());
  m_sink->SetFatalHandler([this](const std::string& what) { EmitFatalError(what); });
  m_sink->SetTornHandler([this](const std::string& reason) {
    if (m_db)
      (void)m_db->WriteCoinStateTorn(reason);
  });
  m_sink->SetBridgeRebuilder([this](const ::CBlockIndex& target)
                                 NO_THREAD_SAFETY_ANALYSIS { return RebuildBridgeTo(&target, true); });
  m_sink->SetBridgeRootVerifier([this](const ::CBlockIndex& target)
                                    NO_THREAD_SAFETY_ANALYSIS { return BridgeMatchesCommittedRoot(&target); });
  m_sink->SetPayloadReconstructor(
      [this](const ::CBlockIndex& idx, std::vector<uint8_t>& body, std::vector<uint8_t>& effects)
          NO_THREAD_SAFETY_ANALYSIS { return ReconstructConnectPayload(idx, body, effects); });
  m_sink->SetPendingVerifier(
      [this](const ::CBlockIndex& idx, const std::vector<uint8_t>& body, std::vector<uint8_t>& effects)
          NO_THREAD_SAFETY_ANALYSIS { return VerifyPendingPayload(idx, body, effects); });
  m_sink->SetAdmissionVerifier([this](const ::CBlockIndex& idx)
                                   NO_THREAD_SAFETY_ANALYSIS { return VerifyBlockRootsForAdmission(idx); });

  if (!specie::chainstate::RepairBodyStore(*m_bodies, *m_db)) {
    LOG_ERROR("FATAL: block-body store recovery refused to truncate (I/O error, interior corruption, or a "
              "failed truncate/fsync) — refusing to run on a possibly-corrupt store; resync: delete the "
              "derived stores <datadir>/{{coinstate,blockdb,blocks,bridge,frontierstate}}");
    return false;
  }

  if (m_state->FailedOpen()) {
    std::fprintf(stderr,
                 "NodeContext::Startup: coin-state durable OPEN FAILED (torn/corrupt metadata) — "
                 "refusing to serve. Delete the derived stores and resync.\n");
    return false;
  }

  const auto rec = specie::chainstate::RecoverCoinState(*m_state, *m_db);
  if (rec == specie::chainstate::RecoveryResult::LAST_RESORT) {
    LOG_ERROR("FATAL: coin-state recovery FAILED (unreconcilable with the committed tip) — refusing to serve. "
              "Rebuild the derived stores and resync: <datadir>/{{coinstate,blockdb,blocks,bridge,frontierstate}}.");
    return false;
  }

  if (rec != specie::chainstate::RecoveryResult::FRESH) {
    const bool unclean = (rec == specie::chainstate::RecoveryResult::REPAIRED_AHEAD ||
                          rec == specie::chainstate::RecoveryResult::REPAIRED_BEHIND);
    const bool deep = unclean || m_check_statedb || (std::getenv("SPECIE_CHECKSTATEDB") != nullptr);
    const auto cons = m_state->CheckConsistency(deep);
    if (cons != specie::ledger::ICoinState::Consistency::Ok) {
      static const char* kName[] = {"Ok",
                                    "MissingHighWater",
                                    "FreeIndexOutOfRange",
                                    "MapCountMismatch",
                                    "TreeLeafMismatch",
                                    "BadNodeHash",
                                    "MapTreeMismatch",
                                    "HoleSetNotCanonical",
                                    "LiveSlotMarkedEmpty"};
      static_assert(std::size(kName) == static_cast<size_t>(specie::ledger::ICoinState::Consistency::Count),
                    "kName[] out of sync with ICoinState::Consistency — add the new verdict's string");
      const size_t ci = static_cast<size_t>(cons);
      const char* cname = ci < std::size(kName) ? kName[ci] : "?";
      (void)m_db->WriteCoinStateTorn(std::string("startup:") + cname);
      LOG_ERROR("FATAL: state DB torn ({}{}) — refusing to serve a possibly-corrupt root; rebuild: delete "
                "the derived stores and resync: <datadir>/{{coinstate,blockdb,blocks,bridge,frontierstate}}.",
                cname,
                deep ? " [deep fsck]" : " [cheap]");
      return false;
    }
  }

  m_chainstate = std::make_unique<specie::chainstate::ChainstateManager>(m_params);
  if (m_check_block_index)
    m_chainstate->SetCheckBlockIndex(*m_check_block_index);
  // spec: rule:aggproof
  m_chainstate->SetCoverageGate([this](const ::CBlockIndex& index) NO_THREAD_SAFETY_ANALYSIS {
    if (!m_aggproof_enforce)
      return true;
    // Do not adopt into m_agg_active from inside the coverage gate: ConnectTip invokes this
    // mid-reorg while ActiveTip() is temporarily on a candidate branch that may still fail and
    // roll back to old_tip (skipping UpdateForReorg). Verified ancestors are still cached in
    // m_agg_verified_ancestors and adopted once the tip settles in UpdateForReorg/ObserveAggregate.
    const AggVerdict v = AggproofVerdict(&index, true, false);
    const bool covered = AggCovered(v);
    if (!covered && ClassifyAggCoverage(v) == AggCoverage::TransientUnavailable)
      ArmCoverageRetry();
    return covered;
  });

  if (m_serve_membership) {
    FrontierFollower::ChainReads reads;
    reads.tip_height = [this]() NO_THREAD_SAFETY_ANALYSIS -> int64_t {
      AssertLockHeld(::cs_main);
      const ::CBlockIndex* t = m_chainstate->GetTip();
      return t ? static_cast<int64_t>(t->nHeight) : 0;
    };
    reads.get_state_root = [this](int64_t h, specie::ledger::Word& out) NO_THREAD_SAFETY_ANALYSIS -> bool {
      AssertLockHeld(::cs_main);
      const ::CBlockIndex* tip = m_chainstate->ActiveTip();
      if (!tip || h < 0 || h > static_cast<int64_t>(tip->nHeight))
        return false;
      const ::CBlockIndex* idx = m_chainstate->GetBlockAtHeight(static_cast<int>(h));
      if (!idx)
        return false;
      std::memcpy(out.data(), idx->stateRoot.data(), 48);
      return true;
    };
    auto durable = std::make_shared<NodeDurableBlocks>(*this);
    reads.get_block_hash = [durable](int64_t h, uint256& out) -> bool { return durable->GetBlockHash(h, out); };
    reads.get_parent_hash = [durable](const uint256& hash, uint256& out) -> bool {
      return durable->GetParentHash(hash, out);
    };
    reads.get_revert_journal = [durable](int64_t h, const uint256& hash, std::vector<uint8_t>& out) -> bool {
      return durable->GetRevertJournal(h, hash, out);
    };
    reads.get_placed_block_by_hash = [durable](const uint256& hash, specie::ledger::PlacedBlock& out) -> bool {
      return durable->PlacedBlockByHash(hash, out);
    };
    m_frontier =
        std::make_unique<FrontierFollower>(m_datadir / "frontierstate", specie::consensus::AGG_LAG, std::move(reads));
  }
  if (m_serve_history) {
    m_history = std::make_unique<HistoryService>(m_datadir);
    m_history_worker = std::make_unique<HistoryWorker>(
        [this](const std::atomic<bool>& cancel) { return DriveHistoryOnce(cancel); },
        std::chrono::milliseconds(50),
        std::chrono::milliseconds(5000),
        std::chrono::milliseconds(1000),
        std::chrono::milliseconds(60000),
        [](bool recovered, uint64_t consecutive, specie::node::DriveResult last) {
          if (recovered) {
            LOG_INFO("history accumulator: recovered after {} consecutive failed drive(s); serving resumes",
                     consecutive);
          } else if (last == specie::node::DriveResult::CapacityExceeded) {
            LOG_WARN("history accumulator: chain exceeds accumulator capacity — history serving is "
                     "unavailable until this is addressed; retrying occasionally");
          } else {
            LOG_WARN("history accumulator: history recovery is failing (a storage fault is a likely cause) — "
                     "history serving is degraded; retrying with escalating backoff");
          }
        });
    m_history_worker->Start();
  }
  BuildMempool();

  const auto genesis_hash = m_params.GenesisBlock().GetHash();
  const bool tried_rebuild = (rec != specie::chainstate::RecoveryResult::FRESH);
  const bool recovered =
      tried_rebuild &&
      specie::chainstate::RebuildBlockTreeFromSubstrate(*m_db, m_chainstate->BlockManagerForRecovery(), genesis_hash);
  if (tried_rebuild && !recovered) {
    LOG_ERROR("FATAL: coin state has a committed tip but the block index is unreadable/corrupt — refusing "
              "to reinitialize from genesis (would durably destroy the tip pointer). Delete the derived "
              "stores and resync: <datadir>/{{coinstate,blockdb,blocks,bridge,frontierstate}}.");
    return false;
  }
  if (!recovered) {
    if (!m_chainstate->Initialize(m_params.GenesisBlock()))
      return false;
    ::CBlockIndex* g = m_chainstate->BlockManagerForRecovery().LookupBlockIndex(genesis_hash);
    if (!g)
      return false;
    g->nTx = 1;
    g->m_chain_tx_count = 1;
    if (m_state->Checkpoint() != specie::ledger::CoinStateStatus::OK) {
      LOG_ERROR("Refusing startup: failed to checkpoint the genesis coin state in {}. Check storage and restart.",
                m_state_dir);
      return false;
    }
    const auto entry = EncodeDiskIndex(*g);
    specie::storage::TipPointer tip;
    tip.height = 0;
    std::memcpy(tip.hash.data(), g->GetBlockHash().data(), 32);
    std::memcpy(tip.root.data(), g->stateRoot.data(), 48);
    m_db->CommitConnect(std::span<const uint8_t>(g->GetBlockHash().data(), 32),
                        std::span<const uint8_t>(entry.data(), entry.size()),
                        tip);
  } else {
    const ::CBlockIndex* rtip = m_chainstate->GetTip();
    if (rtip && rtip->nHeight > 0) {
      std::vector<uint8_t> tip_body;
      if (rtip->GetBlockPos().IsNull() || !m_bodies->ReadBody(rtip->GetBlockPos(), tip_body)) {
        LOG_ERROR("FATAL: committed tip {} at height {} has an unreadable/truncated body — the block "
                  "store is corrupt. Refusing startup (would otherwise fail every subsequent connect "
                  "silently, with no fatalError). Delete the derived stores and resync: "
                  "<datadir>/{{coinstate,blockdb,blocks,bridge,frontierstate}}.",
                  rtip->GetBlockHash().ToString().substr(0, 16),
                  rtip->nHeight);
        return false;
      }
    }
    specie::chainstate::ReloadFailedBlocks(*m_db, m_chainstate->BlockManagerForRecovery());
    m_chainstate->SeedCandidatesAfterRecovery();
  }

  m_chainstate->UpdateIsInitialBlockDownload();

  {
    specie::storage::BlockDB::FinalityFloorRecord persisted_rec;
    if (!m_db->ReadFinalityFloorRecord(persisted_rec) && m_db->HasFinalityFloorKey()) {
      LOG_ERROR("FATAL: the finality-floor record is present but unreadable/malformed — refusing to run "
                "with a silently-lowered floor (would accept a below-floor reorg). Delete the derived stores "
                "and resync: <datadir>/{{coinstate,blockdb,blocks,bridge,frontierstate}}.");
      return false;
    }
    const uint64_t persisted_floor = persisted_rec.height;
    if (persisted_floor > 0 && persisted_rec.has_identity) {
      const ::CBlockIndex* tip = m_chainstate->ActiveTip();
      const int64_t tip_h = tip ? tip->nHeight : -1;
      const ::CBlockIndex* floor_idx = (tip_h >= static_cast<int64_t>(persisted_floor))
                                           ? m_chainstate->GetBlockAtHeight(static_cast<int>(persisted_floor))
                                           : nullptr;
      bool matches = false;
      if (floor_idx) {
        std::array<uint8_t, 32> actual{};
        std::memcpy(actual.data(), floor_idx->GetBlockHash().data(), 32);
        matches = (actual == persisted_rec.block_hash);
      }
      if (!matches) {
        LOG_ERROR("FATAL: persisted finality floor height {} does not match the recovered active chain "
                  "(tip height {}) — refusing startup (local integrity fault).",
                  persisted_floor,
                  tip_h);
        return false;
      }
    }
    {
      std::vector<specie::storage::BlockDB::AnchorConflictRecord> stored;
      if (m_db->ReadAnchorConflicts(stored)) {
        std::lock_guard<std::mutex> acl(m_anchor_conflict_mu);
        m_anchor_conflicts.clear();
        for (const auto& rec : stored) {
          m_anchor_conflicts.push_back(AnchorConflict{rec.height, rec.our_id, rec.anchored_id, rec.btc_txid});
        }
        std::sort(m_anchor_conflicts.begin(),
                  m_anchor_conflicts.end(),
                  [](const AnchorConflict& a, const AnchorConflict& b) {
                    if (a.height != b.height)
                      return a.height < b.height;
                    if (a.anchored_id != b.anchored_id)
                      return a.anchored_id < b.anchored_id;
                    return a.btc_txid < b.btc_txid;
                  });
        m_anchor_conflict_unpersisted = false;
      } else if (m_db->HasAnchorConflictKey()) {
        LOG_ERROR("FATAL: the persisted Bitcoin anchor conflict record is unreadable or malformed. Refusing startup.");
        return false;
      }
    }
    {
      if (persisted_rec.has_btc_anchor) {
        m_floor_has_btc_anchor = true;
        m_floor_btc_block_height = persisted_rec.btc_block_height;
        std::memcpy(m_floor_btc_block_hash.begin(), persisted_rec.btc_block_hash.data(), 32);
        std::memcpy(m_floor_btc_txid.begin(), persisted_rec.btc_txid.data(), 32);
        m_floor_btc_min_confs = IsRegtest() ? 1 : 6;
      }
      if (!RestorePersistedBtcSpvLocked())
        return false;
      UpdateFloorBackingLocked();
    }
    const uint64_t ws_floor = m_params.GetConsensus().nAnchorFloorHeight;
    const std::array<uint8_t, 48>& ws_root = m_params.GetConsensus().anchorFloorRoot;

    if (ws_floor > 0) {
      const bool r0_empty = std::all_of(ws_root.begin(), ws_root.end(), [](uint8_t b) { return b == 0; });
      if (r0_empty) {
        LOG_ERROR(
            "Refusing startup: nAnchorFloorHeight={} is set but anchorFloorRoot is empty — a "
            "height-only checkpoint cannot reject a wrong chain at the checkpoint height. Ship the checkpoint root = root_at(the checkpoint height) or unset "
            "the floor.",
            ws_floor);
        return false;
      }
      if (ws_floor > specie_core::HIST_MAX_HEIGHT) {
        LOG_ERROR("Refusing startup: nAnchorFloorHeight={} exceeds the history-accumulator maximum height "
                  "{} — root_at(the checkpoint height) can never be computed, so the checkpoint is unverifiable.",
                  ws_floor,
                  specie_core::HIST_MAX_HEIGHT);
        return false;
      }
      const ::CBlockIndex* ws_tip = m_chainstate->ActiveTip();
      const int64_t ws_tip_h = ws_tip ? ws_tip->nHeight : -1;
      if (ws_tip_h >= 0 && static_cast<uint64_t>(ws_tip_h) >= ws_floor) {
        const auto have = FrontierRootAt(ws_floor);
        if (!have) {
          LOG_ERROR("Refusing startup: the chain spans the checkpoint height {} (tip {}) but "
                    "root_at(the checkpoint height) could not be computed (missing ancestry / accumulator fault) — the "
                    "weak-subjectivity checkpoint cannot be verified. Refusing (fail closed).",
                    ws_floor,
                    ws_tip_h);
          return false;
        }
        if (*have != ws_root) {
          LOG_ERROR("Refusing startup: this chain's root_at({}) does not match the shipped "
                    "weak-subjectivity checkpoint root — this node is not on the checkpointed chain. "
                    "Resync from a checkpoint-consistent peer.",
                    ws_floor);
          return false;
        }
      }
      const std::array<uint8_t, 48> r0 = ws_root;
      m_chainstate->SetAnchorCheckpointGate([this, ws_floor, r0](const ::CBlockIndex& idx)
                                                NO_THREAD_SAFETY_ANALYSIS -> bool {
                                                  AssertLockHeld(::cs_main);
                                                  if (static_cast<uint64_t>(idx.nHeight) != ws_floor)
                                                    return true;
                                                  const auto r = FrontierRootOfAncestry(&idx, ws_floor);
                                                  return r.has_value() && *r == r0;
                                                });
    }

    const uint64_t floor0 = persisted_floor > ws_floor ? persisted_floor : ws_floor;
    if (floor0 > 0) {
      m_chainstate->SetFinalityFloor(static_cast<int64_t>(floor0));
      if (floor0 > persisted_floor && !m_db->WriteFinalityFloor(floor0)) {
        LOG_WARN("could not persist the checkpoint-raised finality floor {} — the in-RAM floor still "
                 "defends this run; it will be reapplied from the chain params on restart.",
                 floor0);
      }
    }
  }

  m_chainstate->SetCommitSink(m_sink.get());
  if (m_agg_store && m_chainstate) {
    std::vector<uint8_t> agg;
    const ::CBlockIndex* idx = m_chainstate->ActiveTip();
    for (int steps = 0; idx && steps < kServeWalkLimit; idx = idx->pprev, ++steps) {
      if (!m_agg_store->Read(idx->GetBlockHash(), agg))
        continue;
      const int32_t rc = VerifyAggregateForAncestor(idx, agg);
      if (rc == 0) {
        m_agg_verified_ancestors.insert(idx);
        m_agg_active = idx;
        LOG_INFO("aggproof: restored agg_active from disk at height {} (verified)", idx->nHeight);
        break;
      }
      if (ClassifyAggCoverage({.present = true, .rc = rc}) == AggCoverage::Invalid) {
        if (!EraseProvablyBadAggregateAt(idx)) {
          LOG_ERROR("aggproof: cannot remove rejected aggregate at height {}. Refusing startup.", idx->nHeight);
          return false;
        }
        continue;
      }
      LOG_WARN("aggproof: stored aggregate at height {} did NOT verify on restart (rc={}) — trying an "
               "older one",
               idx->nHeight,
               rc);
    }
  }

  if (m_bridge && m_bridge->IsDurable() && m_chainstate) {
    const ::CBlockIndex* tip = m_chainstate->ActiveTip();
    const auto& b = m_bridge->BindingOnDisk();
    const bool at_genesis = (tip == nullptr || tip->nHeight == 0);

    bool agrees = false;
    if (at_genesis) {
      agrees = !b.present;
    } else if (b.present) {
      const uint256 tip_hash = tip->GetBlockHash();
      specie::tx::Word bd_tip{};
      specie::tx::BlockBody tip_bb;
      int got_h = 0;
      if (GetBlockBody(tip_hash.ToString(), tip_bb, got_h)) {
        std::vector<specie::chainstate::TransitionOp> tip_ops;
        if (specie::chainstate::BuildBridgeOps(tip_bb, static_cast<uint64_t>(got_h), tip_ops))
          bd_tip = specie::chainstate::ComputeBridgeOpDigest(tip_ops);
      }
      agrees = (b.height == static_cast<uint64_t>(tip->nHeight)) &&
               std::memcmp(b.block_hash.data(), tip_hash.begin(), 32) == 0 &&
               std::memcmp(m_bridge->BridgeRoot(bd_tip).data(), tip->bridgeRoot.data(), 48) == 0 &&
               m_bridge->HasCompleteRegWords();
    }

    if (!agrees) {
      LOG_WARN("bridge: durable state does not describe the tip ({}) — rebuilding from the chain",
               b.present ? "bound to a different block" : "absent, corrupt, or unbound");
      if (!RebuildBridgeFromChain()) {
        LOG_ERROR("FATAL: bridge state could not be rebuilt from the chain — refusing to serve a "
                  "bridgeRoot no other node computes.");
        return false;
      }
    }
  }

  m_chainstate->SetNotifications(&m_kernel_notifications);

  if (recovered) {
    const ::CBlockIndex* pre_tip = m_chainstate->ActiveTip();
    if (!m_chainstate->ActivateBestChain(nullptr)) {
      if (m_chainstate->HadFatalError() && !m_chainstate->NetworkExpired()) {
        LOG_ERROR("FATAL: startup re-activation latched a fatal error — refusing to start node");
        return false;
      }
      LOG_WARN("startup re-activation did not complete (network expired) — holding at the committed tip");
    } else if (m_chainstate->HadFatalError()) {
      LOG_ERROR("FATAL: startup re-activation latched a fatal error — refusing to start node");
      return false;
    }
    const ::CBlockIndex* post_tip = m_chainstate->ActiveTip();
    if (post_tip && post_tip != pre_tip)
      UpdateForReorg(pre_tip, post_tip);
  }

  if (m_frontier)
    DriveFrontier(nullptr);
  if (m_history_worker)
    NotifyHistory(m_chainstate ? m_chainstate->ActiveTip() : nullptr);

  {
    specie::mempool::ReleaseAdmissionEnv env;
    env.with_tip_lock = [this](const specie::mempool::ReleaseAdmissionEnv::TipLockCallback& fn) -> bool {
      LOCK(::cs_main);
      if (!m_chainstate || !m_bridge)
        return false;
      const ::CBlockIndex* tip = m_chainstate->GetTip();
      if (!tip)
        return false;
      fn(tip->GetBlockHash(), static_cast<uint64_t>(tip->nHeight), *m_bridge, m_release_mempool);
      return true;
    };
    env.get_verifier = [this]() -> specie::consensus::fold::ReleaseVerifier* { return m_release_verifier; };
    env.network_id = SigningNetworkId();
    env.now_unix = []() -> int64_t { return GetTime<std::chrono::seconds>().count(); };
    env.on_admitted = [this](const specie::tx::BatchId& id, int64_t source_peer_id) {
      std::function<void(const uint256&, int64_t)> fn;
      {
        std::lock_guard<std::mutex> lk(m_relbatch_hooks_mtx);
        fn = m_relbatch_relay;
      }
      if (fn) {
        uint256 u;
        std::memcpy(u.begin(), id.data(), 32);
        fn(u, source_peer_id);
      }
    };
    env.on_peer_penalty = [this](int64_t peer_id, int penalty, const std::string& reason) {
      std::function<void(int64_t, int, const std::string&)> fn;
      {
        std::lock_guard<std::mutex> lk(m_relbatch_hooks_mtx);
        fn = m_relbatch_peer_penalty;
      }
      if (fn)
        fn(peer_id, penalty, reason);
    };
    env.on_p2p_finished = [this](const specie::tx::BatchId& id, bool) {
      std::function<void(const uint256&)> fn;
      {
        std::lock_guard<std::mutex> lk(m_relbatch_hooks_mtx);
        fn = m_relbatch_p2p_finished;
      }
      if (fn) {
        uint256 u;
        std::memcpy(u.begin(), id.data(), 32);
        fn(u);
      }
    };
    m_release_admission =
        std::make_unique<specie::mempool::ReleaseAdmission>(std::move(env), m_min_release_batch_fee.load());
    m_release_admission->Start();
  }
  return true;
}

bool NodeContext::RebuildBridgeFromChain() {
  AssertLockHeld(::cs_main);
  return m_chainstate ? RebuildBridgeTo(m_chainstate->ActiveTip()) : false;
}

bool NodeContext::BridgeMatchesCommittedRoot(const ::CBlockIndex* target) const {
  AssertLockHeld(::cs_main);
  if (!m_bridge || !target)
    return false;
  specie::tx::Word bd{};
  if (target->nHeight > 0) {
    specie::tx::BlockBody bb;
    int got_h = 0;
    if (!GetBlockBody(target->GetBlockHash().ToString(), bb, got_h))
      return false;
    std::vector<specie::chainstate::TransitionOp> ops;
    if (!specie::chainstate::BuildBridgeOps(bb, static_cast<uint64_t>(target->nHeight), ops))
      return false;
    bd = specie::chainstate::ComputeBridgeOpDigest(ops);
  }
  const specie::tx::Word live = m_bridge->BridgeRoot(bd);
  return std::memcmp(live.data(), target->bridgeRoot.data(), 48) == 0;
}

bool NodeContext::RebuildBridgeTo(const ::CBlockIndex* target, bool prime_full_path) {
  AssertLockHeld(::cs_main);
  ++m_bridge_rebuild_count;
  if (!m_bridge)
    return false;
  if (!target || target->nHeight == 0) {
    m_bridge->Reset();
    if (target) {
      const specie::tx::Word genesis_root = m_bridge->BridgeRoot(specie::tx::Word{});
      if (std::memcmp(genesis_root.data(), target->bridgeRoot.data(), 48) != 0) {
        LOG_ERROR("bridge rebuild: genesis root does not match committed bridgeRoot");
        return false;
      }
    }
    return true;
  }

  std::vector<const ::CBlockIndex*> chain;
  chain.reserve(static_cast<size_t>(target->nHeight));
  for (const ::CBlockIndex* a = target; a && a->nHeight > 0; a = a->pprev)
    chain.push_back(a);
  std::reverse(chain.begin(), chain.end());

  m_bridge->Reset();

  // Match steady-state kSnapshotDepth so post-restart rebuilds bound snapshot RAM identically.
  static constexpr int64_t kMaxPrimedSnapshots = static_cast<int64_t>(specie::chainstate::BridgeState::kSnapshotDepth);
  const int64_t floor = m_chainstate ? m_chainstate->FinalityFloor() : 0;
  const int64_t prime_from = std::max<int64_t>(floor, static_cast<int64_t>(target->nHeight) - kMaxPrimedSnapshots);
  if (prime_full_path)
    m_last_prime_count = 0;

  for (const ::CBlockIndex* idx : chain) {
    const int h = idx->nHeight;

    specie::tx::BlockBody bb;
    int got_h = 0;
    if (!GetBlockBody(idx->GetBlockHash().ToString(), bb, got_h)) {
      LOG_ERROR("bridge rebuild: block body missing at height {} — cannot replay", h);
      return false;
    }

    const uint64_t base_fee = idx->baseFee;
    const uint64_t height = static_cast<uint64_t>(h);
    const auto fee_burned = specie::chainstate::BridgeState::BurnedFeeAt(base_fee, height);

    if (prime_full_path && h > prime_from) {
      specie::tx::Word key{};
      const uint256 ih = idx->GetBlockHash();
      std::memcpy(key.data(), ih.data(), 32);
      m_bridge->SnapshotFor(key, true);
      ++m_last_prime_count;
    }

    if (m_bridge->ApplyBlock(bb, fee_burned, height) != specie::chainstate::BridgeState::ApplyError::Ok) {
      LOG_ERROR("bridge rebuild: block at height {} was accepted once but its bridge ops no longer "
                "apply — the chain and this engine disagree",
                h);
      return false;
    }

    bool has_bridge_ops = !bb.releases.empty();
    if (!has_bridge_ops) {
      for (const auto& t : bb.txs) {
        if (specie::consensus::BridgeOpsInTx(t) > 0) {
          has_bridge_ops = true;
          break;
        }
      }
    }
    if ((prime_full_path && h >= prime_from) || has_bridge_ops || idx == target) {
      std::vector<specie::chainstate::TransitionOp> bd_ops;
      if (!specie::chainstate::BuildBridgeOps(bb, height, bd_ops)) {
        LOG_ERROR("bridge rebuild: failed to derive bridge ops at height {}", h);
        return false;
      }
      const specie::tx::Word block_bd = specie::chainstate::ComputeBridgeOpDigest(bd_ops);
      const specie::tx::Word rebuilt = m_bridge->BridgeRoot(block_bd);
      if (std::memcmp(rebuilt.data(), idx->bridgeRoot.data(), 48) != 0) {
        LOG_ERROR("bridge rebuild: replayed root does not match the committed bridgeRoot at height {}", h);
        return false;
      }
    }
  }

  const uint256 target_hash = target->GetBlockHash();
  if (!m_bridge->Persist(static_cast<uint64_t>(target->nHeight), std::span<const uint8_t>(target_hash.begin(), 32)))
    LOG_WARN("bridge: rebuilt to height {} but Persist FAILED — bridge.dat not written; will re-derive "
             "from chain on the next persist/restart",
             target->nHeight);
  else
    LOG_INFO("bridge: rebuilt from the chain to height {} (root matches the header)", target->nHeight);
  return true;
}

specie::tx::Word NodeContext::CoinbaseOwnerForHeight(int height) const {
  if (m_coinbase_owner_fixed)
    return m_mining_owner;

  specie::tx::Word owner = m_mining_owner;
  const uint32_t h = static_cast<uint32_t>(height < 0 ? 0 : height);
  const uint32_t lo = h % specie::tx::FIELD_MODULUS;
  const uint32_t hi = h / specie::tx::FIELD_MODULUS;
  for (int i = 0; i < 4; ++i)
    owner[4 + i] = static_cast<uint8_t>((lo >> (8 * i)) & 0xff);
  for (int i = 0; i < 4; ++i)
    owner[8 + i] = static_cast<uint8_t>((hi >> (8 * i)) & 0xff);
  return owner;
}

bool NodeContext::MineTo(int target_height) {
  if (Height() >= target_height)
    return true;
  const int agg_lag = static_cast<int>(specie::consensus::AGG_LAG);
  int agg_pending_retries = 0;
  while (Height() < target_height) {
    if (ShutdownWasRequested()) {
      LOG_INFO("mining: shutdown requested — stopping the miner");
      return false;
    }
    const int need = Height() + 1 - agg_lag;
    if (need > 0) {
      while (!WaitForProducerHeight(need, m_producer_wait_timeout_ms)) {
        if (ShutdownWasRequested()) {
          LOG_INFO("mining: shutdown requested while waiting for the producer — stopping the miner");
          return false;
        }
        const int fail = m_producer_failed_height.load();
        if (fail >= 0 && fail <= need) {
          LOG_WARN("mining: producer FAILED at height {} (need agg({})) — stopping the miner", fail, need);
          return false;
        }
        if (m_producer_stop.load())
          return false;
        LOG_INFO("mining: waiting for the aggregate producer to reach height {} (cursor {}) — "
                 "cold-start bake or prove recovery in progress",
                 need,
                 m_producer_cursor_height.load());
      }
    }
    std::string hash;
    const MintOutcome o = GenerateBlock(CoinbaseOwnerForHeight(Height() + 1), {}, hash);
    if (o == MintOutcome::Failed)
      return false;
    if (o == MintOutcome::AggPending) {
      if (m_producer_stop.load())
        return false;
      const int fail = m_producer_failed_height.load();
      if (fail >= 0 && fail <= need) {
        LOG_WARN("mining: producer FAILED at height {} — stopping the miner", fail);
        return false;
      }
      if (!m_prove || !m_fold_client) {
        if (AggregateRelayEnabled()) {
          if (ShutdownWasRequested())
            return false;
          if (++agg_pending_retries % 10 == 1) {
            LOG_INFO("mining: no local producer — waiting for RELAYED aggregate coverage to reach "
                     "height {} (coverage {}); a peer prover must supply it",
                     need,
                     CoverageHeight());
          }
          std::this_thread::sleep_for(std::chrono::seconds(1));
          continue;
        }
        LOG_WARN("mining: aggregate gate unsatisfied at height {} — this node runs no producer (-prove "
                 "off) AND no aggregate relay, so coverage cannot arrive. Stopping the miner.",
                 need);
        return false;
      }
      if (++agg_pending_retries % 10 == 1) {
        LOG_INFO("mining: aggregate gate not satisfied yet (producer cursor {}, need {}) — waiting",
                 m_producer_cursor_height.load(),
                 need);
      }
      std::this_thread::sleep_for(std::chrono::seconds(1));
      continue;
    }
    agg_pending_retries = 0;
  }
  WaitForProducerIdle(m_producer_wait_timeout_ms);
  return Height() >= target_height;
}

int NodeContext::Height() const {
  if (!m_chainstate)
    return -1;
  LOCK(::cs_main);
  return m_chainstate->GetChainHeight();
}

uint32_t NodeContext::RingDepth() const {
  return m_params.GetConsensus().nRingDepth;
}
uint32_t NodeContext::SigningNetworkId() const {
  return specie::chainstate::SigningNetworkId(m_params.GetChainType());
}

std::optional<specie::anchor::AnchorRoot> NodeContext::FrontierRootOfAncestry(const ::CBlockIndex* top,
                                                                              uint64_t H) const {
  AssertLockHeld(::cs_main);
  if (!top || H > static_cast<uint64_t>(top->nHeight))
    return std::nullopt;

  const ::CBlockIndex* target = top->GetAncestor(static_cast<int>(H));
  if (!target)
    return std::nullopt;

  if (m_history) {
    std::array<uint8_t, 32> tip_id{};
    const uint256 th = target->GetBlockHash();
    std::copy(th.begin(), th.end(), tip_id.begin());
    if (const auto r = m_history->RootAtCount(H + 1, tip_id)) {
      specie::anchor::AnchorRoot out{};
      specie::ledger::WordToBytes(r->data(), out.data());
      return out;
    }
  }

  const std::string key = target->GetBlockHash().ToString();
  if (auto it = m_frontier_root_cache.find(key); it != m_frontier_root_cache.end())
    return it->second;

  ++m_frontier_root_replays;
  specie::node::HistoryArchive arc;
  for (uint64_t h = 0; h <= H; ++h) {
    const ::CBlockIndex* a = top->GetAncestor(static_cast<int>(h));
    if (!a)
      return std::nullopt;
    const uint256 id = a->GetBlockHash();
    if (!arc.Append(id.begin()))
      return std::nullopt;
  }
  const auto f = arc.FrontierAt(H + 1);
  if (!f)
    return std::nullopt;
  const specie_core::W12 root = f->root();
  specie::anchor::AnchorRoot out{};
  specie::ledger::WordToBytes(root.data(), out.data());

  m_frontier_root_cache.emplace(key, out);
  m_frontier_root_cache_fifo.push_back(key);
  if (m_frontier_root_cache_fifo.size() > kFrontierRootCacheMax) {
    m_frontier_root_cache.erase(m_frontier_root_cache_fifo.front());
    m_frontier_root_cache_fifo.pop_front();
  }
  return out;
}

std::optional<specie::anchor::AnchorRoot> NodeContext::FrontierRootAt(uint64_t H) const {
  AssertLockHeld(::cs_main);
  if (!m_chainstate)
    return std::nullopt;
  return FrontierRootOfAncestry(m_chainstate->ActiveTip(), H);
}

std::optional<specie::anchor::AnchorRoot> NodeContext::RootAtHeight(uint64_t height) const {
  if (!m_chainstate)
    return std::nullopt;
  LOCK(::cs_main);
  return FrontierRootAt(height);
}

// spec: def:btcanchor, def:hdrid
std::optional<specie::anchor::AnchorId> NodeContext::HeaderIdAtHeight(uint64_t height) const {
  if (!m_chainstate)
    return std::nullopt;
  LOCK(::cs_main);
  const ::CBlockIndex* tip = m_chainstate->ActiveTip();
  if (!tip || tip->nHeight < 0 || height > static_cast<uint64_t>(tip->nHeight))
    return std::nullopt;
  const ::CBlockIndex* idx = m_chainstate->GetBlockAtHeight(static_cast<int>(height));
  if (!idx)
    return std::nullopt;
  specie::anchor::AnchorId id{};
  std::memcpy(id.data(), idx->GetBlockHash().data(), 32);
  return id;
}

std::optional<std::string> NodeContext::AnchorIdHexAt(uint64_t height) const {
  const auto id = HeaderIdAtHeight(height);
  if (!id)
    return std::nullopt;
  return HexStr(*id);
}

std::optional<NodeContext::AnchorSnapshot> NodeContext::GetAnchorSnapshot(int confs, std::string* err_out) const {
  if (!m_chainstate) {
    if (err_out)
      *err_out = "No chainstate";
    return std::nullopt;
  }
  LOCK(::cs_main);
  const ::CBlockIndex* tip = m_chainstate->ActiveTip();
  if (!tip) {
    if (err_out)
      *err_out = "No chain tip";
    return std::nullopt;
  }
  const int64_t H = static_cast<int64_t>(tip->nHeight) - confs;
  if (H < 0) {
    if (err_out)
      *err_out =
          "chain too short to anchor " + std::to_string(confs) + " deep (tip=" + std::to_string(tip->nHeight) + ")";
    return std::nullopt;
  }
  const ::CBlockIndex* idx = m_chainstate->GetBlockAtHeight(static_cast<int>(H));
  if (!idx) {
    if (err_out)
      *err_out = "could not obtain the header id at H";
    return std::nullopt;
  }
  specie::anchor::AnchorId id{};
  std::memcpy(id.data(), idx->GetBlockHash().data(), 32);
  AnchorSnapshot snap;
  snap.tip = tip->nHeight;
  snap.height = H;
  snap.id_hex = HexStr(id);
  snap.magic = AnchorMagic();
  return snap;
}

uint64_t NodeContext::FinalityFloor() const {
  if (!m_chainstate)
    return 0;
  LOCK(::cs_main);
  const int64_t f = m_chainstate->FinalityFloor();
  return f > 0 ? static_cast<uint64_t>(f) : 0;
}

NodeContext::FloorRaiseResult NodeContext::RaiseFinalityFloorLocked(uint64_t height,
                                                                    const specie::anchor::AnchorId& expected_id,
                                                                    const std::optional<int64_t>& btc_block_height,
                                                                    const std::optional<uint256>& btc_block_hash,
                                                                    const std::optional<uint256>& btc_txid,
                                                                    int min_confs) {
  if (!m_chainstate)
    return FloorRaiseResult::RacedOrIneligible;
  const ::CBlockIndex* tip = m_chainstate->ActiveTip();
  if (!tip || tip->nHeight < 0 || height > static_cast<uint64_t>(tip->nHeight))
    return FloorRaiseResult::RacedOrIneligible;
  const int64_t cur = m_chainstate->FinalityFloor();
  if (static_cast<int64_t>(height) <= cur)
    return FloorRaiseResult::AlreadyFinal;
  // spec: def:btcanchor
  const ::CBlockIndex* idx = m_chainstate->GetBlockAtHeight(static_cast<int>(height));
  if (!idx)
    return FloorRaiseResult::RacedOrIneligible;
  specie::anchor::AnchorId cur_id{};
  std::memcpy(cur_id.data(), idx->GetBlockHash().data(), 32);
  if (cur_id != expected_id)
    return FloorRaiseResult::RacedOrIneligible;

  specie::storage::BlockDB::FinalityFloorRecord rec;
  rec.height = height;
  rec.has_identity = true;
  rec.block_hash = cur_id;
  if (btc_block_hash) {
    rec.has_btc_anchor = true;
    rec.btc_block_height = btc_block_height.value_or(0);
    std::memcpy(rec.btc_block_hash.data(), btc_block_hash->begin(), 32);
    if (btc_txid)
      std::memcpy(rec.btc_txid.data(), btc_txid->begin(), 32);
  }
  if (m_db && !m_db->WriteFinalityFloorRecord(rec)) {
    LOG_ERROR("FATAL: failed to persist finality-floor raise to height {} — storage error; keeping floor at {}",
              height,
              cur);
    return FloorRaiseResult::StorageError;
  }
  m_chainstate->SetFinalityFloor(static_cast<int64_t>(height));
  if (btc_block_hash) {
    m_floor_has_btc_anchor = true;
    m_floor_btc_block_height = btc_block_height.value_or(0);
    m_floor_btc_block_hash = *btc_block_hash;
    m_floor_btc_txid = btc_txid.value_or(uint256{});
    m_floor_btc_min_confs = min_confs > 0 ? min_confs : (IsRegtest() ? 1 : 6);
    m_floor_unbacked = false;
  }
  return FloorRaiseResult::Raised;
}

NodeContext::FloorRaiseResult NodeContext::RaiseFinalityFloorEx(uint64_t height,
                                                                const specie::anchor::AnchorId& expected_id) {
  if (!m_chainstate)
    return FloorRaiseResult::RacedOrIneligible;
  LOCK(::cs_main);
  return RaiseFinalityFloorLocked(height, expected_id, std::nullopt, std::nullopt, std::nullopt, 6);
}

bool NodeContext::RaiseFinalityFloor(uint64_t height, const specie::anchor::AnchorId& expected_id) {
  return RaiseFinalityFloorEx(height, expected_id) == FloorRaiseResult::Raised;
}

NodeContext::FloorRaiseResult NodeContext::RaiseFinalityFloorForBtcAnchorEx(uint64_t height,
                                                                            const specie::anchor::AnchorId& expected_id,
                                                                            const uint256& btc_block_hash,
                                                                            const uint256& btc_txid,
                                                                            int min_confs) {
  if (!m_chainstate)
    return FloorRaiseResult::RacedOrIneligible;
  LOCK(::cs_main);
  if (!m_btc_spv)
    return FloorRaiseResult::RacedOrIneligible;
  const auto depth = m_btc_spv->Depth(btc_block_hash);
  if (!depth || *depth < static_cast<int64_t>(min_confs))
    return FloorRaiseResult::RacedOrIneligible;

  // spec: rule:btcfinality
  // Settled-chain and successor-work gates: refuse to raise the irreversible finality floor
  // while a heavier known header branch forks below H or while successor work is insufficient.
  const ::CBlockIndex* tip = m_chainstate->ActiveTip();
  const int64_t tip_h = tip ? tip->nHeight : -1;
  if (!tip || tip_h < 0 || height > static_cast<uint64_t>(tip_h) ||
      static_cast<uint64_t>(tip_h) - height < static_cast<uint64_t>(specie::anchor::ANCHOR_SPECIE_FINALIZATION_DEPTH))
    return FloorRaiseResult::RacedOrIneligible;

  const ::CBlockIndex* best_hdr = m_chainstate->GetBestHeader();
  if (best_hdr && best_hdr != tip && best_hdr->nChainWork > tip->nChainWork) {
    const ::CBlockIndex* fork = ::LastCommonAncestor(tip, best_hdr);
    if (!fork || static_cast<uint64_t>(fork->nHeight) < height)
      return FloorRaiseResult::AwaitingSync;
  }

  const ::CBlockIndex* idx = m_chainstate->GetBlockAtHeight(static_cast<int>(height));
  if (!idx)
    return FloorRaiseResult::RacedOrIneligible;
  // Require the successors above H to carry at least half of k full-difficulty blocks of work so
  // ASERT-decayed cheap successors on a stale/eclipsed fork cannot satisfy the depth gate.
  const arith_uint256 block_h_work =
      idx->pprev ? arith_uint256(idx->nChainWork - idx->pprev->nChainWork) : idx->nChainWork;
  const arith_uint256 succ_work(tip->nChainWork - idx->nChainWork);
  if (succ_work < block_h_work * (specie::anchor::ANCHOR_SPECIE_FINALIZATION_DEPTH / 2))
    return FloorRaiseResult::AwaitingSync;

  const auto btc_h = m_btc_spv->HeightOf(btc_block_hash);
  return RaiseFinalityFloorLocked(height, expected_id, btc_h, btc_block_hash, btc_txid, min_confs);
}

bool NodeContext::RaiseFinalityFloorForBtcAnchor(uint64_t height,
                                                 const specie::anchor::AnchorId& expected_id,
                                                 const uint256& btc_block_hash,
                                                 int min_confs) {
  return RaiseFinalityFloorForBtcAnchorEx(height, expected_id, btc_block_hash, uint256{}, min_confs) ==
         FloorRaiseResult::Raised;
}

NodeContext::ConflictRecordResult NodeContext::RecordAnchorConflict(const AnchorConflict& c) {
  static constexpr size_t kMaxConflicts = 256;
  const auto conflict_less = [](const AnchorConflict& a, const AnchorConflict& b) {
    if (a.height != b.height)
      return a.height < b.height;
    if (a.anchored_id != b.anchored_id)
      return a.anchored_id < b.anchored_id;
    return a.btc_txid < b.btc_txid;
  };
  const auto persist_list = [&](const char* op) -> bool {
    if (!m_db) {
      m_anchor_conflict_unpersisted = false;
      return true;
    }
    std::vector<specie::storage::BlockDB::AnchorConflictRecord> to_write;
    to_write.reserve(m_anchor_conflicts.size());
    for (const auto& e : m_anchor_conflicts)
      to_write.push_back({e.height, e.our_id, e.anchored_id, e.btc_txid});
    if (!m_db->WriteAnchorConflicts(to_write)) {
      m_anchor_conflict_unpersisted = true;
      LOG_ERROR("ANCHOR CONFLICT at Specie height {}: durable persist FAILED ({}) — the alert is retained "
                "in memory for this session but would be LOST on restart; investigate storage.",
                c.height,
                op);
      return false;
    }
    m_anchor_conflict_unpersisted = false;
    return true;
  };

  std::lock_guard<std::mutex> acl(m_anchor_conflict_mu);
  for (const auto& existing : m_anchor_conflicts) {
    if (existing.height == c.height && existing.anchored_id == c.anchored_id && existing.btc_txid == c.btc_txid) {
      if (m_anchor_conflict_unpersisted) {
        return persist_list("retry") ? ConflictRecordResult::Duplicate : ConflictRecordResult::PersistFailed;
      }
      return ConflictRecordResult::Duplicate;
    }
  }
  if (m_anchor_conflicts.size() >= kMaxConflicts) {
    // A latched alert leaves only by an operator ack, so a full set refuses the new entry.
    LOG_WARN("ANCHOR CONFLICT at Specie height {}: latch cap ({}) reached — not latching this entry until "
             "existing conflicts are acknowledged.",
             c.height,
             kMaxConflicts);
    return ConflictRecordResult::CapacityFull;
  }
  m_anchor_conflicts.push_back(c);
  std::sort(m_anchor_conflicts.begin(), m_anchor_conflicts.end(), conflict_less);
  return persist_list("record") ? ConflictRecordResult::Recorded : ConflictRecordResult::PersistFailed;
}

NodeContext::ConflictRecordResult NodeContext::RecordAnchorConflictIfStillConflicting(
    uint64_t height,
    const specie::anchor::AnchorId& anchored_id,
    const uint256& btc_txid,
    const uint256& btc_block_hash,
    int min_confs) {
  if (!m_chainstate)
    return ConflictRecordResult::NotConflicting;
  LOCK(::cs_main);
  if (!m_btc_spv)
    return ConflictRecordResult::NotConflicting;
  const auto depth = m_btc_spv->Depth(btc_block_hash);
  if (!depth || *depth < static_cast<int64_t>(min_confs))
    return ConflictRecordResult::NotConflicting;
  const ::CBlockIndex* tip = m_chainstate->ActiveTip();
  if (!tip || tip->nHeight < 0 || height > static_cast<uint64_t>(tip->nHeight))
    return ConflictRecordResult::NotConflicting;
  const ::CBlockIndex* idx = m_chainstate->GetBlockAtHeight(static_cast<int>(height));
  if (!idx)
    return ConflictRecordResult::NotConflicting;
  specie::anchor::AnchorId cur_id{};
  std::memcpy(cur_id.data(), idx->GetBlockHash().data(), 32);
  if (cur_id == anchored_id)
    return ConflictRecordResult::NotConflicting;

  AnchorConflict c;
  c.height = height;
  c.our_id = cur_id;
  c.anchored_id = anchored_id;
  std::memcpy(c.btc_txid.data(), btc_txid.begin(), 32);
  return RecordAnchorConflict(c);
}

bool NodeContext::HasUnpersistedAnchorConflict() const {
  std::lock_guard<std::mutex> acl(m_anchor_conflict_mu);
  return m_anchor_conflict_unpersisted;
}

std::optional<NodeContext::AnchorConflict> NodeContext::GetAnchorConflict() const {
  std::lock_guard<std::mutex> acl(m_anchor_conflict_mu);
  if (m_anchor_conflicts.empty())
    return std::nullopt;
  return m_anchor_conflicts.front();
}

std::vector<NodeContext::AnchorConflict> NodeContext::GetAnchorConflicts() const {
  std::lock_guard<std::mutex> acl(m_anchor_conflict_mu);
  return m_anchor_conflicts;
}

NodeContext::ClearOutcome NodeContext::ClearAnchorConflict(std::optional<uint64_t> only_if_height,
                                                           std::optional<std::array<uint8_t, 32>> only_if_btc_txid,
                                                           std::optional<std::array<uint8_t, 32>> only_if_anchored_id) {
  std::lock_guard<std::mutex> acl(m_anchor_conflict_mu);
  if (m_anchor_conflicts.empty())
    return {false, false, 0, false, 0, false};
  const uint64_t first_h = m_anchor_conflicts.front().height;
  std::vector<AnchorConflict> remaining;
  size_t matched_count = 0;
  for (const auto& c : m_anchor_conflicts) {
    const bool match_h = !only_if_height || c.height == *only_if_height;
    const bool match_tx = !only_if_btc_txid || c.btc_txid == *only_if_btc_txid;
    const bool match_id = !only_if_anchored_id || c.anchored_id == *only_if_anchored_id;
    if (match_h && match_tx && match_id) {
      ++matched_count;
    } else {
      remaining.push_back(c);
    }
  }
  if (matched_count == 0)
    return {false, true, first_h, false, m_anchor_conflicts.size(), false};
  if (matched_count > 1)
    return {false, true, first_h, false, m_anchor_conflicts.size(), true};

  if (m_db) {
    std::vector<specie::storage::BlockDB::AnchorConflictRecord> to_write;
    to_write.reserve(remaining.size());
    for (const auto& e : remaining)
      to_write.push_back({e.height, e.our_id, e.anchored_id, e.btc_txid});
    if (!m_db->WriteAnchorConflicts(to_write))
      return {false, true, first_h, true, m_anchor_conflicts.size(), false};
  }
  m_anchor_conflict_unpersisted = false;
  m_anchor_conflicts = std::move(remaining);
  return {true, true, only_if_height.value_or(first_h), false, m_anchor_conflicts.size(), false};
}

void NodeContext::UpdateFloorBackingLocked() {
  if (!m_floor_has_btc_anchor) {
    m_floor_unbacked = false;
    return;
  }
  if (!m_btc_spv)
    return;
  const int need = IsRegtest() ? std::max(1, m_floor_btc_min_confs) : std::max(6, m_floor_btc_min_confs);
  if (m_btc_spv->TipHeight() < m_floor_btc_block_height + need - 1)
    return;
  const auto d = m_btc_spv->Depth(m_floor_btc_block_hash);
  if (!d || *d < need) {
    if (!m_floor_unbacked) {
      LOG_ERROR("FINALITY FLOOR UNBACKED: justifying Bitcoin anchor block {} (height {}) is no longer buried {} deep "
                "on the tracked Bitcoin chain — floor is NOT lowered; investigate.",
                m_floor_btc_block_hash.GetHex(),
                m_floor_btc_block_height,
                need);
    }
    m_floor_unbacked = true;
  } else {
    m_floor_unbacked = false;
  }
}

bool NodeContext::RestorePersistedBtcSpvLocked() {
  if (!m_btc_spv || !m_db)
    return true;
  std::vector<specie::storage::BlockDB::BtcSpvHeaderRecord> persisted;
  bool complete = true;
  m_db->ReadBtcSpvHeaders(persisted, &complete);
  if (!complete) {
    LOG_ERROR("FATAL: persisted Bitcoin SPV header reload encountered an iterator error or malformed record — "
              "refusing to silently drop SPV headers; inspect storage or resync.");
    return false;
  }
  if (persisted.empty())
    return true;
  const int64_t now = GetTime<std::chrono::seconds>().count();
  size_t replayed = 0;
  for (const auto& rec : persisted) {
    const auto hdr = specie::spv::BtcHeaderFromBytes(rec.header);
    if (!hdr || std::memcmp(hdr->Hash().begin(), rec.hash.data(), 32) != 0) {
      LOG_ERROR("FATAL: persisted Bitcoin SPV header at height {} is malformed or hash-mismatched — "
                "refusing to silently skip corrupt SPV records.",
                rec.height);
      return false;
    }
    if (rec.height <= m_btc_spv->CheckpointHeight())
      continue;
    if (m_btc_spv->AddHeader(*hdr, now) == specie::spv::SpvHeaderChain::Accept::Accepted)
      ++replayed;
  }
  if (replayed > 0) {
    LOG_INFO("Bitcoin-anchoring: restored {} persisted SPV header(s); tip height {}", replayed, m_btc_spv->TipHeight());
  }
  return true;
}

void NodeContext::ConfigureBtcAnchorChain(const specie::spv::BtcHeader& checkpoint,
                                          int64_t checkpoint_height,
                                          const specie::spv::SpvChainParams& params) {
  LOCK(::cs_main);
  m_btc_spv = std::make_unique<specie::spv::SpvHeaderChain>(checkpoint, checkpoint_height, params);
  m_btc_anchor_powlimit = params.pow_limit;
  if (!RestorePersistedBtcSpvLocked()) {
    m_btc_spv.reset();
    throw std::runtime_error("persisted Bitcoin SPV header store is corrupt or unreadable");
  }
  UpdateFloorBackingLocked();
}

specie::anchor::AnchorMagic NodeContext::AnchorMagic() const {
  switch (m_params.GetChainType()) {
  case specie::chainstate::ChainType::MAIN:
    return specie::anchor::ANCHOR_MAGIC_MAINNET;
  case specie::chainstate::ChainType::TESTNET:
    return specie::anchor::ANCHOR_MAGIC_TESTNET;
  case specie::chainstate::ChainType::REGTEST:
    return specie::anchor::ANCHOR_MAGIC_REGTEST;
  }
  std::abort();
}

uint256 NodeContext::BtcAnchorPowLimit() const {
  LOCK(::cs_main);
  return m_btc_spv ? m_btc_anchor_powlimit : specie::spv::MainnetPowLimit();
}

int64_t NodeContext::SubmitBtcHeaders(const std::vector<specie::spv::BtcHeader>& headers) {
  LOCK(::cs_main);
  if (!m_btc_spv)
    return -1;
  const int64_t now = GetTime<std::chrono::seconds>().count();
  const auto accepted =
      m_btc_spv->AddHeaders(headers, now, [this](std::span<const specie::spv::SpvHeaderChain::NewHeader> added) {
        if (!m_db)
          return;
        std::vector<specie::storage::BlockDB::BtcSpvHeaderRecord> records;
        records.reserve(added.size());
        for (const auto& entry : added) {
          auto& record = records.emplace_back();
          record.height = entry.height;
          std::copy(entry.hash.begin(), entry.hash.end(), record.hash.begin());
          const auto wire = specie::spv::BtcHeaderToBytes(entry.header);
          std::copy(wire.begin(), wire.end(), record.header.begin());
        }
        if (!m_db->WriteBtcSpvHeaders(records)) {
          LOG_ERROR("Bitcoin-anchoring: failed to persist {} SPV header(s) to BlockDB", records.size());
          throw dbwrapper_error("Failed to persist Bitcoin headers. Retry the batch after storage is available.");
        }
      });
  UpdateFloorBackingLocked();
  return accepted;
}

std::optional<int64_t> NodeContext::BtcAnchorDepth(const uint256& btc_block_hash) const {
  LOCK(::cs_main);
  if (!m_btc_spv)
    return std::nullopt;
  return m_btc_spv->Depth(btc_block_hash);
}

int64_t NodeContext::BtcAnchorTipHeight() const {
  LOCK(::cs_main);
  return m_btc_spv ? m_btc_spv->TipHeight() : -1;
}

uint32_t NodeContext::BtcAnchorTipTime() const {
  LOCK(::cs_main);
  return m_btc_spv ? m_btc_spv->TipTime() : 0;
}

uint256 NodeContext::BtcAnchorTipHash() const {
  LOCK(::cs_main);
  return m_btc_spv ? m_btc_spv->Tip() : uint256();
}

int64_t NodeContext::BtcAnchorCheckpointHeight() const {
  LOCK(::cs_main);
  return m_btc_spv ? m_btc_spv->CheckpointHeight() : -1;
}

uint256 NodeContext::BtcAnchorCheckpointHash() const {
  LOCK(::cs_main);
  return m_btc_spv ? m_btc_spv->CheckpointHash() : uint256();
}

bool NodeContext::BtcAnchorCaughtUp() const {
  LOCK(::cs_main);
  if (!m_btc_spv)
    return false;
  const int64_t now = GetTime<std::chrono::seconds>().count();
  const int64_t tip_time = static_cast<int64_t>(m_btc_spv->TipTime());
  static constexpr int64_t kCaughtUpWindowSeconds = 6 * 60 * 60;
  return tip_time > 0 && now - tip_time <= kCaughtUpWindowSeconds;
}

std::string NodeContext::BtcFloorBackingStatus() const {
  LOCK(::cs_main);
  if (!m_floor_has_btc_anchor)
    return "none";
  if (!m_btc_spv)
    return "unconfigured";
  const int need = IsRegtest() ? std::max(1, m_floor_btc_min_confs) : std::max(6, m_floor_btc_min_confs);
  if (m_btc_spv->TipHeight() < m_floor_btc_block_height + need - 1)
    return "awaiting-spv-catchup";
  return m_floor_unbacked ? "unbacked" : "backed";
}

bool NodeContext::IsFloorUnbacked() const {
  LOCK(::cs_main);
  return m_floor_unbacked;
}

std::optional<NodeContext::FloorRefusedInfo> NodeContext::GetFloorRefusedBranch() const {
  if (!m_chainstate)
    return std::nullopt;
  LOCK(::cs_main);
  const auto br = m_chainstate->GetFloorRefusedBranch();
  if (!br)
    return std::nullopt;
  return FloorRefusedInfo{br->tip_hash.GetHex(), br->tip_height, br->fork_height};
}

int NodeContext::BestHeaderHeight() const {
  if (!m_chainstate)
    return -1;
  LOCK(::cs_main);
  const ::CBlockIndex* h = m_chainstate->GetBestHeader();
  return h ? h->nHeight : -1;
}

NodeContext::AggproofStatus NodeContext::GetAggproofStatus() const {
  LOCK(::cs_main);
  AggproofStatus s;
  s.enforce = m_aggproof_enforce;
  s.proving = m_prove;
  s.relay = (m_agg_store != nullptr);
  s.agg_lag = specie::consensus::AGG_LAG;

  s.initialblockdownload = !m_chainstate || m_chainstate->IsInitialBlockDownload();

  const ::CBlockIndex* tip = m_chainstate ? m_chainstate->ActiveTip() : nullptr;
  const ::CBlockIndex* best = BlockingBranchRef();
  s.tip_height = tip ? tip->nHeight : -1;
  s.best_header_height = best ? best->nHeight : -1;
  s.coverage_height = CoverageHeight();
  s.blocking_coverage_height = BlockingBranchCoverage();

  s.max_connectable_height = std::max<int64_t>(s.agg_lag, s.coverage_height + s.agg_lag);
  const int64_t blocking_connectable = std::max<int64_t>(s.agg_lag, s.blocking_coverage_height + s.agg_lag);

  s.halted = AggproofHalted(s.enforce, s.initialblockdownload, s.best_header_height, blocking_connectable);

  const int64_t now_mono =
      m_mono_now_for_test >= 0
          ? m_mono_now_for_test
          : std::chrono::duration_cast<std::chrono::seconds>(std::chrono::steady_clock::now().time_since_epoch())
                .count();
  s.blocked_seconds =
      AggproofBlockedSeconds(s.halted, m_agg_fr_episode, now_mono, m_agg_prev_episode, m_agg_blocked_since);

  s.failed_rounds = m_agg_failed_rounds;

  {
    std::lock_guard<std::mutex> psl(m_prove_stats_mu);
    s.own_production_height = m_prove_stats.own_height;
    s.folds_this_session = m_prove_stats.folds;
    s.last_prove_ms = m_prove_stats.last_ms;
    s.avg_prove_ms = m_prove_stats.folds > 0 ? m_prove_stats.sum_ms / m_prove_stats.folds : -1;
  }
  if (s.coverage_height >= 0 && tip) {
    if (const ::CBlockIndex* cov_idx = tip->GetAncestor(static_cast<int>(s.coverage_height))) {
      if (auto sz = AggregateSizeForBlockHex(cov_idx->GetBlockHash().GetHex()))
        s.frontier_aggregate_bytes = static_cast<int64_t>(*sz);
    }
  }
  return s;
}

static double DifficultyFromBits(uint32_t nBits) {
  int nShift = (nBits >> 24) & 0xff;
  double dDiff = double(0x0000ffff) / double(nBits & 0x00ffffff);
  while (nShift < 29) {
    dDiff *= 256.0;
    nShift++;
  }
  while (nShift > 29) {
    dDiff /= 256.0;
    nShift--;
  }
  return dDiff;
}

namespace {
std::string Hex48Of(const specie::tx::Word& w) {
  static const char* k = "0123456789abcdef";
  std::string o;
  o.reserve(96);
  for (uint8_t b : w) {
    o.push_back(k[b >> 4]);
    o.push_back(k[b & 0xf]);
  }
  return o;
}
}

NodeContext::BridgeMembership NodeContext::GetBridgeMembership(const std::string& block_hash_hex) const {
  BridgeMembership m;
  if (!m_chainstate)
    return m;

  struct Step {
    std::string hash;
    uint64_t height;
    uint64_t base_fee;
  };
  std::vector<Step> chain;
  specie::tx::Word header_root{};
  std::string target_hash;
  {
    LOCK(::cs_main);
    if (!m_bridge)
      return m;
    const auto parsed = uint256::FromHex(block_hash_hex);
    if (!parsed)
      return m;
    const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(*parsed);
    if (!idx)
      return m;
    m.found = true;
    m.height = idx->nHeight;
    std::memcpy(header_root.data(), idx->bridgeRoot.data(), 48);
    target_hash = idx->GetBlockHash().ToString();
    m.hash = target_hash;
    m.header = HexStr(idx->GetBlockHeader().Serialize());
    m.on_active_chain = m_chainstate->IsOnActiveChain(idx);
    for (const ::CBlockIndex* a = idx; a && a->nHeight > 0; a = a->pprev)
      chain.push_back({a->GetBlockHash().ToString(), static_cast<uint64_t>(a->nHeight), a->baseFee});
    std::reverse(chain.begin(), chain.end());
  }
  m.bridge_root = Hex48Of(header_root);

  specie::tx::BlockBody bb;
  int got_h = 0;
  if (!GetBlockBody(target_hash, bb, got_h)) {
    m.reason = "block body unavailable";
    return m;
  }
  std::vector<specie::chainstate::TransitionOp> ops;
  if (!specie::chainstate::BuildBridgeOps(bb, static_cast<uint64_t>(got_h), ops)) {
    m.reason = "block body does not form an op stream";
    return m;
  }

  std::vector<specie::chainstate::BridgeOpLeaf> folded;
  const specie::tx::Word bd = specie::chainstate::ComputeBridgeOpDigest(ops, &folded);
  size_t rel_cursor = 0;
  for (const auto& f : folded) {
    BridgeMembership::Leaf L;
    L.op_type = f.op_type;
    L.tx_index = f.tx_index;
    L.index = f.index;
    L.gross = f.gross;
    L.pair = Hex48Of(f.pair);
    L.leaf = Hex48Of(f.leaf);
    if (f.op_type == 4 && rel_cursor < bb.releases.size()) {
      const auto& rel = bb.releases[rel_cursor++];
      L.chain_id = Hex48Of(rel.chain_id);
      L.release_fee = specie_release_fee(static_cast<uint64_t>(got_h), rel.gross);
      L.net = (rel.gross >= L.release_fee) ? (rel.gross - L.release_fee) : 0;
      L.dest_owner = Hex48Of(rel.dest);
      L.nf = Hex48Of(rel.nf);
      L.slot = rel.index;
    }
    m.leaves.push_back(std::move(L));
  }
  m.bridge_op_digest = Hex48Of(bd);

  specie::chainstate::BridgeState replay;
  for (const Step& p : chain) {
    specie::tx::BlockBody pb;
    int ph = 0;
    if (!GetBlockBody(p.hash, pb, ph)) {
      m.reason = "ancestor body unavailable at height " + std::to_string(p.height);
      return m;
    }
    if (replay.ApplyBlock(pb, specie::chainstate::BridgeState::BurnedFeeAt(p.base_fee, p.height), p.height) !=
        specie::chainstate::BridgeState::ApplyError::Ok) {
      m.reason = "replay failed at height " + std::to_string(p.height);
      return m;
    }
  }
  m.bridge_state_root = Hex48Of(replay.BridgeStateRoot());

  if (replay.BridgeRoot(bd) != header_root) {
    m.reason = "recomputed bridgeRoot does not match the header — refusing to serve an unverifiable proof";
    return m;
  }
  m.serveable = true;
  return m;
}

NodeContext::HeaderInfo NodeContext::GetBlockHeaderInfo(const std::string& hash_hex) const {
  HeaderInfo h;
  if (!m_chainstate)
    return h;
  LOCK(::cs_main);
  const auto parsed = uint256::FromHex(hash_hex);
  if (!parsed)
    return h;
  const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(*parsed);
  if (!idx)
    return h;

  h.found = true;
  {
    const auto bytes = idx->GetBlockHeader().Serialize();
    h.header_hex = HexStr(bytes);
  }
  h.hash = idx->GetBlockHash().GetHex();
  h.height = idx->nHeight;
  h.chain_tx_count = idx->m_chain_tx_count;
  h.version = idx->nVersion;
  h.time = static_cast<int64_t>(idx->nTime);
  h.mediantime = idx->GetMedianTimePast();
  h.nonce = idx->nNonce;
  h.bits = idx->nBits;
  h.rulesversion = idx->rulesVersion;
  h.extranonce = idx->extraNonce;
  h.base_fee = idx->baseFee;
  h.payloadroot = idx->payloadRoot.GetHex();
  h.stateroot = idx->stateRoot.GetHex();
  h.ringroot = idx->ringRoot.GetHex();
  h.executionroot = idx->executionRoot.GetHex();
  h.hashpow = idx->GetBlockHash().GetHex();
  h.chainwork = idx->nChainWork.GetHex();
  h.difficulty = DifficultyFromBits(idx->nBits);
  if (idx->pprev)
    h.previousblockhash = idx->pprev->GetBlockHash().GetHex();

  h.on_active_chain = m_chainstate->IsOnActiveChain(idx);
  if (h.on_active_chain) {
    const ::CBlockIndex* tip = m_chainstate->GetTip();
    h.confirmations = tip ? (tip->nHeight - idx->nHeight + 1) : 0;
    if (const ::CBlockIndex* next = m_chainstate->GetBlockAtHeight(idx->nHeight + 1)) {
      h.nextblockhash = next->GetBlockHash().GetHex();
    }
  } else {
    h.confirmations = -1;
  }

  h.ntx = static_cast<int>(idx->nTx);
  return h;
}

std::vector<NodeContext::ChainTipInfo> NodeContext::GetChainTips() const {
  std::vector<ChainTipInfo> out;
  if (!m_chainstate)
    return out;
  LOCK(::cs_main);
  using S = specie::chainstate::ChainstateManager::ChainTip::Status;
  for (const auto& t : m_chainstate->GetChainTips()) {
    ChainTipInfo ti;
    ti.hash = t.hash.ToString();
    ti.height = t.height;
    ti.branchlen = t.branchlen;
    ti.status = t.status == S::ACTIVE          ? "active"
                : t.status == S::INVALID       ? "invalid"
                : t.status == S::HEADERS_ONLY  ? "headers-only"
                : t.status == S::VALID_FORK    ? "valid-fork"
                : t.status == S::VALID_HEADERS ? "valid-headers"
                                               : "unknown";
    out.push_back(std::move(ti));
  }
  return out;
}

NodeContext::ChainInfo NodeContext::GetBlockchainInfo(bool with_disk) const {
  ChainInfo c;
  if (!m_chainstate)
    return c;
  {
    LOCK(::cs_main);
    c.chain = m_params.GetChainTypeString();
    c.blocks = m_chainstate->GetChainHeight();
    const ::CBlockIndex* bh = m_chainstate->GetBestHeader();
    c.headers = bh ? bh->nHeight : -1;
    c.initialblockdownload = m_chainstate->IsInitialBlockDownload();
    if (const ::CBlockIndex* tip = m_chainstate->GetTip()) {
      c.bestblockhash = tip->GetBlockHash().GetHex();
      c.difficulty = DifficultyFromBits(tip->nBits);
      c.time = static_cast<int64_t>(tip->nTime);
      c.mediantime = tip->GetMedianTimePast();
      c.chainwork = tip->nChainWork.GetHex();
    }
  }
  if (with_disk) {
    AssertLockNotHeld(::cs_main);
    const DatadirBreakdown d = DiskBreakdown(m_datadir);
    c.size_on_disk = d.blocks;
    c.disk_blockdb = d.blockdb;
    c.disk_state = d.coinstate;
    c.disk_total = d.total;
  }
  return c;
}

specie::chainstate::ChainstateManager& NodeContext::Chainstate() {
  assert(m_chainstate);
  return *m_chainstate;
}

int NodeContext::CoinIsLive(const uint8_t* commitment48) const {
  if (!m_chainstate)
    return -1;
  LOCK(::cs_main);
  return m_chainstate->CoinIsLive(commitment48);
}

specie::ledger::Word NodeContext::EnginePersistedRoot() const {
  LOCK(::cs_main);
  return m_state ? m_state->PersistedRoot() : specie::ledger::Word{};
}

void NodeContext::BuildMempool() {
  m_mempool = std::make_unique<specie::mempool::Mempool>(
      m_mempool_max_bytes,
      [this](const uint8_t* c) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
        if (!m_state)
          return -1;
        try {
          std::vector<uint64_t> slots;
          if (!m_state->LiveSlots(c, slots))
            return 0;
          return static_cast<int>(slots.size());
        } catch (...) {
          return -1;
        }
      },
      m_mempool_expiry,
      [this]() EXCLUSIVE_LOCKS_REQUIRED(::cs_main) -> int64_t {
        const ::CBlockIndex* t = m_chainstate->GetTip();
        return t ? static_cast<int64_t>(t->nHeight) : -1;
      },
      nullptr,
      SigningNetworkId());
}

specie::mempool::Mempool& NodeContext::Mempool() {
  assert(m_mempool);
  return *m_mempool;
}

specie::chainstate::BodyStore& NodeContext::Bodies() {
  assert(m_bodies);
  return *m_bodies;
}

specie::storage::BlockDB& NodeContext::Db() {
  assert(m_db);
  return *m_db;
}
const specie::storage::BlockDB& NodeContext::Db() const {
  assert(m_db);
  return *m_db;
}

const std::filesystem::path& NodeContext::Datadir() const {
  return m_datadir;
}

bool NodeContext::ConnectAssembledBlock(specie::tx::BlockBody bb) {
  LOCK(::cs_main);
  if (m_chainstate->HadFatalError())
    return false;
  const ::CBlockIndex* tip = m_chainstate->GetTip();
  if (!tip)
    return false;
  const uint64_t height = static_cast<uint64_t>(tip->nHeight) + 1;

  for (const auto& co : bb.coinbase)
    if (!specie::tx::IsCanonicalWord(co.owner))
      return false;

  if (!AssignPlacementForMint(bb, tip, height))
    return false;
  const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);
  std::vector<uint8_t> effects;
  uint384 ringRoot, execRoot;
  specie::ledger::PlacedBlock pblk;
  if (!DeriveV9Transition(tip, height, bb, effects, ringRoot, execRoot, nullptr, &pblk))
    return false;

  specie::ledger::Word applied{};
  if (!ProjectPlacedStateRoot(pblk, applied, "mint"))
    return false;

  CBlockHeader h;
  h.nVersion = 1;
  h.hashPrevBlock = tip->GetBlockHash();
  {
    const auto pr = specie::ledger::ComputePayloadRoot(bb);
    std::memcpy(h.payloadRoot.begin(), pr.data(), 32);
  }
  h.nTime = static_cast<uint32_t>(std::max<int64_t>(tip->GetBlockTime() + 1, GetTime<std::chrono::seconds>().count()));
  h.nBits = specie::chainstate::GetNextWorkRequired(tip, m_params);
  h.nNonce = 0;
  std::memcpy(h.stateRoot.data(), applied.data(), 48);
  bool bf_io_err = false;
  h.baseFee = RequiredBaseFee(*m_bodies, tip, BaseFeeTarget(), &bf_io_err);
  if (bf_io_err) {
    LOG_WARN(
        "mint(ConnectAssembledBlock): parent body unreadable — cannot derive baseFee; refusing to mine on a corrupt tip");
    return false;
  }
  h.rulesVersion = 1;
  h.extraNonce = 0;
  h.ringRoot = ringRoot;
  h.executionRoot = execRoot;
  {
    const auto pbr = ProjectedBridgeRoot(bb, h.baseFee, height);
    if (!pbr)
      return false;
    std::memcpy(h.bridgeRoot.data(), pbr->data(), 48);
  }

  {
    uint256 pow;
    bool found = false;
    for (uint32_t xn = 0; xn < kExtraNonceRounds && !found; ++xn) {
      h.extraNonce = xn;
      for (uint64_t n = 0; n <= 0xFFFFFFFFull; ++n) {
        h.nNonce = static_cast<uint32_t>(n);
        if ((n & 0xFFFFFull) == 0 && ShutdownWasRequested())
          return false;
        if (specie::consensus::CheckProofOfWork(h, h.nBits, m_params, specie::crypto::POWVerifyMode::MINING, &pow)) {
          found = true;
          break;
        }
      }
    }
    if (!found)
      return false;
  }

  std::array<uint8_t, 32> hash{};
  std::memcpy(hash.data(), h.GetHash().data(), 32);
  m_sink->SetPendingPayload(hash, body, effects);
  specie::validation::ValidationState state;
  ::CBlockIndex* pindex = m_chainstate->AcceptBlockHeader(h, state);
  if (!pindex)
    return false;
  m_chainstate->ReceivedBlockTransactions(pindex, static_cast<unsigned int>(bb.txs.size()) + 1);
  // spec: rule:aggproof
  if (m_aggproof_enforce && !AggproofAccept(pindex))
    return false;
  const bool activated = m_chainstate->ActivateBestChain(nullptr);
  const ::CBlockIndex* nt = m_chainstate->GetTip();
  if (!activated) {
    if (nt && nt != tip)
      UpdateForReorg(tip, nt);
    return false;
  }
  if (nt == tip)
    return false;
  if (nt != pindex) {
    UpdateForReorg(tip, nt);
    return false;
  }
  IndexConfirmedBlock(nt->GetBlockHash().ToString(), nt->nHeight, body);
  ObserveAggregate(nt);  // spec: rule:aggproof
  DriveProducer(nt);     // spec: rule:aggproof
  DriveFrontier(nullptr);
  // Coinbase-only today, but the tip moved: drop what it mined or spent and evict what it expired.
  if (m_mempool)
    m_mempool->RemoveForBlock(bb.txs);
  if (m_bridge)
    m_release_mempool.RevalidateAgainstTip(static_cast<uint64_t>(nt->nHeight), *m_bridge);
  if (m_release_admission)
    m_release_admission->OnTipChanged();
  return true;
}

bool NodeContext::ConnectMempoolBlock(const specie::tx::Word& owner) {
  std::string hash;
  return GenerateBlock(owner, {}, hash) == MintOutcome::Connected;
}

bool NodeContext::ConnectCoinbaseBlock(const std::vector<std::pair<uint64_t, specie::tx::Word>>& outputs) {
  specie::tx::BlockBody bb;
  for (const auto& [amount, owner] : outputs)
    bb.coinbase.push_back({amount, owner});
  return ConnectAssembledBlock(bb);
}

bool NodeContext::AutoTemplateReproducesReorgFailed(const uint256& tip_hash,
                                                    const specie::tx::Word& owner,
                                                    uint64_t height,
                                                    const std::vector<specie::tx::SpecieTransaction>& txs,
                                                    const CoinbaseSplit& split) const {
  AssertLockHeld(::cs_main);
  if (m_reorg_failed_payloads.empty())
    return false;
  const ::CBlockIndex* tip = m_chainstate->LookupBlockIndex(tip_hash);
  if (!tip)
    return false;
  specie::tx::BlockBody probe;
  probe.txs = txs;
  const uint64_t value = CoinbaseReward(probe.txs, probe.releases, height);
  AppendCoinbaseOutputs(probe.coinbase, value, owner, split);
  if (!AssignPlacementForMint(probe, tip, height))
    return false;
  const auto pr = specie::ledger::ComputePayloadRoot(probe);
  uint256 proot;
  std::memcpy(proot.begin(), pr.data(), 32);
  return m_reorg_failed_payloads.count({tip_hash, proot}) > 0;
}

NodeContext::MintOutcome NodeContext::GenerateBlock(const specie::tx::Word& owner,
                                                    const std::vector<specie::tx::Word>& txids,
                                                    std::string& block_hash_hex) {
  if (!specie::tx::IsCanonicalWord(owner))
    return MintOutcome::Failed;

  specie::tx::BlockBody bb;
  std::vector<uint8_t> body, effects;
  CBlockHeader h;
  uint256 tip_hash;
  uint64_t admitted_snapshot = 0;
  uint64_t rel_admitted_snapshot = 0;
  uint64_t staged_gen = 0;

  {
    LOCK(::cs_main);
    if (m_chainstate->HadFatalError())
      return MintOutcome::Failed;
    const ::CBlockIndex* tip = m_chainstate->GetTip();
    if (!tip)
      return MintOutcome::Failed;
    const uint64_t height = static_cast<uint64_t>(tip->nHeight) + 1;

    bool bf_io_err = false;
    const uint64_t base_fee = RequiredBaseFee(*m_bodies, tip, BaseFeeTarget(), &bf_io_err);
    if (bf_io_err) {
      LOG_WARN(
          "mint(GenerateBlock): parent body unreadable — cannot derive baseFee; refusing to mine on a corrupt tip");
      return MintOutcome::Failed;
    }

    const bool auto_select = txids.empty();
    if (auto_select) {
      admitted_snapshot = m_mempool->TransactionsAdmitted();
      rel_admitted_snapshot = m_release_mempool.TotalAdmitted();
      for (const auto& e : m_mempool->CollectForTemplate(TEMPLATE_SELECT_BYTES))
        bb.txs.push_back(e.tx);
    } else {
      for (const auto& id : txids) {
        specie::tx::SpecieTransaction t;
        if (!m_mempool->Get(id, t))
          return MintOutcome::Failed;
        bb.txs.push_back(std::move(t));
      }
    }
    const size_t before_filter = bb.txs.size();
    RecomputeFloatingChange(bb.txs,
                            base_fee,
                            height,
                            [this](const specie::tx::Word& c) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
                              return m_chainstate->CoinIsLive(c.data()) == 1;
                            });
    if (!auto_select && bb.txs.size() != before_filter)
      return MintOutcome::Failed;
    if (auto_select && !m_staged_releases.empty()) {
      if (height > specie::consensus::AGG_LAG) {
        bb.releases = m_staged_releases;
        bb.witnesses = m_staged_witnesses;
        staged_gen = m_staged_gen;
        LOG_INFO("mint: injected {} staged release(s) into the template at height {}", bb.releases.size(), height);
      } else {
        LOG_INFO("mint: {} staged release(s) present but height {} <= AGG_LAG — not injecting",
                 m_staged_releases.size(),
                 height);
      }
    }
    if (auto_select) {
      ApplyAutoTemplatePolicy(bb, base_fee, height, MAX_BLOCK_TEMPLATE_BYTES);
      if (bb.releases.empty()) {
        PackReleaseMempoolBatches(bb, base_fee, height);
      }
    } else {
      const uint64_t cb_outs = CoinbaseOutputCount(CoinbaseReward(bb.txs, bb.releases, height));
      if (specie::consensus::BlockCapacityClass(specie::consensus::TallyTxShape(bb.txs),
                                                cb_outs,
                                                0,
                                                bb.releases.size()) == 0)
        return MintOutcome::Failed;
      if (!specie::consensus::BridgeOpsWithinCeiling(bb))
        return MintOutcome::Failed;
      if (!specie::consensus::NoTxAfterBridgeOp(bb))
        return MintOutcome::Failed;
    }
    if (auto_select && AutoTemplateReproducesReorgFailed(tip->GetBlockHash(), owner, height, bb.txs))
      bb.txs.clear();
    const uint64_t value = CoinbaseReward(bb.txs, bb.releases, height);
    AppendCoinbaseOutputs(bb.coinbase, value, owner);

    for (const auto& co : bb.coinbase)
      if (!specie::tx::IsCanonicalWord(co.owner))
        return MintOutcome::Failed;

    if (!AssignPlacementForMint(bb, tip, height))
      return MintOutcome::Failed;
    body = specie::tx::SerializeBlockBody(bb);
    uint384 ringRoot, execRoot;
    specie::ledger::PlacedBlock pblk;
    if (!DeriveV9Transition(tip, height, bb, effects, ringRoot, execRoot, nullptr, &pblk))
      return MintOutcome::Failed;
    specie::ledger::Word applied{};
    if (!ProjectPlacedStateRoot(pblk, applied, "mint"))
      return MintOutcome::Failed;

    h.nVersion = 1;
    h.hashPrevBlock = tip->GetBlockHash();
    {
      const auto pr = specie::ledger::ComputePayloadRoot(bb);
      std::memcpy(h.payloadRoot.begin(), pr.data(), 32);
    }
    h.nTime =
        static_cast<uint32_t>(std::max<int64_t>(tip->GetBlockTime() + 1, GetTime<std::chrono::seconds>().count()));
    h.nBits = specie::chainstate::GetNextWorkRequired(tip, m_params);
    h.nNonce = 0;
    std::memcpy(h.stateRoot.data(), applied.data(), 48);
    h.baseFee = base_fee;
    h.rulesVersion = 1;
    h.extraNonce = 0;
    h.ringRoot = ringRoot;
    h.executionRoot = execRoot;
    {
      const auto pbr = ProjectedBridgeRoot(bb, h.baseFee, height);
      if (!pbr)
        return MintOutcome::Failed;
      std::memcpy(h.bridgeRoot.data(), pbr->data(), 48);
    }
    tip_hash = tip->GetBlockHash();
  }

  {
    uint256 pow;
    bool found = false;
    const bool refresh_on = (m_mine_refresh_ms > 0) && txids.empty();
    const auto grind_start = std::chrono::steady_clock::now();
    auto next_refresh = grind_start + std::chrono::milliseconds(m_mine_refresh_ms);
    for (uint32_t xn = 0; xn < kExtraNonceRounds && !found; ++xn) {
      h.extraNonce = xn;
      for (uint64_t n = 0; n <= 0xFFFFFFFFull; ++n) {
        h.nNonce = static_cast<uint32_t>(n);
        if ((n & 0xFFFFFull) == 0 && ShutdownWasRequested())
          return MintOutcome::StaleTip;
        if (refresh_on && (n & 0xFFFFFull) == 0) {
          const bool evaluate =
              m_mine_refresh_probe ? m_mine_refresh_probe() : (std::chrono::steady_clock::now() >= next_refresh);
          if (evaluate) {
            LOCK(::cs_main);
            const ::CBlockIndex* t = m_chainstate->GetTip();
            const bool tip_moved = !t || t->GetBlockHash() != tip_hash;
            const bool pool_grew = m_mempool->TransactionsAdmitted() != admitted_snapshot ||
                                   m_release_mempool.TotalAdmitted() != rel_admitted_snapshot;
            if (tip_moved || pool_grew)
              return MintOutcome::StaleTip;
            next_refresh = std::chrono::steady_clock::now() + std::chrono::milliseconds(m_mine_refresh_ms);
          }
        }
        if (specie::consensus::CheckProofOfWork(h, h.nBits, m_params, specie::crypto::POWVerifyMode::MINING, &pow)) {
          found = true;
          break;
        }
      }
    }
    if (!found)
      return MintOutcome::StaleTip;
  }

  {
    LOCK(::cs_main);
    if (m_chainstate->HadFatalError())
      return MintOutcome::Failed;
    const ::CBlockIndex* tip = m_chainstate->GetTip();
    if (!tip || tip->GetBlockHash() != tip_hash)
      return MintOutcome::StaleTip;

    std::array<uint8_t, 32> hash{};
    std::memcpy(hash.data(), h.GetHash().data(), 32);
    m_sink->SetPendingPayload(hash, body, effects);
    specie::validation::ValidationState state;
    ::CBlockIndex* pindex = m_chainstate->AcceptBlockHeader(h, state);
    if (!pindex)
      return MintOutcome::Failed;
    // spec: rule:aggproof
    m_chainstate->ReceivedBlockTransactions(pindex, static_cast<unsigned int>(bb.txs.size()) + 1);
    AggVerdict v;
    if (m_aggproof_enforce && !AggproofAccept(pindex, &v)) {
      const AggCoverage cov = ClassifyAggCoverage(v);
      return (cov == AggCoverage::Invalid || cov == AggCoverage::ConfigUnavailable) ? MintOutcome::Failed
                                                                                    : MintOutcome::AggPending;
    }
    if (!m_chainstate->ActivateBestChain(nullptr)) {
      const ::CBlockIndex* moved = m_chainstate->GetTip();
      if (moved && moved->GetBlockHash() != tip_hash)
        UpdateForReorg(m_chainstate->LookupBlockIndex(tip_hash), moved);
      return MintOutcome::Failed;
    }
    if ((pindex->nStatus & BLOCK_FAILED_VALID) && !bb.releases.empty()) {
      if (m_staged_gen != staged_gen) {
        LOG_WARN("mint: our staged op-4 release block at height {} was CONDEMNED at connect, but the "
                 "stage was REPLACED during the grind (generation {} -> {}) — KEEPING the {} staged "
                 "release(s): this verdict is about the candidate's release, not the one now held.",
                 pindex->nHeight,
                 staged_gen,
                 m_staged_gen,
                 m_staged_releases.size());
      } else {
        LOG_WARN("mint: our staged op-4 release block at height {} was CONDEMNED at connect "
                 "(BLOCK_FAILED_VALID) — DROPPING the {} staged release(s) so the miner is not wedged "
                 "(re-mining the same release would re-reject forever). Diagnose it with the verifyrelease "
                 "RPC before re-staging.",
                 pindex->nHeight,
                 m_staged_releases.size());
        m_staged_releases.clear();
        m_staged_witnesses.clear();
        ++m_staged_gen;
      }
      const ::CBlockIndex* moved = m_chainstate->GetTip();
      if (moved && moved->GetBlockHash() != tip_hash)
        UpdateForReorg(m_chainstate->LookupBlockIndex(tip_hash), moved);
      return MintOutcome::StaleTip;
    }
    const ::CBlockIndex* nt = m_chainstate->GetTip();
    if (!nt || nt->GetBlockHash() == tip_hash)
      return MintOutcome::Failed;
    if (nt != pindex) {
      UpdateForReorg(m_chainstate->LookupBlockIndex(tip_hash), nt);
      return MintOutcome::StaleTip;
    }
    IndexConfirmedBlock(nt->GetBlockHash().ToString(), nt->nHeight, body);
    ObserveAggregate(nt);  // spec: rule:aggproof
    DriveProducer(nt);     // spec: rule:aggproof
    DriveFrontier(nullptr);
    m_mempool->RemoveForBlock(bb.txs);
    if (m_bridge)
      m_release_mempool.RevalidateAgainstTip(static_cast<uint64_t>(nt->nHeight), *m_bridge);
    if (m_release_admission)
      m_release_admission->OnTipChanged();
    if (!bb.releases.empty()) {
      m_staged_releases.clear();
      m_staged_witnesses.clear();
      ++m_staged_gen;
    }
    block_hash_hex = BestBlockHashHex();
    return MintOutcome::Connected;
  }
}

bool NodeContext::DisconnectTip() {
  if (m_params.GetChainType() != specie::chainstate::ChainType::REGTEST)
    return false;
  LOCK(::cs_main);
  const ::CBlockIndex* tip = m_chainstate->GetTip();
  if (!tip || tip->nHeight == 0)
    return false;
  const uint256 h = tip->GetBlockHash();
  if (!m_chainstate->InvalidateBlock(h))
    return false;
  const ::CBlockIndex* new_tip = m_chainstate->GetTip();
  if (new_tip == tip)
    return false;
  UpdateForReorg(tip, new_tip);
  return true;
}

bool NodeContext::InvalidateBlock(const uint256& hash) {
  LOCK(::cs_main);
  const ::CBlockIndex* pindex = m_chainstate->LookupBlockIndex(hash);
  if (!pindex || pindex->nHeight == 0)
    return false;
  const ::CBlockIndex* old_tip = m_chainstate->GetTip();
  if (!m_chainstate->InvalidateBlock(hash)) {
    const ::CBlockIndex* new_tip = m_chainstate->GetTip();
    if (new_tip && new_tip != old_tip)
      UpdateForReorg(old_tip, new_tip);
    return false;
  }
  const bool activated = m_chainstate->ActivateBestChain(nullptr, old_tip);
  const ::CBlockIndex* new_tip = m_chainstate->GetTip();
  if (new_tip != old_tip)
    UpdateForReorg(old_tip, new_tip);
  return activated && !HadFatalError();
}

bool NodeContext::ReconsiderBlock(const uint256& hash) {
  LOCK(::cs_main);
  const ::CBlockIndex* old_tip = m_chainstate->GetTip();
  if (!m_chainstate->ReconsiderBlock(hash))
    return false;
  const bool activated = m_chainstate->ActivateBestChain(nullptr);
  const ::CBlockIndex* new_tip = m_chainstate->GetTip();
  if (new_tip != old_tip)
    UpdateForReorg(old_tip, new_tip);
  return activated && !HadFatalError();
}

std::optional<NodeContext::BlockTemplate> NodeContext::GetBlockTemplate(const specie::tx::Word& owner,
                                                                        const CoinbaseSplit& split) {
  LOCK(::cs_main);
  if (m_chainstate->HadFatalError())
    return std::nullopt;
  const ::CBlockIndex* tip = m_chainstate->GetTip();
  if (!tip)
    return std::nullopt;
  if (!specie::tx::IsCanonicalWord(owner))
    return std::nullopt;
  if (split.bps >= 10000)
    return std::nullopt;
  if (split.bps > 0 && !specie::tx::IsCanonicalWord(split.owner))
    return std::nullopt;
  const uint64_t height = static_cast<uint64_t>(tip->nHeight) + 1;
  bool bf_io_err = false;
  const uint64_t base_fee = RequiredBaseFee(*m_bodies, tip, BaseFeeTarget(), &bf_io_err);
  if (bf_io_err) {
    LOG_WARN("getblocktemplate: parent body unreadable — cannot derive baseFee; serving no template");
    return std::nullopt;
  }
  specie::tx::BlockBody bb;
  for (const auto& e : m_mempool->CollectForTemplate(TEMPLATE_SELECT_BYTES))
    bb.txs.push_back(e.tx);
  RecomputeFloatingChange(bb.txs,
                          base_fee,
                          height,
                          [this](const specie::tx::Word& c)
                              EXCLUSIVE_LOCKS_REQUIRED(::cs_main) { return m_chainstate->CoinIsLive(c.data()) == 1; });
  const uint64_t min_cb_outputs = (split.bps > 0 && split.owner != owner) ? 2 : 1;
  ApplyAutoTemplatePolicy(bb, base_fee, height, MAX_BLOCK_TEMPLATE_BYTES, min_cb_outputs);
  PackReleaseMempoolBatches(bb, base_fee, height, min_cb_outputs);
  if (AutoTemplateReproducesReorgFailed(tip->GetBlockHash(), owner, height, bb.txs, split))
    bb.txs.clear();
  uint64_t cb_value = CoinbaseReward(bb.txs, bb.releases, height);
  const bool split_applied = CanApplyCoinbaseSplit(cb_value, owner, split);
  AppendCoinbaseOutputs(bb.coinbase, cb_value, owner, split);
  if (!AssignPlacementForMint(bb, tip, height))
    return std::nullopt;
  const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);
  std::vector<uint8_t> effects;
  uint384 ringRoot, execRoot;
  specie::ledger::PlacedBlock pblk;
  if (!DeriveV9Transition(tip, height, bb, effects, ringRoot, execRoot, nullptr, &pblk))
    return std::nullopt;
  specie::ledger::Word applied{};
  if (!ProjectPlacedStateRoot(pblk, applied, "mint/template"))
    return std::nullopt;

  BlockTemplate t;
  t.base_fee = base_fee;
  t.prev_hash_hex = tip->GetBlockHash().ToString();
  t.height = tip->nHeight + 1;
  t.bits = specie::chainstate::GetNextWorkRequired(tip, m_params);
  t.curtime =
      static_cast<uint32_t>(std::max<int64_t>(tip->GetBlockTime() + 1, GetTime<std::chrono::seconds>().count()));
  t.stateroot_hex = ToHex(applied.data(), 48);
  {
    const auto pr = specie::ledger::ComputePayloadRoot(bb);
    t.payloadroot_hex = ToHex(pr.data(), 32);
  }
  t.ringroot_hex = ToHex(ringRoot.begin(), 48);
  t.executionroot_hex = ToHex(execRoot.begin(), 48);
  {
    const auto pbr = ProjectedBridgeRoot(bb, t.base_fee, height);
    if (!pbr)
      return std::nullopt;
    t.bridgeroot_hex = ToHex(pbr->data(), 48);
  }
  for (const auto& tx : bb.txs)
    t.tx_hex.push_back(ToHex(specie::tx::Serialize(tx)));
  t.body_hex = ToHex(body);
  t.coinbase_value = cb_value;
  t.split_applied = split_applied;
  return t;
}

std::optional<std::vector<uint8_t>> NodeContext::AssembleTemplateBlockBytes(const specie::tx::Word& owner) {
  return AssembleTemplateBlockBytesWithReleases(owner, {}, {});
}

std::optional<std::vector<uint8_t>> NodeContext::AssembleTemplateBlockBytesWithReleases(
    const specie::tx::Word& owner,
    const std::vector<specie::tx::BlockRelease>& releases,
    const std::vector<specie::tx::ReleaseWitness>& witnesses,
    bool allow_ramp_for_test) {
  LOCK(::cs_main);
  if (m_chainstate->HadFatalError())
    return std::nullopt;
  const ::CBlockIndex* tip = m_chainstate->GetTip();
  if (!tip)
    return std::nullopt;
  if (!specie::tx::IsCanonicalWord(owner))
    return std::nullopt;
  const uint64_t height = static_cast<uint64_t>(tip->nHeight) + 1;
  if (!allow_ramp_for_test && !releases.empty() && height <= specie::consensus::AGG_LAG)
    return std::nullopt;
  if (releases.empty() != witnesses.empty())
    return std::nullopt;
  if (witnesses.size() > static_cast<size_t>(specie::consensus::MAX_RELEASE_BATCHES))
    return std::nullopt;
  {
    uint64_t covered = 0;
    for (const auto& w : witnesses) {
      if (w.b_cnt == 0 || w.b_cnt > static_cast<uint32_t>(specie::consensus::MAX_BRIDGE_PROOFS))
        return std::nullopt;
      covered += w.b_cnt;
    }
    if (covered != releases.size())
      return std::nullopt;
  }
  bool bf_io_err = false;
  const uint64_t base_fee = RequiredBaseFee(*m_bodies, tip, BaseFeeTarget(), &bf_io_err);
  if (bf_io_err) {
    LOG_WARN("assemble: parent body unreadable — cannot derive baseFee; refusing to assemble");
    return std::nullopt;
  }
  specie::tx::BlockBody bb;
  for (const auto& e : m_mempool->CollectForTemplate(TEMPLATE_SELECT_BYTES))
    bb.txs.push_back(e.tx);
  RecomputeFloatingChange(bb.txs,
                          base_fee,
                          height,
                          [this](const specie::tx::Word& c)
                              EXCLUSIVE_LOCKS_REQUIRED(::cs_main) { return m_chainstate->CoinIsLive(c.data()) == 1; });
  bb.releases = releases;
  bb.witnesses = witnesses;
  if (bb.releases.size() > specie::consensus::BridgeOpCeiling())
    return std::nullopt;
  ApplyAutoTemplatePolicy(bb, base_fee, height, MAX_BLOCK_TEMPLATE_BYTES);
  if (releases.empty()) {
    PackReleaseMempoolBatches(bb, base_fee, height);
  }
  if (AutoTemplateReproducesReorgFailed(tip->GetBlockHash(), owner, height, bb.txs))
    bb.txs.clear();
  uint64_t value = CoinbaseReward(bb.txs, bb.releases, height);
  AppendCoinbaseOutputs(bb.coinbase, value, owner);
  if (!AssignPlacementForMint(bb, tip, height))
    return std::nullopt;
  const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);
  std::vector<uint8_t> effects;
  uint384 ringRoot, execRoot;
  specie::ledger::PlacedBlock pblk;
  if (!DeriveV9Transition(tip, height, bb, effects, ringRoot, execRoot, nullptr, &pblk))
    return std::nullopt;
  specie::ledger::Word applied{};
  if (!ProjectPlacedStateRoot(pblk, applied, "mint/template"))
    return std::nullopt;

  CBlockHeader h;
  h.nVersion = 1;
  h.hashPrevBlock = tip->GetBlockHash();
  {
    const auto pr = specie::ledger::ComputePayloadRoot(bb);
    std::memcpy(h.payloadRoot.begin(), pr.data(), 32);
  }
  h.nTime = static_cast<uint32_t>(std::max<int64_t>(tip->GetBlockTime() + 1, GetTime<std::chrono::seconds>().count()));
  h.nBits = specie::chainstate::GetNextWorkRequired(tip, m_params);
  h.nNonce = 0;
  std::memcpy(h.stateRoot.data(), applied.data(), 48);
  h.baseFee = base_fee;
  h.rulesVersion = 1;
  h.extraNonce = 0;
  h.ringRoot = ringRoot;
  h.executionRoot = execRoot;
  {
    const auto pbr = ProjectedBridgeRoot(bb, h.baseFee, height);
    if (!pbr)
      return std::nullopt;
    std::memcpy(h.bridgeRoot.data(), pbr->data(), 48);
  }
  const auto hb = h.Serialize();
  std::vector<uint8_t> out(hb.begin(), hb.end());
  out.insert(out.end(), body.begin(), body.end());
  return out;
}

specie::chainstate::BlockSubmitOutcome NodeContext::GrindAndSubmitTemplate(const std::vector<uint8_t>& template_bytes) {
  using O = specie::chainstate::BlockSubmitOutcome;
  if (template_bytes.size() < CBlockHeader::HEADER_SIZE)
    return O::INVALID;
  CBlockHeader h;
  if (!h.Deserialize(template_bytes.data(), CBlockHeader::HEADER_SIZE))
    return O::INVALID;

  {
    uint256 pow;
    bool found = false;
    for (uint32_t xn = 0; xn < kExtraNonceRounds && !found; ++xn) {
      h.extraNonce = xn;
      for (uint64_t n = 0; n <= 0xFFFFFFFFull; ++n) {
        h.nNonce = static_cast<uint32_t>(n);
        if ((n & 0xFFFFFull) == 0 && ShutdownWasRequested())
          return O::SYSTEM_ERROR;
        if (specie::consensus::CheckProofOfWork(h, h.nBits, m_params, specie::crypto::POWVerifyMode::MINING, &pow)) {
          found = true;
          break;
        }
      }
    }
    if (!found)
      return O::SYSTEM_ERROR;
  }

  const auto hb = h.Serialize();
  std::vector<uint8_t> mined(hb.begin(), hb.end());
  mined.insert(mined.end(), template_bytes.begin() + CBlockHeader::HEADER_SIZE, template_bytes.end());
  return SubmitBlock(mined);
}

bool NodeContext::StageRelease(const specie::tx::Word& owner,
                               const std::vector<specie::tx::BlockRelease>& releases,
                               const std::vector<specie::tx::ReleaseWitness>& witnesses) {
  if (!AssembleTemplateBlockBytesWithReleases(owner, releases, witnesses))
    return false;
  LOCK(::cs_main);
  m_staged_releases = releases;
  m_staged_witnesses = witnesses;
  ++m_staged_gen;
  LOG_INFO("StageRelease: now holding {} staged release(s)", m_staged_releases.size());
  return true;
}

size_t NodeContext::StagedReleaseCount() const {
  LOCK(::cs_main);
  return m_staged_releases.size();
}

size_t NodeContext::ClearStagedReleases() {
  LOCK(::cs_main);
  const size_t n = m_staged_releases.size();
  m_staged_releases.clear();
  m_staged_witnesses.clear();
  ++m_staged_gen;
  if (n)
    LOG_WARN("ClearStagedReleases: dropped {} staged op-4 release(s) on operator request", n);
  return n;
}

int32_t NodeContext::VerifyReleaseBundle(const specie::tx::BlockRelease& r,
                                         const specie::tx::ReleaseWitness& w,
                                         std::string& reason) const {
  using specie::consensus::fold::RELEASE_VERIFIER_UNAVAILABLE;
  LOCK(::cs_main);
  if (!m_bridge) {
    reason = "no bridge state on this node";
    return RELEASE_VERIFIER_UNAVAILABLE;
  }
  if (!m_release_verifier) {
    reason = "no release verifier installed (Rust-free / regtest-without-verify build)";
    return RELEASE_VERIFIER_UNAVAILABLE;
  }
  if (!m_bridge->IsRegistered(r.chain_id)) {
    reason = "chain is UNREGISTERED — register it (op-5) before staging a release";
    return RELEASE_CHAIN_UNREGISTERED;
  }
  const auto reg = m_bridge->RegWordsFor(r.chain_id);
  const auto anchor = m_bridge->AnchorFor(r.chain_id);
  if (!reg || !anchor) {
    reason = "local registration metadata missing for registered chain";
    return RELEASE_VERIFIER_UNAVAILABLE;
  }
  const ::CBlockIndex* tip = m_chainstate ? m_chainstate->GetTip() : nullptr;
  const uint64_t next_height = tip ? static_cast<uint64_t>(tip->nHeight) + 1 : 1;
  std::array<uint8_t, specie::tx::pw::COUNT * 48> params{};
  for (size_t k = 0; k < specie::tx::pw::COUNT; ++k)
    std::memcpy(params.data() + k * 48, w.params[k].data(), 48);
  const auto abi_releases = specie::tx::EncodePlacedAbiReleases(std::span<const specie::tx::BlockRelease>(&r, 1));
  const int32_t code = m_release_verifier->VerifyBatch(SigningNetworkId(),
                                                       next_height,
                                                       abi_releases,
                                                       w.proof,
                                                       w.vk,
                                                       params,
                                                       reg->vk_commit,
                                                       reg->burn_contract,
                                                       *anchor);
  switch (code) {
  case 0:
    reason = "ACCEPT — would connect";
    break;
  case 1:
    reason = "Malformed";
    break;
  case 3:
    reason = "ParamMismatch — param_words/anchor disagree with the proof's bound chain params";
    break;
  case 4:
    reason = "ProofOrVkRejected — the batch proof or wrap vk did not verify";
    break;
  case 5:
    reason = "PiUnbound — public inputs (dest/net/nf/chain) not bound by the proof";
    break;
  case 6:
    reason = "AmountRange";
    break;
  case 7:
    reason = "BelowFloor";
    break;
  case 9:
    reason = "AmountLimitExceeded";
    break;
  case RELEASE_VERIFIER_UNAVAILABLE:
    reason = "RELEASE_VERIFIER_UNAVAILABLE — verifier installed but the fold link is unavailable";
    break;
  default:
    reason = (code < 0) ? "input error (-1 null/short, -2 non-canonical Word)" : "reject";
    break;
  }
  return code;
}

bool NodeContext::GetBridgeRegistration(const specie::tx::Word& chain_id,
                                        specie::tx::Word& vk_commit,
                                        specie::tx::Word& burn_contract,
                                        specie::tx::Word& anchor) const {
  LOCK(::cs_main);
  if (!m_bridge)
    return false;
  const auto reg = m_bridge->RegWordsFor(chain_id);
  const auto a = m_bridge->AnchorFor(chain_id);
  if (!reg || !a)
    return false;
  vk_commit = reg->vk_commit;
  burn_contract = reg->burn_contract;
  anchor = *a;
  return true;
}

specie::chainstate::BlockSubmitOutcome NodeContext::SubmitBlock(const std::vector<uint8_t>& block_bytes,
                                                                bool min_pow_checked,
                                                                bool force_processing) {
  using O = specie::chainstate::BlockSubmitOutcome;
  if (block_bytes.size() < CBlockHeader::HEADER_SIZE)
    return O::INVALID;
  const size_t body_start = CBlockHeader::HEADER_SIZE;
  // spec: rule:bodysize
  if (block_bytes.size() - body_start > static_cast<size_t>(specie::consensus::MAX_PAYLOAD_BYTES))
    return O::INVALID;
  const std::vector<uint8_t> hdr(block_bytes.begin(), block_bytes.begin() + CBlockHeader::HEADER_SIZE);
  const std::vector<uint8_t> body(block_bytes.begin() + body_start, block_bytes.end());

  CBlockHeader h;
  if (!h.Deserialize(hdr.data(), hdr.size()))
    return O::INVALID;
  const uint256 self_hash = h.GetHash();
  uint64_t height = 0;
  const uint32_t signing_net_id = specie::chainstate::SigningNetworkId(m_params.GetChainType());

  // Cheap header, index, PoW, and reject-cache gates under cs_main before any body work.
  {
    LOCK(::cs_main);
    if (m_chainstate->HadFatalError()) {
      LOG_WARN("SubmitBlock: refusing block submission after a latched fatal error");
      return O::SYSTEM_ERROR;
    }
    if (!m_chainstate->GetTip())
      return O::SYSTEM_ERROR;
    const ::CBlockIndex* parent = m_chainstate->LookupBlockIndex(h.hashPrevBlock);
    if (!parent)
      return O::ORPHAN;

    {
      specie::validation::ValidationState hstate;
      if (!m_chainstate->CheckHeaderContextFree(h, hstate))
        return O::INVALID;
    }

    if (const ::CBlockIndex* known = m_chainstate->LookupBlockIndex(self_hash)) {
      if (known->nStatus & BLOCK_FAILED_VALID)
        return O::CACHED_INVALID;
      if (known->nStatus & BLOCK_HAVE_DATA)
        return O::ALREADY_HAVE;
    }
    if (m_chainstate->IsPreIndexRejected(self_hash))
      return O::CACHED_INVALID;

    if (!force_processing && !min_pow_checked)
      return O::LOW_WORK;

    if (!m_chainstate->TestGetSkipContextualChecks() &&
        h.nBits != specie::chainstate::GetNextWorkRequired(parent, m_params))
      return O::INVALID;

    if (static_cast<int64_t>(h.nTime) >
        GetTime<std::chrono::seconds>().count() + specie::validation::MAX_FUTURE_BLOCK_TIME) {
      return O::TIME_FUTURE;
    }

    if (static_cast<int64_t>(h.nTime) <= parent->GetMedianTimePast())
      return O::INVALID;

    height = static_cast<uint64_t>(parent->nHeight) + 1;
  }

  // Context-free body decode, payloadRoot hashing, and signature verification run off cs_main.
  specie::tx::BlockBody bb;
  if (!specie::tx::DeserializeBlockBody(body, bb))
    return O::INVALID;
  {
    const auto pr = specie::ledger::ComputePayloadRoot(bb);
    if (std::memcmp(pr.data(), h.payloadRoot.begin(), 32) != 0)
      return O::INVALID;
  }

  bool structural_invalid = false;
  // spec: rule:aggproof
  if (!specie::consensus::BridgeOpsWithinCeiling(bb)) {
    structural_invalid = true;
  } else if (!specie::consensus::NoTxAfterBridgeOp(bb)) {
    structural_invalid = true;
    // spec: rule:releaseheight
  } else if (!bb.releases.empty() && height <= specie::consensus::AGG_LAG) {
    structural_invalid = true;
    // spec: def:capclass, rule:aggproof
  } else if (specie::consensus::BlockCapacityClass(specie::consensus::TallyTxShape(bb.txs),
                                                   bb.coinbase.size(),
                                                   0,
                                                   bb.releases.size()) == 0) {
    structural_invalid = true;
  } else {
    m_submit_sig_verify_count.fetch_add(1, std::memory_order_relaxed);
    if (!specie::tx::VerifyBlockBodySignatures(bb, signing_net_id, height))
      structural_invalid = true;
  }

  LOCK(::cs_main);
  if (m_chainstate->HadFatalError()) {
    LOG_WARN("SubmitBlock: refusing block submission after a latched fatal error");
    return O::SYSTEM_ERROR;
  }
  const ::CBlockIndex* old_tip = m_chainstate->GetTip();
  if (!old_tip)
    return O::SYSTEM_ERROR;
  if (const ::CBlockIndex* known = m_chainstate->LookupBlockIndex(self_hash)) {
    if (known->nStatus & BLOCK_FAILED_VALID)
      return O::CACHED_INVALID;
    if (known->nStatus & BLOCK_HAVE_DATA)
      return O::ALREADY_HAVE;
  }
  if (m_chainstate->IsPreIndexRejected(self_hash))
    return O::CACHED_INVALID;
  if (structural_invalid) {
    if (!m_chainstate->MarkHeaderFailedOnStructuralReject(self_hash))
      return O::SYSTEM_ERROR;
    return O::INVALID;
  }
  const ::CBlockIndex* parent = m_chainstate->LookupBlockIndex(h.hashPrevBlock);
  if (!parent)
    return O::ORPHAN;
  // spec: rule:mmr
  if (parent->HaveNumChainTxs()) {
    bool bf_io_err = false;
    const uint64_t required = RequiredBaseFee(*m_bodies, parent, BaseFeeTarget(), &bf_io_err);
    if (bf_io_err)
      return O::SYSTEM_ERROR;
    if (h.baseFee != required) {
      if (!m_chainstate->MarkHeaderFailedOnStructuralReject(self_hash))
        return O::SYSTEM_ERROR;
      return O::INVALID;
    }
  }
  std::vector<uint8_t> effects;
  bool have_effects = false;
  if (parent->HaveNumChainTxs()) {
    uint384 ringRoot, execRoot;
    bool io_err = false;
    if (!DeriveV9Transition(parent, height, bb, effects, ringRoot, execRoot, &io_err)) {
      if (io_err)
        return O::SYSTEM_ERROR;
      if (!m_chainstate->MarkHeaderFailedOnStructuralReject(self_hash))
        return O::SYSTEM_ERROR;
      return O::INVALID;
    }
    if (ringRoot != h.ringRoot) {
      if (!m_chainstate->MarkHeaderFailedOnStructuralReject(self_hash))
        return O::SYSTEM_ERROR;
      return O::INVALID;
    }
    if (execRoot != h.executionRoot) {
      if (!m_chainstate->MarkHeaderFailedOnStructuralReject(self_hash))
        return O::SYSTEM_ERROR;
      return O::INVALID;
    }
    have_effects = true;
  }

  specie::validation::ValidationState state;
  ::CBlockIndex* pindex = m_chainstate->AcceptBlockHeader(h, state);
  bool activation_ok = true;
  if (pindex) {
    if (!(pindex->nStatus & BLOCK_HAVE_DATA)) {
      const FlatFilePos pos = m_bodies->WriteBody(body);
      if (pos.IsNull()) {
        LOG_ERROR("SubmitBlock: failed to write block body for {} at height {} — halting fail-closed",
                  self_hash.ToString().substr(0, 16),
                  pindex->nHeight);
        EmitFatalError("SubmitBlock: failed to write block body to disk (disk full or I/O error).");
        return O::SYSTEM_ERROR;
      }
      pindex->nFile = pos.nFile;
      pindex->nDataPos = pos.nPos;
      pindex->nStatus |= BLOCK_HAVE_DATA;
    }
    if (have_effects) {
      std::array<uint8_t, 32> hash{};
      std::memcpy(hash.data(), self_hash.data(), 32);
      m_sink->SetPendingPayload(hash, body, std::move(effects));
    }
    const unsigned int ntx = static_cast<unsigned int>(bb.txs.size()) + 1;
    m_chainstate->ReceivedBlockTransactions(pindex, ntx);
    activation_ok = m_suppress_activation_for_test ? true : m_chainstate->ActivateBestChain(nullptr);
  }

  const ::CBlockIndex* nt = m_chainstate->GetTip();
  if (nt && nt != old_tip) {
    UpdateForReorg(old_tip, nt);
  }

  if (!activation_ok)
    return O::SYSTEM_ERROR;

  if (!pindex) {
    using RC = specie::validation::ValidationState::RejectClass;
    switch (state.GetRejectClass()) {
    case RC::TIME_FUTURE:
      return O::TIME_FUTURE;
    case RC::CACHED_INVALID:
      return O::CACHED_INVALID;
    case RC::MISSING_PREV:
      return O::ORPHAN;
    case RC::STORAGE:
      return O::SYSTEM_ERROR;
    case RC::CONSENSUS:
      break;
    }
  }

  const ::CBlockIndex* bi = m_chainstate->LookupBlockIndex(h.GetHash());
  if (!bi || (bi->nStatus & BLOCK_FAILED_VALID))
    return O::INVALID;

  // spec: rule:aggproof
  if (pindex && m_chainstate->GetTip() != pindex) {
    if (!parent->HaveNumChainTxs())
      return O::STORED;
    if (m_aggproof_enforce) {
      const AggVerdict v = AggproofVerdict(pindex);
      if (!AggCovered(v))
        return O::AGG_PENDING;
    }
  }
  return O::CONNECTED;
}

bool NodeContext::ActivateBestChain() {
  LOCK(::cs_main);
  if (!m_chainstate)
    return false;
  const ::CBlockIndex* const old_tip = m_chainstate->GetTip();
  const bool ok = m_chainstate->ActivateBestChain(nullptr);
  const ::CBlockIndex* const new_tip = m_chainstate->GetTip();
  if (new_tip && new_tip != old_tip)
    UpdateForReorg(old_tip, new_tip);
  return ok;
}

std::size_t NodeContext::PendingPayloadCount() const {
  return m_sink ? m_sink->PendingPayloadCount() : 0;
}

uint64_t NodeContext::BodyReadCount() const {
  return m_bodies ? m_bodies->ReadCount() : 0;
}
uint64_t NodeContext::BodyWriteCount() const {
  return m_bodies ? m_bodies->WriteCount() : 0;
}

std::size_t NodeContext::IndexedBlockCount() const {
  LOCK(::cs_main);
  return m_blockindex.size();
}

void NodeContext::PersistTxLocations(const std::string& block_hash_hex,
                                     const specie::tx::BlockBody& bb,
                                     uint64_t block_height,
                                     bool erase) {
  if (!m_db || bb.txs.empty())
    return;
  const auto parsed = uint256::FromHex(block_hash_hex);
  if (!parsed)
    return;
  std::vector<std::array<uint8_t, 48>> ids;
  ids.reserve(bb.txs.size());
  for (const auto& tx : bb.txs) {
    specie::tx::Word id{};
    if (specie::tx::Txid(tx, specie::chainstate::SigningNetworkId(m_params.GetChainType()), block_height, id)) {
      std::array<uint8_t, 48> a{};
      std::memcpy(a.data(), id.data(), 48);
      ids.push_back(a);
    }
  }
  try {
    const std::span<const uint8_t> block_hash(parsed->begin(), parsed->size());
    if (erase)
      m_db->EraseTxLocations(ids, block_hash);
    else
      m_db->WriteTxLocations(ids, block_hash);
  } catch (const std::exception& e) {
    LOG_WARN("tx-location index {} FAILED for block {} ({}) — auxiliary lookup index, continuing "
             "(GetConfirmedTx re-checks the active chain)",
             erase ? "erase" : "write",
             block_hash_hex,
             e.what());
  } catch (...) {
    LOG_WARN("tx-location index {} FAILED for block {} (unknown) — auxiliary lookup index, continuing",
             erase ? "erase" : "write",
             block_hash_hex);
  }
}

size_t NodeContext::IndexWindow() const {
  const size_t n = static_cast<size_t>(m_params.GetConsensus().nCoinbaseMaturity);
  return std::max<size_t>(64, n * 2);
}

void NodeContext::TrackIndexed(const std::string& block_hash_hex) {
  m_index_order.push_back(block_hash_hex);
  while (m_index_order.size() > IndexWindow()) {
    const std::string oldest = m_index_order.front();
    m_index_order.pop_front();
    EraseIndexed(oldest);
  }
}

void NodeContext::EraseIndexed(const std::string& block_hash_hex) {
  m_blockindex.erase(block_hash_hex);
}

void NodeContext::IndexConfirmedBlock(const std::string& block_hash_hex, int height, const std::vector<uint8_t>& body) {
  specie::tx::BlockBody bb;
  if (!specie::tx::DeserializeBlockBody(body, bb))
    return;
  const bool fresh = !m_blockindex.count(block_hash_hex);
  PersistTxLocations(block_hash_hex, bb, static_cast<uint64_t>(height), false);
  m_blockindex[block_hash_hex] = {height, std::move(bb)};
  if (fresh)
    TrackIndexed(block_hash_hex);
}
void NodeContext::IndexConfirmedBlock(const std::string& block_hash_hex, int height, const specie::tx::BlockBody& bb) {
  const bool fresh = !m_blockindex.count(block_hash_hex);
  PersistTxLocations(block_hash_hex, bb, static_cast<uint64_t>(height), false);
  m_blockindex[block_hash_hex] = {height, bb};
  if (fresh)
    TrackIndexed(block_hash_hex);
}

void NodeContext::UnindexBlock(const std::string& block_hash_hex) {
  EraseIndexed(block_hash_hex);
  for (auto it = m_index_order.begin(); it != m_index_order.end(); ++it) {
    if (*it == block_hash_hex) {
      m_index_order.erase(it);
      break;
    }
  }
}

NodeContext::LookupResult NodeContext::GetConfirmedTx(const specie::tx::Word& txid, ConfirmedTx& out) const {
  LOCK(::cs_main);
  if (!m_db)
    return LookupResult::NotFound;
  std::array<uint8_t, 32> bh{};
  if (!m_db->ReadTxLocation(std::span<const uint8_t>(txid.data(), 48), bh))
    return LookupResult::NotFound;
  uint256 block_hash;
  std::memcpy(block_hash.begin(), bh.data(), 32);

  const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(block_hash);
  if (!idx || !m_chainstate->ActiveChain().Contains(*idx))
    return LookupResult::NotFound;

  specie::tx::BlockBody bb;
  int h = 0;
  if (GetBlockBodyForServing(block_hash.ToString(), bb, h) != LookupResult::Found)
    return LookupResult::StorageError;
  for (const auto& tx : bb.txs) {
    specie::tx::Word id{};
    if (specie::tx::Txid(tx,
                         specie::chainstate::SigningNetworkId(m_params.GetChainType()),
                         static_cast<uint64_t>(h),
                         id) &&
        id == txid) {
      out = ConfirmedTx{tx, block_hash.ToString(), h};
      return LookupResult::Found;
    }
  }
  return LookupResult::NotFound;
}

NodeContext::LookupResult NodeContext::GetBlockBodyForServing(const std::string& block_hash_hex,
                                                              specie::tx::BlockBody& out,
                                                              int& height) const {
  LOCK(::cs_main);
  const auto hash = uint256::FromHex(block_hash_hex);
  const auto* idx = hash ? m_chainstate->LookupBlockIndex(*hash) : nullptr;
  if (!idx)
    return LookupResult::NotFound;
  if (!GetBlockBody(block_hash_hex, out, height))
    return (idx->nStatus & BLOCK_HAVE_DATA) ? LookupResult::StorageError : LookupResult::NotFound;
  // Genesis has a synthetic empty body and a network-specific header commitment.
  if (height != 0 && !std::ranges::equal(specie::ledger::ComputePayloadRoot(out), idx->payloadRoot))
    return LookupResult::StorageError;
  return LookupResult::Found;
}

bool NodeContext::GetBlockBody(const std::string& block_hash_hex, specie::tx::BlockBody& out, int& height) const {
  LOCK(::cs_main);
  auto it = m_blockindex.find(block_hash_hex);
  if (it != m_blockindex.end()) {
    height = it->second.first;
    out = it->second.second;
    return true;
  }

  const auto parsed = uint256::FromHex(block_hash_hex);
  if (!parsed)
    return false;
  const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(*parsed);
  if (!idx)
    return false;
  height = idx->nHeight;
  if (idx->nStatus & BLOCK_HAVE_DATA) {
    const FlatFilePos pos = idx->GetBlockPos();
    if (!pos.IsNull()) {
      std::vector<uint8_t> body_bytes;
      if (!m_bodies->ReadBody(pos, body_bytes))
        return false;
      return specie::tx::DeserializeBlockBody(body_bytes, out);
    }
  }
  {
    std::array<uint8_t, 32> hb{};
    std::memcpy(hb.data(), parsed->begin(), 32);
    std::vector<uint8_t> pend;
    if (m_sink && m_sink->PeekPendingBody(hb, pend))
      return specie::tx::DeserializeBlockBody(pend, out);
  }
  if (idx->nHeight == 0) {
    out = specie::tx::BlockBody{};
    return true;
  }
  return false;
}

bool NodeContext::ComputeRingTransition(const ::CBlockIndex* parent,
                                        uint64_t height,
                                        const std::vector<specie::tx::Word>& this_cb,
                                        std::vector<specie::tx::Word>& matured_out,
                                        uint384& ringroot_out,
                                        bool* io_error) const {
  AssertLockHeld(::cs_main);
  if (io_error)
    *io_error = false;
  if (this_cb.size() > specie_core::MAXCB)
    return false;
  using specie::chainstate::W12;
  using specie::chainstate::WordToW12;
  const int N = m_params.GetConsensus().nCoinbaseMaturity;
  specie::chainstate::CoinbaseMaturityRing ring(static_cast<size_t>(N));
  matured_out.clear();

  const auto to_w8 = [](const std::vector<specie::tx::Word>& ws) {
    std::vector<W12> o;
    o.reserve(ws.size());
    for (const auto& w : ws)
      o.push_back(WordToW12(w.data()));
    return o;
  };

  const ::CBlockIndex* a = parent;
  for (int k = static_cast<int>(height) - 1; k >= static_cast<int>(height) - N && a; --k, a = a->pprev) {
    std::vector<specie::tx::Word> cb;
    specie::tx::BlockBody abb;
    int ah = 0;
    if (!GetBlockBody(a->GetBlockHash().ToString(), abb, ah)) {
      if (a->nHeight > 0) {
        if (io_error)
          *io_error = true;
        return false;
      }
    } else {
      if (a->nHeight > 0) {
        const auto got_pr = specie::ledger::ComputePayloadRoot(abb);
        if (std::memcmp(got_pr.data(), a->payloadRoot.begin(), 32) != 0) {
          if (io_error)
            *io_error = true;
          return false;
        }
      }
      for (uint32_t j = 0; j < abb.coinbase.size(); ++j) {
        specie::tx::Word c{};
        if (specie::tx::CoinbaseCommitment(static_cast<uint64_t>(a->nHeight),
                                           j,
                                           abb.coinbase[j].amount,
                                           abb.coinbase[j].owner,
                                           c))
          cb.push_back(c);
      }
    }
    if (k == static_cast<int>(height) - N)
      matured_out = std::move(cb);
    else
      ring.push(ring.slot_of(static_cast<uint64_t>(k)), to_w8(cb));
  }
  ring.push(ring.slot_of(height), to_w8(this_cb));
  const W12 r = ring.root();
  specie::chainstate::W12ToWord(r, ringroot_out.begin());
  return true;
}

bool NodeContext::AssignPlacementForMint(specie::tx::BlockBody& bb,
                                         const ::CBlockIndex* parent,
                                         uint64_t height) const {
  AssertLockHeld(::cs_main);
  std::vector<specie::tx::Word> this_cb;
  for (uint32_t j = 0; j < bb.coinbase.size(); ++j) {
    specie::tx::Word c{};
    if (!specie::tx::CoinbaseCommitment(height, j, bb.coinbase[j].amount, bb.coinbase[j].owner, c))
      return false;
    this_cb.push_back(c);
  }
  std::vector<specie::tx::Word> matured;
  uint384 ringRoot;
  bool io_err = false;
  if (!ComputeRingTransition(parent, height, this_cb, matured, ringRoot, &io_err))
    return false;
  return specie::chainstate::AssignPlacement(bb, *m_state, matured.size(), height);
}

bool NodeContext::DeriveV9Transition(const ::CBlockIndex* parent,
                                     uint64_t height,
                                     const specie::tx::BlockBody& bb,
                                     std::vector<uint8_t>& effects,
                                     uint384& ringRoot,
                                     uint384& executionRoot,
                                     bool* io_error,
                                     specie::ledger::PlacedBlock* out_placed,
                                     std::vector<uint64_t>* out_effect_indices) const {
  AssertLockHeld(::cs_main);
  if (io_error)
    *io_error = false;
  // spec: def:bodygrammar
  if (bb.coinbase.empty() || bb.coinbase.size() > specie_core::MAXCB)
    return false;
  std::vector<specie::tx::Word> this_cb;
  for (uint32_t j = 0; j < bb.coinbase.size(); ++j) {
    specie::tx::Word c{};
    if (!specie::tx::CoinbaseCommitment(height, j, bb.coinbase[j].amount, bb.coinbase[j].owner, c))
      return false;
    this_cb.push_back(c);
  }
  std::vector<specie::tx::Word> matured;
  if (!ComputeRingTransition(parent, height, this_cb, matured, ringRoot, io_error))
    return false;

  if (specie::consensus::BlockCapacityClass(specie::consensus::TallyTxShape(bb.txs),
                                            bb.coinbase.size(),
                                            matured.size(),
                                            bb.releases.size()) == 0)
    return false;

  // spec: rule:bridgeposition
  if (!specie::consensus::BridgeOpsWithinCeiling(bb))
    return false;
  if (!specie::consensus::NoTxAfterBridgeOp(bb))
    return false;

  std::vector<specie::chainstate::TransitionOp> ops;
  if (!specie::chainstate::BuildBlockOps(matured, bb, height, ops))
    return false;
  specie::chainstate::SerializeEffects(ops, effects);
  if (out_effect_indices)
    specie::chainstate::SerializeEffectIndices(ops, *out_effect_indices);
  const specie::tx::Word er = specie::chainstate::ComputeExecutionRoot(ops, height);
  std::memcpy(executionRoot.begin(), er.data(), 48);
  if (out_placed && !specie::chainstate::BuildPlacedBlock(ops, *out_placed))
    return false;
  return true;
}

bool NodeContext::GetConfirmedStateRoot(int64_t height, specie::ledger::Word& out) const {
  if (!m_chainstate)
    return false;
  LOCK(::cs_main);
  if (height < 0)
    return false;
  const ::CBlockIndex* idx = m_chainstate->ActiveChain()[static_cast<int>(height)];
  if (!idx)
    return false;
  std::memcpy(out.data(), idx->stateRoot.begin(), 48);
  return true;
}

bool NodeContext::GetConfirmedEffects(int64_t height, std::vector<uint8_t>& out) const {
  if (!m_chainstate)
    return false;
  LOCK(::cs_main);
  out.clear();
  if (height < 1)
    return false;
  const ::CBlockIndex* idx = m_chainstate->ActiveChain()[static_cast<int>(height)];
  if (!idx)
    return false;
  specie::tx::BlockBody bb;
  int bh = 0;
  if (!GetBlockBody(idx->GetBlockHash().ToString(), bb, bh))
    return false;
  uint384 ring_root, exec_root;
  bool io_err = false;
  if (!DeriveV9Transition(idx->pprev, static_cast<uint64_t>(height), bb, out, ring_root, exec_root, &io_err))
    return false;
  return true;
}

bool NodeContext::GetConfirmedPlacedEffects(int64_t height,
                                            std::vector<uint8_t>& effects,
                                            std::vector<uint64_t>& indices) const {
  if (!m_chainstate)
    return false;
  LOCK(::cs_main);
  effects.clear();
  indices.clear();
  if (height < 1)
    return false;
  const ::CBlockIndex* idx = m_chainstate->ActiveChain()[static_cast<int>(height)];
  if (!idx)
    return false;
  return GetConfirmedPlacedEffectsByHash(idx->GetBlockHash(), effects, indices);
}

bool NodeContext::GetConfirmedPlacedEffectsByHash(const uint256& hash,
                                                  std::vector<uint8_t>& effects,
                                                  std::vector<uint64_t>& indices) const {
  if (!m_chainstate)
    return false;
  LOCK(::cs_main);
  effects.clear();
  indices.clear();
  const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(hash);
  if (!idx || idx->nHeight < 1)
    return false;
  specie::tx::BlockBody bb;
  int bh = 0;
  if (!GetBlockBody(hash.ToString(), bb, bh))
    return false;
  uint384 ring_root, exec_root;
  bool io_err = false;
  if (!DeriveV9Transition(idx->pprev,
                          static_cast<uint64_t>(idx->nHeight),
                          bb,
                          effects,
                          ring_root,
                          exec_root,
                          &io_err,
                          nullptr,
                          &indices))
    return false;
  return true;
}

bool NodeContext::ParentHashOf(const uint256& hash, uint256& out) const {
  if (!m_chainstate)
    return false;
  LOCK(::cs_main);
  const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(hash);
  if (!idx || !idx->pprev)
    return false;
  out = idx->pprev->GetBlockHash();
  return true;
}

bool NodeContext::GetConfirmedStateRootByHash(const uint256& hash, specie::ledger::Word& out) const {
  if (!m_chainstate)
    return false;
  LOCK(::cs_main);
  const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(hash);
  if (!idx)
    return false;
  std::memcpy(out.data(), idx->stateRoot.begin(), 48);
  return true;
}

bool NodeContext::GetConfirmedEffectsByHash(const uint256& hash, std::vector<uint8_t>& out) const {
  if (!m_chainstate)
    return false;
  LOCK(::cs_main);
  out.clear();
  const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(hash);
  if (!idx || idx->nHeight < 1)
    return false;
  specie::tx::BlockBody bb;
  int bh = 0;
  if (!GetBlockBody(hash.ToString(), bb, bh))
    return false;
  uint384 ring_root, exec_root;
  bool io_err = false;
  if (!DeriveV9Transition(idx->pprev, static_cast<uint64_t>(idx->nHeight), bb, out, ring_root, exec_root, &io_err))
    return false;
  return true;
}

bool NodeContext::GetConfirmedPlacedBlockByHash(const uint256& hash, specie::ledger::PlacedBlock& out) const {
  if (!m_chainstate)
    return false;
  LOCK(::cs_main);
  out = specie::ledger::PlacedBlock{};
  const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(hash);
  if (!idx || idx->nHeight < 1)
    return false;
  specie::tx::BlockBody bb;
  int bh = 0;
  if (!GetBlockBody(hash.ToString(), bb, bh))
    return false;
  std::vector<uint8_t> effects;
  uint384 ring_root, exec_root;
  bool io_err = false;
  if (!DeriveV9Transition(idx->pprev,
                          static_cast<uint64_t>(idx->nHeight),
                          bb,
                          effects,
                          ring_root,
                          exec_root,
                          &io_err,
                          &out))
    return false;
  return true;
}

bool NodeContext::GetConfirmedRingRoot(int64_t height, specie::ledger::Word& out) const {
  if (!m_chainstate)
    return false;
  LOCK(::cs_main);
  if (height < 0)
    return false;
  const ::CBlockIndex* idx = m_chainstate->ActiveChain()[static_cast<int>(height)];
  if (!idx)
    return false;
  std::memcpy(out.data(), idx->ringRoot.begin(), 48);
  return true;
}

bool NodeContext::GetConfirmedRingWitness(int64_t height,
                                          specie::consensus::fold::RingSlot& ring_slot,
                                          std::vector<specie::consensus::fold::CoinbasePreimage>& matured) const {
  if (!m_chainstate)
    return false;
  LOCK(::cs_main);
  if (height < 1)
    return false;
  const ::CBlockIndex* idx = m_chainstate->ActiveChain()[static_cast<int>(height)];
  if (!idx)
    return false;
  return GetConfirmedRingWitnessByHash(idx->GetBlockHash(), ring_slot, matured);
}

bool NodeContext::GetConfirmedRingWitnessByHash(const uint256& hash,
                                                specie::consensus::fold::RingSlot& ring_slot,
                                                std::vector<specie::consensus::fold::CoinbasePreimage>& matured) const {
  if (!m_chainstate)
    return false;
  LOCK(::cs_main);
  matured.clear();
  const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(hash);
  if (!idx || idx->nHeight < 1)
    return false;
  const int64_t height = idx->nHeight;
  const int N = static_cast<int>(m_params.GetConsensus().nCoinbaseMaturity);
  if (N < 1)
    return false;
  int depth = 0;
  for (size_t s = static_cast<size_t>(N); s > 1; s >>= 1)
    ++depth;
  specie_core::CoinbaseRing ring(static_cast<size_t>(depth));

  const ::CBlockIndex* a = idx->pprev;
  for (int k = static_cast<int>(height) - 1; k >= static_cast<int>(height) - N && a; --k, a = a->pprev) {
    std::vector<specie_core::W12> cb;
    specie::tx::BlockBody abb;
    int ah = 0;
    const bool have = GetBlockBody(a->GetBlockHash().ToString(), abb, ah);
    if (!have) {
      if (a->nHeight > 0)
        return false;
    } else {
      for (uint32_t j = 0; j < abb.coinbase.size(); ++j) {
        specie::tx::Word c{};
        if (specie::tx::CoinbaseCommitment(static_cast<uint64_t>(a->nHeight),
                                           j,
                                           abb.coinbase[j].amount,
                                           abb.coinbase[j].owner,
                                           c))
          cb.push_back(specie::chainstate::WordToW12(c.data()));
      }
    }
    ring.push(ring.slot_of(static_cast<uint64_t>(k)), cb);

    if (k == static_cast<int>(height) - N && have) {
      for (uint32_t j = 0; j < abb.coinbase.size(); ++j) {
        specie::consensus::fold::CoinbasePreimage p;
        p.amount = abb.coinbase[j].amount;
        p.owner = abb.coinbase[j].owner;
        p.salt = specie::tx::CoinbaseSalt(static_cast<uint64_t>(a->nHeight), j);
        matured.push_back(p);
      }
    }
  }
  ring_slot = specie::consensus::fold::BuildRingSlotWitness(ring, static_cast<uint64_t>(height));
  return true;
}

namespace {
// spec: rule:releaseheight
bool ExtractBridgeOps(const specie::tx::BlockBody& bb,
                      uint64_t height,
                      std::vector<specie::consensus::fold::BridgeOpInput>& out) {
  using namespace specie::consensus;
  out.clear();
  std::vector<specie::chainstate::TransitionOp> ops;
  if (!specie::chainstate::BuildBridgeOps(bb, height, ops))
    return false;

  size_t rel_cursor = 0;
  for (const specie::chainstate::TransitionOp& op : ops) {
    if (op.op_type == OP_BRIDGE_LOCK_RESERVE) {
      if (op.tx_index == 0 || op.tx_index > bb.txs.size())
        return false;
      const specie::tx::SpecieTransaction& t = bb.txs[op.tx_index - 1];
      if (t.version != TX_VERSION_BRIDGE_LOCK)
        return false;
      fold::BridgeOpInput in;
      in.op = fold::BridgeOpTag::Lock;
      in.chain_id = t.chain_id;
      in.amount = t.a_lock;
      out.push_back(in);
    } else if (op.op_type == OP_BRIDGE_REGISTER) {
      if (op.tx_index == 0 || op.tx_index > bb.txs.size())
        return false;
      const specie::tx::SpecieTransaction& t = bb.txs[op.tx_index - 1];
      if (t.version != TX_VERSION_BRIDGE_REGISTER)
        return false;
      fold::BridgeOpInput in;
      in.op = fold::BridgeOpTag::Register;
      in.chain_id = op.commitment;
      in.anchor_state = t.reg_params.anchor_genesis;
      out.push_back(in);
    } else if (op.op_type == OP_BRIDGE_RELEASE) {
      if (rel_cursor >= bb.releases.size())
        return false;
      const specie::tx::BlockRelease& r = bb.releases[rel_cursor++];
      if (r.nf != op.mint_commitment)
        return false;
      fold::BridgeOpInput in;
      in.op = fold::BridgeOpTag::Release;
      in.chain_id = r.chain_id;
      in.nf = r.nf;
      in.amount = r.gross;
      out.push_back(in);
    }
  }
  return out.size() <= static_cast<size_t>(MAX_BRIDGE_PROOFS);
}
}

namespace {
bool BlockTouchesBridge(const specie::tx::BlockBody& bb) {
  if (!bb.releases.empty())
    return true;
  for (const auto& t : bb.txs)
    if (t.version == specie::consensus::TX_VERSION_BRIDGE_LOCK ||
        t.version == specie::consensus::TX_VERSION_BRIDGE_REGISTER)
      return true;
  return false;
}
}

bool NodeContext::GetConfirmedBridgeWitness(int64_t height,
                                            std::vector<specie::consensus::fold::BridgeWitness>& out) const {
  out.clear();
  if (!m_chainstate)
    return false;
  if (height < 1)
    return false;
  uint256 hash{};
  {
    LOCK(::cs_main);
    const ::CBlockIndex* idx = m_chainstate->ActiveChain()[static_cast<int>(height)];
    if (!idx)
      return false;
    hash = idx->GetBlockHash();
  }
  return GetConfirmedBridgeWitnessByHash(hash, out);
}

bool BridgeReplayMatchesParentCommit(const specie::chainstate::BridgeState& scratch,
                                     const specie::tx::BlockBody* parent_body,
                                     uint64_t parent_height,
                                     const specie::tx::Word& parent_committed_bridge_root) {
  specie::tx::Word parent_bd{};
  if (parent_height >= 1) {
    if (!parent_body)
      return false;
    std::vector<specie::chainstate::TransitionOp> pops;
    if (!specie::chainstate::BuildBridgeOps(*parent_body, parent_height, pops))
      return false;
    parent_bd = specie::chainstate::ComputeBridgeOpDigest(pops);
  }
  return scratch.BridgeRoot(parent_bd) == parent_committed_bridge_root;
}

bool NodeContext::GetConfirmedBridgeWitnessByHash(const uint256& hash,
                                                  std::vector<specie::consensus::fold::BridgeWitness>& out) const {
  out.clear();
  if (!m_chainstate)
    return false;

  std::vector<specie::consensus::fold::BridgeOpInput> ops;
  struct AncestorRef {
    std::string hash_hex;
    uint64_t base_fee;
    uint64_t height;
  };
  std::vector<AncestorRef> ancestry;
  std::optional<std::vector<uint8_t>> snap_blob;
  int64_t height = 0;
  specie::tx::Word parent_bridge_root{};
  std::string parent_hash_hex;
  int64_t parent_height = 0;
  auto snap_key = [](const uint256& h) {
    specie::tx::Word w{};
    std::memcpy(w.data(), h.data(), 32);
    return w;
  };
  {
    LOCK(::cs_main);
    const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(hash);
    if (!idx || idx->nHeight < 1)
      return false;
    height = idx->nHeight;
    specie::tx::BlockBody bb;
    int bh = 0;
    if (!GetBlockBody(hash.ToString(), bb, bh))
      return false;
    if (!ExtractBridgeOps(bb, static_cast<uint64_t>(height), ops))
      return false;
    if (ops.empty()) {
      m_last_bridge_witness_replayed.store(0, std::memory_order_relaxed);
      return true;
    }

    if (const ::CBlockIndex* p = idx->pprev) {
      std::memcpy(parent_bridge_root.data(), p->bridgeRoot.data(), 48);
      parent_height = p->nHeight;
      parent_hash_hex = p->GetBlockHash().ToString();
    }

    // SnapshotFor(h) records the pre-block state of block h (i.e. post-parent). When retained in
    // m_bridge's rolling snapshot window, copying that blob avoids replaying ancestors from genesis.
    if (m_bridge)
      snap_blob = m_bridge->SnapshotBlobFor(snap_key(hash));
    if (!snap_blob) {
      for (const ::CBlockIndex* a = idx->pprev; a && a->nHeight > 0; a = a->pprev)
        ancestry.push_back({a->GetBlockHash().ToString(), a->baseFee, static_cast<uint64_t>(a->nHeight)});
    }
  }

  specie::tx::BlockBody pbb;
  int pph = 0;
  const specie::tx::BlockBody* pbody = nullptr;
  if (parent_height >= 1) {
    if (!GetBlockBody(parent_hash_hex, pbb, pph))
      return false;
    pbody = &pbb;
  }

  specie::chainstate::BridgeState scratch;
  bool have_verified_state = false;
  if (snap_blob) {
    if (!scratch.LoadSnapshotBlob(*snap_blob)) {
      LOG_ERROR("bridge witness: failed to decode retained snapshot for block {} - retrying from genesis", height);
    } else if (!BridgeReplayMatchesParentCommit(scratch,
                                                pbody,
                                                static_cast<uint64_t>(parent_height),
                                                parent_bridge_root)) {
      LOG_ERROR("bridge witness: retained snapshot for block {} does not match parent bridgeRoot at height {} - "
                "retrying from genesis",
                height,
                parent_height);
    } else {
      m_last_bridge_witness_replayed.store(0, std::memory_order_relaxed);
      have_verified_state = true;
    }
  }

  if (!have_verified_state) {
    if (snap_blob) {
      LOCK(::cs_main);
      const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(hash);
      if (!idx || idx->nHeight < 1)
        return false;
      for (const ::CBlockIndex* a = idx->pprev; a && a->nHeight > 0; a = a->pprev)
        ancestry.push_back({a->GetBlockHash().ToString(), a->baseFee, static_cast<uint64_t>(a->nHeight)});
    }
    std::reverse(ancestry.begin(), ancestry.end());
    m_last_bridge_witness_replayed.store(ancestry.size(), std::memory_order_relaxed);

    scratch.Reset();
    for (const AncestorRef& a : ancestry) {
      specie::tx::BlockBody abb;
      int ah = 0;
      if (!GetBlockBody(a.hash_hex, abb, ah))
        return false;
      if (!BlockTouchesBridge(abb))
        continue;
      const auto fee_burned = specie::chainstate::BridgeState::BurnedFeeAt(a.base_fee, a.height);
      if (scratch.ApplyBlock(abb, fee_burned, a.height) != specie::chainstate::BridgeState::ApplyError::Ok) {
        LOG_ERROR("bridge witness: replay of block {} into the scratch bridge failed", a.height);
        return false;
      }
    }
    if (!BridgeReplayMatchesParentCommit(scratch, pbody, static_cast<uint64_t>(parent_height), parent_bridge_root)) {
      LOG_ERROR("bridge witness: scratch replay bridgeRoot does not match the parent's committed bridgeRoot at "
                "height {} — refusing to emit a witness against a divergent bridge state",
                parent_height);
      return false;
    }
  }

  const auto st =
      specie::consensus::fold::BuildBridgeWitnessSequence(scratch.Registry(), scratch.Nullifier(), ops, out);
  if (st != specie::consensus::fold::BridgeEmitStatus::Ok) {
    LOG_ERROR("bridge witness: BuildBridgeWitnessSequence failed for block {} (status {})",
              height,
              static_cast<int>(st));
    out.clear();
    return false;
  }
  return true;
}

#ifdef SPECIE_TEST_SEAMS
bool NodeContext::ReplaceBridgeSnapshotForTest(int64_t height, std::vector<uint8_t> blob) {
  LOCK(::cs_main);
  if (!m_chainstate || !m_bridge || height < 1)
    return false;
  const ::CBlockIndex* idx = m_chainstate->ActiveChain()[static_cast<int>(height)];
  if (!idx)
    return false;
  specie::tx::Word key{};
  const uint256 bh = idx->GetBlockHash();
  std::memcpy(key.data(), bh.data(), 32);
  return m_bridge->ReplaceSnapshotForTest(key, std::move(blob));
}
#endif

bool NodeContext::ActiveBlockId(int64_t height, uint256& out) const {
  if (!m_chainstate)
    return false;
  LOCK(::cs_main);
  if (height < 0)
    return false;
  const ::CBlockIndex* idx = m_chainstate->ActiveChain()[static_cast<int>(height)];
  if (!idx)
    return false;
  out = idx->GetBlockHash();
  return true;
}

bool NodeContext::ActiveBlockWire(int64_t height, std::vector<uint8_t>& out) const {
  if (!m_chainstate)
    return false;
  LOCK(::cs_main);
  out.clear();
  if (height < 1)
    return false;
  const ::CBlockIndex* idx = m_chainstate->ActiveChain()[static_cast<int>(height)];
  if (!idx)
    return false;
  return BlockWireByHash(idx->GetBlockHash(), out);
}

bool NodeContext::BlockWireByHash(const uint256& hash, std::vector<uint8_t>& out) const {
  if (!m_chainstate)
    return false;
  LOCK(::cs_main);
  out.clear();
  const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(hash);
  if (!idx || idx->nHeight < 1)
    return false;
  specie::tx::BlockBody bb;
  int bh = 0;
  if (!GetBlockBody(hash.ToString(), bb, bh))
    return false;
  const auto hdr = idx->GetBlockHeader().Serialize();
  const std::vector<uint8_t> body = SerializeProducerBody(bb);  // spec: def:relayedextra
  out.reserve(hdr.size() + body.size());
  out.insert(out.end(), hdr.begin(), hdr.end());
  out.insert(out.end(), body.begin(), body.end());
  return true;
}

void NodeContext::SetBodyReadFailForTest(bool fail) {
  if (m_bodies)
    m_bodies->TestSetFailReads(fail);
}

specie::chainstate::PayloadOutcome NodeContext::DeriveCheckedEffects(const ::CBlockIndex& index,
                                                                     const specie::tx::BlockBody& bb,
                                                                     std::vector<uint8_t>& effects) {
  using PO = specie::chainstate::PayloadOutcome;
  AssertLockHeld(::cs_main);
  {
    const auto pr = specie::ledger::ComputePayloadRoot(bb);
    if (std::memcmp(pr.data(), index.payloadRoot.begin(), 32) != 0)
      return PO::Mismatch;
  }
  std::vector<uint8_t> fx;
  uint384 ringRoot, execRoot;
  bool io_err = false;
  if (!DeriveV9Transition(index.pprev, static_cast<uint64_t>(index.nHeight), bb, fx, ringRoot, execRoot, &io_err)) {
    if (io_err) {
      EmitFatalError(
          "ring derivation: unreadable ancestor block body — block bodies on disk may be corrupt; delete the derived stores and resync: <datadir>/{coinstate,blockdb,blocks,bridge,frontierstate}");
      return PO::LocalIoFault;
    }
    return PO::Mismatch;
  }
  if (ringRoot != index.ringRoot || execRoot != index.executionRoot)
    return PO::Mismatch;
  if (index.pprev) {
    bool bf_io_err = false;
    const uint64_t required = RequiredBaseFee(*m_bodies, index.pprev, BaseFeeTarget(), &bf_io_err);
    if (bf_io_err) {
      EmitFatalError(
          "baseFee derivation: unreadable parent block body — block bodies on disk may be corrupt; delete the derived stores and resync: <datadir>/{coinstate,blockdb,blocks,bridge,frontierstate}");
      return PO::LocalIoFault;
    }
    if (index.baseFee != required)
      return PO::Mismatch;
  }
  effects = std::move(fx);
  return PO::Ok;
}

specie::chainstate::AdmissionVerdict NodeContext::VerifyBlockRootsForAdmission(const ::CBlockIndex& index) const {
  AssertLockHeld(::cs_main);
  using V = specie::chainstate::AdmissionVerdict;

  specie::tx::BlockBody bb;
  int gh = 0;
  if (!GetBlockBody(index.GetBlockHash().ToString(), bb, gh))
    return (index.nStatus & BLOCK_HAVE_DATA) ? V::TORN : V::DEFER;

  {
    const auto pr = specie::ledger::ComputePayloadRoot(bb);
    if (std::memcmp(pr.data(), index.payloadRoot.begin(), 32) != 0)
      return V::TORN;
  }

  {
    const int N = m_params.GetConsensus().nCoinbaseMaturity;
    const ::CBlockIndex* a = index.pprev;
    for (int k = index.nHeight - 1; k >= index.nHeight - N && a; --k, a = a->pprev) {
      if (a->nHeight == 0)
        continue;
      specie::tx::BlockBody abb;
      int ah = 0;
      if (!GetBlockBody(a->GetBlockHash().ToString(), abb, ah)) {
        if (a->nStatus & BLOCK_HAVE_DATA) {
          LOG_WARN_RL("admission verdict: unreadable ancestor block body at height {} (a maturity ancestor of {}) "
                      "— block bodies on disk may be corrupt; the tip cannot advance past it. If this persists, "
                      "resync: delete the derived stores <datadir>/{{coinstate,blockdb,blocks,bridge,frontierstate}}",
                      a->nHeight,
                      index.GetBlockHash().ToString());
        }
        return V::DEFER;
      }
      const auto apr = specie::ledger::ComputePayloadRoot(abb);
      if (std::memcmp(apr.data(), a->payloadRoot.begin(), 32) != 0)
        return V::TORN;
    }
  }

  std::vector<uint8_t> fx;
  uint384 ringRoot, execRoot;
  bool io_err = false;
  if (!DeriveV9Transition(index.pprev, static_cast<uint64_t>(index.nHeight), bb, fx, ringRoot, execRoot, &io_err))
    return io_err ? V::DEFER : V::LIE;
  if (ringRoot != index.ringRoot || execRoot != index.executionRoot)
    return V::LIE;

  if (index.pprev) {
    bool bf_io = false;
    const uint64_t required = RequiredBaseFee(*m_bodies, index.pprev, BaseFeeTarget(), &bf_io);
    if (bf_io)
      return V::DEFER;
    if (index.baseFee != required)
      return V::LIE;
  }
  return V::MATCH;
}

specie::chainstate::PayloadOutcome NodeContext::VerifyPendingPayload(const ::CBlockIndex& index,
                                                                     const std::vector<uint8_t>& pending_body,
                                                                     std::vector<uint8_t>& effects) {
  AssertLockHeld(::cs_main);
  specie::tx::BlockBody bb;
  if (!specie::tx::DeserializeBlockBody(pending_body, bb))
    return specie::chainstate::PayloadOutcome::Mismatch;
  return DeriveCheckedEffects(index, bb, effects);
}

specie::chainstate::PayloadOutcome NodeContext::ReconstructConnectPayload(const ::CBlockIndex& index,
                                                                          std::vector<uint8_t>& body,
                                                                          std::vector<uint8_t>& effects) {
  using PO = specie::chainstate::PayloadOutcome;
  AssertLockHeld(::cs_main);
  if (!(index.nStatus & BLOCK_HAVE_DATA))
    return PO::Unavailable;
  const FlatFilePos pos = index.GetBlockPos();
  if (pos.IsNull())
    return PO::Unavailable;

  std::vector<uint8_t> b;
  if (!m_bodies->ReadBody(pos, b)) {
    EmitFatalError(
        "connect payload: unreadable OWN block body — block bodies on disk may be corrupt; delete the derived stores and resync: <datadir>/{coinstate,blockdb,blocks,bridge,frontierstate}");
    return PO::LocalIoFault;
  }
  specie::tx::BlockBody bb;
  if (!specie::tx::DeserializeBlockBody(b, bb)) {
    EmitFatalError(
        "connect payload: OWN block body on disk failed to parse — block bodies may be corrupt; delete the derived stores and resync: <datadir>/{coinstate,blockdb,blocks,bridge,frontierstate}");
    return PO::LocalIoFault;
  }
  const PO d = DeriveCheckedEffects(index, bb, effects);
  if (d != PO::Ok)
    return d;
  body = std::move(b);
  return PO::Ok;
}

void NodeContext::SetAggregateVerifier(specie::consensus::fold::AggregateVerifier* v) {
  {
    LOCK(::cs_main);
    m_agg_verified_ancestors.clear();
  }
  m_agg_verifier = v ? v : (m_owned_verifier ? m_owned_verifier.get() : m_null_verifier.get());
}

void NodeContext::SetOwnedAggregateVerifier(std::unique_ptr<specie::consensus::fold::AggregateVerifier> v) {
  m_owned_verifier = std::move(v);
  SetAggregateVerifier(m_owned_verifier.get());
}

void NodeContext::SetReleaseVerifier(specie::consensus::fold::ReleaseVerifier* v) {
  m_release_verifier = v ? v : (m_owned_release_verifier ? m_owned_release_verifier.get() : nullptr);
  if (m_commit)
    m_commit->SetReleaseVerifier(m_release_verifier);
}

void NodeContext::SetOwnedReleaseVerifier(std::unique_ptr<specie::consensus::fold::ReleaseVerifier> v) {
  m_owned_release_verifier = std::move(v);
  SetReleaseVerifier(m_owned_release_verifier.get());
}

void NodeContext::SetHistoryReceiptVerifier(specie::consensus::fold::HistoryReceiptVerifier* v) {
  m_history_verifier = v;
}

void NodeContext::SetOwnedHistoryReceiptVerifier(std::unique_ptr<specie::consensus::fold::HistoryReceiptVerifier> v) {
  m_owned_history_verifier = std::move(v);
  SetHistoryReceiptVerifier(m_owned_history_verifier.get());
}

void NodeContext::SetRequireReleaseVerifyForTest(bool require) {
  m_require_release_verify = require;
  if (m_commit)
    m_commit->SetRequireReleaseVerify(require);
}

void NodeContext::BuildProducerEnv() {
  if (m_producer_env)
    return;
  assert(m_chainstate);
  const std::filesystem::path pdir = m_datadir / "producerstate";
  int64_t start_height = 0;
  uint256 start_hash;
  ReadProducerPointer(pdir, start_height, start_hash);
  m_producer_trailing = std::make_unique<specie::ledger::CoinState>(pdir);

  specie::ledger::Word header_root{};
  const bool consistent =
      GetConfirmedStateRoot(start_height, header_root) && m_producer_trailing->Root() == header_root;
  if (!consistent) {
    LOG_INFO("aggproof(prove): producer restart pointer (height {}) is inconsistent with the recovered state "
             "(crash-window or reorg-during-downtime) — rebuilding the trailing replica from genesis",
             start_height);
    m_producer_trailing.reset();
    std::error_code ec;
    std::filesystem::remove_all(pdir, ec);
    m_producer_trailing = std::make_unique<specie::ledger::CoinState>(pdir);
    start_height = 0;
    start_hash = uint256();
  }

  m_producer_env = std::make_unique<NodeProducerEnv>(
      *this,
      *m_producer_trailing,
      start_height,
      start_hash,
      [pdir](int64_t h, const uint256& hash) { WriteProducerPointer(pdir, h, hash); });
  m_producer_cursor_height.store(static_cast<int>(m_producer_env->Cov()));
}

void NodeContext::SetFoldClient(std::unique_ptr<specie::consensus::fold::IStatelessFold> fc) {
  m_fold_client = std::move(fc);
}

bool NodeContext::EnableMockProof() {
  return EnableMockVerifier() && EnableMockProducer();
}

bool NodeContext::EnableMockProducer() {
  if (m_params.GetChainType() != specie::chainstate::ChainType::REGTEST)
    return false;
  assert(m_mock_verifier);
  std::array<uint8_t, 32> gid{};
  const uint256 gh = m_params.GenesisBlock().GetHash();
  std::memcpy(gid.data(), gh.begin(), 32);
  BuildProducerEnv();
  SetFoldClient(std::make_unique<specie::consensus::fold::MockFoldClient>(gid));
  SetProve(true);
  return true;
}

bool NodeContext::EnableMockVerifier() {
  if (m_params.GetChainType() != specie::chainstate::ChainType::REGTEST)
    return false;
  m_mock_verifier = std::make_unique<specie::consensus::fold::MockAggregateVerifier>();
  SetAggregateVerifier(m_mock_verifier.get());
  return true;
}

bool NodeContext::OnSameBranch(const ::CBlockIndex* a, const ::CBlockIndex* b) {
  if (!a || !b)
    return false;
  return (a->nHeight <= b->nHeight) ? (b->GetAncestor(static_cast<int>(a->nHeight)) == a)
                                    : (a->GetAncestor(static_cast<int>(b->nHeight)) == b);
}

bool NodeContext::NoteAggregateAdopted(const ::CBlockIndex* A) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
  AssertLockHeld(::cs_main);
  if (!A)
    return false;
  RefreshAggEpisode();
  const ::CBlockIndex* tip = m_chainstate ? m_chainstate->ActiveTip() : nullptr;

  if (OnSameBranch(A, tip)) {
    if (!m_agg_active || !OnSameBranch(m_agg_active, tip) || A->nHeight > m_agg_active->nHeight) {
      m_agg_active = A;
      RefreshAggEpisode();
      return true;
    }
    return false;
  }
  const ::CBlockIndex* target = BlockingBranchRef();
  if (m_agg_acquiring && !OnSameBranch(A, m_agg_acquiring) && OnSameBranch(m_agg_acquiring, target) &&
      !OnSameBranch(A, target)) {
    return false;
  }
  if (!m_agg_acquiring || !OnSameBranch(A, m_agg_acquiring) || A->nHeight > m_agg_acquiring->nHeight) {
    m_agg_acquiring = A;
    RefreshAggEpisode();
    return true;
  }
  return false;
}

int64_t NodeContext::CoverageForBranch(const ::CBlockIndex* block) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
  AssertLockHeld(::cs_main);
  int64_t best = -1;
  if (OnSameBranch(m_agg_active, block))
    best = std::max(best, (int64_t)m_agg_active->nHeight);
  if (OnSameBranch(m_agg_acquiring, block))
    best = std::max(best, (int64_t)m_agg_acquiring->nHeight);
  return best;
}

const ::CBlockIndex* NodeContext::BlockingBranchRef() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
  AssertLockHeld(::cs_main);
  return m_chainstate ? m_chainstate->GetBestHeader() : nullptr;
}

int64_t NodeContext::BranchCoverage(const ::CBlockIndex* branch) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
  AssertLockHeld(::cs_main);
  if (!branch)
    return -1;
  int64_t best = CoverageForBranch(branch);
  const ::CBlockIndex* tip = m_chainstate ? m_chainstate->ActiveTip() : nullptr;
  if (tip && OnSameBranch(branch, tip))
    best = std::max(best, CoverageHeight());
  return best;
}

int64_t NodeContext::BlockingBranchCoverage() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
  AssertLockHeld(::cs_main);
  return BranchCoverage(BlockingBranchRef());
}

bool NodeContext::AggPullTarget(uint256& out_target, int64_t& out_coverage) const {
  LOCK(::cs_main);
  const ::CBlockIndex* branch = BlockingBranchRef();
  if (!branch)
    return false;
  const int64_t cov = CoverageForBranch(branch);
  if (cov + static_cast<int64_t>(specie::consensus::AGG_LAG) > static_cast<int64_t>(branch->nHeight))
    return false;
  out_target = branch->GetBlockHash();
  out_coverage = cov;
  return true;
}

void NodeContext::RefreshAggEpisode() const {
  AssertLockHeld(::cs_main);
  const ::CBlockIndex* best = BlockingBranchRef();
  const int64_t cov = BranchCoverage(best);
  if (!m_agg_fr_target_idx || !OnSameBranch(best, m_agg_fr_target_idx)) {
    m_agg_fr_target_idx = best;
    m_agg_fr_cov = cov;
    return;
  }
  m_agg_fr_target_idx = best;
  if (cov < m_agg_fr_cov)
    m_agg_fr_cov = cov;
  if (cov > m_agg_fr_cov) {
    m_agg_failed_rounds = 0;
    ++m_agg_fr_episode;
    m_agg_fr_cov = cov;
  }
}

uint64_t NodeContext::CurrentAggEpoch() const {
  LOCK(::cs_main);
  RefreshAggEpisode();
  return m_agg_fr_episode;
}

void NodeContext::NoteAggRoundOutcome(uint64_t epoch, specie::chainstate::AggRoundOutcome kind) {
  LOCK(::cs_main);
  RefreshAggEpisode();
  if (epoch != m_agg_fr_episode)
    return;
  switch (kind) {
  case specie::chainstate::AggRoundOutcome::NotSupplied:
    ++m_agg_failed_rounds;
    break;
  case specie::chainstate::AggRoundOutcome::LocalFault:
    ++m_agg_local_faults;
    break;
  case specie::chainstate::AggRoundOutcome::Supplied:
    break;
  }
}

NodeContext::AggCoverage NodeContext::ClassifyAggCoverage(const AggVerdict& v) {
  using namespace specie::consensus::fold;
  if (v.exempt)
    return AggCoverage::Exempt;
  if (!v.present)
    return AggCoverage::Pending;
  if (v.rc == 0)
    return AggCoverage::Covered;
  if (v.rc < 0)
    return AggCoverage::TransientUnavailable;
  if (v.rc == VK_UNAVAILABLE)
    return AggCoverage::ConfigUnavailable;
  return AggCoverage::Invalid;
}

NodeContext::AggVerdict NodeContext::AggproofVerdict(const ::CBlockIndex* block, bool erase_bad, bool adopt)
    EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
  AssertLockHeld(::cs_main);
  AggVerdict v;
  if (!block) {
    v.exempt = true;
    return v;
  }
  const int64_t N = block->nHeight;
  if (N <= specie::consensus::AGG_LAG) {
    v.exempt = true;
    return v;
  }
  const int64_t floor_h = N - specie::consensus::AGG_LAG;
  if (floor_h < 0) {
    v.exempt = true;
    return v;
  }
  v.height = N;

  if (CoverageForBranch(block) >= floor_h) {
    v.a_height = CoverageForBranch(block);
    v.present = true;
    v.rc = 0;
    return v;
  }

  std::vector<uint8_t> agg;
  AggVerdict bad = v;
  bool have_bad = false;
  const ::CBlockIndex* active_tip = m_chainstate ? m_chainstate->ActiveTip() : nullptr;
  for (int64_t h = N - 1; h >= floor_h; --h) {
    const ::CBlockIndex* cand = block->GetAncestor(static_cast<int>(h));
    if (!cand)
      continue;
    if (m_agg_verified_ancestors.count(cand) && m_agg_store && m_agg_store->Has(cand->GetBlockHash())) {
      if (adopt && OnSameBranch(cand, active_tip))
        NoteAggregateAdopted(cand);
      v.a_height = cand->nHeight;
      v.present = true;
      v.rc = 0;
      return v;
    }
    if (!(m_agg_store && m_agg_store->Read(cand->GetBlockHash(), agg)))
      continue;
    const int32_t rc = VerifyAggregateForAncestor(cand, agg);
    if (rc == 0) {
      m_agg_verified_ancestors.insert(cand);
      if (adopt && OnSameBranch(cand, active_tip))
        NoteAggregateAdopted(cand);
      v.a_height = cand->nHeight;
      v.present = true;
      v.rc = 0;
      return v;
    }
    if (rc < 0 || rc == specie::consensus::fold::VK_UNAVAILABLE) {
      v.a_height = cand->nHeight;
      v.present = true;
      v.rc = rc;
      return v;
    }
    if (erase_bad)
      EraseProvablyBadAggregateAt(cand);
    if (!have_bad) {
      bad.a_height = cand->nHeight;
      bad.present = true;
      bad.rc = rc;
      have_bad = true;
    }
  }
  if (have_bad) {
    return bad;
  }
  const ::CBlockIndex* want = block->GetAncestor(static_cast<int>(floor_h));
  v.a_height = want ? want->nHeight : floor_h;
  v.present = false;
  return v;
}

std::optional<uint64_t> NodeContext::AggregateSizeForBlockHex(const std::string& hash_hex) const {
  if (!m_chainstate || !m_agg_store)
    return std::nullopt;
  LOCK(::cs_main);
  const auto parsed = uint256::FromHex(hash_hex);
  if (!parsed)
    return std::nullopt;
  const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(*parsed);
  if (!idx)
    return std::nullopt;
  return m_agg_store->Size(idx->GetBlockHash());
}

std::optional<NodeContext::HeldAggregate> NodeContext::HeldAggregateForBlockHex(const std::string& hash_hex) const {
  if (!m_chainstate || !m_agg_store)
    return std::nullopt;
  const auto parsed = uint256::FromHex(hash_hex);
  if (!parsed)
    return std::nullopt;
  uint256 bh;
  int64_t height = -1;
  {
    LOCK(::cs_main);
    const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(*parsed);
    if (!idx)
      return std::nullopt;
    bh = idx->GetBlockHash();
    height = idx->nHeight;
  }
  HeldAggregate out;
  if (!m_agg_store->Read(bh, out.bytes))
    return std::nullopt;
  out.hash_hex = bh.GetHex();
  out.height = height;
  return out;
}

std::optional<NodeContext::HeldAggregate> NodeContext::ActiveAggregateBytes() const {
  if (!m_chainstate || !m_agg_store)
    return std::nullopt;
  uint256 bh;
  int64_t height = -1;
  {
    LOCK(::cs_main);
    const ::CBlockIndex* tip = m_chainstate->ActiveTip();
    if (!tip)
      return std::nullopt;
    const int64_t cov = CoverageHeight();
    if (cov < 0)
      return std::nullopt;
    const ::CBlockIndex* cov_idx = tip->GetAncestor(static_cast<int>(cov));
    if (!cov_idx)
      return std::nullopt;
    bh = cov_idx->GetBlockHash();
    height = cov_idx->nHeight;
  }
  HeldAggregate out;
  if (!m_agg_store->Read(bh, out.bytes))
    return std::nullopt;
  out.hash_hex = bh.GetHex();
  out.height = height;
  return out;
}

NodeContext::AggVerifyInputs NodeContext::DeriveAggVerifyInputs(const ::CBlockIndex* A) const
    EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
  AssertLockHeld(::cs_main);
  AggVerifyInputs in;
  in.header = A->GetBlockHeader().Serialize();
  in.rules_version = A->rulesVersion;
  in.height = static_cast<uint64_t>(A->nHeight);
  const ::CBlockIndex* g = A->GetAncestor(0);
  arith_uint256 mined_work = A->nChainWork;
  if (g)
    mined_work -= g->nChainWork;
  in.cum_work = specie::consensus::fold::CumWorkBE(mined_work);
  in.groot = specie::consensus::RGenesisStateRootBytes();
  if (g) {
    const uint256 gh = g->GetBlockHash();
    std::memcpy(in.gid.data(), gh.begin(), 32);
  }
  return in;
}

int32_t NodeContext::VerifyAggregateWithInputs(const AggVerifyInputs& in, std::span<const uint8_t> agg) {
  return m_agg_verifier->Verify(in.rules_version, in.header, in.height, in.cum_work, in.groot, in.gid, agg);
}

int32_t NodeContext::VerifyAggregateForAncestor(const ::CBlockIndex* A, std::span<const uint8_t> agg)
    EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
  AssertLockHeld(::cs_main);
  const CBlockHeader::HeaderBytes header = A->GetBlockHeader().Serialize();
  const ::CBlockIndex* g = A->GetAncestor(0);
  arith_uint256 mined_work = A->nChainWork;
  if (g)
    mined_work -= g->nChainWork;
  const std::array<uint8_t, 32> cw = specie::consensus::fold::CumWorkBE(mined_work);
  const std::array<uint8_t, 48> groot = specie::consensus::RGenesisStateRootBytes();
  std::array<uint8_t, 32> gid{};
  if (g) {
    const uint256 gh = g->GetBlockHash();
    std::memcpy(gid.data(), gh.begin(), 32);
  }
  return m_agg_verifier->Verify(A->rulesVersion, header, static_cast<uint64_t>(A->nHeight), cw, groot, gid, agg);
}

bool NodeContext::AggregateRelayEnabled() const {
  return m_agg_verifier && m_agg_verifier != m_null_verifier.get();
}

bool NodeContext::HasAggregate(const uint256& ancestor) const {
  return m_agg_store && m_agg_store->Has(ancestor);
}

bool NodeContext::ReadAggregate(const uint256& ancestor, std::vector<uint8_t>& out) const {
  return m_agg_store && m_agg_store->Read(ancestor, out);
}

bool NodeContext::ActiveAggregate(uint256& ancestor, std::vector<uint8_t>& out) const {
  if (!m_agg_store)
    return false;
  LOCK(::cs_main);

  const ::CBlockIndex* idx = m_chainstate ? m_chainstate->ActiveTip() : nullptr;

  const uint256 memo_tip = idx ? idx->GetBlockHash() : uint256{};
  const uint64_t memo_epoch = m_agg_store_epoch.load(std::memory_order_relaxed);
  if (m_agg_active_neg_valid && m_agg_active_neg_tip == memo_tip && m_agg_active_neg_epoch == memo_epoch)
    return false;

  for (int steps = 0; idx && steps < kServeWalkLimit; idx = idx->pprev, ++steps) {
    if (m_agg_store->Read(idx->GetBlockHash(), out)) {
      ancestor = idx->GetBlockHash();
      return true;
    }
  }
  m_agg_active_neg_tip = memo_tip;
  m_agg_active_neg_epoch = memo_epoch;
  m_agg_active_neg_valid = true;
  return false;
}

int64_t NodeContext::AggActiveHeightForTest() const {
  LOCK(::cs_main);
  return m_agg_active ? static_cast<int64_t>(m_agg_active->nHeight) : -1;
}

uint64_t NodeContext::RequiredBaseFeeForTest(const ::CBlockIndex* parent, uint64_t target, bool* io_err) const {
  LOCK(::cs_main);
  return RequiredBaseFee(*m_bodies, parent, target, io_err);
}

int64_t NodeContext::CoverageHeight() const {
  if (!m_agg_store)
    return -1;
  LOCK(::cs_main);
  const ::CBlockIndex* idx = m_chainstate ? m_chainstate->ActiveTip() : nullptr;

  const uint256 tip_hash = idx ? idx->GetBlockHash() : uint256{};
  const uint64_t epoch = m_agg_store_epoch.load(std::memory_order_relaxed);
  if (m_cov_memo_valid && m_cov_memo_tip == tip_hash && m_cov_memo_epoch == epoch)
    return m_cov_memo_value;

  int64_t result = -1;
  for (int steps = 0; idx && steps < kServeWalkLimit; idx = idx->pprev, ++steps) {
    if (m_agg_store->Has(idx->GetBlockHash())) {
      result = idx->nHeight;
      break;
    }
  }
  m_cov_memo_tip = tip_hash;
  m_cov_memo_epoch = epoch;
  m_cov_memo_value = result;
  m_cov_memo_valid = true;
  return result;
}

int64_t NodeContext::CoverageForAnnouncement(const uint256& block_hash) const {
  LOCK(::cs_main);
  const ::CBlockIndex* idx = m_chainstate ? m_chainstate->LookupBlockIndex(block_hash) : nullptr;
  if (!idx)
    return -1;
  return CoverageForBranch(idx);
}

int32_t NodeContext::VerifyAndStoreAggregate(const uint256& ancestor, std::span<const uint8_t> agg) {
  return VerifyStoreAggImpl(ancestor, agg, nullptr);
}

int32_t NodeContext::VerifyStoreAndNoteAggRound(const uint256& ancestor,
                                                std::span<const uint8_t> agg,
                                                uint64_t epoch,
                                                const uint256& request_target,
                                                int64_t request_target_cov) {
  bool local_unavail = false;
  const int32_t rc = VerifyStoreAggImpl(ancestor, agg, &local_unavail);

  using specie::chainstate::AggRoundOutcome;
  AggRoundOutcome kind;
  if (local_unavail || rc == specie::chainstate::AGG_STORAGE_ERROR) {
    kind = AggRoundOutcome::LocalFault;
  } else if (rc == 0 || rc == specie::chainstate::AGG_ALREADY_HELD) {
    const int64_t cov_now = CoverageForAnnouncement(request_target);
    kind = (cov_now > request_target_cov) ? AggRoundOutcome::Supplied : AggRoundOutcome::NotSupplied;
  } else {
    kind = AggRoundOutcome::NotSupplied;
  }
  NoteAggRoundOutcome(epoch, kind);
  return rc;
}

int32_t NodeContext::VerifyStoreAggImpl(const uint256& ancestor,
                                        std::span<const uint8_t> agg,
                                        bool* out_local_unavail) {
  AggVerifyInputs in;
  std::vector<uint8_t> held_agg;
  bool already_held = false;
  bool held_already_verified = false;
  {
    LOCK(::cs_main);
    const ::CBlockIndex* A = m_chainstate->LookupBlockIndex(ancestor);
    if (HasAggregate(ancestor)) {
      already_held = true;
      if (!A || CoverageForBranch(A) >= A->nHeight)
        return specie::chainstate::AGG_ALREADY_HELD;
      held_already_verified = m_agg_verified_ancestors.count(A) != 0;
      if (!held_already_verified) {
        if (!m_agg_store->Read(ancestor, held_agg))
          return specie::chainstate::AGG_ALREADY_HELD;
        in = DeriveAggVerifyInputs(A);
      }
    } else {
      if (!A)
        return specie::chainstate::AGG_UNKNOWN_ANCESTOR;
      in = DeriveAggVerifyInputs(A);
    }
  }

  if (already_held) {
    const int32_t held_rc = held_already_verified ? 0 : VerifyAggregateWithInputs(in, held_agg);
    const auto verdict = ClassifyAggCoverage({.present = true, .rc = held_rc});
    if (verdict == AggCoverage::TransientUnavailable || verdict == AggCoverage::ConfigUnavailable) {
      if (out_local_unavail)
        *out_local_unavail = true;
      return specie::chainstate::AGG_ALREADY_HELD;
    }
    LOCK(::cs_main);
    const ::CBlockIndex* A = m_chainstate ? m_chainstate->LookupBlockIndex(ancestor) : nullptr;
    bool bytes_still_match = false;
    if (A && HasAggregate(ancestor)) {
      if (held_already_verified) {
        bytes_still_match = m_agg_verified_ancestors.count(A) != 0;
      } else {
        std::vector<uint8_t> now_held;
        bytes_still_match = m_agg_store && m_agg_store->Read(ancestor, now_held) && now_held == held_agg;
      }
    }
    if (!bytes_still_match)
      return specie::chainstate::AGG_ALREADY_HELD;
    if (held_rc == 0) {
      m_agg_verified_ancestors.insert(A);
      const bool advanced = NoteAggregateAdopted(A);
      if (m_chainstate && advanced) {
        const ::CBlockIndex* const old_tip = m_chainstate->GetTip();
        m_chainstate->ReconsiderCoverage();
        m_chainstate->ActivateBestChain(nullptr);
        const ::CBlockIndex* const new_tip = m_chainstate->GetTip();
        if (new_tip != old_tip)
          UpdateForReorg(old_tip, new_tip);
      }
      return specie::chainstate::AGG_ALREADY_HELD;
    }
    if (!EraseProvablyBadAggregateAt(A))
      return specie::chainstate::AGG_STORAGE_ERROR;
  }

  const int32_t rc = VerifyAggregateWithInputs(in, agg);

  if (out_local_unavail &&
      (rc == specie::consensus::fold::VK_UNAVAILABLE || rc == specie::consensus::fold::VERIFIER_UNAVAILABLE)) {
    *out_local_unavail = true;
  }

  if (rc == 0 && m_agg_store) {
    LOCK(::cs_main);
    RefreshAggEpisode();
    m_agg_store_epoch.fetch_add(1, std::memory_order_relaxed);
    bool adopt;
    if (!HasAggregate(ancestor)) {
      if (!m_agg_store->Write(ancestor, agg)) {
        LOG_WARN("aggproof: FAILED to persist a VERIFIED aggregate for ancestor {} (disk full / I/O?) — "
                 "NOT adopting the coverage cursor; will re-accept it later",
                 ancestor.ToString().substr(0, 16));
        return specie::chainstate::AGG_STORAGE_ERROR;
      }
      adopt = true;
    } else {
      std::vector<uint8_t> held;
      adopt = m_agg_store->Read(ancestor, held) && held == std::vector<uint8_t>(agg.begin(), agg.end());
    }
    const ::CBlockIndex* adopted_idx = m_chainstate ? m_chainstate->LookupBlockIndex(ancestor) : nullptr;
    if (adopt && adopted_idx)
      m_agg_verified_ancestors.insert(adopted_idx);
    const bool advanced = adopt && NoteAggregateAdopted(adopted_idx);
    if (m_chainstate && advanced) {
      const ::CBlockIndex* const old_tip = m_chainstate->GetTip();
      m_chainstate->ReconsiderCoverage();
      m_chainstate->ActivateBestChain(nullptr);
      const ::CBlockIndex* const new_tip = m_chainstate->GetTip();
      if (new_tip != old_tip)
        UpdateForReorg(old_tip, new_tip);
    }
  }
  return rc;
}

void NodeContext::ObserveAggregate(const ::CBlockIndex* block) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
  const AggVerdict v = AggproofVerdict(block);
  if (v.exempt)
    return;
  const char* mode = m_aggproof_enforce ? "enforced" : "observe, -aggproof off";
  if (!v.present)
    LOG_DEBUG("aggproof: no aggregate held for ancestor A@{} ({}, N={})", v.a_height, mode, v.height);
  else
    LOG_DEBUG("aggproof: ancestor A@{} rc={} ({})", v.a_height, v.rc, mode);
}

bool NodeContext::EraseProvablyBadAggregateAt(const ::CBlockIndex* a) {
  AssertLockHeld(::cs_main);
  if (!m_agg_store || !a)
    return false;
  m_agg_verified_ancestors.erase(a);
  m_agg_store_epoch.fetch_add(1, std::memory_order_relaxed);
  m_agg_gap_epoch.fetch_add(1, std::memory_order_relaxed);
  const bool erased = m_agg_store->Erase(a->GetBlockHash());
  if (erased)
    LOG_WARN("aggproof: DROPPED the provably-invalid stored aggregate for A@{} — a peer's valid "
             "aggregate for that ancestor can now replace it",
             a->nHeight);
  RefreshAggEpisode();
  return erased;
}

bool NodeContext::CommitAggregate(const uint256& id, std::span<const uint8_t> agg) {
  if (!m_agg_store)
    return false;
  LOCK(::cs_main);
  if (m_chainstate) {
    if (const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(id)) {
      m_agg_verified_ancestors.erase(idx);
      if (m_agg_active == idx) {
        m_agg_active = nullptr;
        for (const ::CBlockIndex* p = idx->pprev; p; p = p->pprev) {
          if (m_agg_verified_ancestors.count(p)) {
            m_agg_active = p;
            break;
          }
        }
      }
      if (m_agg_acquiring == idx)
        m_agg_acquiring = nullptr;
    }
  }
  RefreshAggEpisode();
  m_agg_store_epoch.fetch_add(1, std::memory_order_relaxed);
  if (!m_agg_store->Write(id, agg))
    return false;
  RefreshAggEpisode();
  return true;
}

bool NodeContext::AggproofAccept(const ::CBlockIndex* block, AggVerdict* out) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
  const AggVerdict v = AggproofVerdict(block, true);
  if (out)
    *out = v;
  switch (ClassifyAggCoverage(v)) {
  case AggCoverage::Exempt:
  case AggCoverage::Covered:
    return true;
  case AggCoverage::Pending:
    LOG_WARN("aggproof: REJECT block@{} — no aggregate held for ancestor A@{} (-aggproof=1)", v.height, v.a_height);
    return false;
  case AggCoverage::Invalid:
  case AggCoverage::TransientUnavailable:
  case AggCoverage::ConfigUnavailable:
    LOG_WARN("aggproof: REJECT block@{} — aggregate for A@{} rc={} (-aggproof=1)", v.height, v.a_height, v.rc);
    return false;
  }
  return false;
}

// spec: rule:aggproof
void NodeContext::DriveProducer(const ::CBlockIndex* new_tip) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
  AssertLockHeld(::cs_main);
  if (!m_prove || !new_tip || !m_agg_store || !m_fold_client)
    return;
  StartProducerThread();
  {
    std::lock_guard<std::mutex> lk(m_producer_wake_mtx);
    m_producer_target_hash = new_tip->GetBlockHash();
    m_producer_target_set = true;
  }
  m_producer_wake_cv.notify_one();
}

void NodeContext::ArmCoverageRetry() {
  m_coverage_retry_armed.store(true, std::memory_order_relaxed);
  {
    std::lock_guard<std::mutex> lk(m_producer_wake_mtx);
    m_producer_target_set = true;
  }
  m_producer_wake_cv.notify_one();
}

bool NodeContext::RetryWithheldCoverageIfArmed() {
  if (!m_coverage_retry_armed.exchange(false))
    return false;
  if (!m_chainstate)
    return false;
  {
    LOCK(::cs_main);
    const ::CBlockIndex* const tip = m_chainstate->GetTip();
    const ::CBlockIndex* const best = m_chainstate->GetBestHeader();
    if (best && (!tip || best->nChainWork > tip->nChainWork)) {
      m_chainstate->ReconsiderCoverage();
      m_chainstate->ActivateBestChain(nullptr);
      const ::CBlockIndex* const new_tip = m_chainstate->GetTip();
      if (new_tip != tip)
        UpdateForReorg(tip, new_tip);
    }
  }
  return m_coverage_retry_armed.load();
}

void NodeContext::KickProducerToTip() {
  LOCK(::cs_main);
  if (const ::CBlockIndex* tip = m_chainstate ? m_chainstate->ActiveTip() : nullptr)
    DriveProducer(tip);
}

namespace {
struct CBlockIndexAncestry final : specie::node::HistoryAncestry {
  const ::CBlockIndex* tip;
  explicit CBlockIndexAncestry(const ::CBlockIndex* t) : tip(t) {}
  uint64_t Count() const override { return tip ? static_cast<uint64_t>(tip->nHeight) + 1 : 0; }
  bool IdAt(uint64_t h, uint8_t out[32]) const override {
    if (!tip || h > static_cast<uint64_t>(tip->nHeight))
      return false;
    const ::CBlockIndex* a = tip->GetAncestor(static_cast<int>(h));
    if (!a)
      return false;
    const uint256 id = a->GetBlockHash();
    std::memcpy(out, id.begin(), 32);
    return true;
  }
};
}

void NodeContext::NotifyHistory(const ::CBlockIndex* new_tip) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
  if (!m_history_worker)
    return;
  {
    std::lock_guard<std::mutex> lk(m_history_cap_mtx);
    m_history_target = new_tip;
  }
  m_history_worker->Notify();
}

specie::node::DriveResult NodeContext::DriveHistoryOnce(const std::atomic<bool>& cancel) {
  using specie::node::DriveResult;
  const ::CBlockIndex* target;
  {
    std::lock_guard<std::mutex> lk(m_history_cap_mtx);
    target = m_history_target;
  }
  if (!target || !m_history)
    return DriveResult::Applied;
  const uint64_t hc = static_cast<uint64_t>(target->nHeight) + 1;
  if (hc > specie_core::HIST_MAX_HEIGHT + 1)
    return DriveResult::CapacityExceeded;
  CBlockIndexAncestry anc(target);
  if (m_history->Drive(anc, &cancel))
    return DriveResult::Applied;
  return m_history->Degraded() ? DriveResult::RecoveryFault : DriveResult::Transient;
}

void NodeContext::DriveFrontier(const ::CBlockIndex* fork) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
  AssertLockHeld(::cs_main);
  NotifyHistory(m_chainstate ? m_chainstate->ActiveTip() : nullptr);
  if (!m_frontier)
    return;
  if (fork)
    m_frontier->OnReorg(static_cast<int64_t>(fork->nHeight));
  m_frontier->OnConnect();
}

void NodeContext::StartProducerThread() {
  if (m_producer_thread.joinable())
    return;
  m_producer_stop.store(false);
  m_producer_thread = std::thread([this] { ProducerThreadLoop(); });
}

void NodeContext::StopProducerThread() {
  {
    std::lock_guard<std::mutex> lk(m_producer_wake_mtx);
    m_producer_stop.store(true);
  }
  m_producer_wake_cv.notify_all();
  if (m_fold_client)
    m_fold_client->InterruptForShutdown();
  if (m_producer_thread.joinable())
    m_producer_thread.join();
}

void NodeContext::SignalProducerReorg(int64_t lca_height) {
  int64_t cur = m_producer_reorg_lca.load(std::memory_order_relaxed);
  while (lca_height < cur && !m_producer_reorg_lca.compare_exchange_weak(cur, lca_height, std::memory_order_relaxed)) {
  }
}

int64_t NodeContext::TakePendingProducerReorg() {
  return m_producer_reorg_lca.exchange(kNoProducerReorg, std::memory_order_relaxed);
}

int64_t NodeContext::ProducerTrailingHeightForTest() const {
  return m_producer_env ? m_producer_env->Trailing().Height() : -1;
}

void NodeContext::DriveProducerOnceForTest() {
  ProduceBundleUpTo();
}

int64_t NodeContext::ProducerCoverageForTest() {
  return m_producer_env ? m_producer_env->Cov() : -1;
}

specie::ledger::Word NodeContext::ProducerTrailingRootForTest() const {
  return m_producer_env ? m_producer_env->Trailing().Root() : specie::ledger::Word{};
}

void NodeContext::ProducerThreadLoop() {
  while (!m_producer_stop.load()) {
    uint256 target;
    {
      std::unique_lock<std::mutex> lk(m_producer_wake_mtx);
      m_producer_idle.store(true);
      if (m_producer_retry_scheduled) {
        m_producer_wake_cv.wait_until(lk, m_producer_retry_at, [this] {
          return m_producer_target_set || m_producer_stop.load();
        });
        if (m_producer_stop.load())
          return;
        m_producer_retry_scheduled = false;
      } else {
        m_producer_wake_cv.wait(lk, [this] { return m_producer_target_set || m_producer_stop.load(); });
        if (m_producer_stop.load())
          return;
      }
      target = m_producer_target_hash;
      m_producer_target_set = false;
      m_producer_idle.store(false);
    }
    (void)target;
    try {
      if (m_producer_env && m_fold_client)
        ProduceBundleUpTo();
    } catch (const std::exception& e) {
      LOG_WARN("aggproof(prove): producer pass threw ({}) — backing off, not terminating; retrying", e.what());
      std::unique_lock<std::mutex> lk(m_producer_wake_mtx);
      m_producer_wake_cv.wait_for(lk, m_coverage_retry_backoff, [this] { return m_producer_stop.load(); });
      if (!m_producer_stop.load()) {
        m_producer_target_set = true;
        m_coverage_retry_backoff = std::min(m_coverage_retry_backoff * 2, kCoverageRetryMax);
      }
      continue;
    }

    if (RetryWithheldCoverageIfArmed()) {
      std::unique_lock<std::mutex> lk(m_producer_wake_mtx);
      m_producer_wake_cv.wait_for(lk, m_coverage_retry_backoff, [this] { return m_producer_stop.load(); });
      if (!m_producer_stop.load()) {
        m_producer_target_set = true;
        m_coverage_retry_backoff = std::min(m_coverage_retry_backoff * 2, kCoverageRetryMax);
      }
    } else {
      m_coverage_retry_backoff = kCoverageRetryBase;
    }
  }
}

void NodeContext::ProduceBundleUpTo() {
  if (!m_producer_env || !m_fold_client)
    return;
  const int64_t reorg_lca = TakePendingProducerReorg();
  if (reorg_lca != kNoProducerReorg && !m_producer_env->Trailing().OnReorg(reorg_lca))
    LOG_WARN("aggproof(prove): trailing replica STALLED reverting to reorg LCA {} — reorg deeper than the "
             "durable journal retention window; production halts until it clears (restart re-derives)",
             reorg_lca);
  const int64_t old_cov = m_producer_env->Cov();
  specie::consensus::fold::DriveTrace trace;
  constexpr auto kProducerRetryBudget = std::chrono::seconds(kProducerRetryBudgetSecs);
  const specie::consensus::fold::DriveResult r =
      specie::consensus::fold::DriveToTarget(*m_producer_env, *m_fold_client, trace, 1000, kProducerRetryBudget);
  const int64_t new_cov = m_producer_env->Cov();
  m_producer_cursor_height.store(static_cast<int>(new_cov));

  if (new_cov > old_cov) {
    // Verify the highest newly folded aggregate off cs_main before adopting into m_agg_active,
    // keeping producer coverage and AggPullTarget current without trusting an unverified fold.
    uint256 top_folded_id;
    AggVerifyInputs top_in;
    std::vector<uint8_t> top_agg;
    bool have_top = false;
    {
      LOCK(::cs_main);
      if (ActiveBlockId(new_cov, top_folded_id) && m_agg_store && m_agg_store->Read(top_folded_id, top_agg)) {
        if (const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(top_folded_id)) {
          top_in = DeriveAggVerifyInputs(idx);
          have_top = true;
        }
      }
    }
    const bool top_verified = have_top && VerifyAggregateWithInputs(top_in, top_agg) == 0;

    LOCK(::cs_main);
    if (top_verified) {
      if (const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(top_folded_id)) {
        m_agg_verified_ancestors.insert(idx);
        NoteAggregateAdopted(idx);
      }
    }
    LOG_INFO("aggproof(prove): coverage advanced {}→{} (+{} block(s) folded) — relaying to peers",
             old_cov,
             new_cov,
             new_cov - old_cov);
    for (int64_t h = old_cov + 1; h <= new_cov; ++h) {
      uint256 id;
      if (!ActiveBlockId(h, id))
        continue;
      RelayAgg(id);
      if (const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(id); idx && idx->pprev && idx->pprev->nHeight >= 1)
        RelayAgg(idx->pprev->GetBlockHash());
    }
    const ::CBlockIndex* const tip = m_chainstate->GetTip();
    const ::CBlockIndex* const best = m_chainstate->GetBestHeader();
    if (best && (!tip || best->nChainWork > tip->nChainWork)) {
      m_chainstate->ReconsiderCoverage();
      m_chainstate->ActivateBestChain(nullptr);
      const ::CBlockIndex* const new_tip = m_chainstate->GetTip();
      if (new_tip != tip)
        UpdateForReorg(tip, new_tip);
    }
  }

  switch (r) {
  case specie::consensus::fold::DriveResult::ReachedTarget:
  case specie::consensus::fold::DriveResult::Yielded:
  case specie::consensus::fold::DriveResult::Cancelled:
    m_producer_failed_height.store(-1);
    break;
  case specie::consensus::fold::DriveResult::Halted: {
    const int failed_h = static_cast<int>(new_cov) + 1;
    m_producer_failed_height.store(failed_h);
    LOG_ERROR("aggproof(bundle): producer HALTED at block@{} — prover disagreed with the node's "
              "consensus verdict (permanent fault; coverage withheld above cov+AGG_LAG until resolved).",
              failed_h);
    break;
  }
  case specie::consensus::fold::DriveResult::Stalled: {
    const int failed_h = static_cast<int>(new_cov) + 1;
    m_producer_failed_height.store(failed_h);
    LOG_WARN("aggproof(bundle): producer STALLED at block@{} after bundle reconcile — coverage "
             "withheld above cov+AGG_LAG until it clears (relay / retry / operator).",
             failed_h);
    break;
  }
  case specie::consensus::fold::DriveResult::SystemError: {
    const int failed_h = static_cast<int>(new_cov) + 1;
    m_producer_failed_height.store(failed_h);
    LOG_WARN("aggproof(bundle): producer hit local/daemon SystemError at block@{} — coverage "
             "withheld above cov+AGG_LAG until the prover recovers.",
             failed_h);
    break;
  }
  }

  if (new_cov > old_cov || r == specie::consensus::fold::DriveResult::ReachedTarget ||
      r == specie::consensus::fold::DriveResult::Yielded || r == specie::consensus::fold::DriveResult::Halted) {
    std::lock_guard<std::mutex> lk(m_producer_wake_mtx);
    m_producer_error_backoff = m_producer_error_retry_base;
    m_producer_retry_scheduled = false;
  }

  if ((r == specie::consensus::fold::DriveResult::SystemError || r == specie::consensus::fold::DriveResult::Stalled) &&
      new_cov < m_producer_env->Target()) {
    std::lock_guard<std::mutex> lk(m_producer_wake_mtx);
    if (!m_producer_stop.load()) {
      m_producer_retry_at = std::chrono::steady_clock::now() + m_producer_error_backoff;
      m_producer_retry_scheduled = true;
      m_producer_error_backoff = std::min(m_producer_error_backoff * 2, kProducerErrorRetryMax);
    }
  }

  if (r == specie::consensus::fold::DriveResult::Yielded && new_cov < m_producer_env->Target()) {
    std::unique_lock<std::mutex> lk(m_producer_wake_mtx);
    m_producer_wake_cv.wait_for(lk, std::chrono::seconds(3), [this] { return m_producer_stop.load(); });
    if (!m_producer_stop.load())
      m_producer_target_set = true;
  }
}

void NodeContext::WaitForProducerIdle(int timeout_ms) {
  if (!m_prove || !m_fold_client)
    return;
  const int steps = timeout_ms / 20;
  for (int i = 0; i < steps; ++i) {
    {
      std::lock_guard<std::mutex> lk(m_producer_wake_mtx);
      if (m_producer_idle.load() && !m_producer_target_set)
        return;
    }
    if (m_producer_stop.load())
      return;
    std::this_thread::sleep_for(std::chrono::milliseconds(20));
  }
}

void NodeContext::NoteProveSample(int64_t h, int64_t fold_ms) {
  std::lock_guard<std::mutex> psl(m_prove_stats_mu);
  m_prove_stats.own_height = std::max(m_prove_stats.own_height, h);
  m_prove_stats.folds += 1;
  m_prove_stats.sum_ms += fold_ms;
  m_prove_stats.last_ms = fold_ms;
}

bool NodeContext::NoteProducerCoveredIfActive(int64_t h, const uint256& expect) {
  if (h <= 0)
    return false;
  LOCK(::cs_main);
  if (!m_chainstate)
    return false;
  const ::CBlockIndex* idx = m_chainstate->ActiveChain()[static_cast<int>(h)];
  if (!idx || idx->GetBlockHash() != expect)
    return false;
  const int prev = m_producer_cursor_height.load();
  m_producer_cursor_height.store(static_cast<int>(h));
  if (static_cast<int>(h) > prev)
    LOG_INFO("aggproof(prove): folded block@{} (own production; cursor {}→{}) — producer live",
             h,
             prev,
             static_cast<int>(h));
  return true;
}

bool NodeContext::WaitForProducerHeight(int target_h, int timeout_ms) {
  if (target_h <= 0 || !m_prove || !m_fold_client)
    return true;
  const int steps = timeout_ms / 20;
  for (int i = 0; i < steps; ++i) {
    if (m_producer_cursor_height.load() >= target_h)
      return true;
    const int fail = m_producer_failed_height.load();
    if (fail >= 0 && fail <= target_h)
      return false;
    if (m_producer_stop.load())
      return false;
    std::this_thread::sleep_for(std::chrono::milliseconds(20));
  }
  return m_producer_cursor_height.load() >= target_h;
}

void NodeContext::UpdateForReorg(const ::CBlockIndex* old_tip, const ::CBlockIndex* new_tip)
    EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
  AssertLockHeld(::cs_main);
  if (!new_tip)
    return;
  const ::CBlockIndex* fork = old_tip ? ::LastCommonAncestor(old_tip, new_tip) : nullptr;

  std::vector<specie::tx::SpecieTransaction> readd;
  std::vector<specie::tx::ReleaseBatch> readd_releases;
  bool disconnected_any = false;
  // REORG-EFFECT-CELL: reorg-failed-payloads
  m_reorg_failed_payloads.clear();
  std::vector<const ::CBlockIndex*> disconnected;
  for (const ::CBlockIndex* p = old_tip; p && p != fork; p = p->pprev)
    disconnected.push_back(p);
  // Process disconnected blocks oldest-first so re-admission visits earlier transactions first.
  std::reverse(disconnected.begin(), disconnected.end());
  for (const ::CBlockIndex* p : disconnected) {
    disconnected_any = true;
    const std::string hh = p->GetBlockHash().ToString();
    specie::tx::BlockBody db;
    int h{};
    if (GetBlockBody(hh, db, h)) {
      PersistTxLocations(hh, db, static_cast<uint64_t>(h), true);
      if (p->nStatus & BLOCK_FAILED_VALID) {
        const auto pr = specie::ledger::ComputePayloadRoot(db);
        uint256 proot;
        std::memcpy(proot.begin(), pr.data(), 32);
        m_reorg_failed_payloads.insert({p->pprev ? p->pprev->GetBlockHash() : uint256{}, proot});
      }
      for (auto& t : db.txs)
        readd.push_back(std::move(t));
      if (!db.releases.empty() && !db.witnesses.empty()) {
        size_t rcur = 0;
        for (const auto& w : db.witnesses) {
          if (w.b_cnt == 0 || rcur + w.b_cnt > db.releases.size())
            break;
          readd_releases.push_back(
              specie::tx::FromPlacedSlice(std::span<const specie::tx::BlockRelease>(db.releases.data() + rcur, w.b_cnt),
                                          w));
          rcur += w.b_cnt;
        }
      }
    }
    UnindexBlock(hh);  // REORG-EFFECT-CELL: tx-index
  }

  if (disconnected_any && (!m_agg_active || !OnSameBranch(m_agg_active, new_tip))) {
    if (m_agg_acquiring && OnSameBranch(m_agg_acquiring, new_tip)) {
      m_agg_active = m_agg_acquiring;
      m_agg_acquiring = nullptr;
    } else {
      m_agg_active = nullptr;
      for (const ::CBlockIndex* p = new_tip; p; p = p->pprev) {
        if (m_agg_verified_ancestors.count(p)) {
          m_agg_active = p;
          break;
        }
      }
    }
    RefreshAggEpisode();
  }

  // Connect in height order so a repeated txid is indexed under its first block on this branch.
  std::vector<const ::CBlockIndex*> connected;
  for (const ::CBlockIndex* p = new_tip; p && p != fork; p = p->pprev)
    connected.push_back(p);
  for (auto it = connected.rbegin(); it != connected.rend(); ++it) {
    const ::CBlockIndex* p = *it;
    const std::string hh = p->GetBlockHash().ToString();
    specie::tx::BlockBody cb;
    int h{};
    if (GetBlockBody(hh, cb, h)) {
      if (m_mempool)
        m_mempool->RemoveForBlock(cb.txs);
      IndexConfirmedBlock(hh, p->nHeight, cb);
    }
    ObserveAggregate(p);  // spec: rule:aggproof  // REORG-EFFECT-CELL: agg-cursor
  }
  if (disconnected_any && fork)
    SignalProducerReorg(static_cast<int64_t>(fork->nHeight));
  DriveProducer(new_tip);  // spec: rule:aggproof
  DriveFrontier(fork);     // REORG-EFFECT-CELL: frontier

  if (m_mempool && disconnected_any)
    m_mempool->EvictNonLive();
  if (m_mempool)
    m_mempool->RevalidateForForkChange();

  // REORG-EFFECT-CELL: mempool
  if (m_mempool)
    for (auto& t : readd) {
      if (m_mempool->Accept(t) == specie::mempool::AcceptResult::ACCEPTED) {
        specie::tx::Word txid;
        if (specie::tx::Txid(t,
                             specie::chainstate::SigningNetworkId(m_params.GetChainType()),
                             (m_chainstate ? static_cast<uint64_t>(m_chainstate->GetChainHeight()) + 1 : 0),
                             txid))
          RelayTx(txid);
      }
    }

  if (m_bridge) {
    m_release_mempool.RevalidateAgainstTip(static_cast<uint64_t>(new_tip->nHeight), *m_bridge);
  }
  if (m_release_admission) {
    m_release_admission->OnTipChanged();
    for (const auto& rb : readd_releases) {
      m_release_admission->SubmitFromReorg(rb);
    }
  }
}

std::string NodeContext::BestBlockHashHex() const {
  if (!m_chainstate)
    return {};
  LOCK(::cs_main);
  const ::CBlockIndex* tip = m_chainstate->GetTip();
  return tip ? tip->GetBlockHash().ToString() : std::string{};
}

std::optional<std::string> NodeContext::BlockHashAtHeightHex(int height) const {
  if (!m_chainstate)
    return std::nullopt;
  LOCK(::cs_main);
  const ::CBlockIndex* bi = m_chainstate->GetBlockAtHeight(height);
  if (!bi)
    return std::nullopt;
  return bi->GetBlockHash().ToString();
}

bool NodeContext::ServeMembershipProof(const uint8_t* commitment48,
                                       FrontierFollower::ProofOutcome& outcome_out,
                                       specie::ledger::MembershipProof& proof_out,
                                       int64_t& height_out,
                                       std::string& blockhash_hex_out) const {
  LOCK(::cs_main);
  if (!m_frontier)
    return false;
  outcome_out = m_frontier->ServeMembership(commitment48, proof_out, height_out);
  blockhash_hex_out.clear();
  if (m_chainstate && height_out >= 0) {
    if (const ::CBlockIndex* bi = m_chainstate->GetBlockAtHeight(static_cast<int>(height_out)))
      blockhash_hex_out = bi->GetBlockHash().ToString();
  }
  return true;
}

std::optional<std::pair<std::string, uint64_t>> NodeContext::LatestAggregateTip() {
  if (!m_chainstate || !m_agg_store)
    return std::nullopt;
  struct Cand {
    uint256 hash;
    uint64_t height;
    AggVerifyInputs inputs;
  };
  std::vector<Cand> cands;
  {
    LOCK(::cs_main);
    const ::CBlockIndex* idx = m_chainstate->ActiveTip();
    for (int steps = 0; idx && steps < kServeWalkLimit; idx = idx->pprev, ++steps) {
      if (!m_agg_store->Has(idx->GetBlockHash()))
        continue;
      cands.push_back(Cand{idx->GetBlockHash(), static_cast<uint64_t>(idx->nHeight), DeriveAggVerifyInputs(idx)});
    }
  }
  std::vector<uint8_t> agg;
  for (const Cand& c : cands) {
    if (!m_agg_store->Read(c.hash, agg))
      continue;
    if (VerifyAggregateWithInputs(c.inputs, agg) == 0)
      return std::make_pair(c.hash.ToString(), c.height + 1);
  }
  return std::nullopt;
}

std::optional<uint64_t> NodeContext::HeightOfBlockHex(const std::string& hash_hex) const {
  if (!m_chainstate)
    return std::nullopt;
  const auto parsed = uint256::FromHex(hash_hex);
  if (!parsed)
    return std::nullopt;
  LOCK(::cs_main);
  const ::CBlockIndex* bi = m_chainstate->LookupBlockIndex(*parsed);
  if (!bi)
    return std::nullopt;
  return static_cast<uint64_t>(bi->nHeight);
}

int32_t NodeContext::VerifyHistoryReceiptForTip(specie::consensus::fold::HistoryReceiptVerifier& v,
                                                const std::string& tip_hex,
                                                uint64_t claim_height,
                                                std::span<const uint8_t> claim_header,
                                                const std::vector<specie_core::W12>& path,
                                                uint8_t out_id32[32]) {
  namespace F = specie::consensus::fold;
  if (!m_agg_store || !m_chainstate)
    return F::HISTORY_RECEIPT_UNAVAILABLE;
  const auto tipu = uint256::FromHex(tip_hex);
  if (!tipu)
    return F::HISTORY_RECEIPT_UNAVAILABLE;

  AggVerifyInputs in;
  {
    LOCK(::cs_main);
    const ::CBlockIndex* tip = m_chainstate->LookupBlockIndex(*tipu);
    if (!tip || claim_height > static_cast<uint64_t>(tip->nHeight))
      return F::HISTORY_RECEIPT_UNAVAILABLE;
    in = DeriveAggVerifyInputs(tip);
  }
  std::vector<uint8_t> agg;
  if (!m_agg_store->Read(*tipu, agg) || agg.empty())
    return F::HISTORY_RECEIPT_UNAVAILABLE;
  const std::span<const uint8_t> vk = F::FoldVkFor(in.rules_version, RingDepth());
  if (vk.empty())
    return F::HISTORY_VK_UNAVAILABLE;

  const int32_t rc = F::CheckHistoryReceipt(v,
                                            vk,
                                            std::span<const uint8_t>(in.header.data(), in.header.size()),
                                            in.height,
                                            std::span<const uint8_t>(in.cum_work.data(), in.cum_work.size()),
                                            std::span<const uint8_t>(in.groot.data(), in.groot.size()),
                                            std::span<const uint8_t>(in.gid.data(), in.gid.size()),
                                            std::span<const uint8_t>(agg.data(), agg.size()),
                                            claim_height,
                                            claim_header,
                                            path,
                                            out_id32);
  if (rc == F::HISTORY_ABI_VK_DECODE)
    return F::HISTORY_VK_UNAVAILABLE;
  return rc;
}

int32_t NodeContext::VerifyServedHistoryReceipt(specie::consensus::fold::HistoryReceiptVerifier& v,
                                                uint64_t claim_height,
                                                const std::optional<std::string>& explicit_tip_hex,
                                                uint8_t out_id32[32]) {
  namespace F = specie::consensus::fold;
  if (!m_history || !m_agg_store || !m_chainstate)
    return F::HISTORY_RECEIPT_UNAVAILABLE;

  std::string tip_hex;
  uint64_t count = 0;
  if (explicit_tip_hex) {
    tip_hex = *explicit_tip_hex;
    const auto th = HeightOfBlockHex(tip_hex);
    if (!th)
      return F::HISTORY_RECEIPT_UNAVAILABLE;
    count = *th + 1;
  } else {
    const auto sel = LatestAggregateTip();
    if (!sel)
      return F::HISTORY_RECEIPT_UNAVAILABLE;
    tip_hex = sel->first;
    count = sel->second;
  }
  const auto tipu = uint256::FromHex(tip_hex);
  if (!tipu)
    return F::HISTORY_RECEIPT_UNAVAILABLE;
  std::array<uint8_t, 32> tip_internal{};
  std::memcpy(tip_internal.data(), tipu->begin(), 32);

  const auto proof = m_history->ServeProofAtTip(claim_height, count, tip_internal);
  if (!proof)
    return F::HISTORY_RECEIPT_UNAVAILABLE;

  if (m_history_serve_mid_hook)
    m_history_serve_mid_hook();

  std::vector<uint8_t> claim_header;
  {
    LOCK(::cs_main);
    const ::CBlockIndex* tip = m_chainstate->LookupBlockIndex(*tipu);
    if (!tip || claim_height > static_cast<uint64_t>(tip->nHeight))
      return F::HISTORY_RECEIPT_UNAVAILABLE;
    const ::CBlockIndex* claim = tip->GetAncestor(static_cast<int>(claim_height));
    if (!claim)
      return F::HISTORY_RECEIPT_UNAVAILABLE;
    const auto hdr = claim->GetBlockHeader().Serialize();
    claim_header.assign(hdr.begin(), hdr.end());
  }
  return VerifyHistoryReceiptForTip(v, tip_hex, claim_height, claim_header, proof->path, out_id32);
}

std::optional<std::string> NodeContext::AncestorHashHex(const std::string& tip_hash_hex, uint64_t height) const {
  if (!m_chainstate)
    return std::nullopt;
  const auto parsed = uint256::FromHex(tip_hash_hex);
  if (!parsed)
    return std::nullopt;
  LOCK(::cs_main);
  const ::CBlockIndex* tip = m_chainstate->LookupBlockIndex(*parsed);
  if (!tip || height > static_cast<uint64_t>(tip->nHeight))
    return std::nullopt;
  const ::CBlockIndex* a = tip->GetAncestor(static_cast<int>(height));
  if (!a)
    return std::nullopt;
  return a->GetBlockHash().ToString();
}

std::optional<std::string> NodeContext::HeadersBytesRange(int start_height, int count) const {
  if (!m_chainstate || start_height < 0 || count <= 0)
    return std::nullopt;
  static constexpr int kMaxHeaders = 2000;
  if (count > kMaxHeaders)
    count = kMaxHeaders;
  LOCK(::cs_main);
  if (!m_chainstate->GetBlockAtHeight(start_height))
    return std::nullopt;
  std::string out;
  out.reserve(static_cast<size_t>(count) * specie::consensus::HEADER_BYTES * 2);
  for (int h = start_height; h < start_height + count; ++h) {
    const ::CBlockIndex* bi = m_chainstate->GetBlockAtHeight(h);
    if (!bi)
      break;
    out += HexStr(bi->GetBlockHeader().Serialize());
  }
  return out;
}

bool NodeContext::IsRegtest() const {
  return m_params.GetChainType() == specie::chainstate::ChainType::REGTEST;
}

bool NodeContext::IsTestnet() const {
  return m_params.GetChainType() == specie::chainstate::ChainType::TESTNET;
}

void NodeContext::SetMockTime(int64_t t) {
  ::SetMockTime(std::chrono::seconds{t});
}

void NodeContext::SetMinReleaseBatchFee(uint64_t min_fee) {
  m_min_release_batch_fee.store(min_fee);
  if (m_release_admission)
    m_release_admission->SetMinReleaseBatchFee(min_fee);
}

bool NodeContext::ReleaseRelayEnabled() const {
  return m_release_verifier != nullptr;
}

bool NodeContext::ShouldSkipReleaseBatch(const uint256& batch_id) const {
  specie::tx::BatchId id{};
  std::memcpy(id.data(), batch_id.begin(), 32);
  if (m_release_admission && m_release_admission->IsKnownRejectedOrPending(id))
    return true;
  LOCK(::cs_main);
  return m_release_mempool.Contains(id);
}

bool NodeContext::ReadReleaseBatch(const uint256& batch_id, std::vector<uint8_t>& out) const {
  specie::tx::BatchId id{};
  std::memcpy(id.data(), batch_id.begin(), 32);
  LOCK(::cs_main);
  return m_release_mempool.GetRawBytes(id, out);
}

bool NodeContext::SubmitRelayedReleaseBatch(int64_t peer_id, std::span<const uint8_t> raw_bytes) {
  if (!m_release_admission)
    return false;
  return m_release_admission->SubmitFromP2p(raw_bytes, peer_id);
}

NodeContext::BridgeEligibility NodeContext::GetBridgeEligibility(const specie::tx::Word& chain_id,
                                                                 const std::vector<specie::tx::Word>& nfs) const {
  LOCK(::cs_main);
  BridgeEligibility e;
  e.chain = m_params.GetChainTypeString();
  if (!m_chainstate || !m_bridge)
    return e;
  const ::CBlockIndex* tip = m_chainstate->GetTip();
  if (!tip)
    return e;

  e.tip_hash = tip->GetBlockHash().ToString();
  e.tip_height = static_cast<int64_t>(tip->nHeight);
  e.finality_floor = m_chainstate->FinalityFloor();
  e.next_height = static_cast<uint64_t>(tip->nHeight) + 1;
  e.release_height_eligible = (e.next_height > specie::consensus::AGG_LAG);
  e.release_fee_bps = specie_release_fee_bps(e.next_height);

  const bool reg_exists = m_bridge->IsRegistered(chain_id);
  const auto rw = m_bridge->RegWordsFor(chain_id);
  const auto anc = m_bridge->AnchorFor(chain_id);
  if (reg_exists && rw && anc) {
    e.registered = true;
    e.vk_commit = Hex48Of(rw->vk_commit);
    e.burn_contract = Hex48Of(rw->burn_contract);
    e.anchor = Hex48Of(*anc);
    e.balance = m_bridge->Balance(chain_id);
  } else {
    e.registered = false;
    e.balance = 0;
  }

  e.nullifiers_spent.reserve(nfs.size());
  for (const auto& nf : nfs) {
    e.nullifiers_spent.push_back(m_bridge->IsNullifierSpent(chain_id, nf));
  }
  return e;
}

NodeContext::BridgeRegistrationDetails NodeContext::GetBridgeRegistrationDetails(
    const specie::tx::Word& chain_id) const {
  LOCK(::cs_main);
  BridgeRegistrationDetails d;
  if (!m_chainstate || !m_bridge)
    return d;
  const ::CBlockIndex* tip = m_chainstate->GetTip();
  if (tip) {
    d.tip_hash = tip->GetBlockHash().ToString();
    d.tip_height = static_cast<int64_t>(tip->nHeight);
  }
  const auto rw = m_bridge->RegWordsFor(chain_id);
  const auto anc = m_bridge->AnchorFor(chain_id);
  if (m_bridge->IsRegistered(chain_id) && rw && anc) {
    d.registered = true;
    d.vk_commit = Hex48Of(rw->vk_commit);
    d.burn_contract = Hex48Of(rw->burn_contract);
    d.anchor = Hex48Of(*anc);
    d.balance = m_bridge->Balance(chain_id);
  }
  return d;
}

specie::mempool::ReleaseAdmissionResult NodeContext::SubmitReleaseBatchRpc(std::span<const uint8_t> raw_bytes) {
  if (!m_release_admission) {
    specie::mempool::ReleaseAdmissionResult r;
    r.local_fault = true;
    r.abi_rc = -1;
    r.stage = "phase_a";
    r.verdict = "NodeNotReady";
    return r;
  }
  return m_release_admission->SubmitFromRpc(raw_bytes);
}

specie::mempool::ReleaseAdmissionResult NodeContext::VerifyReleaseBatchRpc(std::span<const uint8_t> raw_bytes) {
  if (!m_release_admission) {
    specie::mempool::ReleaseAdmissionResult r;
    r.local_fault = true;
    r.abi_rc = -1;
    r.stage = "phase_a";
    r.verdict = "NodeNotReady";
    return r;
  }
  return m_release_admission->DryRunVerify(raw_bytes);
}

NodeContext::ReleaseMempoolSnapshot NodeContext::GetReleaseMempoolSnapshot() const {
  LOCK(::cs_main);
  ReleaseMempoolSnapshot s;
  if (m_chainstate) {
    const ::CBlockIndex* tip = m_chainstate->GetTip();
    if (tip)
      s.tip_hash = tip->GetBlockHash().ToString();
  }
  s.size = m_release_mempool.Size();
  s.max_size = specie::mempool::MAX_RELEASE_MEMPOOL_BATCHES;
  s.bytes = m_release_mempool.TotalBytes();
  s.batches = m_release_mempool.CollectOrdered();
  return s;
}

bool NodeContext::ProjectPlacedStateRoot(const specie::ledger::PlacedBlock& pblk,
                                         specie::ledger::Word& out_applied,
                                         const char* context) {
  AssertLockHeld(::cs_main);
  const specie::ledger::Word expected_back = m_state->Root();
  specie::ledger::Word applied{};
  std::vector<uint8_t> prec;
  const auto apply_status = m_state->ApplyPlaced(pblk, applied, prec);
  if (apply_status != specie::ledger::CoinStateStatus::OK) {
    if (apply_status == specie::ledger::CoinStateStatus::IO_ERROR ||
        apply_status == specie::ledger::CoinStateStatus::CORRUPT) {
      if (!m_state->Reopen()) {
        EmitFatalError(std::string(context) +
                       ": coin-state projection apply faulted and Reopen() failed — engine unrecoverable");
      }
    }
    return false;
  }

  struct ProjectionRevertGuard {
    NodeContext* self;
    specie::ledger::ICoinState* state;
    const std::vector<uint8_t>* prec;
    const specie::ledger::Word expected_back;
    const char* context;
    bool reverted{false};
    bool ok{false};

    void RevertNow() noexcept {
      if (reverted)
        return;
      reverted = true;
      bool revert_ok = false;
      try {
        specie::ledger::Word back{};
        revert_ok = (state->RevertPlaced(*prec, back) == specie::ledger::CoinStateStatus::OK && back == expected_back);
      } catch (...) {
        revert_ok = false;
      }
      if (revert_ok) {
        ok = true;
        return;
      }
      bool reopened = false;
      try {
        reopened = state->Reopen();
      } catch (...) {
        reopened = false;
      }
      if (!reopened) {
        try {
          self->EmitFatalError(
              std::string(context) +
              ": coin-state projection rollback failed and checkpoint-restore (Reopen) failed — engine unrecoverable");
        } catch (...) {
        }
      }
      ok = false;
    }

    ~ProjectionRevertGuard() { RevertNow(); }
  } guard{this, m_state.get(), &prec, expected_back, context};

#ifdef SPECIE_TEST_SEAMS
  if (m_test_throw_after_projection_apply) {
    m_test_throw_after_projection_apply = false;
    throw std::bad_alloc();
  }
#endif
  out_applied = applied;
  guard.RevertNow();
  return guard.ok;
}

void NodeContext::PackReleaseMempoolBatches(specie::tx::BlockBody& bb,
                                            uint64_t base_fee,
                                            uint64_t height,
                                            uint64_t min_cb_outputs) const {
  AssertLockHeld(::cs_main);
  if (height <= specie::consensus::AGG_LAG)
    return;
  if (!m_bridge || m_release_mempool.Size() == 0)
    return;

  const auto candidates = m_release_mempool.CollectOrdered();
  if (candidates.empty())
    return;

  auto working = m_bridge->ProjectionScratch();
  if (!bb.txs.empty()) {
    specie::tx::BlockBody tx_only;
    tx_only.txs = bb.txs;
    if (working.ApplyBlock(tx_only, specie::chainstate::BridgeState::BurnedFeeAt(base_fee, height), height) !=
        specie::chainstate::BridgeState::ApplyError::Ok) {
      return;
    }
  }

  const auto shape = specie::consensus::TallyTxShape(bb.txs);

  size_t base_body_bytes = 1u + 4u + 4u * static_cast<size_t>(specie_core::MAXCB) + 4u + 8u;
  for (const auto& t : bb.txs) {
    base_body_bytes += 4u + specie::tx::Serialize(t).size();
  }
  size_t extra_rel_bytes = 0;
  uint64_t n_rel = static_cast<uint64_t>(bb.releases.size());
  size_t n_batches = bb.witnesses.size();

  for (const auto& entry : candidates) {
    if (n_batches >= static_cast<size_t>(specie::consensus::MAX_RELEASE_BATCHES))
      break;
    const uint64_t b_cnt = static_cast<uint64_t>(entry.batch.records.size());
    if (b_cnt == 0)
      continue;

    if (shape.locks + shape.registers + n_rel + b_cnt > static_cast<uint64_t>(specie::consensus::MAX_BRIDGE_PROOFS))
      continue;

    if (!working.IsRegistered(entry.chain_id))
      continue;
    const auto rw = working.RegWordsFor(entry.chain_id);
    const auto anc = working.AnchorFor(entry.chain_id);
    if (!rw || !anc || !(*rw == entry.reg_words) || *anc != entry.anchor)
      continue;

    bool items_ok = true;
    unsigned __int128 sum_gross = 0;
    uint64_t batch_fee_sum = 0;
    for (const auto& rec : entry.batch.records) {
      specie::tx::BlockRelease tmp{rec.chain_id, rec.gross, rec.dest, rec.nf, 0u};
      specie::consensus::ReleaseEffect eff{};
      if (specie::consensus::CheckRelease(tmp, height, eff) != specie::consensus::ReleaseGateError::Ok) {
        items_ok = false;
        break;
      }
      if (working.IsNullifierSpent(rec.chain_id, rec.nf)) {
        items_ok = false;
        break;
      }
      sum_gross += rec.gross;
      batch_fee_sum += eff.fee;
    }
    if (!items_ok)
      continue;

    if (sum_gross > static_cast<unsigned __int128>(working.Balance(entry.chain_id)))
      continue;

    const uint64_t trial_cb_val = CoinbaseReward(bb.txs, bb.releases, height) + batch_fee_sum;
    const uint64_t trial_cb_outs = std::max(CoinbaseOutputCount(trial_cb_val), min_cb_outputs);
    if (specie::consensus::BlockCapacityClass(shape, trial_cb_outs, specie_core::MAXCB, n_rel + b_cnt) == 0) {
      continue;
    }

    const size_t batch_wire_bytes = static_cast<size_t>(b_cnt) * 156u + 4u + entry.batch.witness.proof.size() + 4u +
                                    entry.batch.witness.vk.size() + specie::tx::pw::COUNT * sizeof(specie::tx::Word) +
                                    4u;
    const size_t cb_wire_overhead = static_cast<size_t>(trial_cb_outs) * 56u;
    if (base_body_bytes + extra_rel_bytes + batch_wire_bytes + cb_wire_overhead >
        static_cast<size_t>(specie_core::MAX_PAYLOAD)) {
      continue;
    }

    std::vector<uint32_t> zero_slots(static_cast<size_t>(b_cnt), 0u);
    auto placed = specie::tx::ToPlacedReleases(entry.batch, zero_slots);
    specie::tx::ReleaseWitness wit = entry.batch.witness;
    wit.b_cnt = static_cast<uint32_t>(b_cnt);

    specie::tx::BlockBody one_batch;
    one_batch.releases = placed;
    one_batch.witnesses.push_back(wit);
    if (working.ApplyBlock(one_batch, specie::chainstate::BridgeState::BurnedFeeAt(0, height), height) !=
        specie::chainstate::BridgeState::ApplyError::Ok) {
      continue;
    }

    for (auto& r : placed)
      bb.releases.push_back(std::move(r));
    bb.witnesses.push_back(std::move(wit));
    extra_rel_bytes += batch_wire_bytes;
    n_rel += b_cnt;
    ++n_batches;
  }
}

}
