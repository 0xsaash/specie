// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implementation of CoinStateCommitSink.
//
// On tip connect, disconnect and invalidate it drives BlockCommit over the coin state and storage,
// and owns the bridge state's block-boundary bookkeeping: the snapshot taken before a connect and
// the rewind on disconnect. The bridge apply itself belongs to BlockCommit, because it must run
// inside the same gate sequence; this sink owns only the half that must survive a restart.
// ::CBlockIndex::GetBlockHash() returns by value, so copy it to a local before spanning it.
// The index entry is encoded with EncodeDiskIndex under LOCK(::cs_main).

#include <chainstate/coin_state_commit_sink_graft.hpp>
#include <chainstate/block_transition.hpp>
#include <chainstate/block_commit.hpp>
#include <tx/transaction.hpp>

#include <chain.h>
#include <chainstate/disk_index_codec.hpp>
#include <util/logging.hpp>

#include <array>
#include <cstdio>
#include <cstring>
#include <span>
#include <string>
#include <vector>

namespace specie::chainstate {

using Result = IStateCommitSink::Result;

namespace {
specie::tx::Word BlockHashWord(const uint256& h) {
  specie::tx::Word w{};
  std::memcpy(w.data(), h.data(), 32);
  return w;
}
}

void CoinStateCommitSink::EmitFatalError(const std::string& what) {
  std::fprintf(stderr, "FATAL: %s\n", what.c_str());
  if (m_fatal)
    m_fatal(what);
}

void CoinStateCommitSink::GetPayload(const ::CBlockIndex& index,
                                     std::vector<uint8_t>& body,
                                     std::vector<uint8_t>& effects) {
  m_payload_reconstruct_failed = false;
  m_pending_verify_failed = false;
  m_payload_outcome = PayloadOutcome::Unavailable;
  bool pending_verify_failed = false;
  PayloadOutcome pending_outcome = PayloadOutcome::Unavailable;
  PayloadOutcome reconstruct_outcome = PayloadOutcome::Unavailable;
  const uint256 bh = index.GetBlockHash();
  std::array<uint8_t, 32> h{};
  std::memcpy(h.data(), bh.data(), 32);
  auto it = m_pending.find(h);
  if (it != m_pending.end()) {
    const std::size_t entry_bytes = it->second.body.size() + it->second.effects.size();
    std::vector<uint8_t> pbody = std::move(it->second.body);
    std::vector<uint8_t> peffects = std::move(it->second.effects);
    it->second.bytes = entry_bytes;
    ErasePendingEntry(it);
    if (m_verify_pending) {
      std::vector<uint8_t> derived;
      pending_outcome = m_verify_pending(index, pbody, derived);
      if (pending_outcome == PayloadOutcome::Ok) {
        body = std::move(pbody);
        effects = std::move(derived);
        m_payload_outcome = PayloadOutcome::Ok;
        return;
      }
      pending_verify_failed = true;
    } else {
      // Fail closed: never trust caller-supplied pending effects without a verifier.
      pending_verify_failed = true;
      pending_outcome = PayloadOutcome::Unavailable;
    }
  }
  if (m_reconstruct) {
    reconstruct_outcome = m_reconstruct(index, body, effects);
    if (reconstruct_outcome == PayloadOutcome::Ok) {
      m_payload_outcome = CombinePayloadOutcome(pending_outcome, PayloadOutcome::Ok);
      return;
    }
  }
  if (m_reconstruct)
    m_payload_reconstruct_failed = true;
  m_pending_verify_failed = pending_verify_failed;
  m_payload_outcome = CombinePayloadOutcome(pending_outcome, reconstruct_outcome);
  effects.assign(4, 0x00);
  body.clear();
}

void CoinStateCommitSink::ErasePendingEntry(std::map<std::array<uint8_t, 32>, PendingEntry>::iterator it) {
  const std::size_t bytes = it->second.Bytes();
  m_pending_bytes = (m_pending_bytes >= bytes) ? (m_pending_bytes - bytes) : 0;
  m_pending_order.erase(it->second.order_it);
  m_pending.erase(it);
}

void CoinStateCommitSink::PruneExpiredPendingPayloads() {
  if (m_pending.empty() || m_pending_ttl.count() <= 0)
    return;
  const auto now = PendingNow();
  while (!m_pending_order.empty()) {
    auto it = m_pending.find(m_pending_order.front());
    if (it == m_pending.end()) {
      m_pending_order.pop_front();
      continue;
    }
    if (IsPendingExpired(it->second, now)) {
      ErasePendingEntry(it);
    } else {
      break;
    }
  }
}

void CoinStateCommitSink::SetPendingPayload(const std::array<uint8_t, 32>& block_hash,
                                            std::vector<uint8_t> body,
                                            std::vector<uint8_t> effects) {
  PruneExpiredPendingPayloads();
  if (auto existing = m_pending.find(block_hash); existing != m_pending.end()) {
    ErasePendingEntry(existing);
  }
  const std::size_t entry_bytes = body.size() + effects.size();
  if (entry_bytes > m_max_pending_bytes) {
    // Larger than the whole pending budget: skip staging (durable body reconstructor serves connect).
    return;
  }
  while (!m_pending_order.empty() &&
         (m_pending.size() >= kMaxPendingPayloads || m_pending_bytes + entry_bytes > m_max_pending_bytes)) {
    auto oldest = m_pending.find(m_pending_order.front());
    if (oldest == m_pending.end()) {
      m_pending_order.pop_front();
      continue;
    }
    ErasePendingEntry(oldest);
  }
  m_pending_order.push_back(block_hash);
  auto order_it = std::prev(m_pending_order.end());
  PendingEntry entry;
  entry.body = std::move(body);
  entry.effects = std::move(effects);
  entry.bytes = entry_bytes;
  entry.staged_at = PendingNow();
  entry.order_it = order_it;
  m_pending_bytes += entry_bytes;
  m_pending.emplace(block_hash, std::move(entry));
}

bool CoinStateCommitSink::PersistBridge(uint64_t height, std::span<const uint8_t> hash) const {
  return !m_bridge || m_bridge->Persist(height, hash);
}

void CoinStateCommitSink::PersistBridgeBestEffort(uint64_t height,
                                                  std::span<const uint8_t> hash,
                                                  const char* op) const noexcept {
  if (!m_bridge)
    return;
  try {
    if (!PersistBridge(height, hash)) {
      LOG_WARN("bridge: Persist(height {}) FAILED after a committed {} — bridge.dat is now "
               "stale-behind; recoverable at startup (rebuild from chain), but the disk write is failing",
               height,
               op);
    }
  } catch (const std::exception& e) {
    LOG_WARN("bridge: Persist(height {}) threw ({}) after a committed {} — bridge.dat is now "
             "stale-behind; recoverable at startup (rebuild from chain)",
             height,
             e.what(),
             op);
  } catch (...) {
    LOG_WARN("bridge: Persist(height {}) threw an unknown exception after a committed {} — "
             "bridge.dat is now stale-behind; recoverable at startup (rebuild from chain)",
             height,
             op);
  }
}

void CoinStateCommitSink::RecoverCoinState() {
  m_state.Reopen();
}

bool CoinStateCommitSink::OurStateProvenSoundBeforeCondemn(const char* trigger) {
  bool ok = false;
  try {
    ok = (m_state.CheckConsistency(true) == specie::ledger::ICoinState::Consistency::Ok);
  } catch (const std::exception& e) {
    std::fprintf(stderr,
                 "FATAL: %s — the local coin-state consistency check FAULTED (%s). Treating as OUR "
                 "corruption; refusing to condemn the chain; halting. Rebuild: delete the derived "
                 "stores and resync: <datadir>/{coinstate,blockdb,blocks,bridge,frontierstate}.\n",
                 trigger,
                 e.what());
    return false;
  } catch (...) {
    std::fprintf(stderr,
                 "FATAL: %s — the local coin-state consistency check FAULTED (unknown error). Treating "
                 "as OUR corruption; refusing to condemn the chain; halting. Rebuild: delete the "
                 "derived stores and resync: <datadir>/{coinstate,blockdb,blocks,bridge,frontierstate}.\n",
                 trigger);
    return false;
  }
  if (!ok) {
    if (m_on_torn) {
      try {
        m_on_torn(trigger ? std::string(trigger) : std::string("coin-state consistency failure"));
      } catch (...) {
      }
    }
    std::fprintf(stderr,
                 "FATAL: %s WITH a torn local coin state — this is OUR corruption, not the block's. "
                 "Refusing to condemn the chain; halting. Rebuild: delete the derived stores and resync: "
                 "<datadir>/{coinstate,blockdb,blocks,bridge,frontierstate}.\n",
                 trigger);
    return false;
  }
  return true;
}

bool CoinStateCommitSink::OurBridgeProvenSoundBeforeCondemn(const ::CBlockIndex& index, const char* trigger) {
  if (!m_bridge || !m_verify_bridge_root || !index.pprev)
    return true;
  bool ok = false;
  try {
    ok = m_verify_bridge_root(*index.pprev);
  } catch (const std::exception& e) {
    std::fprintf(stderr,
                 "FATAL: %s — the local bridge-state check FAULTED (%s). Treating as OUR "
                 "corruption; refusing to condemn the chain; halting. Rebuild: delete the derived "
                 "stores and resync: <datadir>/{coinstate,blockdb,blocks,bridge,frontierstate}.\n",
                 trigger,
                 e.what());
    return false;
  } catch (...) {
    std::fprintf(stderr,
                 "FATAL: %s — the local bridge-state check FAULTED (unknown error). Treating as OUR "
                 "corruption; refusing to condemn the chain; halting. Rebuild: delete the derived "
                 "stores and resync: <datadir>/{coinstate,blockdb,blocks,bridge,frontierstate}.\n",
                 trigger);
    return false;
  }
  if (!ok) {
    std::fprintf(stderr,
                 "FATAL: %s WITH a divergent local bridge state (does not match parent bridgeRoot) — "
                 "this is OUR corruption, not the block's. Refusing to condemn the chain; halting. "
                 "Rebuild: delete the derived stores and resync: "
                 "<datadir>/{coinstate,blockdb,blocks,bridge,frontierstate}.\n",
                 trigger);
    return false;
  }
  return true;
}

Result CoinStateCommitSink::OnConnect(::CBlockIndex& index) {
  AssertLockHeld(::cs_main);
  std::vector<uint8_t> body, effects;
  GetPayload(index, body, effects);

  switch (m_payload_outcome) {
  case PayloadOutcome::LocalIoFault:
    return Result::ENGINE_POISONED;
  case PayloadOutcome::Mismatch:
  case PayloadOutcome::Unavailable:
    return Result::BODY_MISMATCH;
  case PayloadOutcome::Ok:
    break;
  }

  if (index.pprev) {
    try {
      const specie::ledger::Word live_root = m_state.Root();
      if (std::memcmp(live_root.data(), index.pprev->stateRoot.data(), live_root.size()) != 0) {
        std::fprintf(stderr,
                     "FATAL: connect at height %d — live coin-state root does not match parent stateRoot. "
                     "Treating as OUR corruption; refusing to connect or condemn; halting. Rebuild: delete "
                     "the derived stores and resync: <datadir>/{coinstate,blockdb,blocks,bridge,frontierstate}.\n",
                     index.nHeight);
        return Result::ENGINE_POISONED;
      }
    } catch (const std::exception& e) {
      std::fprintf(stderr,
                   "FATAL: connect at height %d — live coin-state Root() FAULTED (%s). Halting.\n",
                   index.nHeight,
                   e.what());
      return Result::ENGINE_POISONED;
    } catch (...) {
      std::fprintf(stderr,
                   "FATAL: connect at height %d — live coin-state Root() FAULTED (unknown error). Halting.\n",
                   index.nHeight);
      return Result::ENGINE_POISONED;
    }
  }

  const uint64_t height = static_cast<uint64_t>(index.nHeight);
  const uint256 bh = index.GetBlockHash();
  const uint384 expected_root = index.stateRoot;
  const uint384 expected_bridge_root = index.bridgeRoot;
  const std::span<const uint8_t> hash{bh.data(), 32};
  const std::span<const uint8_t> expected{expected_root.data(), 48};
  const std::span<const uint8_t> sig{};

  const auto make_entry = [&index](const FlatFilePos& pos) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
    index.nFile = pos.nFile;
    index.nDataPos = pos.nPos;
    index.nStatus |= BLOCK_HAVE_DATA;
    const uint32_t live = index.nStatus;
    index.nStatus = (live & ~BLOCK_VALID_MASK) | BLOCK_VALID_SCRIPTS;
    const auto bytes = EncodeDiskIndex(index);
    index.nStatus = live;
    return bytes;
  };

  const bool have_body = (index.nStatus & BLOCK_HAVE_DATA) != 0;
  const FlatFilePos prepos = index.GetBlockPos();
  const std::span<const uint8_t> expected_bridge{expected_bridge_root.data(), 48};
  specie::tx::Word bridge_bd{};
  if (!specie::chainstate::BridgeOpDigestFromBody(body, height, bridge_bd))
    return Result::BODY_MISMATCH;
  const std::span<const uint8_t> bd_span{bridge_bd.data(), bridge_bd.size()};
  if (m_bridge)
    m_bridge->SnapshotFor(BlockHashWord(bh));
  const specie::chainstate::CommitResult r = m_commit.Connect(height,
                                                              index.baseFee,
                                                              hash,
                                                              expected,
                                                              expected_bridge,
                                                              bd_span,
                                                              make_entry,
                                                              body,
                                                              effects,
                                                              sig,
                                                              have_body ? &prepos : nullptr);
  if (r != specie::chainstate::CommitResult::OK && m_bridge)
    m_bridge->RemoveSnapshot(BlockHashWord(bh));
  if (r != specie::chainstate::CommitResult::OK) {
    LOG_WARN("connect: block at height {} hash {} rejected/parked by CommitResult::{}",
             height,
             index.GetBlockHash().ToString().substr(0, 16),
             specie::chainstate::CommitResultName(r));
  }
  // EXHAUSTIVE: no default case, so -Wswitch reports any new enum value.
  switch (r) {
  case specie::chainstate::CommitResult::OK:
    PersistBridgeBestEffort(height, hash, "tip");
    return Result::COMMITTED;

  case specie::chainstate::CommitResult::STRUCTURE_FAIL:
  case specie::chainstate::CommitResult::SIGNATURE_FAIL:
  case specie::chainstate::CommitResult::EXPIRED_FAIL:
    return Result::REJECT_INVALID;

  case specie::chainstate::CommitResult::BRIDGE_MISMATCH:
    if (!OurBridgeProvenSoundBeforeCondemn(index, "bridge mismatch"))
      return Result::ENGINE_POISONED;
    return Result::REJECT_INVALID;

  case specie::chainstate::CommitResult::VALUE_FAIL:
    if (!OurStateProvenSoundBeforeCondemn("value/membership rejection") ||
        !OurBridgeProvenSoundBeforeCondemn(index, "value/membership rejection"))
      return Result::ENGINE_POISONED;
    return Result::REJECT_INVALID;

  case specie::chainstate::CommitResult::STATE_MISMATCH:
    if (!OurStateProvenSoundBeforeCondemn("state-root mismatch"))
      return Result::ENGINE_POISONED;
    return Result::REJECT_INVALID;
  case specie::chainstate::CommitResult::COINSTATE_REJECTED:
    if (!OurStateProvenSoundBeforeCondemn("coin-state slot rejection"))
      return Result::ENGINE_POISONED;
    return Result::REJECT_INVALID;
  case specie::chainstate::CommitResult::STATE_MISMATCH_POISONED:
    RecoverCoinState();
    return Result::ENGINE_POISONED;

  case specie::chainstate::CommitResult::COINSTATE_ERR:
    RecoverCoinState();
    return Result::ENGINE_POISONED;
  case specie::chainstate::CommitResult::BODY_WRITE_FAIL:
  case specie::chainstate::CommitResult::JOURNAL_MISSING:
  case specie::chainstate::CommitResult::DB_READ_FAIL:
    return Result::ENGINE_POISONED;
  case specie::chainstate::CommitResult::RELEASE_VERIFY_UNAVAILABLE:
    return Result::ENGINE_POISONED;
  case specie::chainstate::CommitResult::DB_WRITE_FAIL:
    RecoverCoinState();
    return Result::ENGINE_POISONED;
  }
  return Result::ENGINE_POISONED;
}

Result CoinStateCommitSink::OnDisconnect(const ::CBlockIndex& index) {
  AssertLockHeld(::cs_main);
  const ::CBlockIndex* parent = index.pprev;
  if (!parent)
    return Result::ENGINE_POISONED;

  const uint64_t height = static_cast<uint64_t>(index.nHeight);
  const uint256 bh = index.GetBlockHash();
  const uint256 parent_bh = parent->GetBlockHash();
  const uint384 parent_root = parent->stateRoot;
  const std::span<const uint8_t> hash{bh.data(), 32};
  const std::span<const uint8_t> parent_hash{parent_bh.data(), 32};
  const std::span<const uint8_t> proot{parent_root.data(), 48};

  // Save the live bridge state before rewinding so any disconnect failure leaves m_bridge aligned
  // with the still-connected tip instead of stranded at the parent.
  std::vector<uint8_t> pre_bridge;
  if (m_bridge) {
    try {
      pre_bridge = m_bridge->EncodeSnapshotBlob();
    } catch (const std::exception& e) {
      LOG_WARN("bridge: failed to snapshot pre-disconnect bridge state at height {}: {}", height, e.what());
      return Result::ENGINE_POISONED;
    } catch (...) {
      LOG_WARN("bridge: failed to snapshot pre-disconnect bridge state at height {} (unknown exception)", height);
      return Result::ENGINE_POISONED;
    }
  }

  const auto restore_pre_bridge = [&]() EXCLUSIVE_LOCKS_REQUIRED(::cs_main) noexcept {
    if (!m_bridge || pre_bridge.empty())
      return;
    try {
      if (!m_bridge->LoadSnapshotBlob(pre_bridge)) {
        LOG_WARN("bridge: failed to restore pre-disconnect bridge state after disconnect failure "
                 "at height {}",
                 height);
      }
    } catch (const std::exception& e) {
      LOG_WARN("bridge: restoring pre-disconnect bridge state threw at height {}: {}", height, e.what());
    } catch (...) {
      LOG_WARN("bridge: restoring pre-disconnect bridge state threw unknown exception at height {}", height);
    }
  };

  if (m_bridge) {
    bool restored = m_bridge->RestoreTo(BlockHashWord(bh));
    if (restored && m_verify_bridge_root && !m_verify_bridge_root(*parent)) {
      LOG_WARN("bridge: restored snapshot for disconnect at height {} does not match parent "
               "bridgeRoot — rebuilding from chain",
               height);
      restored = false;
    }
    if (!restored) {
      bool rebuilt = false;
      try {
        rebuilt = m_rebuild_bridge && m_rebuild_bridge(*parent);
      } catch (const std::exception& e) {
        LOG_WARN("bridge: rebuild for disconnect at height {} threw ({}) — restoring pre-disconnect state",
                 height,
                 e.what());
        rebuilt = false;
      } catch (...) {
        LOG_WARN("bridge: rebuild for disconnect at height {} threw unknown exception — restoring pre-disconnect state",
                 height);
        rebuilt = false;
      }
      if (!rebuilt) {
        restore_pre_bridge();
        return Result::ENGINE_POISONED;
      }
    }
  }

  const specie::chainstate::CommitResult r = m_commit.Disconnect(height, hash, parent_hash, proot);
  if (r != specie::chainstate::CommitResult::OK)
    restore_pre_bridge();
  // EXHAUSTIVE: no default case, so -Wswitch reports any new enum value.
  switch (r) {
  case specie::chainstate::CommitResult::OK:
    PersistBridgeBestEffort(static_cast<uint64_t>(parent->nHeight), parent_hash, "disconnect");
    return Result::COMMITTED;
  case specie::chainstate::CommitResult::COINSTATE_ERR:
    RecoverCoinState();
    return Result::ENGINE_POISONED;
  case specie::chainstate::CommitResult::STATE_MISMATCH:
    RecoverCoinState();
    return Result::ENGINE_POISONED;
  case specie::chainstate::CommitResult::JOURNAL_MISSING:
  case specie::chainstate::CommitResult::DB_READ_FAIL:
    return Result::ENGINE_POISONED;
  case specie::chainstate::CommitResult::STRUCTURE_FAIL:
  case specie::chainstate::CommitResult::SIGNATURE_FAIL:
  case specie::chainstate::CommitResult::VALUE_FAIL:
  case specie::chainstate::CommitResult::EXPIRED_FAIL:
  case specie::chainstate::CommitResult::BRIDGE_MISMATCH:
  case specie::chainstate::CommitResult::STATE_MISMATCH_POISONED:
  case specie::chainstate::CommitResult::COINSTATE_REJECTED:
  case specie::chainstate::CommitResult::RELEASE_VERIFY_UNAVAILABLE:
  case specie::chainstate::CommitResult::BODY_WRITE_FAIL:
  case specie::chainstate::CommitResult::DB_WRITE_FAIL:
    return Result::ENGINE_POISONED;
  }
  return Result::ENGINE_POISONED;
}

bool CoinStateCommitSink::OnInvalidBlock(const ::CBlockIndex& index) {
  const uint256 bh = index.GetBlockHash();
  const std::vector<uint8_t> entry = EncodeDiskIndex(index);
  try {
    m_commit.MarkFailedAtomic(std::span<const uint8_t>(bh.data(), 32), entry);
  } catch (const std::exception& e) {
    EmitFatalError(std::string("marking a block FAILED could not be persisted: ") + e.what());
    return false;
  } catch (...) {
    EmitFatalError("marking a block FAILED could not be persisted (unknown error)");
    return false;
  }
  return true;
}

bool CoinStateCommitSink::OnReconsiderBlock(const ::CBlockIndex& index) {
  const uint256 bh = index.GetBlockHash();
  const std::vector<uint8_t> entry = EncodeDiskIndex(index);
  try {
    m_commit.MarkFailed(std::span<const uint8_t>(bh.data(), 32), entry);
    m_commit.RemoveFailedMark(std::span<const uint8_t>(bh.data(), 32));
  } catch (const std::exception& e) {
    EmitFatalError(std::string("un-failing a block could not be persisted: ") + e.what());
    return false;
  } catch (...) {
    EmitFatalError("un-failing a block could not be persisted (unknown error)");
    return false;
  }
  return true;
}

AdmissionVerdict CoinStateCommitSink::VerifyRootsForAdmission(const ::CBlockIndex& index) {
  if (m_verify_admission)
    return m_verify_admission(index);
  return AdmissionVerdict::MATCH;
}

int CoinStateCommitSink::IsLive(const uint8_t* commitment48) const {
  try {
    return m_state.Contains(commitment48) ? 1 : 0;
  } catch (const std::exception& e) {
    std::fprintf(stderr,
                 "IsLive: the coin-state membership read FAULTED (%s) — reporting -1 (coin state "
                 "unavailable), not absent.\n",
                 e.what());
    return -1;
  } catch (...) {
    std::fprintf(stderr,
                 "IsLive: the coin-state membership read FAULTED (unknown error) — reporting -1 "
                 "(coin state unavailable), not absent.\n");
    return -1;
  }
}

BodyResolution CoinStateCommitSink::ClassifyBody(const ::CBlockIndex& index) const NO_THREAD_SAFETY_ANALYSIS {
  AssertLockHeld(::cs_main);
  const uint256 bh = index.GetBlockHash();
  std::array<uint8_t, 32> key{};
  std::memcpy(key.data(), bh.data(), 32);
  if (m_pending.find(key) != m_pending.end())
    return BodyResolution::Pending;
  if ((index.nStatus & BLOCK_HAVE_DATA) != 0)
    return BodyResolution::Durable;
  if (index.HaveNumChainTxs())
    return BodyResolution::CountedBodyless;
  return BodyResolution::Absent;
}

bool CoinStateCommitSink::HasConnectableBody(const ::CBlockIndex& index) const NO_THREAD_SAFETY_ANALYSIS {
  AssertLockHeld(::cs_main);
  return IsConnectable(ClassifyBody(index));
}

}
