// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implementation of BlockCommit::Connect and Disconnect.
// Connect runs the validation gates in order (structure including the bridge-op ceiling and
// trailing-suffix rule, signatures, expiry, release height, bridge registration envelope, ledger
// value gate, sequential bridge apply with release verification and the bridgeRoot check,
// effects-batch checks), then applies the coin state and compares its root to the header.
// Bridge state is rewound on any non-OK return after the checkpoint.
// Durable writes happen last: journal, pending marker, coin-state checkpoint, then the tip commit.
// Storage exceptions are caught and reported as DB_WRITE_FAIL or DB_READ_FAIL.
// See rule:bridgeposition, rule:bridgeregister.

#include <chainstate/block_commit.hpp>
#include <chainstate/block_prescreen.hpp>
#include <chainstate/block_transition.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/bridge_op_ceiling.hpp>     // spec: rule:bridgeposition
#include <consensus/bridge_register_gate.hpp>  // spec: rule:bridgeregister
#include <ledger/ledger_abi.h>
#include <ledger/ledger_journal.hpp>
#include <tx/transaction.hpp>

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <vector>

namespace specie::chainstate {

using specie::ledger::CoinStateStatus;
using specie::ledger::Word;

namespace {
bool RootEq(const Word& r, std::span<const uint8_t> expect) {
  return expect.size() == 48 && std::memcmp(r.data(), expect.data(), 48) == 0;
}
}

namespace {
int32_t LedgerIsLive(const uint8_t* commitment48, void* ctx) {
  try {
    return static_cast<const specie::ledger::ICoinState*>(ctx)->Contains(commitment48) ? 1 : 0;
  } catch (const std::exception& e) {
    std::fprintf(stderr, "LedgerIsLive: membership oracle THREW (%s) — reporting ABI oracle-error (-2)\n", e.what());
    return -2;
  } catch (...) {
    std::fprintf(stderr, "LedgerIsLive: membership oracle THREW (unknown) — reporting ABI oracle-error (-2)\n");
    return -2;
  }
}

}

std::optional<CommitResult> ClassifyValueGateResult(int32_t ledger_rc) {
  if (ledger_rc == 0)
    return std::nullopt;
  if (ledger_rc < 0)
    return CommitResult::COINSTATE_ERR;
  return CommitResult::VALUE_FAIL;
}

BlockCommit::BlockCommit(chainstate::BodyStore& bodies, storage::BlockDB& db, specie::ledger::ICoinState& engine)
    : m_bodies(bodies), m_db(db), m_state(engine) {}

CommitResult BlockCommit::Connect(uint64_t height,
                                  uint64_t base_fee,
                                  std::span<const uint8_t> block_hash32,
                                  std::span<const uint8_t> expected_state_root32,
                                  std::span<const uint8_t> expected_bridge_root48,
                                  std::span<const uint8_t> bridge_op_digest48,
                                  const MakeIndexEntry& make_index_entry,
                                  std::span<const uint8_t> body,
                                  std::span<const uint8_t> effects,
                                  std::span<const uint8_t> sig_material,
                                  const FlatFilePos* prewritten_body_pos) {
  if (body.empty() || expected_state_root32.size() != 48 || effects.size() < 4)
    return CommitResult::STRUCTURE_FAIL;

  (void)sig_material;
  // Parse once, before the signature gate, so an unparseable body reports STRUCTURE_FAIL.
  tx::BlockBody parsed;
  if (!tx::DeserializeBlockBody(body, parsed))
    return CommitResult::STRUCTURE_FAIL;
  if (!tx::VerifyBlockBodySignatures(parsed, m_signing_network_id, height))
    return CommitResult::SIGNATURE_FAIL;

  const BridgeState::Mark bridge_mark = m_bridge ? m_bridge->Checkpoint() : BridgeState::Mark{};

  struct BridgeUnwindGuard {
    BridgeState* bridge;
    const BridgeState::Mark& mark;
    bool committed{false};
    ~BridgeUnwindGuard() {
      if (bridge && !committed)
        bridge->RevertTo(mark);
    }
  } bridge_guard{m_bridge, bridge_mark};

  specie::ledger::PlacedBlock pblk;
  {
    tx::BlockBody bb = std::move(parsed);

    const auto prescreen = PrescreenBody(bb, height);
    // EXHAUSTIVE: no default case, so -Wswitch reports any new enum value.
    switch (prescreen) {
    case Prescreen::Ok:
      break;
    case Prescreen::BridgeOps:
      return CommitResult::STRUCTURE_FAIL;
    case Prescreen::Expired:
      return CommitResult::EXPIRED_FAIL;
    case Prescreen::ReleaseHeight:
      return CommitResult::VALUE_FAIL;
    case Prescreen::RegisterEnvelope:
      return CommitResult::BRIDGE_MISMATCH;
    }
    if (prescreen != Prescreen::Ok)
      return CommitResult::STRUCTURE_FAIL;

    LedgerBlockView lview;
    BuildLedgerBlockView(bb, height, lview);
    const SpecieBlockView sview = lview.view();
    const uint64_t total_release_fees = TotalReleaseFees(bb, height);
    int32_t sub = 0;
    const int32_t ledger_rc = specie_ledger_check_block_view(&sview,
                                                             height,
                                                             base_fee,
                                                             &LedgerIsLive,
                                                             &m_state,
                                                             &sub,
                                                             m_bridge ? &m_bridge->Registry() : nullptr,
                                                             total_release_fees);
    if (const auto gate = ClassifyValueGateResult(ledger_rc))
      return *gate;

    bool has_bridge_ops = !bb.releases.empty();
    if (!has_bridge_ops) {
      for (const auto& t : bb.txs) {
        if (specie::consensus::BridgeOpsInTx(t) > 0) {
          has_bridge_ops = true;
          break;
        }
      }
    }
    const bool has_nonzero_expected_bridge =
        !expected_bridge_root48.empty() &&
        std::any_of(expected_bridge_root48.begin(), expected_bridge_root48.end(), [](uint8_t b) { return b != 0; });
    if (!m_bridge && (has_bridge_ops || has_nonzero_expected_bridge))
      return CommitResult::RELEASE_VERIFY_UNAVAILABLE;

    if (m_bridge) {
      if (expected_bridge_root48.size() != sizeof(Word))
        return CommitResult::BRIDGE_MISMATCH;
      const auto fee_burned = BridgeState::BurnedFeeAt(base_fee, height);
      const auto bridge_err = m_bridge->ApplyBlock(bb,
                                                   fee_burned,
                                                   height,
                                                   m_release_verifier,
                                                   m_require_release_verify,
                                                   m_signing_network_id);
      if (bridge_err != BridgeState::ApplyError::Ok) {
        switch (bridge_err) {
        case BridgeState::ApplyError::Ok:
          break;
        case BridgeState::ApplyError::VerifierUnavailable:
        case BridgeState::ApplyError::LocalStateMissing:
        case BridgeState::ApplyError::Internal:
          return CommitResult::RELEASE_VERIFY_UNAVAILABLE;
        case BridgeState::ApplyError::BadReleaseProof:
          return CommitResult::VALUE_FAIL;
        case BridgeState::ApplyError::NotRegistered:
          return !bb.releases.empty() ? CommitResult::VALUE_FAIL : CommitResult::BRIDGE_MISMATCH;
        case BridgeState::ApplyError::EnvelopeViolation:
        case BridgeState::ApplyError::Duplicate:
        case BridgeState::ApplyError::FeeInsufficient:
        case BridgeState::ApplyError::BelowFee:
        case BridgeState::ApplyError::InactivePool:
        case BridgeState::ApplyError::ReserveUnderflow:
        case BridgeState::ApplyError::ReplayedNullifier:
        case BridgeState::ApplyError::AmountRange:
        case BridgeState::ApplyError::AmountLimitExceeded:
          return CommitResult::BRIDGE_MISMATCH;
        }
        return CommitResult::RELEASE_VERIFY_UNAVAILABLE;
      }
      Word bd{};
      if (!bridge_op_digest48.empty()) {
        if (bridge_op_digest48.size() != bd.size())
          return CommitResult::BRIDGE_MISMATCH;
        std::memcpy(bd.data(), bridge_op_digest48.data(), bd.size());
      }
      const Word post = m_bridge->BridgeRoot(bd);
      if (std::memcmp(post.data(), expected_bridge_root48.data(), post.size()) != 0) {
        return CommitResult::BRIDGE_MISMATCH;
      }
    }

    {
      const uint32_t op_count = static_cast<uint32_t>(effects[0]) | (static_cast<uint32_t>(effects[1]) << 8) |
                                (static_cast<uint32_t>(effects[2]) << 16) | (static_cast<uint32_t>(effects[3]) << 24);
      uint64_t body_s_ops = bb.releases.size();
      for (const auto& t : bb.txs)
        body_s_ops += t.inputs.size() + t.outputs.size();
      constexpr size_t kOpBytes = 1 + 48;
      if (static_cast<uint64_t>(effects.size()) != 4u + static_cast<uint64_t>(op_count) * kOpBytes)
        return CommitResult::STRUCTURE_FAIL;
      if (op_count < body_s_ops)
        return CommitResult::STRUCTURE_FAIL;
      const uint64_t n_matured64 = static_cast<uint64_t>(op_count) - body_s_ops;
      if (n_matured64 > specie_core::MAXCB)
        return CommitResult::STRUCTURE_FAIL;
      const size_t n_matured = static_cast<size_t>(n_matured64);
      // spec: def:bodygrammar
      if (bb.matured_slots.size() != n_matured)
        return CommitResult::STRUCTURE_FAIL;
      std::vector<tx::Word> matured_cb;
      matured_cb.reserve(n_matured);
      for (size_t j = 0; j < n_matured; ++j) {
        const size_t off = 4 + j * kOpBytes;
        if (effects[off] != 0x00)
          return CommitResult::STRUCTURE_FAIL;
        tx::Word w{};
        std::memcpy(w.data(), &effects[off + 1], 48);
        matured_cb.push_back(w);
      }
      std::vector<TransitionOp> ops;
      if (!BuildBlockOps(matured_cb, bb, height, ops))
        return CommitResult::STRUCTURE_FAIL;
      if (!BuildPlacedBlock(ops, pblk))
        return CommitResult::STRUCTURE_FAIL;
    }
  }

  const FlatFilePos body_pos = prewritten_body_pos ? *prewritten_body_pos : m_bodies.WriteBody(body);
  if (body_pos.IsNull())
    return CommitResult::BODY_WRITE_FAIL;
  const std::vector<uint8_t> index_entry = make_index_entry(body_pos);

  Word computed{};
  std::vector<uint8_t> placed_record;
  const CoinStateStatus st = m_state.ApplyPlaced(pblk, computed, placed_record);
  if (st == CoinStateStatus::REJECTED)
    return CommitResult::COINSTATE_REJECTED;
  if (st != CoinStateStatus::OK)
    return CommitResult::COINSTATE_ERR;
  // spec: rule:join
  if (!RootEq(computed, expected_state_root32)) {
    Word tmp{};
    if (m_state.RevertPlaced(placed_record, tmp) != CoinStateStatus::OK)
      return CommitResult::STATE_MISMATCH_POISONED;
    return CommitResult::STATE_MISMATCH;
  }

  try {
    m_db.WriteJournal(height, block_hash32, placed_record);
    m_db.WritePendingConnect(height, block_hash32);

    if (m_state.Checkpoint() != CoinStateStatus::OK)
      return CommitResult::COINSTATE_ERR;

    storage::TipPointer tip;
    tip.height = height;
    std::memcpy(tip.hash.data(), block_hash32.data(), 32);
    std::memcpy(tip.root.data(), computed.data(), 48);
    m_db.CommitConnect(block_hash32, index_entry, tip);
  } catch (const std::exception& e) {
    std::fprintf(stderr,
                 "BlockCommit::Connect: durable write FAILED at height %llu (%s) — DB_WRITE_FAIL\n",
                 static_cast<unsigned long long>(height),
                 e.what());
    return CommitResult::DB_WRITE_FAIL;
  } catch (...) {
    std::fprintf(stderr,
                 "BlockCommit::Connect: durable write FAILED at height %llu (unknown) — DB_WRITE_FAIL\n",
                 static_cast<unsigned long long>(height));
    return CommitResult::DB_WRITE_FAIL;
  }

  bridge_guard.committed = true;

  return CommitResult::OK;
}

CommitResult BlockCommit::Disconnect(uint64_t height,
                                     std::span<const uint8_t> block_hash32,
                                     std::span<const uint8_t> parent_hash32,
                                     std::span<const uint8_t> parent_state_root32) {
  std::vector<uint8_t> record;
  try {
    if (!m_db.ReadJournal(height, block_hash32, record))
      return CommitResult::JOURNAL_MISSING;
  } catch (const std::exception& e) {
    std::fprintf(stderr,
                 "BlockCommit::Disconnect: journal read FAILED at height %llu (%s) — DB_READ_FAIL\n",
                 static_cast<unsigned long long>(height),
                 e.what());
    return CommitResult::DB_READ_FAIL;
  } catch (...) {
    std::fprintf(stderr,
                 "BlockCommit::Disconnect: journal read FAILED at height %llu (unknown) — DB_READ_FAIL\n",
                 static_cast<unsigned long long>(height));
    return CommitResult::DB_READ_FAIL;
  }
  Word computed{};
  const CoinStateStatus st = m_state.RevertPlaced(record, computed);
  if (st != CoinStateStatus::OK)
    return CommitResult::COINSTATE_ERR;
  if (!RootEq(computed, parent_state_root32))
    return CommitResult::STATE_MISMATCH;

  if (m_state.Checkpoint() != CoinStateStatus::OK)
    return CommitResult::COINSTATE_ERR;

  storage::TipPointer tip;
  tip.height = (height == 0) ? 0 : height - 1;
  std::memcpy(tip.hash.data(), parent_hash32.data(), 32);
  std::memcpy(tip.root.data(), parent_state_root32.data(), 48);
  try {
    m_db.CommitTip(tip);
  } catch (const std::exception& e) {
    std::fprintf(stderr,
                 "BlockCommit::Disconnect: durable tip flip FAILED at height %llu (%s) — DB_WRITE_FAIL\n",
                 (unsigned long long)height,
                 e.what());
    return CommitResult::DB_WRITE_FAIL;
  } catch (...) {
    std::fprintf(stderr,
                 "BlockCommit::Disconnect: durable tip flip FAILED at height %llu (unknown) — DB_WRITE_FAIL\n",
                 (unsigned long long)height);
    return CommitResult::DB_WRITE_FAIL;
  }

  return CommitResult::OK;
}

void BlockCommit::MarkFailed(std::span<const uint8_t> block_hash32, std::span<const uint8_t> index_entry) {
  m_db.WriteIndexSync(block_hash32, index_entry);
}

void BlockCommit::MarkFailedAtomic(std::span<const uint8_t> block_hash32, std::span<const uint8_t> index_entry) {
  m_db.MarkFailedAtomic(block_hash32, index_entry);
}

void BlockCommit::AddFailedMark(std::span<const uint8_t> block_hash32) {
  m_db.AddFailedMark(block_hash32);
}
void BlockCommit::RemoveFailedMark(std::span<const uint8_t> block_hash32) {
  m_db.RemoveFailedMark(block_hash32);
}

}
