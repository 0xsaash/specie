// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Freeze each signed input and complete the required vault save before releasing the transaction.
#include "wallet_spend.hpp"
#include "wallet_scan.hpp"

#include "wallet_rpc.hpp"
#include "wallet_replay.hpp"
#include "wallet_payments.hpp"
#include "wallet_state_files.hpp"

#include <crypto/hex_base.h>
#include <rpc/protocol.h>
#include <rpc/request.h>

#include <utility>

namespace specie::walletd {
using namespace specie::wallet;

void require_sign_freshness(WalletContext& w, uint64_t tip) {
  if (w.signer && w.signer->recovery_destination())
    throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_ONLY: ordinary and end-of-life spending are disabled");
  if (w.provenance_unknown)
    throw JSONRPCError(
        RPC_WALLET_ERROR,
        "RESTORE_PROVENANCE_UNKNOWN: this wallet's restore marker is missing and it carries no fresh-wallet "
        "attestation, so it may be a restored wallet whose protection was deleted. Signing is refused; the "
        "wallet requires a recovery scan through a synced tip before signing.");
  if (w.recovered_height >= 0 && !w.restore_fence_applied)
    throw JSONRPCError(
        RPC_WALLET_ERROR,
        "RESTORE_FENCE_PENDING: this wallet was restored from a recovery phrase and has not completed a "
        "recovery scan, so its one-time-key cursors are not yet fenced to their on-chain positions. Signing "
        "now could re-sign an already-consumed leaf and DISCLOSE the key. Run a recovery scan (the Restore "
        "flow, or Settings -> Recovery scan) against a fully-synced, non-pruned node first.");
  if (w.chain && !w.chain->node_network_synced())
    throw JSONRPCError(RPC_WALLET_ERROR,
                       "NODE_NOT_SYNCED: the node is not at the network tip (still syncing, no peers, or behind) — "
                       "refusing to sign until it catches up so the anti-rollback chain floor is complete. Read-only "
                       "RPCs remain available.");
  require_wallet_network(w);
  require_wallet_tip_floor(w, tip);
  if (w.chain_check_pending)
    throw JSONRPCError(
        RPC_WALLET_ERROR,
        "CHAIN_CHECK_PENDING: the wallet has not yet verified that the node's block at height " +
            std::to_string(w.highwater.last_scanned_height) +
            " is the block it last scanned (the node could not "
            "serve it). Refusing to sign until the check completes at a later sync; if the node cannot serve that "
            "height at all (pruned?), run a recovery scan (rescan) to re-establish the record on this chain.");
  if (w.chain_diverged)
    throw JSONRPCError(
        RPC_WALLET_ERROR,
        "NODE_FORKED: the node's block at height " + std::to_string(w.highwater.last_scanned_height) +
            " is not the block this wallet scanned — the node is on a different chain than the one the wallet's "
            "anti-rollback floor was computed on (a node swap, a snapshot restored onto a fork, or an eclipse "
            "across a restart). Refusing to sign. Verify the node's chain independently, then run a recovery "
            "scan (rescan) to re-establish the record.");
  const uint64_t node_blocks = w.chain->get_block_count();
  const uint64_t node_tip = node_blocks ? node_blocks - 1 : 0;
  if (w.highwater.last_scanned_height < node_tip)
    throw JSONRPCError(RPC_WALLET_ERROR,
                       "WALLET_SYNCING: the wallet has scanned to height " +
                           std::to_string(w.highwater.last_scanned_height) + " but the node tip is " +
                           std::to_string(node_tip) +
                           " — refusing to sign until the scan catches up "
                           "so the anti-rollback chain floor is complete. Read-only RPCs remain available.");
  const uint64_t prune = w.chain->node_prune_height();
  if (prune > w.highwater.birthday)
    throw JSONRPCError(
        RPC_WALLET_ERROR,
        "NODE_PRUNED: the node pruned block history above the wallet birthday (prune height " + std::to_string(prune) +
            " > birthday " + std::to_string(w.highwater.birthday) +
            ") — it can't serve "
            "the depth the anti-rollback chain floor needs. Sign against an unpruned node (or one pruned no "
            "deeper than the wallet birthday).");
}

void guard_complete_inputs(const WalletContext& w, const Tx& tx) {
  std::map<Hash, size_t> counts;
  for (const auto& in : tx.inputs) {
    if (!in.coin.slot)
      throw JSONRPCError(RPC_WALLET_ERROR, "INPUT_SLOT_REQUIRED: the wallet has no confirmed placement for this input");
    ++counts[in.coin.commitment];
  }
  for (const auto& [commitment, count] : counts) {
    if (w.tracker->live_count(commitment) != count)
      throw JSONRPCError(RPC_WALLET_ERROR, "TWIN_GROUP_INCOMPLETE: all live instances must be spent together.");
  }
}

static void guard_inputs_unused(const WalletContext& w, const Tx& tx) {
  guard_complete_inputs(w, tx);
  for (const auto& in : tx.inputs)
    if (w.used_coins.count(in.coin.commitment) || coin_bound_in_replay(w, in.coin.commitment))
      throw JSONRPCError(RPC_WALLET_ERROR,
                         "COIN_FROZEN: an input is reserved for an earlier spend. Use rebroadcast to replay "
                         "the original transaction.");
}

PreparedSpend PreparedSpend::sign(WalletContext& w,
                                  const Tx& tx,
                                  SpendKind kind,
                                  uint64_t tip,
                                  bool allow_recovery_risk,
                                  ChangeTarget change,
                                  const std::optional<PaymentRequest>& request,
                                  const std::optional<DelegatedLimits>& delegation) {
  guard_inputs_unused(w, tx);
  guard_inputs_not_quarantined(w, tx);
  guard_withheld_risk(w, tx, kind != SpendKind::Consolidation && allow_recovery_risk);
  guard_inputs_no_pending_spend(w, tx);
  require_sign_freshness(w, tip);

  if (change != ChangeTarget::Wallet && kind != SpendKind::BridgeLock)
    throw JSONRPCError(RPC_WALLET_ERROR, "only a bridge lock may specify an external change address");
  const bool has_wallet_change = change == ChangeTarget::Wallet;
  auto commit_change = [&] {
    // Exact replay can release the payment after any later interruption.
    // Make its change discoverable before creating that replayable binding.
    if (tx.outputs.empty() || tx.outputs.back().owner != w.km->peek_change().owner)
      throw JSONRPCError(RPC_WALLET_ERROR, "CHANGE_OWNER_MISMATCH: build the payment again");
    const bool new_root = !w.km->locate_owner(tx.outputs.back().owner);
    const auto owner = w.km->commit_change_address();
    w.tracker->watch_owner(owner);
    if (new_root)
      persist_watchonly(w);
  };
  if (has_wallet_change && !delegation)
    commit_change();
  SignedTx st;
  try {
    SigningReservation reservation;
    reservation.request = request;
    reservation.delegation = delegation;
    if (has_wallet_change && delegation)
      reservation.prepare_change = commit_change;
    reservation.on_reserved = [&] {
      for (const auto& input : tx.inputs)
        w.used_coins.insert(input.coin.commitment);
      if (kind == SpendKind::Payment)
        record_paid_outputs(w, {tx.outputs.at(0)});
      persist_used(w);
    };
    st = sign_tx(tx, *w.km, w.digest, w.signer.get(), kind == SpendKind::OwnerSweep, reservation);
  } catch (const DelegatedPaymentError& e) {
    throw JSONRPCError(RPC_WALLET_ERROR, e.what());
  } catch (const DisasterLeafReserved& e) {
    if (kind == SpendKind::OwnerSweep)
      throw JSONRPCError(RPC_WALLET_ERROR, e.what());
    throw;
  } catch (const AlreadyBoundToOther&) {
    switch (kind) {
    case SpendKind::Payment:
      throw JSONRPCError(RPC_WALLET_ERROR,
                         "COIN_FROZEN: an input's one-time key was already bound to a different spend; re-signing "
                         "it would disclose the key (theft). Use `rebroadcast` to resend the original transaction.");
    case SpendKind::Consolidation:
      throw JSONRPCError(RPC_WALLET_ERROR,
                         "COIN_FROZEN: a consolidation input's one-time key was already bound to a spend "
                         "(re-signing discloses it). Use `rebroadcast` for the original transaction.");
    case SpendKind::OwnerSweep:
      throw JSONRPCError(
          RPC_WALLET_ERROR,
          "COIN_FROZEN: this owner's one-time key was already bound to a different spend. Use rebroadcast.");
    case SpendKind::BridgeLock:
      throw;
    }
    throw;
  }

  autosave_vault(w, true, true);
  const auto frozen = frozen_branches_of(w);
  for (const auto& input : tx.inputs) {
    auto owner = w.km->locate_owner(input.coin.owner);
    if (!owner || frozen.count(owner->first) || w.signer->owner_conflicted(owner->first, owner->second))
      throw std::runtime_error("vault merge froze a signing input; transaction withheld");
  }
  return PreparedSpend(w, std::move(st));
}

PreparedSpend PreparedSpend::recovery(WalletContext& w, const Tx& tx, uint64_t tip, RecoveryApproval&& approval) {
  require_wallet_tip_floor(w, tip);
  guard_inputs_unused(w, tx);
  guard_inputs_no_pending_spend(w, tx);
  guard_output_collisions(w, tx);
  auto signed_tx = w.signer->sign_recovery_leaf(tx, *w.km, w.digest, tip, std::move(approval));
  auto updated = w.used_coins;
  for (const auto& input : tx.inputs)
    updated.insert(input.coin.commitment);
  persist_used(w, updated);
  w.used_coins.swap(updated);
  return PreparedSpend(w, std::move(signed_tx));
}

PreparedSpend::PreparedSpend(WalletContext& w, SignedTx tx) : wallet_(w), signed_tx_(std::move(tx)) {
  if (w.serialize_signed)
    wire_ = w.serialize_signed(signed_tx_);
}

bool PreparedSpend::broadcast() const {
  if (!wire_)
    return false;
  if (!wallet_.signer || !wallet_.signer->recovery_destination())
    persist_wire(wallet_, HexStr(txid()), *wire_);
  wallet_.chain->broadcast(*wire_);
  for (const auto& input : signed_tx_.tx.inputs)
    wallet_.pending_spends.insert(input.coin.commitment);
  return true;
}

}
