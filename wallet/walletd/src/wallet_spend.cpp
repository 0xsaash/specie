// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Freeze each signed input and complete the required vault save before releasing the transaction.
#include "wallet_spend.hpp"

#include "wallet_rpc.hpp"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/wallet_mac.h"

#include <rpc/protocol.h>
#include <rpc/request.h>

#include <cstring>

namespace specie::walletd {
using namespace specie::wallet;

static constexpr char USED_MAGIC[8] = {'S', 'P', 'C', 'U', 'S', 'E', 'D', '1'};

void persist_used(const WalletContext& w) {
  if (w.used_path.empty())
    return;
  if (!w.km)
    throw std::runtime_error("cannot persist used coins while locked");
  std::vector<uint8_t> out(USED_MAGIC, USED_MAGIC + 8);
  const uint32_t n = uint32_t(w.used_coins.size());
  for (int i = 0; i < 4; i++)
    out.push_back(uint8_t(n >> (8 * i)));
  for (const auto& c : w.used_coins)
    out.insert(out.end(), c.begin(), c.end());
  auto seed_fn = [&w](const specie::wallet::Path& p) { return w.km->derive_path_seed(p.change, p.index); };
  specie::wallet::wallet_mac_append(out, seed_fn);
  specie::wallet::atomic_write(w.used_path, out);
}

void load_used(WalletContext& w) {
  w.used_coins.clear();
  if (w.used_path.empty())
    return;
  std::vector<uint8_t> raw;
  const specie::wallet::ReadStatus rs = specie::wallet::read_file_status(w.used_path, raw);
  if (rs == specie::wallet::ReadStatus::Absent)
    return;
  if (rs == specie::wallet::ReadStatus::Unreadable)
    throw std::runtime_error(
        "used.dat exists but is UNREADABLE (a symlink, a permission denial, or a non-file "
        "at the path) — refusing to load an EMPTY one-time-key freeze set over it (that would unfreeze every "
        "used key -> theft). Restore the real file or rescan to rebuild the freeze from the chain.");
  if (!w.km)
    return;
  auto seed_fn = [&w](const specie::wallet::Path& p) { return w.km->derive_path_seed(p.change, p.index); };
  if (!specie::wallet::wallet_mac_verify_strip(raw, seed_fn))
    throw std::runtime_error(
        "used.dat failed its keyed MAC — tampered, corrupt, or written by a different "
        "seed; refusing to load the one-time-key freeze set (a dropped entry would unfreeze a used key -> "
        "theft). Restore from backup or rescan.");
  if (raw.size() < 8 + 4 || std::memcmp(raw.data(), USED_MAGIC, 8) != 0)
    throw std::runtime_error("used.dat: corrupt frame (magic/size)");
  const uint8_t* p = raw.data() + 8;
  const uint8_t* end = raw.data() + raw.size();
  uint32_t n = 0;
  for (int i = 0; i < 4; i++)
    n |= uint32_t(p[i]) << (8 * i);
  p += 4;
  if (uint64_t(end - p) != uint64_t(n) * Hash{}.size())
    throw std::runtime_error("used.dat: incorrect record count or trailing bytes");
  std::set<Hash> used;
  for (uint32_t i = 0; i < n; i++) {
    Hash h{};
    std::memcpy(h.data(), p, 48);
    p += 48;
    if (!used.insert(h).second)
      throw std::runtime_error("used.dat: duplicate used coin");
  }
  w.used_coins.swap(used);
}

SignedTx sign_and_backup(WalletContext& w, const Tx& tx, SpendKind kind) {
  SignedTx st;
  try {
    st = sign_tx(tx, *w.km, w.digest, w.signer.get(), kind == SpendKind::OwnerSweep);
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

  for (const auto& in : tx.inputs)
    w.used_coins.insert(in.coin.commitment);
  persist_used(w);
  autosave_vault(w, true, true);
  const auto frozen = frozen_branches_of(w);
  for (const auto& input : tx.inputs) {
    auto owner = w.km->locate_owner(input.coin.owner);
    if (!owner || frozen.count(owner->first) || w.signer->owner_conflicted(owner->first, owner->second))
      throw std::runtime_error("vault merge froze a signing input; transaction withheld");
  }
  return st;
}

}
