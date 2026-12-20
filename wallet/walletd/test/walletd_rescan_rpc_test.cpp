// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Test: the safety gates of the walletd `rescan` RPC handler, run through the real RPC dispatch.
// These gates sit between a malicious or buggy node and one-time-key disclosure:
//   1. A restore (restore=true) is refused (RESTORE_UNFENCED) if the node reports a spend of an
//      owned address without a leaf_index, since adopting would re-sign consumed leaves.
//   2. A routine rescan (restore omitted) is not gated and keeps the durable forward-only cursor.
//   3. Only a complete recovery scan through a synced tip can authorize signing.
//   4. The initial verified recovery covers the scanned tip. Repeated scans preserve that height.
//   5. If adopting throws mid-restore, the handler relocks so a half-fenced key manager cannot
//      sign, and reports the error.
// A non-owned address spent without leaf_index must not block a restore. A scripted ChainClient
// plays the node, because an honest node never omits leaf_index.

#include "walletd_rescan_fixture.hpp"

int main() {
  const sfs::path dir = sfs::temp_directory_path() / ("specie_wd_rescan_rpc_" + std::to_string(::getpid()));
  ScriptedChain chain;
  CoinTracker tracker;
  WalletContext ctx;
  init_wallet(dir, chain, tracker, ctx);

  std::string err;
  Check(specie::walletd::wallet_unlock(ctx, PASS, err) && ctx.km, "unlock: real KeyManager (keygen)");
  if (!ctx.km) {
    std::printf("FATAL: %s\n", err.c_str());
    return 1;
  }
  const OwnerRoot R = ctx.km->active_root();

  {
    WTx cb;
    cb.txid = fill(0x01);
    cb.coinbase = true;
    cb.outputs = {{5000, R, fill(0xA1)}};
    WBlock b0;
    b0.height = 0;
    b0.hash = fill(0xB0);
    b0.txs = {cb};
    Hash commit{};
    Check(specie_commit(5000, R.data(), fill(0xA1).data(), commit.data()) == SPECIE_SIG_VALID,
          "the fixture creates a valid commitment for the observed spend");
    WTx sp;
    sp.txid = fill(0x02);
    WInput in;
    in.commitment = commit;
    in.owner = R;
    in.leaf_index = std::nullopt;
    sp.inputs = {in};
    const OwnerRoot X = fill(0xEE);
    sp.outputs = {{4000, X, fill(0xA2)}};
    WBlock b1;
    b1.height = 1;
    b1.hash = fill(0xB1);
    b1.txs = {sp};
    chain.blocks = {b0, b1};
  }

  Rpc rpc;
  std::printf("\n[1] restore=true + a spend of an owned address WITHOUT leaf_index\n");
  {
    std::string e;
    const UniValue r = rpc.call(ctx, "rescan", params(true), e);
    Check(r.isNull() && e.find("RESTORE_UNFENCED") != std::string::npos,
          "the handler REFUSES with RESTORE_UNFENCED (fail closed: the cursor cannot be fenced)");
    Check(ctx.km != nullptr, "the wallet stays unlocked (the refusal happens BEFORE adopt; nothing half-applied)");
    Check(!ctx.restore_fence_applied && !sfs::exists(ctx.fence_applied_path),
          "no fence marker was written (signing stays blocked for a restored wallet)");
    Check(ctx.recovered_height < 0 && !sfs::exists(ctx.recovered_path),
          "the recovery marker was NOT armed by a refused restore");
  }

  std::printf("\n[2] routine rescan (restore omitted) over the same unfenceable chain\n");
  {
    std::string e;
    const UniValue r = rpc.call(ctx, "rescan", params(std::nullopt), e);
    Check(!r.isNull() && e.empty(), "a routine rescan is NOT refused (it keeps the durable forward-only cursor)");
    bool refused = false;
    try {
      (void)ctx.signer->next_leaf_for(0, 0);
    } catch (const std::runtime_error& e) {
      refused = std::string(e.what()).find("leaf_index") != std::string::npos;
    }
    Check(refused, "an unindexed confirmed spend blocks leaf selection for that address");
    Check(!ctx.restore_fence_applied && !sfs::exists(ctx.fence_applied_path),
          "... but the fence marker is still NOT written while a spend is unfenceable");
    Check(ctx.recovered_height < 0, "... and a routine rescan never arms the recovery marker");
  }

  {
    std::string e;
    chain.mismatched_parent = true;
    const auto r = rpc.call(ctx, "rescan", params(true), e);
    Check(r.isNull() && e.find("CHAIN_SCAN_CHANGED") != std::string::npos && !ctx.restore_fence_applied,
          "discovery rejects an unlinked block even when the tip hash stays the same");
    chain.mismatched_parent = false;
  }

  std::printf("\n[3] the node now reports leaf_index=0 for that spend: restore=true succeeds and FENCES\n");
  {
    chain.blocks[1].txs[0].inputs[0].leaf_index = 0;
    {
      const OwnerRoot Y = fill(0x99);
      WTx st;
      st.txid = fill(0x04);
      WInput in;
      in.commitment = fill(0xC4);
      in.owner = Y;
      in.leaf_index = std::nullopt;
      st.inputs = {in};
      WBlock b2;
      b2.height = 2;
      b2.hash = fill(0xB2);
      b2.txs = {st};
      chain.blocks.push_back(b2);
    }
    std::string e;
    ctx.recovered_height = 0;
    specie::walletd::persist_recovered(ctx);
    chain.synced = false;
    Check(rpc.call(ctx, "rescan", params(true), e).isNull() && e.find("NODE_NOT_SYNCED") != std::string::npos,
          "an unsynced node cannot complete recovery");
    Check(!ctx.restore_fence_applied && !sfs::exists(ctx.fence_applied_path) && ctx.recovered_height == 0,
          "unsynced recovery leaves the pending state intact");

    // A background scan sees a prior spend before it reaches the chain tip.
    sfs::remove(ctx.recovered_path);
    sfs::remove(ctx.highwater_path);
    ctx.recovered_height = -1;
    ctx.provenance_unknown = false;
    ctx.vault_synced = false;
    tracker.scan_range(chain, 0, 1);
    specie::walletd::maybe_mark_recovery_pending(ctx);
    Check(ctx.provenance_unknown && ctx.recovered_height == -1 &&
              sfs::exists(specie::walletd::restore_pending_path(ctx)),
          "partial scan records state loss without starting the cooldown");
    specie::walletd::wallet_lock(ctx);
    Check(specie::walletd::wallet_unlock(ctx, PASS, err) && ctx.provenance_unknown && ctx.recovered_height == -1,
          "pending recovery survives a restart before the tip is reached");

    chain.synced = true;
    chain.network_known = false;
    Check(rpc.call(ctx, "rescan", params(true), e).isNull() && e.find("NODE_CHAIN_UNKNOWN") != std::string::npos &&
              !ctx.restore_fence_applied && !sfs::exists(ctx.fence_applied_path),
          "unknown network keeps recovery pending even on a synced node");
    chain.network_known = true;
    Check(!rpc.call(ctx, "rescan", params(std::nullopt), e).isNull() && e.empty(),
          "a routine scan can rediscover wallet coins");
    Check(!ctx.restore_fence_applied && !sfs::exists(ctx.fence_applied_path),
          "a routine scan cannot certify a pending recovery");
    chain.mempool_available = false;
    const auto previous_checkpoint = ctx.highwater.last_scanned_hash;
    Check(rpc.call(ctx, "rescan", params(true), e).isNull() && e.find("MEMPOOL_UNAVAILABLE") != std::string::npos &&
              !ctx.restore_fence_applied && !sfs::exists(ctx.fence_applied_path) &&
              ctx.highwater.last_scanned_hash == previous_checkpoint,
          "an incomplete recovery scan preserves the checkpoint and leaves signing pending");
    chain.mempool_available = true;
    chain.replace_tip_after_discovery = true;
    Check(rpc.call(ctx, "rescan", params(true), e).isNull() && e.find("RESTORE_TIP_CHANGED") != std::string::npos,
          "a replacement block at the same height requires a fresh recovery scan");
    Check(!ctx.restore_fence_applied && !sfs::exists(ctx.fence_applied_path), "a changed tip leaves signing pending");

    const UniValue r = rpc.call(ctx, "rescan", params(true), e);
    Check(
        !r.isNull() && e.empty(),
        "restore=true is accepted once every OWNED spend carries a leaf_index — a NON-owned spend without one does not block it");
    Check(ctx.km && ctx.km->tree_for(0, 0).cursor() == 1 + specie::wallet::TIER2_RESTORE_LEAF_STRIDE,
          "address-0 cursor fenced past on-chain leaf + Tier-2 safety stride (1 + 1024 = 1025)");
    Check(ctx.restore_fence_applied && sfs::exists(ctx.fence_applied_path),
          "the fence marker is written ONLY on a fully-fenced rescan");
    Check(ctx.recovered_height == 2 && sfs::exists(ctx.recovered_path),
          "the recovery marker is armed at the restore tip (2)");
    Check(r.isObject() && r["recovered_marker"].getInt<int64_t>() == 2 && r["tip"].getInt<int64_t>() == 2,
          "the result reports recovered_marker == tip == 2");
  }

  std::printf("\n[4] recovery height and idempotence of the Tier-2 stride\n");
  {
    WBlock b3;
    b3.height = 3;
    b3.hash = fill(0xB3);
    chain.blocks.push_back(b3);
    std::string e;
    (void)rpc.call(ctx, "rescan", params(true), e);
    Check(e.empty() && ctx.recovered_height == 2,
          "a restore-rescan at tip 3 keeps the marker at 2 (never un-protects coins minted since)");
    Check(ctx.km && ctx.km->tree_for(0, 0).cursor() == 1 + specie::wallet::TIER2_RESTORE_LEAF_STRIDE,
          "repeating restore=true is idempotent (does not burn another 1024 leaves)");
  }

  std::printf("\n[5] adopt_recovered throws mid-restore (tree persist fails): the handler must relock\n");
  {
    WTx sp;
    sp.txid = fill(0x03);
    WInput in;
    in.commitment = fill(0xC3);
    in.owner = R;
    in.leaf_index = 2000;
    sp.inputs = {in};
    WBlock b4;
    b4.height = 4;
    b4.hash = fill(0xB4);
    b4.txs = {sp};
    chain.blocks.push_back(b4);
    const sfs::path tree0 = dir / "keys" / "tree0";
    std::vector<uint8_t> tree0_bytes;
    {
      std::ifstream f(tree0, std::ios::binary);
      tree0_bytes.assign(std::istreambuf_iterator<char>(f), {});
    }
    Check(!tree0_bytes.empty(), "precondition — address 0's tree file exists to be substituted");
    sfs::remove(tree0);
    sfs::create_directory(tree0);
    std::string e;
    const UniValue r = rpc.call(ctx, "rescan", params(true), e);
    {
      std::error_code ec;
      sfs::remove(tree0 / ".." / "tree0.tmp", ec);
      sfs::remove(tree0, ec);
    }
    {
      std::ofstream f(tree0, std::ios::binary | std::ios::trunc);
      f.write(reinterpret_cast<const char*>(tree0_bytes.data()), tree0_bytes.size());
    }
    Check(r.isNull() && !e.empty() && e.find("RESTORE_UNFENCED") == std::string::npos,
          "the persist failure is surfaced as an error (not swallowed, not the unfenced refusal)");
    Check(ctx.km == nullptr, "the wallet is RELOCKED (poisoned): a half-fenced KeyManager can never sign");
    Check(specie::walletd::wallet_unlock(ctx, PASS, err) && ctx.km &&
              ctx.km->tree_for(0, 0).cursor() == 1 + specie::wallet::TIER2_RESTORE_LEAF_STRIDE,
          "a fresh unlock reloads the clean durable state (cursor still at 1025)");
    std::string e2;
    (void)rpc.call(ctx, "rescan", params(true), e2);
    Check(e2.empty() && ctx.km && ctx.km->tree_for(0, 0).cursor() >= 2001,
          "re-running the rescan with keys/ writable completes the fence (cursor >= 2001)");
  }

  {
    std::string e;
    WBlock paid;
    paid.height = chain.blocks.size();
    paid.hash = fill(0xC5);
    WTx payment;
    payment.txid = fill(0xD5);
    payment.outputs = {{70000, R, fill(0x15)}};
    paid.txs = {payment};
    const auto commitment = tracker.watch_invoice(70000, R, fill(0x15));
    chain.blocks.push_back(paid);
    auto scan = [&] { return rpc.call(ctx, "rescan", params(false), e); };
    Check(scan().isObject() && tracker.live_count(commitment) == 1 && tracker.invoices().at(0).paid,
          "routine rescan records a live payment and marks its invoice paid");
    const auto floor = ctx.highwater.high_water_for(0, 0);
    chain.blocks.back().hash = fill(0xE5);
    chain.blocks.back().txs.clear();
    Check(scan().isObject() && tracker.live_count(commitment) == 0 && !tracker.invoices().at(0).paid &&
              tracker.scanned_hash_at(paid.height) == chain.blocks.back().hash,
          "rescan drops an orphaned coin and clears its registered invoice at the replacement tip");
    Check(floor >= 2001 && ctx.highwater.high_water_for(0, 0) >= floor,
          "rebuilding the active chain keeps the durable signing floor");

    paid.height = chain.blocks.size();
    paid.hash = fill(0xB6);
    chain.blocks.push_back(paid);
    WBlock last;
    last.height = chain.blocks.size();
    last.hash = fill(0xB7);
    WTx spend;
    spend.txid = fill(0xD6);
    spend.inputs = {{commitment, R, LEAF_CAPACITY - 1}};
    last.txs = {spend};
    chain.blocks.push_back(last);
    Check(rpc.call(ctx, "rescan", params(true), e).isObject() && ctx.km && ctx.km->leaves_remaining_at(0, 0) == 0 &&
              ctx.highwater.high_water_for(0, 0) == LEAF_CAPACITY,
          "restore checkpoints an observed final leaf as an exhausted address");
    specie::walletd::wallet_lock(ctx);
    const bool reopened = specie::walletd::wallet_unlock(ctx, PASS, e);
    Check(reopened && ctx.km && ctx.km->tree_for(0, 0).root() == R && ctx.km->leaves_remaining_at(0, 0) == 0,
          "the persisted native tree retains its owner and terminal cursor after reopen");
    bool exhausted = false;
    if (reopened && ctx.signer) {
      try {
        (void)ctx.signer->next_leaf_for(0, 0);
      } catch (const LeafRangeExhausted&) {
        exhausted = true;
      }
    }
    Check(exhausted, "the reopened signer refuses a new spend from the exhausted address");
  }

  specie::walletd::wallet_lock(ctx);
  sfs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
