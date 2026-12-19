// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Durable leaf floors across wallet recovery, locked scans, and restarts.
#include "walletd_rescan_fixture.hpp"

int main() {
  Rpc rpc;
  std::printf("\n[6] Tier-2 0-onchain-spend stride vs Tier-1 vault-synced exact fence\n");
  {
    // (a) Vault-less Tier-2 restore on an address that received coins but has 0 confirmed spends.
    const sfs::path d6a = sfs::temp_directory_path() / ("specie-rescan-t2-0spend-" + std::to_string(::getpid()));
    ScriptedChain c6a;
    CoinTracker t6a;
    WalletContext w6a;
    init_wallet(d6a, c6a, t6a, w6a);
    std::string e6;
    Check(specie::walletd::wallet_unlock(w6a, PASS, e6), "t2-0spend: unlock");
    if (!w6a.km)
      return 1;
    const OwnerRoot R = w6a.km->active_root();
    WBlock b0;
    b0.height = 0;
    b0.hash = fill(0xD0);
    WTx fund;
    fund.txid = fill(0xE0);
    fund.coinbase = true;
    fund.outputs = {{100'000'000, R, fill(0xF0)}};
    b0.txs = {fund};

    sfs::copy_file(d6a / "keys/tree0", d6a / "before-fence");
    c6a.blocks.push_back(b0);
    std::string re;
    const UniValue res = rpc.call(w6a, "rescan", params(true), re);
    Check(!res.isNull() && re.empty(), "t2-0spend: restore=true succeeds");
    Check(w6a.km && w6a.km->tree_for(0, 0).cursor() == specie::wallet::TIER2_RESTORE_LEAF_STRIDE,
          "t2-0spend: touched address with 0 on-chain spends jumps to 1024 (clears expired txs)");
    specie::walletd::wallet_lock(w6a);
    sfs::copy_file(d6a / "before-fence", d6a / "keys/tree0", sfs::copy_options::overwrite_existing);
    w6a.highwater = {};
    t6a.reset();
    Check(specie::walletd::wallet_unlock(w6a, PASS, e6) && w6a.km->tree_for(0, 0).cursor() == 0 &&
              w6a.signer->next_leaf_for(0, 0) == TIER2_RESTORE_LEAF_STRIDE,
          "the durable restore fence survives reopening an older tree file");
    specie::walletd::wallet_lock(w6a);
    sfs::remove_all(d6a);

    // (b) Tier-1 (vault_synced) restore keeps the exact chain floor without burning 1024 leaves.
    const sfs::path d6b = sfs::temp_directory_path() / ("specie-rescan-t1-exact-" + std::to_string(::getpid()));
    ScriptedChain c6b;
    CoinTracker t6b;
    WalletContext w6b;
    init_wallet(d6b, c6b, t6b, w6b);
    Check(specie::walletd::wallet_unlock(w6b, PASS, e6), "t1-exact: unlock");
    w6b.vault_synced = true;
    c6b.blocks.push_back(b0);
    WBlock b1;
    b1.height = 1;
    b1.hash = fill(0xD1);
    WTx sp1;
    sp1.txid = fill(0xE1);
    WInput in1;
    in1.commitment = fill(0xC1);
    in1.owner = R;
    in1.leaf_index = 2;
    sp1.inputs = {in1};
    b1.txs = {sp1};
    c6b.blocks.push_back(b1);
    re.clear();
    const UniValue res1 = rpc.call(w6b, "rescan", params(true), re);
    Check(!res1.isNull() && re.empty(), "t1-exact: restore=true succeeds");
    Check(w6b.km && w6b.km->tree_for(0, 0).cursor() == 3,
          "t1-exact: vault-synced Tier-1 restore fences exactly to 2 + 1 = 3 (no stride burned)");
    specie::walletd::wallet_lock(w6b);
    auto later = b1;
    later.height = 2;
    later.hash = fill(0xD2);
    later.txs[0].inputs[0].leaf_index = 42;
    c6b.blocks.push_back(later);
    Check(specie::walletd::wallet_sync_tick(w6b, 0), "scan a skipped leaf while locked");
    Check(specie::walletd::wallet_unlock(w6b, PASS, e6) && w6b.signer->next_leaf_for(0, 0) == 43,
          "unlock checkpoints a leaf observed while locked at the same tip");
    later.height = 3;
    later.hash = fill(0xD3);
    later.txs[0].inputs[0].leaf_index = 50;
    c6b.blocks.push_back(later);
    sfs::rename(w6b.highwater_path, d6b / "previous-highwater");
    sfs::create_directory(w6b.highwater_path);
    (void)specie::walletd::wallet_sync_tick(w6b, 0);
    Check(w6b.highwater.high_water_for(0, 0) == 43,
          "a failed checkpoint leaves the previous high-water eligible for retry");
    sfs::remove(w6b.highwater_path);
    sfs::rename(d6b / "previous-highwater", w6b.highwater_path);
    w6b.sync_tick_next = {};
    Check(specie::walletd::wallet_sync_tick(w6b, 0) && w6b.highwater.high_water_for(0, 0) == 51,
          "ordinary sync checkpoints the highest observed leaf plus one");
    specie::walletd::wallet_lock(w6b);
    t6b.reset();
    w6b.highwater = {};
    Check(specie::walletd::wallet_unlock(w6b, PASS, e6) && w6b.km->tree_for(0, 0).cursor() == 3 &&
              w6b.signer->next_leaf_for(0, 0) == 51,
          "a reopened signer uses the durable chain floor before any new scan");
    (void)specie::walletd::enroll_device(w6b, "peer", 128);
    later.height = 4;
    later.hash = fill(0xD4);
    later.txs[0].inputs[0].leaf_index = 59;
    auto peer_input = later.txs[0].inputs[0];
    peer_input.leaf_index = LEAF_CAPACITY - 1;
    WTx peer_spend;
    peer_spend.txid = fill(0xE4);
    peer_spend.inputs = {peer_input};
    later.txs.push_back(peer_spend);
    c6b.blocks.push_back(later);
    Check(specie::walletd::wallet_sync_tick(w6b, 0) && w6b.signer->next_leaf_for(0, 0) == 60,
          "ordinary sync excludes a peer's higher leaf on the same address");
    Check(!rpc.call(w6b, "rescan", params(true), re).isNull() && w6b.km->tree_for(0, 0).cursor() == 60 &&
              w6b.highwater.high_water_for(0, 0) == 60,
          "recovery applies and checkpoints only this device's range");
    specie::walletd::wallet_lock(w6b);
    sfs::remove_all(d6b);
  }

  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
