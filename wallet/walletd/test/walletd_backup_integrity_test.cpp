// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Single-signer backup integrity, restore-marker network scope, Tier-2 cooldown, and disaster-spend floor checks.
#include "bbox_harness.hpp"
#include "wallet_scan.hpp"

using namespace specie::walletd;

struct IntegrityChain : FakeChain {
  std::map<uint64_t, WBlock> blocks;
  WBlock get_block(uint64_t height) override {
    const auto it = blocks.find(height);
    return it != blocks.end() ? it->second : FakeChain::get_block(height);
  }
};

static std::string coin_id(const WOutput& out) {
  Hash c{};
  specie_commit(out.amount, out.owner.data(), out.salt.data(), c.data());
  return hex({c.begin(), c.end()});
}

int main() {
  const auto base = sfs::temp_directory_path() / ("specie-backup-integrity-" + std::to_string(::getpid()));
  sfs::remove_all(base);
  std::array<uint8_t, 64> seed{};
  seed.fill(0x47);
  Rpc rpc;

  // 1. Restore markers are bound to their network.
  {
    IntegrityChain chain;
    Device w;
    w.setup("marker", base / "marker", seed, chain, rpc, "");
    if (!w.unlock())
      return 1;
    w.ctx.recovered_height = 50;
    persist_recovered(w.ctx);
    w.ctx.recovered_height = -1;
    w.ctx.net = Network::Mainnet;
    load_recovered(w.ctx);
    Check(w.ctx.recovered_height < 0, "a regtest restore marker is rejected on mainnet");
    w.ctx.net = Network::Regtest;
    load_recovered(w.ctx);
    Check(w.ctx.recovered_height == 50, "the restore marker loads cleanly on its own network");
    w.lock();
  }

  // 2-4. Failed backup save withholds broadcast; corrupt backup blocks save; offline backup folder blocks restart.
  {
    IntegrityChain chain;
    Device w;
    w.setup("writer", base / "writer", seed, chain, rpc, "");
    if (!w.unlock())
      return 1;
    const auto owner = w.ctx.km->active_receive_address();
    const WOutput c1{50'000'000, owner, mksalt(1), 0};
    const WOutput c2{50'000'000, owner, mksalt(2), 1};
    WBlock fund;
    fund.height = 5;
    fund.txs = {WTx{mksalt(10), false, {}, {c1, c2}}};
    chain.blocks[5] = fund;

    const auto backup_dir = base / "ext-backup";
    sfs::create_directories(backup_dir);
    std::string err;
    UniValue loc(UniValue::VARR);
    loc.push_back(backup_dir.string());
    loc.push_back(PASS);
    rpc.call(w.ctx, "vaultsetlocation", std::move(loc), err);
    Check(err.empty() && sfs::exists(w.ctx.vault_path), "configured external backup folder created: " + err);

    // Corrupt backup blocks save without overwriting the corrupt bytes.
    std::vector<uint8_t> good_bytes;
    Check(read_file(w.ctx.vault_path, good_bytes) && !good_bytes.empty(), "saved valid backup bytes");
    auto bad_bytes = good_bytes;
    bad_bytes.back() ^= 0xff;
    atomic_write(w.ctx.vault_path, bad_bytes);
    const int before_corrupt = chain.broadcasts;
    Check(!w.pay(err, coin_id(c1)) && chain.broadcasts == before_corrupt,
          "a corrupt configured backup blocks save and withholds broadcast: " + err);
    std::vector<uint8_t> after_corrupt;
    Check(read_file(w.ctx.vault_path, after_corrupt) && after_corrupt == bad_bytes,
          "corrupt backup bytes are preserved rather than overwritten");

    // Failed backup save (backup path unavailable) withholds broadcast.
    sfs::remove(w.ctx.vault_path);
    sfs::create_directory(w.ctx.vault_path);
    Check(!w.pay(err, coin_id(c2)) && chain.broadcasts == before_corrupt,
          "a failed backup write withholds broadcast: " + err);
    sfs::remove(w.ctx.vault_path);

    // Offline backup folder blocks restart.
    w.lock();
    sfs::remove_all(backup_dir);
    Device offline;
    offline.reopen("writer", base / "writer", chain, rpc, "");
    load_durable_state(offline.ctx);
    Check(!wallet_unlock(offline.ctx, PASS, err) && err.find("missing") != std::string::npos,
          "an offline configured backup folder blocks restart: " + err);

    // Restoring the folder and valid backup allows restart again.
    sfs::create_directories(backup_dir);
    atomic_write(w.ctx.vault_path, good_bytes);
    Device restored;
    restored.reopen("writer", base / "writer", chain, rpc, "");
    load_durable_state(restored.ctx);
    Check(restored.unlock(), "restoring the configured backup folder allows clean restart");
    restored.lock();
  }

  // 5 & 6. Tier-2 cooldown holds pre-restore coins while allowing post-restore coins, and a disaster-band
  // spend observed by an ordinary installation stops further ordinary signing on that address.
  {
    IntegrityChain chain;
    Device w;
    w.setup("tier2", base / "tier2", seed, chain, rpc, "");
    if (!w.unlock())
      return 1;
    const auto owner = w.ctx.km->active_receive_address();
    const WOutput pre{50'000'000, owner, mksalt(21), 0};
    WBlock b5;
    b5.height = 5;
    b5.txs = {WTx{mksalt(22), false, {}, {pre}}};
    chain.blocks[5] = b5;

    std::string err;
    UniValue scan(UniValue::VARR);
    scan.push_back(true);
    (void)rpc.call(w.ctx, "rescan", std::move(scan), err);
    Check(err.empty() && restore_tier(w.ctx) == 2 && w.ctx.recovered_height == int64_t(chain.count - 1),
          "Tier-2 restore scan succeeds: " + err);

    const uint64_t post_h = chain.count;
    const WOutput post{50'000'000, owner, mksalt(23), 1};
    const WOutput post2{50'000'000, owner, mksalt(27), 3};
    WBlock bpost;
    bpost.height = post_h;
    bpost.txs = {WTx{mksalt(24), false, {}, {post, post2}}};
    chain.blocks[post_h] = bpost;
    chain.count = post_h + 20;

    Check(!w.pay(err, coin_id(pre)) && err.find("COIN_SETTLING") != std::string::npos,
          "Tier-2 cooldown holds pre-restore coins during RECOVERY_SETTLE_BLOCKS: " + err);
    Check(w.pay(err, coin_id(post)), "post-restore coin spends during Tier-2 cooldown: " + err);

    // Advance past RECOVERY_SETTLE_BLOCKS and EXPIRY_DELTA_BLOCKS: pre-restore coin clears
    // settling (requiring explicit allow_recovery_risk=true) and sole-tree signing stays free
    // of StaleFreshness without a vault sync checkpoint.
    chain.count = post_h + EXPIRY_DELTA_BLOCKS + 10;
    const bool pre_without_arm = w.pay(err, coin_id(pre));
    Check(!pre_without_arm && err.find("RECOVERY_RISK_NOT_ARMED") != std::string::npos,
          "pre-restore coin clears COIN_SETTLING after cooldown and requires allow_recovery_risk: " + err);
    const bool post2_ok = w.pay(err, coin_id(post2));
    Check(post2_ok, "sole-tree installation spends past EXPIRY_DELTA without StaleFreshness: " + err);

    // Observe a disaster-band spend on the same address: surviving ordinary signer stops signing on it.
    const uint64_t dis_h = chain.count;
    const WOutput fresh{50'000'000, owner, mksalt(25), 2};
    WBlock bdis;
    bdis.height = dis_h;
    WInput dis_in;
    dis_in.owner = owner;
    dis_in.leaf_index = uint32_t(DISASTER_LEAF_BEGIN + 5);
    bdis.txs = {WTx{mksalt(26), false, {dis_in}, {fresh}}};
    chain.blocks[dis_h] = bdis;
    chain.count = dis_h + 10;
    Check(sync_logged(w.ctx) >= dis_h && w.ctx.highwater.high_water_for(0, 0) >= DISASTER_LEAF_BEGIN + 6,
          "observing a disaster-band spend raises the ordinary installation's floor into the disaster band");
    Check(!w.pay(err, coin_id(fresh)), "ordinary installation refuses fresh signing after observing disaster spend");
    w.lock();
  }

  sfs::remove_all(base);
  return g_fail ? 1 : 0;
}
