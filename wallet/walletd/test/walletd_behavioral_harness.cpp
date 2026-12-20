// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Behavioral scenario harness for the wallet spec appendix on binding map, vault and restore.
// These requirements concern the signer's I/O across crashes, merges and restores, so they are
// checked as scenarios rather than known-answer vectors. Uses the real ABI and a real walletd
// context. See walletd_binding_test and the vault test for the underlying mechanics.

#include "regtest_chain_client.hpp"
#include "specie/wallet/testutil/binding_trees.h"
#include "wallet_rpc.hpp"
#include "wallet_coins.hpp"
#include "seed_boot_policy.hpp"
#include <univalue.h>

#include "specie/wallet/abi.h"
#include "specie/wallet/at_rest.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/binding.h"
#include "specie/wallet/bip39.h"
#include "specie/wallet/highwater.h"
#include "specie/wallet/consts.h"
#include "specie/wallet/vault.h"

#include <unistd.h>

#include <array>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <functional>
#include <string>
#include <vector>

namespace fs = std::filesystem;
using namespace specie::wallet;
using specie::walletd::WalletContext;

namespace {
int g_fail = 0;
void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

std::array<uint8_t, 64> BIP39() {
  std::array<uint8_t, 64> s{};
  s.fill(0x24);
  return s;
}
Seed seed_for(const Path& p) {
  Seed s{};
  auto b = BIP39();
  specie_derive_seed(b.data(), 0, p.change, p.index, s.data());
  return s;
}
Msg mkdig(uint8_t b) {
  Msg m{};
  m[0] = b;
  m[1] = 0x33;
  return m;
}
ReplayBlob mkreplay(uint64_t fee) {
  ReplayBlob r;
  r.version = 1;
  r.fee_max = fee;
  Hash c{};
  c[0] = 0xC7;
  r.inputs.push_back(c);
  TxOut a;
  a.amount = 900;
  a.owner[0] = 0xA7;
  a.salt[0] = 0xB7;
  TxOut z;
  z.owner[0] = 0xD7;
  z.salt[0] = 0xE7;
  r.outputs = {a, z};
  return r;
}
void seal_seed(const std::string& path, const std::string& pass, const std::array<uint8_t, 64>& seed) {
  std::vector<uint8_t> payload{'S'};
  payload.insert(payload.end(), seed.begin(), seed.end());
  at_rest_write(path, pass, payload);
}
struct OnlineChain : public specie::wallet::test::RegtestChainClient {
  uint64_t get_base_fee() override { return 0; }
  bool node_network_synced() override { return true; }
  uint64_t node_prune_height() override { return 0; }
  uint64_t count = 2000;
  uint64_t get_block_count() override { return count; }
  Hash get_best_block_hash() override { return Hash{}; }
  WBlock get_block(uint64_t h) override {
    WBlock b;
    b.height = h;
    return b;
  }
  CoinStatus get_coin(const Hash&) override { return CoinStatus{}; }
};
OnlineChain g_online_chain;

WalletContext make_ctx(const fs::path& dir) {
  WalletContext ctx;
  ctx.net = Network::Regtest;
  ctx.seed_path = (dir / "seed.enc").string();
  ctx.keys_dir = (dir / "keys").string();
  ctx.binding_path = (dir / "bindings.dat").string();
  ctx.vault_path = (dir / "vault.bin").string();
  ctx.vault_location_path = (dir / "vault.location").string();
  ctx.vault_synced_path = (dir / "vault.synced").string();
  ctx.account = 0;
  return ctx;
}
}

int main() {
  fs::path dir = fs::temp_directory_path() / ("specie_appA_" + std::to_string(::getpid()));
  fs::remove_all(dir);
  fs::create_directories(dir / "keys");
  const std::string PASS = "correct horse";
  seal_seed((dir / "seed.enc").string(), PASS, BIP39());

  std::printf("App. A behavioral harness (wallet spec v0.24)\n");

  std::printf("\n[1] crash between bind and emit\n");
  {
    const std::string store = (dir / "s1.dat").string();
    const Path p{0, 0};
    const Msg d1 = mkdig(1), d2 = mkdig(2);
    const ReplayBlob rb = mkreplay(500);
    std::vector<uint8_t> sig;
    {
      test::SignerWithTrees s(seed_for, store);
      sig = s.bind_and_sign(p, d1, rb);
    }
    test::SignerWithTrees s2(seed_for, store);
    Check(s2.is_bound(p) && *s2.is_bound(p) == d1, "binding is durable across the crash");
    bool refused = false;
    try {
      s2.bind_and_sign(p, d2, rb);
    } catch (const AlreadyBoundToOther&) {
      refused = true;
    }
    Check(refused, "post-crash bind of a DIFFERENT dig -> AlreadyBoundToOther");
    Check(s2.resign(p) == sig, "post-crash resign == the original sigma");
  }

  std::printf("\n[2] vault merge conflict -> double-sign alarm + freeze + refuse\n");
  {
    auto ctx = make_ctx(dir);
    ctx.chain = &g_online_chain;
    std::string e;
    (void)specie::walletd::wallet_unlock(ctx, PASS, e);
    const OwnerRoot own = ctx.km->generate(0);
    const Path p{0, 0};
    const auto sig = ctx.signer->bind_and_sign(p, mkdig(1), mkreplay(500));
    (void)sig;
    VaultContent local;
    local.bindings = ctx.signer->bindings();
    VaultContent incoming;
    incoming.bindings[p] = Binding{mkdig(9), mkreplay(999)};
    const auto conflicts = Vault::merge(local, incoming);
    Check(conflicts.size() == 1, "merge flags the same-path/different-dig double-sign");
    Coin c;
    c.owner = own;
    c.commitment.fill(0xC1);
    const auto frozen = specie::walletd::conflicted_owner_coins({c}, *ctx.km, local.freezes.owners);
    Check(frozen.size() == 1 && frozen.contains(c.commitment), "every coin at the affected owner freezes");
    bool refused = false;
    try {
      ctx.signer->bind_and_sign(p, mkdig(9), mkreplay(999));
    } catch (const AlreadyBoundToOther&) {
      refused = true;
    }
    Check(refused, "the conflicted path refuses all further signing");
    specie::walletd::wallet_lock(ctx);
  }

  std::printf("\n[3] freshness gate (refuse new vs permit resign)\n");
  {
    const std::string store = (dir / "s3.dat").string();
    const Path pa{0, 0}, pb{0, 1};
    const ReplayBlob rb = mkreplay(500);
    test::SignerWithTrees s(seed_for, store);
    const auto sig = s.bind_and_sign(pa, mkdig(1), rb);
    bool stale = true;
    s.set_freshness([&] { return !stale; });
    bool gated = false;
    try {
      s.bind_and_sign(pb, mkdig(1), rb);
    } catch (const StaleFreshness&) {
      gated = true;
    }
    Check(gated, "a stale replica refuses a NEW binding (StaleFreshness)");
    Check(s.resign(pa) == sig, "resign of an EXISTING binding is freshness-exempt");
    const int64_t W = int64_t(FRESHNESS_WINDOW_W);
    Check(!specie::walletd::vault_replica_fresh(-1, 100), "predicate: never-synced -> not fresh");
    Check(specie::walletd::vault_replica_fresh(100, uint64_t(100 + W)), "predicate: within W -> fresh");
    Check(!specie::walletd::vault_replica_fresh(100, uint64_t(100 + W + 1)), "predicate: beyond W -> stale");
  }

  std::printf("\n[4] Tier-1 in-flight binding: broadcast vs never-broadcast -> identical\n");
  {
    const Path p{0, 0};
    const Msg d = mkdig(1);
    const ReplayBlob rb = mkreplay(700);
    std::vector<uint8_t> orig_sig;
    std::map<Path, Binding> vault;
    {
      test::SignerWithTrees s(seed_for, (dir / "s4o.dat").string());
      orig_sig = s.bind_and_sign(p, d, rb);
      vault = s.bindings();
    }
    auto restore_arm = [&](const std::string& arm) {
      test::SignerWithTrees s(seed_for, (dir / ("s4-" + arm + ".dat")).string());
      s.adopt_bindings(vault);
      Check(s.is_bound(p) && *s.is_bound(p) == d,
            arm == "broadcast" ? "arm A: restored wallet sees the in-flight binding"
                               : "arm B: restored wallet sees the in-flight binding");
      const auto rs = s.resign(p);
      Check(rs == orig_sig,
            arm == "broadcast" ? "arm A: RESIGNS the bound tx (byte-identical), not a new spend"
                               : "arm B: RESIGNS the bound tx (byte-identical), not a new spend");
      bool refused = false;
      try {
        s.bind_and_sign(p, mkdig(2), rb);
      } catch (const AlreadyBoundToOther&) {
        refused = true;
      }
      Check(refused,
            arm == "broadcast" ? "arm A: CANNOT build a new spend of those inputs"
                               : "arm B: CANNOT build a new spend of those inputs");
      return rs;
    };
    const auto a = restore_arm("broadcast");
    const auto b = restore_arm("neverbroadcast");
    Check(a == b, "both arms produce IDENTICAL behavior (indistinguishability is the property)");
  }

  std::printf("\n[5] Tier-2 full path: scan-and-quarantine + global cool-down\n");
  {
    auto ctx = make_ctx(dir);
    std::string e;
    (void)specie::walletd::wallet_unlock(ctx, PASS, e);
    ctx.vault_synced = false;
    ctx.recovered_height = 1000;
    Check(specie::walletd::restore_tier(ctx) == 2, "no synced vault -> Tier-2");
    Coin pre;
    pre.height = 1000;
    pre.owner = ctx.km->generate(0);
    pre.commitment.fill(0xA0);
    Check(specie::walletd::coin_quarantined(ctx, pre, 1000), "a pre-restore coin is quarantined at the restore tip");
    Check(specie::walletd::coin_quarantined(ctx, pre, 1000 + RECOVERY_SETTLE_BLOCKS - 1),
          "still quarantined within the cool-down");
    Check(!specie::walletd::coin_quarantined(ctx, pre, 1000 + RECOVERY_SETTLE_BLOCKS),
          "cleared only after the chain advances RECOVERY_SETTLE_BLOCKS");
    Check(!specie::walletd::coin_vault_cleared(ctx, pre), "Tier-2 clears nothing (no vault/index shortcut)");
    Coin post;
    post.height = 1001;
    post.owner.fill(0x5A);
    post.commitment.fill(0xA1);
    Check(!specie::walletd::coin_quarantined(ctx, post, 1001), "a post-restore coin is not quarantined");

    pre.amount = 500;
    post.amount = 300;
    {
      const auto s = specie::walletd::split_spendable(ctx, {pre, post}, 1000);
      Check(s.spendable == 800, "split: total depth-D spendable value = pre + post");
      Check(s.settling == 500, "split: the settling bucket == the quarantined (pre-restore) coin only");
      Check(s.spendable - s.settling == 300,
            "split: available (spendable - settling) == the post coin — NOT the settling value");
    }
    {
      const auto s = specie::walletd::split_spendable(ctx, {pre, post}, 1000 + RECOVERY_SETTLE_BLOCKS);
      Check(s.settling == 0 && s.spendable == 800,
            "split: after the cool-down clears, the settling coin self-heals into available");
    }
    specie::walletd::wallet_lock(ctx);
  }

  std::printf("\n[6] replay_blob wire reconstruction (byte-match up to the floating amount)\n");
  {
    const Path p{0, 0};
    const ReplayBlob rb = mkreplay(1234);
    test::SignerWithTrees s(seed_for, (dir / "s6.dat").string());
    s.bind_and_sign(p, mkdig(1), rb);
    const auto stored = s.replay_of(p);
    Check(stored.has_value() && *stored == rb, "the vault carries the replay_blob for the bound path");
    const auto bytes = stored->serialize();
    const auto back = ReplayBlob::deserialize(bytes);
    Check(back.has_value() && back->serialize() == bytes, "replay_blob re-serializes byte-identically");
    Check(back && back->version == 1 && back->fee_max == 1234 && back->inputs.size() == rb.inputs.size(),
          "fee_max + inputs reconstruct from the blob");
    Check(back && back->outputs.size() == rb.outputs.size(),
          "outputs reconstruct (recipient fixed; last output floats, amount re-realized at inclusion)");
  }

  std::printf("\n[7] demo seed.enc refused on a real network (regtest --passphrase datadir reused on mainnet)\n");
  {
    std::array<uint8_t, 64> demo{};
    specie::walletd::fill_demo_seed(demo.data(), demo.size());
    auto seal_demo = [&](const fs::path& d) {
      fs::create_directories(d / "keys");
      seal_seed((d / "seed.enc").string(), "pw", demo);
    };
    {
      fs::path d = dir / "h1_main";
      seal_demo(d);
      auto c = make_ctx(d);
      c.net = Network::Mainnet;
      std::string e;
      const bool ok = specie::walletd::wallet_unlock(c, "pw", e);
      Check(!ok && c.km == nullptr, "demo seed.enc on MAINNET -> unlock REFUSED (no signing wallet built)");
      Check(e.find("demo") != std::string::npos, "the refusal message names the PUBLIC demo seed");
      Check(specie::walletd::unlock_failure_is_demo_refusal(e),
            "the refusal is DEMO_SEED_REFUSED-tagged (limiter exempt: not a passphrase miss)");
    }
    {
      fs::path d = dir / "h1_reg";
      seal_demo(d);
      auto c = make_ctx(d);
      c.net = Network::Regtest;
      std::string e;
      const bool ok = specie::walletd::wallet_unlock(c, "pw", e);
      Check(ok && c.km != nullptr, "the SAME demo seed.enc on REGTEST -> unlock ALLOWED");
      specie::walletd::wallet_lock(c);
    }
    {
      fs::path d = dir / "h1_ins";
      seal_demo(d);
      auto c = make_ctx(d);
      c.net = Network::Mainnet;
      c.allow_insecure_seed = true;
      std::string e;
      const bool ok = specie::walletd::wallet_unlock(c, "pw", e);
      Check(ok && c.km != nullptr, "demo seed.enc on MAINNET + --i-know-this-is-insecure -> ALLOWED (escape hatch)");
      specie::walletd::wallet_lock(c);
    }
  }

  std::printf("\n[8] marker replay — one seed-MAC'd marker cannot be `cp`'d as another\n");
  {
    fs::path d = dir / "h2";
    fs::create_directories(d / "keys");
    seal_seed((d / "seed.enc").string(), PASS, BIP39());
    auto c = make_ctx(d);
    std::string e;
    c.recovered_path = (d / "recovered.marker").string();
    c.fence_applied_path = (d / "keys" / "fence.applied").string();
    Check(specie::walletd::wallet_unlock(c, PASS, e), "unlock (the seed MAC needs the seed)");

    c.recovered_height = 130;
    specie::walletd::persist_recovered(c);
    c.vault_sync_height = 203;
    specie::walletd::persist_vault_synced(c);
    specie::walletd::persist_fence_applied(c);
    specie::walletd::load_recovered(c);
    Check(c.recovered_height == 130, "genuine recovered.marker round-trips (RCVR magic + MAC)");
    specie::walletd::load_vault_synced(c);
    Check(c.vault_synced && c.vault_sync_height == 203, "genuine vault.synced round-trips (VSYN magic + MAC)");
    specie::walletd::load_fence_applied(c);
    Check(c.restore_fence_applied, "genuine fence.applied round-trips (FENC magic + MAC + '1')");

    auto cp = [](const std::string& from, const std::string& to) {
      fs::copy_file(from, to, fs::copy_options::overwrite_existing);
    };
    cp(c.recovered_path, c.fence_applied_path);
    specie::walletd::load_fence_applied(c);
    Check(!c.restore_fence_applied, "recovered.marker replayed as fence.applied is REJECTED (fence stays pending)");

    specie::walletd::persist_fence_applied(c);
    cp(c.fence_applied_path, c.vault_synced_path);
    specie::walletd::load_vault_synced(c);
    Check(!c.vault_synced, "fence.applied replayed as vault.synced is REJECTED (stays Tier-2)");

    cp(c.recovered_path, c.vault_synced_path);
    specie::walletd::load_vault_synced(c);
    Check(!c.vault_synced, "recovered.marker replayed as vault.synced is REJECTED");
    specie::walletd::persist_vault_synced(c);
    cp(c.vault_synced_path, c.recovered_path);
    specie::walletd::load_recovered(c);
    Check(c.recovered_height == -1, "vault.synced replayed as recovered.marker is REJECTED (-1, never restored)");
    cp(c.fence_applied_path, c.recovered_path);
    specie::walletd::load_recovered(c);
    Check(c.recovered_height == -1, "fence.applied replayed as recovered.marker is REJECTED");
    specie::walletd::persist_recovered(c);
    cp(c.vault_synced_path, c.fence_applied_path);
    specie::walletd::load_fence_applied(c);
    Check(!c.restore_fence_applied, "vault.synced replayed as fence.applied is REJECTED");

    specie::walletd::persist_fence_applied(c);
    {
      std::vector<uint8_t> raw;
      specie::wallet::read_file(c.fence_applied_path, raw);
      raw[8] = '0';
      std::ofstream(c.fence_applied_path, std::ios::binary)
          .write(reinterpret_cast<const char*>(raw.data()), raw.size());
    }
    specie::walletd::load_fence_applied(c);
    Check(!c.restore_fence_applied, "a fence.applied with a tampered payload (MAC now invalid) is REJECTED");
    specie::walletd::wallet_lock(c);
  }

  std::printf("\n[9] autoload of a wallet's own snapshot preserves its recovery tier and clock\n");
  {
    fs::path d = dir / "h2_autoload";
    fs::create_directories(d / "keys");
    seal_seed((d / "seed.enc").string(), PASS, BIP39());
    auto c = make_ctx(d);
    std::string e;
    c.recovered_path = (d / "recovered.marker").string();
    Check(specie::walletd::wallet_unlock(c, PASS, e), "first unlock");
    specie::walletd::autosave_vault(c);
    Check(fs::exists(c.vault_path), "a seed-sealed vault.bin was written");
    specie::walletd::wallet_lock(c);
    Check(specie::walletd::wallet_unlock(c, PASS, e), "second unlock (autoload runs)");
    Check(!c.vault_synced && !fs::exists(c.vault_synced_path), "own autoload leaves Tier-1 unarmed");
    specie::walletd::load_vault_synced(c);
    Check(!c.vault_synced && c.vault_sync_height == -1, "reloading preserves the unknown clock");
    specie::walletd::wallet_lock(c);
  }

  std::printf("\n[10] substitution (symlink/chmod/garbage) — absent == ENOENT only; unreadable fails CLOSED\n");
  {
    fs::path d = dir / "h3";
    fs::create_directories(d / "keys");
    seal_seed((d / "seed.enc").string(), PASS, BIP39());
    auto c = make_ctx(d);
    std::string e;
    c.highwater_path = (d / "keys" / "highwater").string();
    Check(specie::walletd::wallet_unlock(c, PASS, e), "unlock");
    auto seed_for = [&](const Path& p) { return c.km->derive_path_seed(p.change, p.index); };
    auto unlock_refused = [&](specie::walletd::WalletContext& w, std::string& err) {
      try {
        const bool ok = specie::walletd::wallet_unlock(w, PASS, err);
        return !ok && w.km == nullptr && !w.km_store;
      } catch (const std::exception& ex) {
        err = std::string("ESCAPED: ") + ex.what();
        return false;
      }
    };

    Check(!specie::walletd::trusted_highwater_present(c), "absent (ENOENT) highwater -> no trusted floor");
    specie::wallet::highwater_store(c.highwater_path, c.highwater, seed_for);
    Check(specie::walletd::trusted_highwater_present(c), "a genuine keyed highwater -> trusted floor present");
    fs::remove(c.highwater_path);
    fs::create_symlink("/dev/null", c.highwater_path);
    Check(fs::exists(c.highwater_path),
          "std::filesystem::exists() FOLLOWS the symlink and reports true — the old suppressed-guard oracle");
    Check(!specie::walletd::trusted_highwater_present(c),
          "highwater -> symlink(/dev/null) reads as NO trusted floor (the guard re-arms)");
    if (::geteuid() != 0) {
      fs::remove(c.highwater_path);
      specie::wallet::highwater_store(c.highwater_path, c.highwater, seed_for);
      fs::permissions(c.highwater_path, fs::perms::none);
      Check(fs::exists(c.highwater_path), "exists() reports a chmod-000 file as present");
      Check(!specie::walletd::trusted_highwater_present(c), "chmod-000 highwater reads as NO trusted floor");
      fs::permissions(c.highwater_path, fs::perms::owner_read | fs::perms::owner_write);
    } else {
      std::printf("  [skip] chmod-000 variant (running as root: permissions are not enforced)\n");
    }
    {
      std::ofstream(c.highwater_path, std::ios::binary | std::ios::trunc) << "garbage";
    }
    Check(
        fs::exists(c.highwater_path) && !specie::walletd::trusted_highwater_present(c),
        "garbage / bad-MAC highwater reads as NO trusted floor (exists() true, loader false — same disagreement, same fix)");

    specie::walletd::wallet_lock(c);

    {
      fs::path dt = dir / "h3t";
      fs::create_directories(dt / "keys");
      seal_seed((dt / "seed.enc").string(), PASS, BIP39());
      auto ct = make_ctx(dt);
      std::string et;
      Check(specie::walletd::wallet_unlock(ct, PASS, et), "unlock");
      (void)ct.km->branch_address(0);
      const fs::path tree0 = dt / "keys" / "tree0";
      Check(fs::exists(tree0) && !fs::is_symlink(tree0), "branch_address materialized a real tree0");
      specie::walletd::wallet_lock(ct);
      fs::remove(tree0);
      fs::create_symlink("/dev/null", tree0);
      bool refused = false;
      std::string msg;
      bool unlock_threw = false;
      bool ok = false;
      try {
        ok = specie::walletd::wallet_unlock(ct, PASS, et);
      } catch (const std::exception& ex) {
        unlock_threw = true;
        msg = ex.what();
      }
      Check(!unlock_threw,
            "wallet_unlock never lets the tree refusal ESCAPE (graceful return — no abort with the seed on the stack)");
      if (!ok) {
        refused = true;
        msg = et;
        Check(!ct.km_store, "a refused unlock leaves NO live seed behind (km_store reset — post-lock hygiene)");
      } else {
        try {
          (void)ct.km->branch_address(0);
        } catch (const std::exception& ex) {
          refused = true;
          msg = ex.what();
        }
      }
      Check(refused, "tree0 -> symlink(/dev/null): the tree loader REFUSES (no silent leaf-0 rebuild)");
      Check(msg.find("UNREADABLE") != std::string::npos, "the refusal names the UNREADABLE tree state");
      Check(fs::is_symlink(tree0),
            "tree0 is STILL the symlink — no fresh tree was written over it (a leaf-0 rebuild would have replaced it)");
      if (ct.km)
        specie::walletd::wallet_lock(ct);
    }

    {
      fs::path d2 = dir / "h3b";
      fs::create_directories(d2 / "keys");
      seal_seed((d2 / "seed.enc").string(), PASS, BIP39());
      auto c2 = make_ctx(d2);
      std::string e2;
      fs::create_symlink("/dev/null", c2.binding_path);
      Check(unlock_refused(c2, e2),
            "bindings.dat -> symlink(/dev/null): unlock is REFUSED (no empty/unfrozen binding map over it)");
      Check(e2.find("UNREADABLE") != std::string::npos, "the refusal names the UNREADABLE bind-once store");
    }

    {
      fs::path d3 = dir / "h3c";
      fs::create_directories(d3 / "keys");
      seal_seed((d3 / "seed.enc").string(), PASS, BIP39());
      auto c3 = make_ctx(d3);
      std::string e3;
      c3.highwater_path = (d3 / "keys" / "highwater").string();
      fs::create_symlink("/dev/null", c3.highwater_path);
      Check(unlock_refused(c3, e3), "keys/highwater -> symlink(/dev/null): unlock is REFUSED (no empty floor over it)");
      Check(e3.find("UNREADABLE") != std::string::npos, "the refusal names the UNREADABLE high-water");
    }
    {
      fs::path d4 = dir / "h3d";
      fs::create_directories(d4 / "keys");
      seal_seed((d4 / "seed.enc").string(), PASS, BIP39());
      auto c4 = make_ctx(d4);
      std::string e4;
      c4.used_path = (d4 / "used.dat").string();
      fs::create_symlink("/dev/null", c4.used_path);
      Check(unlock_refused(c4, e4), "used.dat -> symlink(/dev/null): unlock is REFUSED (no EMPTY freeze set over it)");
      Check(e4.find("UNREADABLE") != std::string::npos, "the refusal names the UNREADABLE used-coin freeze");
    }
    {
      fs::path d5 = dir / "h3e";
      fs::create_directories(d5 / "keys");
      seal_seed((d5 / "seed.enc").string(), PASS, BIP39());
      auto c5 = make_ctx(d5);
      std::string e5;
      fs::create_symlink("/dev/null", d5 / "keys" / "keychain");
      Check(
          unlock_refused(c5, e5),
          "keys/keychain -> symlink(/dev/null): unlock is REFUSED gracefully (caught at open; no escape; km_store reset)");
      Check(e5.find("UNREADABLE") != std::string::npos, "the refusal names the UNREADABLE keychain");
    }
  }

  std::printf(
      "\n[11] deleting recovered.marker must not silently disarm the fence / quarantine — provenance is attested\n");
  {
    auto gate_msg = [](specie::walletd::WalletContext& w) -> std::string {
      try {
        specie::walletd::require_sign_freshness(w, 100);
        return "";
      } catch (const UniValue& e) {
        return e["message"].get_str();
      } catch (...) {
        return "<non-UniValue throw>";
      }
    };
    auto has = [](const std::string& s, const char* k) { return s.find(k) != std::string::npos; };
    fs::path d = dir / "h4";
    fs::create_directories(d / "keys");
    seal_seed((d / "seed.enc").string(), PASS, BIP39());
    auto c = make_ctx(d);
    std::string e;
    c.recovered_path = (d / "recovered.marker").string();
    c.origin_fresh_path = (d / "keys" / "origin.fresh").string();
    {
      std::string ce;
      Check(specie::walletd::declare_wallet_creation(c, BIP39(), ce),
            "this context is a CREATED wallet (declared before its first unlock)");
    }
    c.fence_applied_path = (d / "keys" / "fence.applied").string();
    c.highwater_path = (d / "keys" / "highwater").string();

    Check(specie::walletd::wallet_unlock(c, PASS, e), "first unlock (keygen)");
    Check(fs::exists(c.origin_fresh_path), "first keygen wrote keys/origin.fresh — the positive fresh attestation");
    specie::walletd::load_recovered(c);
    Check(c.recovered_height == -1 && !c.provenance_unknown, "attested fresh -> never restored, provenance KNOWN");
    OnlineChain genesis;
    genesis.count = 1;
    c.chain = &genesis;
    Check(gate_msg(c).empty(), "a fresh, attested wallet is NOT sign-gated");

    c.recovered_height = 130;
    specie::walletd::persist_recovered(c);
    Check(!fs::exists(c.origin_fresh_path),
          "arming a restore REMOVES origin.fresh (a restored wallet never attests fresh)");
    specie::walletd::load_recovered(c);
    Check(c.recovered_height == 130 && !c.provenance_unknown, "restored -> recovered_height reloads (130)");
    Check(has(gate_msg(c), "RESTORE_FENCE_PENDING"), "the restored wallet is fence-gated");

    fs::remove(c.recovered_path);
    specie::walletd::load_recovered(c);
    Check(c.recovered_height == -1 && c.provenance_unknown,
          "rm recovered.marker -> provenance UNKNOWN (not 'never restored')");
    Check(has(gate_msg(c), "RESTORE_PROVENANCE_UNKNOWN"),
          "signing is REFUSED while provenance is unknown (fail closed)");
    specie::walletd::maybe_mark_recovery_pending(c);
    Check(c.recovered_height == -1 && c.provenance_unknown && !fs::exists(c.recovered_path),
          "background sync leaves recovery pending without assigning a height");
    Check(fs::exists(specie::walletd::restore_pending_path(c)), "pending recovery is durable");
    specie::walletd::wallet_lock(c);
    Check(specie::walletd::wallet_unlock(c, PASS, e), "restart after a partial scan");
    Check(c.recovered_height == -1 && has(gate_msg(c), "RESTORE_PROVENANCE_UNKNOWN"),
          "signing remains blocked after restarting with a pending scan");
    fs::remove(specie::walletd::restore_pending_path(c));
    {
      std::ofstream(c.origin_fresh_path, std::ios::binary | std::ios::trunc) << "1";
    }
    specie::walletd::load_recovered(c);
    Check(c.provenance_unknown, "a PLANTED bare origin.fresh (no seed MAC) does NOT attest fresh -> still UNKNOWN");
    specie::walletd::persist_fence_applied(c);
    fs::copy_file(c.fence_applied_path, c.origin_fresh_path, fs::copy_options::overwrite_existing);
    specie::walletd::load_recovered(c);
    Check(
        c.provenance_unknown,
        "a REPLAYED sibling marker (valid MAC, wrong magic) does NOT attest fresh (sibling-marker domain) -> still UNKNOWN");

    {
      auto c2 = make_ctx(d);
      c2.km = c.km;
      c2.recovered_path = (d / "none.marker").string();
      specie::walletd::load_recovered(c2);
      Check(c2.recovered_height == -1 && !c2.provenance_unknown,
            "no origin path configured (session-only) -> rule not applied, -1 as before");
    }
    specie::walletd::wallet_lock(c);

    {
      fs::path dg = dir / "h4g";
      fs::create_directories(dg / "keys");
      seal_seed((dg / "seed.enc").string(), PASS, BIP39());
      auto cg = make_ctx(dg);
      std::string eg;
      cg.recovered_path = (dg / "recovered.marker").string();
      cg.origin_fresh_path = (dg / "keys" / "origin.fresh").string();
      {
        std::string ce;
        Check(specie::walletd::declare_wallet_creation(cg, BIP39(), ce),
              "this context is a CREATED wallet (declared before its first unlock)");
      }
      cg.highwater_path = (dg / "keys" / "highwater").string();
      Check(specie::walletd::wallet_unlock(cg, PASS, eg), "unlock (keygen attests, bound to the initial highwater)");
      auto seed_for_g = [&](const Path& p) { return cg.km->derive_path_seed(p.change, p.index); };
      auto read_bytes = [](const std::string& p) {
        std::vector<uint8_t> v;
        specie::wallet::read_file(p, v);
        return v;
      };
      auto sync_to = [&](uint8_t tag, uint64_t h) {
        cg.highwater.last_scanned_height = h;
        cg.highwater.last_scanned_hash.fill(tag);
        specie::wallet::highwater_store(cg.highwater_path, cg.highwater, seed_for_g);
        specie::walletd::persist_origin_fresh(cg, false);
      };
      const std::vector<uint8_t> snapshot_early = read_bytes(cg.origin_fresh_path);
      sync_to(0xA1, 1000);
      const std::vector<uint8_t> snapshot_latest = read_bytes(cg.origin_fresh_path);
      specie::walletd::load_recovered(cg);
      Check(cg.recovered_height == -1 && !cg.provenance_unknown,
            "the CURRENT attestation (bound to the current highwater) reads fresh");
      cg.recovered_height = 1000;
      specie::walletd::persist_recovered(cg);
      Check(!fs::exists(cg.origin_fresh_path), "the restore removed origin.fresh");
      sync_to(0xB2, 1001);
      Check(!fs::exists(cg.origin_fresh_path), "an ARMED wallet never re-writes origin.fresh on sync");
      fs::remove(cg.recovered_path);
      {
        std::ofstream(cg.origin_fresh_path, std::ios::binary | std::ios::trunc)
            .write(reinterpret_cast<const char*>(snapshot_early.data()), snapshot_early.size());
      }
      specie::walletd::load_recovered(cg);
      Check(cg.provenance_unknown,
            "a replayed EARLY pre-restore snapshot binds a stale highwater hash -> UNKNOWN (fail closed), not 'fresh'");
      {
        std::ofstream(cg.origin_fresh_path, std::ios::binary | std::ios::trunc)
            .write(reinterpret_cast<const char*>(snapshot_latest.data()), snapshot_latest.size());
      }
      specie::walletd::load_recovered(cg);
      Check(cg.provenance_unknown,
            "the LATEST pre-restore snapshot, replayed after the next block, is stale too -> UNKNOWN");
      specie::wallet::highwater_store(cg.highwater_path,
                                      (cg.highwater.last_scanned_hash.fill(0xA1), cg.highwater),
                                      seed_for_g);
      cg.provenance_unknown = false;
      specie::walletd::load_recovered(cg);
      Check(!cg.provenance_unknown,
            "KNOWN DEFEAT (pinned): latest snapshot + highwater rolled back to match -> reads fresh (2-file rollback)");
      sync_to(0xC3, 1002);
      specie::walletd::load_recovered(cg);
      Check(
          !cg.provenance_unknown,
          "KNOWN DEFEAT (pinned): the next sync RE-BINDS and CEMENTS the replay — it does not close it (closed only by design A)");
      specie::walletd::wallet_lock(cg);
    }
    {
      fs::path dh = dir / "h4h";
      fs::create_directories(dh / "keys");
      seal_seed((dh / "seed.enc").string(), PASS, BIP39());
      auto ch = make_ctx(dh);
      std::string eh;
      ch.recovered_path = (dh / "recovered.marker").string();
      ch.origin_fresh_path = (dh / "keys" / "origin.fresh").string();
      {
        std::string ce;
        Check(specie::walletd::declare_wallet_creation(ch, BIP39(), ce),
              "this context is a CREATED wallet (declared before its first unlock)");
      }
      ch.highwater_path = (dh / "keys" / "highwater").string();
      Check(specie::walletd::wallet_unlock(ch, PASS, eh), "window: unlock");
      auto seed_for_h = [&](const Path& p) { return ch.km->derive_path_seed(p.change, p.index); };
      ch.highwater.last_scanned_height = 3000;
      ch.highwater.last_scanned_hash.fill(0xD4);
      specie::wallet::highwater_store(ch.highwater_path, ch.highwater, seed_for_h);
      specie::walletd::persist_origin_fresh(ch, false);
      std::vector<uint8_t> snap;
      specie::wallet::read_file(ch.origin_fresh_path, snap);
      ch.recovered_height = 3000;
      specie::walletd::persist_recovered(ch);
      fs::remove(ch.recovered_path);
      {
        std::ofstream(ch.origin_fresh_path, std::ios::binary | std::ios::trunc)
            .write(reinterpret_cast<const char*>(snap.data()), snap.size());
      }
      specie::walletd::load_recovered(ch);
      Check(
          !ch.provenance_unknown,
          "KNOWN WINDOW (pinned): same-tip restore + latest snapshot replayed before the next block -> hashes match -> reads fresh");
      ch.highwater.last_scanned_height = 3001;
      ch.highwater.last_scanned_hash.fill(0xE5);
      specie::wallet::highwater_store(ch.highwater_path, ch.highwater, seed_for_h);
      specie::walletd::persist_origin_fresh(ch, false);
      specie::walletd::load_recovered(ch);
      Check(
          !ch.provenance_unknown,
          "KNOWN WINDOW (pinned): the next sync cements it (closed only by design A: a per-write counter in highwater)");
      specie::walletd::wallet_lock(ch);
    }
  }

  std::printf(
      "\n[12] consolidationstatus on a LOCKED wallet refuses (RPC_WALLET_UNLOCK_NEEDED), never null-derefs km\n");
  {
    specie::walletd::WalletContext lw;
    bool refused = false;
    std::string msg;
    try {
      (void)specie::walletd::consolidation_status(lw);
    } catch (const UniValue& e) {
      refused = true;
      msg = e["message"].get_str();
    } catch (...) {
    }
    Check(refused && msg.find("locked") != std::string::npos,
          "locked wallet -> consolidation_status throws 'wallet is locked' (refused, no crash)");
  }

  std::printf(
      "\n[13] keychain regenerated over a restored datadir -> UNKNOWN, never fresh; import provenance durable before the seal\n");
  {
    fs::path d = dir / "h4c";
    fs::create_directories(d / "keys");
    seal_seed((d / "seed.enc").string(), PASS, BIP39());
    auto c = make_ctx(d);
    std::string e;
    c.recovered_path = (d / "recovered.marker").string();
    c.origin_fresh_path = (d / "keys" / "origin.fresh").string();
    {
      std::string ce;
      Check(specie::walletd::declare_wallet_creation(c, BIP39(), ce),
            "this context is a CREATED wallet (declared before its first unlock)");
    }
    c.highwater_path = (d / "keys" / "highwater").string();
    c.used_path = (d / "used.dat").string();
    c.fence_applied_path = (d / "keys" / "fence.applied").string();
    Check(specie::walletd::wallet_unlock(c, PASS, e), "first unlock (a fresh datadir: attested fresh)");
    Check(fs::exists(c.origin_fresh_path), "precondition: the fresh wallet carries an attestation");
    c.recovered_height = 130;
    specie::walletd::persist_recovered(c);
    Check(!fs::exists(c.origin_fresh_path) && fs::exists(c.recovered_path),
          "precondition: restored — marker present, attestation gone");
    specie::walletd::wallet_lock(c);
    for (const char* f : {"bindings.dat", "used.dat"})
      fs::remove(d / f);
    fs::remove(c.highwater_path);
    fs::remove(c.recovered_path);
    fs::remove(d / "keys" / "keychain");
    Check(!fs::exists(c.highwater_path) && !fs::exists(d / "bindings.dat") && fs::exists(c.seed_path),
          "precondition: the datadir is BARE — seed.enc only, plus the seed's regenerable trees");
    auto c2 = make_ctx(d);
    c2.recovered_path = c.recovered_path;
    c2.origin_fresh_path = c.origin_fresh_path;
    c2.highwater_path = c.highwater_path;
    c2.used_path = c.used_path;
    c2.fence_applied_path = c.fence_applied_path;
    Check(specie::walletd::wallet_unlock(c2, PASS, e),
          "a FRESH context unlocks after rm recovered.marker keys/keychain (the keychain regenerates)");
    Check(
        c2.provenance_unknown,
        "a keychain regenerated with NO creation record is provenance UNKNOWN — even on a BARE datadir (was: fresh, recovered_height -1)");
    Check(!fs::exists(c2.origin_fresh_path), "NO fresh attestation was written");
    std::string g;
    try {
      specie::walletd::require_sign_freshness(c2, 130);
    } catch (const UniValue& ex) {
      g = ex["message"].get_str();
    } catch (...) {
      g = "?";
    }
    Check(g.find("RESTORE_PROVENANCE_UNKNOWN") != std::string::npos,
          "signing is refused (fail closed) until a recovery scan re-establishes provenance");
    specie::walletd::wallet_lock(c2);

    fs::path d2 = dir / "h4c-new";
    fs::create_directories(d2 / "keys");
    seal_seed((d2 / "seed.enc").string(), PASS, BIP39());
    auto n = make_ctx(d2);
    n.recovered_path = (d2 / "recovered.marker").string();
    n.origin_fresh_path = (d2 / "keys" / "origin.fresh").string();
    n.highwater_path = (d2 / "keys" / "highwater").string();
    n.used_path = (d2 / "used.dat").string();
    {
      std::string ce;
      Check(specie::walletd::declare_wallet_creation(n, BIP39(), ce),
            "the control wallet is a DECLARED creation (as createwallet declares it)");
    }
    Check(specie::walletd::wallet_unlock(n, PASS, e) && !n.provenance_unknown && fs::exists(n.origin_fresh_path),
          "a DECLARED creation's first keygen is attested fresh (the honest path is intact)");
    specie::walletd::wallet_lock(n);

    fs::path d3 = dir / "h4c-import";
    fs::create_directories(d3 / "keys");
    auto im = make_ctx(d3);
    im.recovered_path = (d3 / "recovered.marker").string();
    im.origin_fresh_path = (d3 / "keys" / "origin.fresh").string();
    im.highwater_path = (d3 / "keys" / "highwater").string();
    im.used_path = (d3 / "used.dat").string();
    const std::string phrase = specie::wallet::bip39_generate(128);
    std::string ie;
    {
      bool okc = false;
      try {
        okc = specie::walletd::restore_from_mnemonic(im, phrase, PASS, ie, true, true);
      } catch (const UniValue& ex) {
        ie = ex["message"].isStr() ? ex["message"].get_str() : "?";
      } catch (const std::exception& ex) {
        ie = ex.what();
      }
      Check(okc && ie.empty(),
            "the import itself succeeds (no chain: the tip-accurate marker is deferred to the first sync)");
    }
    Check(
        fs::exists(specie::walletd::restore_pending_path(im)) || fs::exists(im.recovered_path),
        "the import recorded its restore intent durably (the pending sentinel; the MAC'd marker needs the seed and, with no chain, is not finalised)");
    Check(!fs::exists(im.origin_fresh_path), "an import never carries a fresh attestation");
    specie::walletd::wallet_lock(im);
    fs::remove(d3 / "keys" / "keychain");
    auto after = make_ctx(d3);
    after.recovered_path = im.recovered_path;
    after.origin_fresh_path = im.origin_fresh_path;
    after.highwater_path = im.highwater_path;
    after.used_path = im.used_path;
    Check(specie::walletd::wallet_unlock(after, PASS, e), "the next boot unlocks the imported seed");
    Check((after.recovered_height >= 0 || after.provenance_unknown) && !fs::exists(after.origin_fresh_path),
          "... and reads RESTORED or UNKNOWN (never fresh), with no fresh attestation written by the keygen path");
    specie::walletd::wallet_lock(after);

    fs::path d4 = dir / "h4c-ow";
    fs::create_directories(d4 / "keys");
    seal_seed((d4 / "seed.enc").string(), PASS, BIP39());
    auto o = make_ctx(d4);
    o.recovered_path = (d4 / "recovered.marker").string();
    o.origin_fresh_path = (d4 / "keys" / "origin.fresh").string();
    o.highwater_path = (d4 / "keys" / "highwater").string();
    o.used_path = (d4 / "used.dat").string();
    {
      std::string ce;
      (void)specie::walletd::declare_wallet_creation(o, BIP39(), ce);
    }
    Check(specie::walletd::wallet_unlock(o, PASS, e), "unlock (writes bindings.dat + the attestation)");
    specie::walletd::wallet_lock(o);
    Check(fs::exists(o.binding_path) || fs::exists(o.origin_fresh_path), "precondition: the datadir carries history");
    fs::remove(o.seed_path);
    std::string oe;
    const bool ok2 =
        specie::walletd::restore_from_mnemonic(o, specie::wallet::bip39_generate(128), PASS, oe, false, true);
    Check(
        !ok2 && oe.find("IMPORT_OVERWRITE_NOT_ARMED") != std::string::npos,
        "with seed.enc deleted but history present, an unarmed different-seed import is REFUSED (was: proceeded and wiped)");
    Check(fs::exists(o.binding_path) || fs::exists(o.origin_fresh_path), "... and the history was NOT wiped");

    fs::path d5 = dir / "h4c-intent";
    fs::create_directories(d5 / "keys");
    seal_seed((d5 / "seed.enc").string(), PASS, BIP39());
    auto r5 = make_ctx(d5);
    r5.recovered_path = (d5 / "recovered.marker").string();
    r5.origin_fresh_path = (d5 / "keys" / "origin.fresh").string();
    r5.highwater_path = (d5 / "keys" / "highwater").string();
    r5.used_path = (d5 / "used.dat").string();
    {
      std::string ce;
      (void)specie::walletd::declare_wallet_creation(r5, BIP39(), ce);
    }
    Check(specie::walletd::wallet_unlock(r5, PASS, e), "unlock the old wallet");
    r5.recovered_height = 77;
    specie::walletd::persist_recovered(r5);
    const bool had_bindings = fs::exists(r5.binding_path);
    specie::walletd::wallet_lock(r5);
    fs::create_directories(specie::walletd::restore_pending_path(r5));
    std::string e5;
    const bool ok5 =
        specie::walletd::restore_from_mnemonic(r5, specie::wallet::bip39_generate(128), PASS, e5, true, true);
    Check(!ok5 && e5.find("RESTORE_INTENT_FAILED") != std::string::npos, "the import fails at the intent write");
    Check(
        fs::exists(r5.recovered_path) && (fs::exists(r5.binding_path) == had_bindings) && fs::exists(r5.seed_path),
        "... and NOTHING was deleted (marker, bindings, seed.enc all intact) — the intent precedes the first deletion");
    fs::remove_all(specie::walletd::restore_pending_path(r5));
    auto r5b = make_ctx(d5);
    r5b.recovered_path = r5.recovered_path;
    r5b.origin_fresh_path = r5.origin_fresh_path;
    r5b.highwater_path = r5.highwater_path;
    r5b.used_path = r5.used_path;
    Check(specie::walletd::wallet_unlock(r5b, PASS, e) && r5b.recovered_height == 77 && !r5b.provenance_unknown,
          "the OLD seed still unlocks as RESTORED at its marker height (never fresh)");
    specie::walletd::wallet_lock(r5b);

    fs::path d6 = dir / "h4c-outlive";
    fs::create_directories(d6 / "keys");
    seal_seed((d6 / "seed.enc").string(), PASS, BIP39());
    auto r6 = make_ctx(d6);
    r6.recovered_path = (d6 / "recovered.marker").string();
    r6.origin_fresh_path = (d6 / "keys" / "origin.fresh").string();
    {
      std::string ce;
      (void)specie::walletd::declare_wallet_creation(r6, BIP39(), ce);
    }
    Check(specie::walletd::wallet_unlock(r6, PASS, e), "unlock");
    specie::wallet::atomic_write(specie::walletd::restore_pending_path(r6), std::vector<uint8_t>{'1'});
    fs::create_directories(r6.recovered_path);
    bool threw = false;
    try {
      r6.recovered_height = 5;
      specie::walletd::persist_recovered(r6);
    } catch (...) {
      threw = true;
    }
    Check(threw, "the marker write fails (injected)");
    Check(fs::exists(specie::walletd::restore_pending_path(r6)),
          "... and the sentinel SURVIVES it (deleted only after a successful marker write)");
    fs::remove_all(r6.recovered_path);
    specie::walletd::wallet_lock(r6);

    fs::path d7 = dir / "h4e";
    fs::create_directories(d7 / "keys");
    seal_seed((d7 / "seed.enc").string(), PASS, BIP39());
    auto p7 = make_ctx(d7);
    p7.recovered_path = (d7 / "recovered.marker").string();
    p7.origin_fresh_path = (d7 / "keys" / "origin.fresh").string();
    p7.highwater_path = (d7 / "keys" / "highwater").string();
    p7.used_path = (d7 / "used.dat").string();
    {
      std::string ce;
      (void)specie::walletd::declare_wallet_creation(p7, BIP39(), ce);
    }
    Check(specie::walletd::wallet_unlock(p7, PASS, e), "unlock (declared creation)");
    p7.recovered_height = 88;
    specie::walletd::persist_recovered(p7);
    specie::walletd::wallet_lock(p7);
    auto attack = [&](const char* label, std::function<void()> plant) {
      fs::remove(p7.recovered_path);
      fs::remove(d7 / "keys" / "keychain");
      fs::remove(p7.origin_fresh_path);
      fs::remove(specie::walletd::created_pending_path(p7));
      plant();
      Check(fs::exists(specie::walletd::created_pending_path(p7)),
            "precondition: the sentinel was actually planted (a silent declaration failure must never read as a pass)");
      auto v = make_ctx(d7);
      v.recovered_path = p7.recovered_path;
      v.origin_fresh_path = p7.origin_fresh_path;
      v.highwater_path = p7.highwater_path;
      v.used_path = p7.used_path;
      std::string ve;
      const bool ok = specie::walletd::wallet_unlock(v, PASS, ve);
      const bool unknown = ok && v.provenance_unknown && !fs::exists(v.origin_fresh_path);
      specie::walletd::wallet_lock(v);
      return unknown;
    };
    Check(
        attack("empty", [&] { std::ofstream(specie::walletd::created_pending_path(p7), std::ios::binary).put('1'); }),
        "a PLANTED empty origin.fresh.pending does NOT authorise freshness — UNKNOWN, no attestation (the round-2 hole)");
    Check(
        attack("wrong-seed",
               [&] {
                 std::array<uint8_t, 64> other{};
                 other.fill(0x99);
                 std::string ce2;
                 (void)specie::walletd::declare_wallet_creation(p7, other, ce2);
               }),
        "a sentinel MAC'd by a DIFFERENT seed does NOT verify under the installed seed — UNKNOWN (bound to the seed, not just well-formed)");
    {
      fs::path d7g = dir / "h4e-genuine";
      fs::create_directories(d7g / "keys");
      seal_seed((d7g / "seed.enc").string(), PASS, BIP39());
      auto g = make_ctx(d7g);
      g.recovered_path = (d7g / "recovered.marker").string();
      g.origin_fresh_path = (d7g / "keys" / "origin.fresh").string();
      g.highwater_path = (d7g / "keys" / "highwater").string();
      g.used_path = (d7g / "used.dat").string();
      std::string ce3;
      Check(specie::walletd::declare_wallet_creation(g, BIP39(), ce3), "creation declared on a pristine datadir");
      Check(
          specie::walletd::wallet_unlock(g, PASS, e) && !g.provenance_unknown && fs::exists(g.origin_fresh_path) &&
              !fs::exists(specie::walletd::created_pending_path(g)),
          "a record MAC'd under the INSTALLED seed, in the CREATION STATE, converts to a fresh attestation and is consumed (the honest creation path)");
      specie::walletd::wallet_lock(g);
    }

    fs::path d8 = dir / "h4f";
    fs::create_directories(d8 / "keys");
    seal_seed((d8 / "seed.enc").string(), PASS, BIP39());
    auto p8 = make_ctx(d8);
    p8.recovered_path = (d8 / "recovered.marker").string();
    p8.origin_fresh_path = (d8 / "keys" / "origin.fresh").string();
    p8.highwater_path = (d8 / "keys" / "highwater").string();
    p8.used_path = (d8 / "used.dat").string();
    {
      std::string ce;
      Check(specie::walletd::declare_wallet_creation(p8, BIP39(), ce), "authentic creation declared");
    }
    std::vector<uint8_t> saved;
    Check(specie::wallet::read_file(specie::walletd::created_pending_path(p8), saved) && !saved.empty(),
          "the attacker SAVES the authentic record before consumption");
    Check(specie::walletd::wallet_unlock(p8, PASS, e) && fs::exists(p8.origin_fresh_path) &&
              !fs::exists(specie::walletd::created_pending_path(p8)),
          "the first unlock converts and consumes it (attested fresh)");
    {
      auto sf = [&](const Path& q) { return p8.km->derive_path_seed(q.change, q.index); };
      p8.highwater.last_scanned_height = 40;
      p8.highwater.last_scanned_hash.fill(0x4F);
      specie::wallet::highwater_store(p8.highwater_path, p8.highwater, sf);
    }
    p8.recovered_height = 40;
    specie::walletd::persist_recovered(p8);
    specie::walletd::wallet_lock(p8);
    bool last_unlock_ok = false;
    std::string last_unlock_err;
    auto replay = [&](const char* label) {
      fs::remove(p8.recovered_path);
      fs::remove(d8 / "keys" / "keychain");
      fs::remove(p8.origin_fresh_path);
      {
        std::ofstream f(specie::walletd::created_pending_path(p8), std::ios::binary | std::ios::trunc);
        f.write(reinterpret_cast<const char*>(saved.data()), std::streamsize(saved.size()));
      }
      Check(fs::exists(specie::walletd::created_pending_path(p8)),
            "precondition: the saved record was replayed onto the datadir");
      auto v = make_ctx(d8);
      v.recovered_path = p8.recovered_path;
      v.origin_fresh_path = p8.origin_fresh_path;
      v.highwater_path = p8.highwater_path;
      v.used_path = p8.used_path;
      std::string ve;
      const bool ok = specie::walletd::wallet_unlock(v, PASS, ve);
      const bool closed =
          (ok && v.provenance_unknown && !fs::exists(v.origin_fresh_path)) || (!ok && !fs::exists(v.origin_fresh_path));
      last_unlock_ok = ok;
      last_unlock_err = ve;
      if (ok)
        specie::walletd::wallet_lock(v);
      return closed;
    };
    Check(
        replay("evidence present") && last_unlock_ok,
        "an authentic record replayed over a datadir with lifecycle evidence (bindings/highwater from use) does NOT convert — UNKNOWN, no attestation");
    fs::remove(p8.highwater_path);
    fs::create_directories(p8.highwater_path);
    Check(
        replay("evidence unreadable"),
        "with the highwater made UNREADABLE (a directory), the replay does NOT convert — fail closed (refused, no attestation); absence is ENOENT only");
    Check(!last_unlock_ok && !last_unlock_err.empty(),
          "... the unlock was REFUSED with an error (the loader, one gate earlier) — not silently treated as absent");
    fs::remove_all(p8.highwater_path);
    for (const char* f : {"bindings.dat", "used.dat"})
      fs::remove(d8 / f);
    fs::remove(p8.origin_fresh_path);
    const fs::path fp_dir = d8 / "keys" / "seed.fp";
    fs::remove(fp_dir);
    fs::create_directories(fp_dir);
    Check(
        replay("seed.fp unreadable, nothing else") && last_unlock_ok,
        "with every loader-read evidence erased and ONLY seed.fp made unreadable (a directory no loader touches), the replay STILL does not convert — the ENOENT-only creation-state rule is the sole gate here");
    fs::remove_all(fp_dir);
    specie::walletd::wallet_lock(p8);
  }

  std::printf("\n%s\n", g_fail == 0 ? "App. A HARNESS PASSED" : "App. A HARNESS FAILED");
  fs::remove_all(dir);
  return g_fail == 0 ? 0 : 1;
}
