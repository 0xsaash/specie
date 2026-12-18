// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the walletd glue for the bind-once signer and the vault.
// Checks that wallet_unlock builds the signer and derives the vault key, that bindings persist
// across lock/unlock so a frozen one-time key stays frozen, and that the live signer refuses a
// second digest on a bound key. Also checks that vault export/import round-trips, that a divergent
// replica raises a double-sign alarm, and that wallet_lock drops the signer and zeroizes the key.
// Runs in-process (no HTTP); XMSS key generation makes it slow.

#include "wallet_rpc.hpp"
#include <stdexcept>
#include <univalue.h>

#include "specie/wallet/at_rest.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/leaf_cursor.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/leaf_cursor.h"
#include "specie/wallet/bip39.h"
#include "specie/wallet/binding.h"
#include "specie/wallet/vault.h"
#include "specie/wallet/wallet_mac.h"

#include <unistd.h>

#include <array>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <set>
#include <set>
#include <string>
#include <vector>

namespace fs = std::filesystem;
using namespace specie::wallet;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

static void seal_seed(const std::string& path, const std::string& pass, const std::array<uint8_t, 64>& seed) {
  std::vector<uint8_t> payload{'S'};
  payload.insert(payload.end(), seed.begin(), seed.end());
  at_rest_write(path, pass, payload);
}

struct MempoolChain : public ChainClient {
  bool node_network_synced() override { return true; }
  uint64_t node_prune_height() override { return 0; }
  std::vector<WTx> mem;
  bool throw_mem = false;
  uint64_t get_block_count() override { return 2000; }
  Hash get_best_block_hash() override { return Hash{}; }
  WBlock get_block(uint64_t h) override {
    WBlock b;
    b.height = h;
    return b;
  }
  CoinStatus get_coin(const Hash&) override { return CoinStatus{}; }
  Hash broadcast(const std::vector<uint8_t>&) override { return Hash{}; }
  std::vector<WTx> get_mempool() override {
    if (throw_mem)
      throw std::runtime_error("no mempool RPC");
    return mem;
  }
};

static specie::walletd::WalletContext make_ctx(const fs::path& dir) {
  specie::walletd::WalletContext ctx;
  ctx.net = Network::Regtest;
  ctx.seed_path = (dir / "seed.enc").string();
  ctx.keys_dir = (dir / "keys").string();
  ctx.origin_fresh_path = (dir / "keys" / "origin.fresh").string();
  ctx.binding_path = (dir / "bindings.dat").string();
  ctx.vault_path = (dir / "vault.bin").string();
  ctx.vault_location_path = (dir / "vault.location").string();
  ctx.vault_synced_path = (dir / "vault.synced").string();
  ctx.account = 0;
  return ctx;
}

int main() {
  fs::path dir = fs::temp_directory_path() / ("specie_wdbind_" + std::to_string(::getpid()));
  fs::remove_all(dir);
  fs::create_directories(dir / "keys");
  std::array<uint8_t, 64> seed{};
  seed.fill(0x24);
  const std::string PASS = "correct horse";
  seal_seed((dir / "seed.enc").string(), PASS, seed);

  Msg dig1{};
  dig1.fill(0x71);
  Msg dig2{};
  dig2.fill(0x72);
  Path P{0, 0};

  {
    auto ctx = make_ctx(dir);
    std::string err;
    {
      std::string ce;
      Check(specie::walletd::declare_wallet_creation(ctx, seed, ce),
            "declare the wallet's creation before its first unlock");
    }
    Check(specie::walletd::wallet_unlock(ctx, PASS, err), "wallet_unlock succeeds");
    Check(ctx.signer != nullptr, "unlock builds the bind-once signer over km_store");
    Check(ctx.vault_key_ready, "unlock derives the vault key");
    Check(ctx.vault_key == derive_vault_key(seed), "vault_key == derive_vault_key(seed)");
    Check(ctx.signer->size() == 0, "no bindings yet");

    ReplayBlob rb;
    rb.version = 1;
    rb.fee_max = 1000;
    rb.inputs.push_back([] {
      Hash h{};
      h.fill(0x21);
      return h;
    }());
    TxOut o;
    o.owner.fill(0x31);
    o.salt.fill(0x41);
    rb.outputs.push_back(o);
    const std::vector<uint8_t> sig1 = ctx.signer->bind_and_sign(P, dig1, rb);
    Check(!sig1.empty() && ctx.signer->size() == 1, "bind_and_sign binds P and emits a sig");

    bool refused = false;
    try {
      ctx.signer->bind_and_sign(P, dig2, rb);
    } catch (const AlreadyBoundToOther&) {
      refused = true;
    }
    Check(refused, "the live signer refuses a second dig on a bound key");

    Check(ctx.signer->bind_and_sign(P, dig1, rb) == sig1, "same-dig resign is byte-identical");

    specie::walletd::wallet_lock(ctx);
    Check(ctx.signer == nullptr, "wallet_lock drops the signer");
    Check(!ctx.vault_key_ready, "wallet_lock clears the vault key");
  }

  std::vector<uint8_t> exported_blob;
  {
    auto ctx = make_ctx(dir);
    std::string err;
    if (!specie::walletd::wallet_unlock(ctx, PASS, err)) {
      std::fprintf(stderr, "re-unlock failed: %s\n", err.c_str());
      return 1;
    }
    Check(ctx.signer->size() == 1 && ctx.signer->is_bound(P).has_value(),
          "binding reloaded from bindings.dat (freeze survives restart)");
    Check(*ctx.signer->is_bound(P) == dig1, "reloaded binding maps P -> dig1");

    VaultContent vc;
    vc.bindings = ctx.signer->bindings();
    exported_blob = Vault::seal(ctx.vault_key, vc);
    Check(!exported_blob.empty(), "vaultexport: sealed the binding map");
    auto reopened = Vault::open(ctx.vault_key, exported_blob);
    Check(reopened && reopened->bindings.size() == 1, "the sealed blob reopens under the vault key");
    specie::walletd::wallet_lock(ctx);
  }

  {
    auto ctx = make_ctx(dir);
    std::string err;
    (void)specie::walletd::wallet_unlock(ctx, PASS, err);

    VaultContent incoming;
    Binding b;
    b.dig = dig2;
    b.replay.version = 1;
    b.replay.fee_max = 1000;
    b.replay.inputs.push_back([] {
      Hash h{};
      h.fill(0x21);
      return h;
    }());
    TxOut o;
    o.owner.fill(0x31);
    o.salt.fill(0x41);
    b.replay.outputs.push_back(o);
    incoming.bindings[P] = b;

    VaultContent local;
    local.bindings = ctx.signer->bindings();
    auto conflicts = Vault::merge(local, incoming);
    size_t added = ctx.signer->adopt_bindings(local.bindings);
    Check(conflicts.size() == 1 && conflicts[0].path == P, "merge flags the same-path/different-dig double-sign");
    Check(added == 0, "no new binding adopted (local kept)");
    Check(*ctx.signer->is_bound(P) == dig1, "the LOCAL binding (dig1) is never overwritten by the merge");

    VaultContent fresh;
    Binding b2;
    b2.dig.fill(0x99);
    b2.replay.version = 1;
    TxOut o2;
    o2.owner.fill(0x01);
    o2.salt.fill(0x02);
    b2.replay.outputs.push_back(o2);
    fresh.bindings[Path{1, 7}] = b2;
    VaultContent local2;
    local2.bindings = ctx.signer->bindings();
    auto c2 = Vault::merge(local2, fresh);
    size_t added2 = ctx.signer->adopt_bindings(local2.bindings);
    Check(c2.empty() && added2 == 1 && ctx.signer->is_bound(Path{1, 7}).has_value(),
          "a new-path replica merges by union (no conflict)");
    specie::walletd::wallet_lock(ctx);
  }

  {
    std::string err;
    auto ctxk = make_ctx(dir);
    (void)specie::walletd::wallet_unlock(ctxk, PASS, err);
    VaultContent vc;
    Binding b3;
    b3.dig.fill(0x33);
    b3.replay.version = 1;
    TxOut o;
    o.owner.fill(0x0a);
    o.salt.fill(0x0b);
    b3.replay.outputs.push_back(o);
    vc.bindings[Path{1, 99}] = b3;
    const std::vector<uint8_t> blob = Vault::seal(ctxk.vault_key, vc);
    specie::walletd::wallet_lock(ctxk);
    fs::remove((dir / "vault.synced").string());
    {
      std::ofstream f((dir / "vault.bin").string(), std::ios::binary);
      f.write(reinterpret_cast<const char*>(blob.data()), std::streamsize(blob.size()));
    }

    auto ctx2 = make_ctx(dir);
    (void)specie::walletd::wallet_unlock(ctx2, PASS, err);
    Check(ctx2.signer && ctx2.signer->is_bound(Path{1, 99}).has_value(),
          "unlock AUTO-LOADS a placed vault.bin (restore drops it in -> bindings merge)");
    Check(!ctx2.vault_synced, "autoload merges an unstamped backup without granting Tier-1");
    specie::walletd::wallet_lock(ctx2);

    fs::remove((dir / "vault.synced").string());
    {
      std::ofstream f((dir / "vault.bin").string(), std::ios::binary);
      f.write(reinterpret_cast<const char*>(blob.data()), std::streamsize(blob.size()));
    }
    auto ctx3 = make_ctx(dir);
    ctx3.recovered_height = 1000;
    (void)specie::walletd::wallet_unlock(ctx3, PASS, err);
    Check(ctx3.signer && ctx3.signer->is_bound(Path{1, 99}).has_value(),
          "restored wallet still MERGES the placed vault (bindings adopted)");
    Check(!ctx3.vault_synced,
          "restored wallet does NOT self-arm Tier-1 from autoload (was: cool-down defeated -> theft)");
    specie::walletd::wallet_lock(ctx3);
  }

  {
    std::string err;
    auto ctx = make_ctx(dir);
    (void)specie::walletd::wallet_unlock(ctx, PASS, err);
    std::array<uint8_t, 48> foreign_key = ctx.vault_key;
    foreign_key[0] ^= 0xFF;
    VaultContent fvc;
    Binding fb;
    fb.dig.fill(0x7e);
    fb.replay.version = 1;
    TxOut fo;
    fo.owner.fill(0x11);
    fo.salt.fill(0x22);
    fb.replay.outputs.push_back(fo);
    fvc.bindings[Path{0, 0, 1}] = fb;
    const std::vector<uint8_t> foreign_blob = Vault::seal(foreign_key, fvc);
    Check(!Vault::open(ctx.vault_key, foreign_blob).has_value(), "planted vault is undecryptable to us");
    std::vector<uint8_t> original;
    Check(read_file(ctx.vault_path, original), "read the original replica");
    {
      std::ofstream f(ctx.vault_path, std::ios::binary);
      f.write(reinterpret_cast<const char*>(foreign_blob.data()), std::streamsize(foreign_blob.size()));
    }

    specie::walletd::autosave_vault(ctx);

    auto readfile = [](const std::string& p) {
      std::ifstream f(p, std::ios::binary);
      return std::vector<uint8_t>((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
    };
    const std::vector<uint8_t> now = readfile(ctx.vault_path);
    Check(now == foreign_blob, "autosave leaves another seed's vault intact at its original path");
    atomic_write(ctx.vault_path, original);
    specie::walletd::wallet_lock(ctx);
  }

  {
    std::string err;
    auto ctx = make_ctx(dir);
    (void)specie::walletd::wallet_unlock(ctx, PASS, err);
    ctx.recovered_height = 1000;
    ctx.vault_synced = false;
    specie::walletd::autosave_vault(ctx);
    auto readfile = [](const std::string& p) {
      std::ifstream f(p, std::ios::binary);
      return std::vector<uint8_t>((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
    };
    const std::vector<uint8_t> own = readfile(ctx.vault_path);
    Check(specie::walletd::vault_is_own_replica(ctx, own), "the wallet recognizes its own autosave replica");
    Check(!specie::walletd::vault_authorizes_tier1(ctx, own),
          "restored wallet does NOT arm Tier-1 from its OWN replica (was: unsound self-vouch -> theft)");
    specie::walletd::autosave_vault(ctx);
    const std::vector<uint8_t> newer = readfile(ctx.vault_path);
    Check(newer != own, "second autosave produced a distinct replica (fresh nonce)");
    Check(specie::walletd::vault_is_own_replica(ctx, own),
          "an OLDER own replica is still recognized as self (the authenticated writer ID survives later writes)");
    Check(!specie::walletd::vault_authorizes_tier1(ctx, own),
          "restored wallet does NOT arm Tier-1 from an OLDER own replica (was: stale self-replica bypass -> theft)");
    Check(specie::walletd::vault_is_own_replica(ctx, newer), "the newest own replica is recognized too");
    VaultContent evc;
    Binding eb;
    eb.dig.fill(0x4e);
    eb.replay.version = 1;
    TxOut eo;
    eo.owner.fill(0x5f);
    eo.salt.fill(0x6a);
    eb.replay.outputs.push_back(eo);
    evc.bindings[Path{0, 0, 2}] = eb;
    const std::vector<uint8_t> external = Vault::seal(ctx.vault_key, evc);
    Check(!specie::walletd::vault_is_own_replica(ctx, external), "an external backup is NOT our replica");
    Check(!specie::walletd::vault_authorizes_tier1(ctx, external),
          "an external backup without a writer checkpoint cannot authorize Tier-1");
    ctx.recovered_height = -1;
    Check(!specie::walletd::vault_authorizes_tier1(ctx, own),
          "an own snapshot is recognized before any recovery marker exists");
    specie::walletd::wallet_lock(ctx);
    fs::remove(ctx.vault_path + ".self");
  }

  {
    const fs::path rd = fs::temp_directory_path() / ("specie_wdbind_n2_" + std::to_string(::getpid()));
    fs::remove_all(rd);
    fs::create_directories(rd / "keys");
    seal_seed((rd / "seed.enc").string(), PASS, seed);
    auto ctx = make_ctx(rd);
    ctx.recovered_path = (rd / "recovered.marker").string();
    MempoolChain chain;
    ctx.chain = &chain;
    Check(ctx.recovered_height == -1, "pre-restore: marker not armed");
    std::string err;
    const std::string PHRASE =
        "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";
    const bool ok = specie::walletd::restore_from_mnemonic(ctx, PHRASE, "newpass", err, true, true);
    Check(ok, "restore_from_mnemonic (different seed) succeeds");
    Check(ctx.recovered_height == 1999,
          "restore ARMS the marker at the tip on the restore event itself (was: -1 until rescan(restore=true))");
    specie::walletd::WalletContext w2;
    w2.recovered_path = ctx.recovered_path;
    specie::walletd::load_recovered(w2);
    Check(w2.recovered_height == 1999, "the restore-event marker is durable across restart");
    specie::walletd::wallet_lock(ctx);
    fs::remove_all(rd);
  }

  {
    auto ctx = make_ctx(dir);
    fs::remove(ctx.vault_synced_path);
    specie::walletd::load_vault_synced(ctx);
    Check(!ctx.vault_synced, "no marker => Tier-2 (vault_synced false)");
    {
      std::ofstream f(ctx.vault_synced_path);
      f << "1";
    }
    specie::walletd::load_vault_synced(ctx);
    Check(ctx.vault_synced, "marker present => Tier-1 (vault_synced true) across restart");
  }

  {
    auto ctx = make_ctx(dir);
    std::string e;
    (void)specie::walletd::wallet_unlock(ctx, PASS, e);
    OwnerRoot own = ctx.km->generate(0);
    auto pp = ctx.km->locate_owner(own);
    Check(pp && pp->first == 0 && pp->second == 0, "km locates the generated owner at (0,0)");
    Coin hit;
    hit.owner = own;
    hit.commitment.fill(0xC1);
    Coin other;
    other.owner.fill(0x9A);
    other.commitment.fill(0xC2);
    MergeConflict cf;
    cf.path = Path{0, 0, 5};
    cf.local = dig1;
    cf.incoming = dig2;
    auto frozen = specie::walletd::conflicted_owner_coins({hit, other}, *ctx.km, {cf});
    Check(frozen.size() == 1 && frozen[0] == hit.commitment,
          "a leaf-5 conflict at address (0,0) freezes that address's coin (any leaf forfeits the tree)");
    Check(specie::walletd::conflicted_owner_coins({hit, other}, *ctx.km, {}).empty(), "no conflicts -> nothing frozen");
    MergeConflict other_addr;
    other_addr.path = Path{0, 1, 5};
    other_addr.local = dig1;
    other_addr.incoming = dig2;
    Check(specie::walletd::conflicted_owner_coins({hit, other}, *ctx.km, {other_addr}).empty(),
          "a conflict at address (0,1) does NOT freeze the (0,0) coin (per-address, not branch-wide)");
    specie::walletd::wallet_lock(ctx);
  }

  {
    const int64_t W = int64_t(specie::wallet::FRESHNESS_WINDOW_W);
    Check(!specie::walletd::vault_replica_fresh(-1, 100), "never-synced replica -> NOT fresh (refuse new)");
    Check(specie::walletd::vault_replica_fresh(100, 100), "synced at the tip -> fresh");
    Check(specie::walletd::vault_replica_fresh(100, uint64_t(100 + W)), "exactly W blocks stale -> still fresh");
    Check(!specie::walletd::vault_replica_fresh(100, uint64_t(100 + W + 1)), "beyond W -> stale (refuse new)");
  }

  {
    auto ctx = make_ctx(dir);
    std::string e;
    (void)specie::walletd::wallet_unlock(ctx, PASS, e);
    OwnerRoot o2 = ctx.km->generate(2);
    Coin paid;
    paid.owner = o2;
    paid.commitment.fill(0xE1);
    Check(specie::walletd::allocation_gap({paid}, *ctx.km, 25) == 23, "gap = active - highest paid receive index");
    Check(specie::walletd::allocation_gap({}, *ctx.km, 5) == 6, "no paid coin -> gap = active + 1");
    specie::walletd::wallet_lock(ctx);
  }

  {
    auto ctx = make_ctx(dir);
    const auto cloud = dir / "cloud";
    fs::create_directories(cloud);
    std::string err;
    Check(specie::walletd::wallet_unlock(ctx, PASS, err), "open the wallet before testing legacy migration");
    auto seed_for = [&](const Path& p) { return ctx.km->derive_path_seed(p.change, p.index); };
    auto payload = Vault::encode_ranges(ctx.ranges, ctx.vault_sequences);
    std::vector<uint8_t> legacy{'S', 'P', 'C', 'R', 'N', 'G', 'E', '1'};
    legacy.insert(legacy.end(), payload.begin(), payload.end());
    wallet_mac_append(legacy, seed_for);
    atomic_write((dir / "keys" / "ranges.dat").string(), legacy);
    fs::copy_file(ctx.vault_path, cloud / "vault.bin");
    specie::walletd::wallet_lock(ctx);
    const auto folder = cloud.string();
    atomic_write(ctx.vault_location_path, {folder.begin(), folder.end()});
    Check(specie::walletd::wallet_unlock(ctx, PASS, err) &&
              fs::path(ctx.vault_path).parent_path() == fs::canonical(cloud) &&
              fs::path(ctx.vault_path).filename() != "vault.bin",
          "authenticated legacy backup migrated to a writer file");
    specie::walletd::wallet_lock(ctx);
    fs::rename(cloud, dir / "disconnected");
    auto offline = make_ctx(dir);
    Check(!specie::walletd::wallet_unlock(offline, PASS, err) && !offline.signer &&
              err.find(ctx.vault_path) != std::string::npos,
          "a missing configured backup directory blocks unlock");
    fs::rename(dir / "disconnected", cloud);
    Check(specie::walletd::wallet_unlock(offline, PASS, err) && offline.signer,
          "reconnecting the authenticated backup directory permits unlock");
    specie::walletd::wallet_lock(offline);
  }

  fs::remove_all(dir);
  {
    fs::create_directories(dir / "keys");
    auto ctx = make_ctx(dir);
    {
      std::ofstream f(ctx.vault_synced_path, std::ios::binary);
      f << "4200";
    }
    ctx.vault_sync_height = -1;
    specie::walletd::load_vault_synced(ctx);
    Check(ctx.vault_synced && ctx.vault_sync_height == 4200,
          "load_vault_synced reads the persisted HEIGHT (was: bare '1' -> -1 -> boot exemption)");
    Check(specie::walletd::vault_replica_fresh(4200, 4200 + specie::wallet::FRESHNESS_WINDOW_W),
          "replica within W of tip is FRESH");
    Check(!specie::walletd::vault_replica_fresh(4200, 4200 + specie::wallet::FRESHNESS_WINDOW_W + 1),
          "replica staler than W is REFUSED (the gate now actually bites after restart)");
    {
      std::ofstream f(ctx.vault_synced_path, std::ios::binary);
      f << "1";
    }
    ctx.vault_sync_height = 999;
    specie::walletd::load_vault_synced(ctx);
    Check(ctx.vault_synced && ctx.vault_sync_height == -1, "legacy '1' marker -> synced, height unknown");
  }

  {
    const fs::path d2 = fs::temp_directory_path() / ("specie_reimport_" + std::to_string(::getpid()));
    fs::remove_all(d2);
    fs::create_directories(d2 / "keys");
    const std::string mnem = bip39_generate(256);
    {
      std::vector<uint8_t> pl{'M'};
      pl.insert(pl.end(), mnem.begin(), mnem.end());
      at_rest_write((d2 / "seed.enc").string(), PASS, pl);
    }
    std::string err;
    auto c1 = make_ctx(d2);
    Check(specie::walletd::wallet_unlock(c1, PASS, err), "reimport: unlock the mnemonic wallet");
    Check(fs::exists((d2 / "keys" / "seed.fp").string()), "reimport: unlock backfilled the seed fingerprint");
    ReplayBlob rb;
    rb.version = 1;
    rb.fee_max = 500;
    rb.inputs.push_back([] {
      Hash h{};
      h.fill(0x5a);
      return h;
    }());
    TxOut o;
    o.owner.fill(0x6b);
    o.salt.fill(0x7c);
    rb.outputs.push_back(o);
    (void)c1.signer->bind_and_sign(P, dig1, rb);
    Check(fs::exists(c1.binding_path), "reimport: a bind wrote bindings.dat (the freeze)");
    specie::walletd::wallet_lock(c1);

    auto c2 = make_ctx(d2);
    Check(specie::walletd::restore_from_mnemonic(c2, mnem, PASS, err), "same-seed re-import unlocks");
    Check(c2.signer && c2.signer->is_bound(P).has_value(),
          "SAME-seed re-import PRESERVES the binding (was: wiped -> one-time key re-signable)");
    specie::walletd::wallet_lock(c2);

    std::string other = bip39_generate(256);
    {
      auto cX = make_ctx(d2);
      std::string e2;
      const bool refused = !specie::walletd::restore_from_mnemonic(cX, other, PASS, e2, false);
      Check(refused && e2.rfind("IMPORT_OVERWRITE_NOT_ARMED", 0) == 0,
            "different-seed import over an existing wallet is REFUSED without overwrite=true");
      Check(fs::exists((d2 / "seed.enc")) && fs::exists(c1.binding_path),
            "the refusal did NOT touch the existing wallet (seed.enc + bindings survive)");
    }
    {
      auto cM7 = make_ctx(d2);
      std::string e7;
      const bool refused7 = !specie::walletd::restore_from_mnemonic(cM7, other, PASS, e7, true, false);
      Check(refused7 && e7.rfind("SECOND_DEVICE_UNCONFIRMED", 0) == 0,
            "different-seed restore is REFUSED without sole_device=true (even with overwrite)");
    }
    auto c3 = make_ctx(d2);
    Check(specie::walletd::restore_from_mnemonic(c3, other, PASS, err, true, true),
          "different-seed import unlocks when overwrite=true + sole_device=true");
    Check(c3.signer && !c3.signer->is_bound(P).has_value(),
          "DIFFERENT-seed import WIPES the prior binding (correct: new keys, stale freeze)");
    std::fill(other.begin(), other.end(), 0);
    specie::walletd::wallet_lock(c3);
    fs::remove_all(d2);
  }

  {
    const fs::path d26 = fs::temp_directory_path() / ("specie_issue26_" + std::to_string(::getpid()));
    fs::remove_all(d26);
    fs::create_directories(d26 / "keys");
    const std::string mnemA = bip39_generate(256);
    {
      std::vector<uint8_t> pl{'M'};
      pl.insert(pl.end(), mnemA.begin(), mnemA.end());
      at_rest_write((d26 / "seed.enc").string(), PASS, pl);
    }
    auto with_hw = [&](const fs::path& dir) {
      auto c = make_ctx(dir);
      c.highwater_path = (dir / "keys" / "highwater").string();
      return c;
    };
    std::string err;
    {
      auto cA = with_hw(d26);
      Check(specie::walletd::wallet_unlock(cA, PASS, err), "unlock wallet A (highwater_path set)");
      ReplayBlob rb;
      rb.version = 1;
      rb.fee_max = 500;
      rb.inputs.push_back([] {
        Hash h{};
        h.fill(0x5a);
        return h;
      }());
      TxOut o;
      o.owner.fill(0x6b);
      o.salt.fill(0x7c);
      rb.outputs.push_back(o);
      (void)cA.signer->bind_and_sign(P, dig1, rb);
      Check(fs::exists(cA.highwater_path), "the sign wrote seed-A-keyed keys/highwater (used wallet)");
      specie::walletd::wallet_lock(cA);
    }
    std::string mnemB = bip39_generate(256);
    auto cB = with_hw(d26);
    const bool ok = specie::walletd::restore_from_mnemonic(cB, mnemB, PASS, err, true, true);
    Check(ok, "different-seed overwrite of a USED wallet SUCCEEDS");
    Check(!fs::exists(cB.highwater_path), "the stale seed-A keys/highwater was wiped with the seed");
    specie::walletd::wallet_lock(cB);
    auto cB2 = with_hw(d26);
    Check(specie::walletd::wallet_unlock(cB2, PASS, err),
          "the wallet unlocks cleanly after the overwrite (not bricked)");
    std::fill(mnemB.begin(), mnemB.end(), 0);
    specie::walletd::wallet_lock(cB2);
    fs::remove_all(d26);
  }

  {
    const fs::path d27 = fs::temp_directory_path() / ("specie_issue27_" + std::to_string(::getpid()));
    fs::remove_all(d27);
    fs::create_directories(d27 / "keys");
    const std::string mnem = bip39_generate(256);
    {
      std::vector<uint8_t> pl{'M'};
      pl.insert(pl.end(), mnem.begin(), mnem.end());
      at_rest_write((d27 / "seed.enc").string(), PASS, pl);
    }
    auto c = make_ctx(d27);
    c.recovered_path = (d27 / "recovered.marker").string();
    std::string err;
    Check(specie::walletd::wallet_unlock(c, PASS, err), "unlock (km available for the marker MAC)");
    auto seed_for = [&](const Path& p) { return c.km->derive_path_seed(p.change, p.index); };
    const auto put = [](const std::string& p, std::vector<uint8_t> b) {
      std::ofstream f(p, std::ios::binary | std::ios::trunc);
      f.write(reinterpret_cast<const char*>(b.data()), std::streamsize(b.size()));
    };

    specie::walletd::persist_vault_synced(c);
    specie::walletd::load_vault_synced(c);
    Check(c.vault_synced, "an AUTHENTIC (seed-MAC'd) vault.synced is honored (vault_synced=true)");
    put(c.vault_synced_path, std::vector<uint8_t>{'1'});
    specie::walletd::load_vault_synced(c);
    Check(!c.vault_synced, "a PLANTED unauthenticated vault.synced is IGNORED (no Tier-1 forgery)");

    c.recovered_height = 130;
    specie::walletd::persist_recovered(c);
    specie::walletd::load_recovered(c);
    Check(c.recovered_height == 130, "an AUTHENTIC recovered.marker reloads (130) when unlocked");
    put(c.recovered_path, std::vector<uint8_t>{'1', '3', '0'});
    specie::walletd::load_recovered(c);
    Check(c.recovered_height == -1, "a PLANTED unauthenticated recovered.marker is IGNORED (-1) when unlocked");

    specie::walletd::wallet_lock(c);
    fs::remove_all(d27);
  }

  {
    const fs::path d4 = fs::temp_directory_path() / ("specie_fpless_" + std::to_string(::getpid()));
    fs::remove_all(d4);
    fs::create_directories(d4 / "keys");
    const std::string mnem = bip39_generate(256);
    {
      std::vector<uint8_t> pl{'M'};
      pl.insert(pl.end(), mnem.begin(), mnem.end());
      at_rest_write((d4 / "seed.enc").string(), PASS, pl);
    }
    std::string err;
    auto a = make_ctx(d4);
    Check(specie::walletd::wallet_unlock(a, PASS, err), "fpless: unlock the mnemonic wallet");
    ReplayBlob rb;
    rb.version = 1;
    rb.fee_max = 500;
    rb.inputs.push_back([] {
      Hash h{};
      h.fill(0x5a);
      return h;
    }());
    TxOut o;
    o.owner.fill(0x6b);
    o.salt.fill(0x7c);
    rb.outputs.push_back(o);
    (void)a.signer->bind_and_sign(P, dig1, rb);
    Check(fs::exists(a.binding_path), "fpless: a bind wrote bindings.dat (the freeze)");
    specie::walletd::wallet_lock(a);
    fs::remove((d4 / "keys" / "seed.fp"));
    Check(!fs::exists((d4 / "keys" / "seed.fp").string()), "fpless: seed.fp deleted; bindings.dat kept");
    auto b = make_ctx(d4);
    Check(specie::walletd::restore_from_mnemonic(b, mnem, PASS, err), "fpless: same-seed re-import unlocks");
    Check(b.signer && b.signer->is_bound(P).has_value(),
          "fpless same-seed re-import PRESERVES the binding via bindings.dat fingerprint (was: fail-OPEN wipe)");
    specie::walletd::wallet_lock(b);
    fs::remove_all(d4);
  }

  {
    const fs::path d8 = fs::temp_directory_path() / ("specie_issue8_" + std::to_string(::getpid()));
    fs::remove_all(d8);
    fs::create_directories(d8 / "keys");
    const std::string mnem = bip39_generate(256);
    {
      std::vector<uint8_t> pl{'M'};
      pl.insert(pl.end(), mnem.begin(), mnem.end());
      at_rest_write((d8 / "seed.enc").string(), PASS, pl);
    }
    std::string err;
    auto a = make_ctx(d8);
    Check(specie::walletd::wallet_unlock(a, PASS, err), "unlock the mnemonic wallet");
    ReplayBlob rb;
    rb.version = 1;
    rb.fee_max = 500;
    rb.inputs.push_back([] {
      Hash h{};
      h.fill(0x5a);
      return h;
    }());
    TxOut o;
    o.owner.fill(0x6b);
    o.salt.fill(0x7c);
    rb.outputs.push_back(o);
    (void)a.signer->bind_and_sign(P, dig1, rb);
    Check(fs::exists(a.binding_path), "a bind wrote bindings.dat");
    specie::walletd::wallet_lock(a);
    {
      std::ofstream f((d8 / "keys" / "seed.fp").string(), std::ios::binary | std::ios::trunc);
      const char junk[] = "not-a-real-fingerprint-0123456789abcdef0123456789";
      f.write(junk, sizeof(junk) - 1);
    }
    auto b = make_ctx(d8);
    const bool ok = specie::walletd::restore_from_mnemonic(b, mnem, PASS, err);
    Check(ok, "same-seed re-import with a GARBAGE seed.fp is ADOPTED (not forced onto the destructive wipe)");
    Check(b.signer && b.signer->is_bound(P).has_value(), "the one-time-key freeze (binding) is PRESERVED");
    specie::walletd::wallet_lock(b);
    fs::remove_all(d8);
  }

  {
    const fs::path d29 = fs::temp_directory_path() / ("specie_issue29g_" + std::to_string(::getpid()));
    fs::remove_all(d29);
    fs::create_directories(d29 / "keys");
    const std::string mnem = bip39_generate(256);
    {
      std::vector<uint8_t> pl{'M'};
      pl.insert(pl.end(), mnem.begin(), mnem.end());
      at_rest_write((d29 / "seed.enc").string(), PASS, pl);
    }
    auto c = make_ctx(d29);
    c.fence_applied_path = (d29 / "keys" / "fence.applied").string();
    std::string err;
    {
      std::string ce;
      Bip39Seed cs = bip39_to_seed(mnem);
      Check(specie::walletd::declare_wallet_creation(c, cs, ce),
            "Issue29g: declare the wallet's creation (under its OWN mnemonic-derived seed) before its first unlock");
    }
    Check(specie::walletd::wallet_unlock(c, PASS, err), "Issue29g: unlock (km available for the marker MAC)");
    c.chain = nullptr;
    auto seed_for = [&](const Path& p) { return c.km->derive_path_seed(p.change, p.index); };
    const auto put = [](const std::string& p, std::vector<uint8_t> b) {
      std::ofstream f(p, std::ios::binary | std::ios::trunc);
      f.write(reinterpret_cast<const char*>(b.data()), std::streamsize(b.size()));
    };
    auto threw = [&]() {
      try {
        specie::walletd::require_sign_freshness(c, 100);
        return false;
      } catch (...) {
        return true;
      }
    };

    c.recovered_height = -1;
    c.restore_fence_applied = false;
    Check(!threw(), "Issue29g: a NON-restored wallet is not fence-gated");

    c.recovered_height = 100;
    c.restore_fence_applied = false;
    Check(threw(), "Issue29g: a restored wallet with NO fence marker is REFUSED (RESTORE_FENCE_PENDING)");

    specie::walletd::persist_fence_applied(c);
    specie::walletd::load_fence_applied(c);
    Check(c.restore_fence_applied, "Issue29g: an AUTHENTIC fence.applied marker loads as applied");
    Check(!threw(), "Issue29g: once fenced, the restored wallet is no longer gated");

    put(c.fence_applied_path, std::vector<uint8_t>{'1'});
    specie::walletd::load_fence_applied(c);
    Check(!c.restore_fence_applied, "Issue29g: a PLANTED unauthenticated fence.applied is IGNORED");
    Check(threw(), "Issue29g: with the forged marker ignored, a restored wallet is still REFUSED");

    c.chain = nullptr;
    specie::walletd::wallet_lock(c);
    fs::remove_all(d29);
  }

  {
    auto ctx = make_ctx(dir);
    ctx.chain = nullptr;
    ctx.recovered_height = 100;
    ctx.vault_synced = false;
    auto mktx = [](uint64_t h) {
      Tx t;
      TxIn in;
      in.coin.height = h;
      in.coin.owner.fill(0xD0);
      in.coin.commitment.fill(uint8_t(h));
      t.inputs.push_back(in);
      return t;
    };
    auto guarded_throws = [&](const Tx& t) {
      try {
        specie::walletd::guard_inputs_not_quarantined(ctx, t);
        return false;
      } catch (...) {
        return true;
      }
    };
    Check(guarded_throws(mktx(50)),
          "offline + pre-restore coin -> guard FAILS CLOSED (was: permissive -> one-time key re-signable)");
    std::string offmsg;
    try {
      specie::walletd::guard_inputs_not_quarantined(ctx, mktx(50));
    } catch (const UniValue& e) {
      offmsg = e["message"].get_str();
    } catch (...) {
    }
    Check(offmsg.find("COIN_SETTLING") != std::string::npos && offmsg.find("CANNOT be overridden") != std::string::npos,
          "offline quarantine error states it is un-armable (allow_recovery_risk can't override it)");
    Check(!guarded_throws(mktx(150)), "offline + post-restore coin -> allowed (not at risk)");
    ctx.recovered_height = -1;
    Check(!guarded_throws(mktx(50)), "offline + never-restored wallet -> allowed (no quarantine)");
  }

  {
    auto ctx = make_ctx(dir);
    ctx.recovered_height = 1000;
    ctx.vault_synced = false;
    auto mktx = [](uint64_t h) {
      Tx t;
      TxIn in;
      in.coin.height = h;
      in.coin.owner.fill(0xE0);
      t.inputs.push_back(in);
      return t;
    };
    auto guard_throws = [&](const Tx& t, bool armed) {
      try {
        specie::walletd::guard_withheld_risk(ctx, t, armed);
        return false;
      } catch (...) {
        return true;
      }
    };
    Check(guard_throws(mktx(500), false),
          "pre-restore coin, NOT armed -> REFUSED (was: signed with only a warning attached)");
    Check(!guard_throws(mktx(500), true),
          "pre-restore coin, allow_recovery_risk=true -> permitted (deliberate, on purpose)");
    Check(!guard_throws(mktx(1500), false), "post-restore coin -> permitted (no withheld risk)");
    ctx.recovered_height = -1;
    Check(!guard_throws(mktx(500), false), "never-restored wallet -> permitted (no withheld risk)");
  }

  {
    MempoolChain chain;
    auto ctx = make_ctx(dir);
    ctx.chain = &chain;
    ctx.recovered_height = 1000;
    ctx.vault_synced = false;
    Hash cC{};
    cC[0] = 0xC0;
    cC[1] = 0xDE;
    auto mktx = [&](const Hash& comm, uint64_t h) {
      Tx t;
      TxIn in;
      in.coin.commitment = comm;
      in.coin.height = h;
      in.coin.owner.fill(0xE1);
      t.inputs.push_back(in);
      return t;
    };
    auto guard_throws = [&](const Tx& t) {
      try {
        specie::walletd::guard_inputs_no_pending_spend(ctx, t);
        return false;
      } catch (...) {
        return true;
      }
    };
    auto put_mempool_spend = [&](const Hash& comm) {
      chain.mem.clear();
      WTx mt;
      WInput mi;
      mi.commitment = comm;
      mt.inputs.push_back(mi);
      chain.mem.push_back(mt);
    };

    put_mempool_spend(cC);
    Check(guard_throws(mktx(cC, 500)),
          "recovered coin with a VISIBLE mempool spend -> REFUSED (its key already signed)");
    Check(!guard_throws(mktx(cC, 1500)), "a post-restore coin -> allowed (not a recovered coin)");
    chain.mem.clear();
    Check(!guard_throws(mktx(cC, 500)), "recovered coin, mempool clean -> allowed (no visible spend)");
    chain.throw_mem = true;
    Check(!guard_throws(mktx(cC, 500)),
          "mempool UNQUERYABLE (the 99% case) -> allowed, NOT fail-closed (cool-down is the backstop)");
    chain.throw_mem = false;
    ctx.recovered_height = -1;
    put_mempool_spend(cC);
    Check(!guard_throws(mktx(cC, 500)),
          "never-restored wallet -> allowed (own spends covered by used.dat + binding map)");
  }

  {
    CoinTracker tracker;
    OwnerRoot O{};
    O[0] = 0xF1;
    tracker.watch_owner(O);
    auto fund = [&](uint64_t h, uint8_t sb) {
      WBlock b;
      b.height = h;
      WTx tx;
      tx.coinbase = false;
      WOutput o;
      o.amount = 1000000;
      o.owner = O;
      o.salt.fill(sb);
      tx.outputs.push_back(o);
      b.txs.push_back(tx);
      tracker.process_block(b);
    };
    fund(500, 0x01);
    fund(1500, 0x02);
    auto ctx = make_ctx(dir);
    ctx.tracker = &tracker;
    ctx.recovered_height = 1000;
    ctx.vault_synced = false;
    const uint64_t tip = 500000;
    const auto all = tracker.spendable(tip);
    const auto pool = specie::walletd::unattended_pool(ctx, tip);
    Check(all.size() == 2, "both coins are spendable (control: exclude_pending would keep both)");
    Check(pool.size() == 1 && pool[0].height == 1500,
          "unattended_pool DROPS the pre-restore withheld-risk coin (consolidate/bridge use safe coins only)");
  }

  {
    const fs::path de = fs::temp_directory_path() / ("specie_enroll_" + std::to_string(::getpid()));
    fs::remove_all(de);
    fs::create_directories(de / "keys");
    const std::string mnem = bip39_generate(256);
    {
      std::vector<uint8_t> pl{'M'};
      pl.insert(pl.end(), mnem.begin(), mnem.end());
      at_rest_write((de / "seed.enc").string(), PASS, pl);
    }
    std::string err;
    auto w = make_ctx(de);
    w.device_id = "device-A";
    Check(specie::walletd::wallet_unlock(w, PASS, err), "enroll: unlock (ranges auto-seed [0,LEAF_CAPACITY))");
    w.km->generate(1);
    w.km->tree_for(0, 1).skip_to(5000);
    Check(w.signer->next_leaf_for(0, 0) < 5000 && w.signer->next_leaf_for(0, 1) >= 5000,
          "enroll setup: index 0 fresh (<5000), retired index 1 cursor >= 5000");
    bool refused = false;
    try {
      specie::walletd::enroll_device(w, "device-C", LEAF_CAPACITY - 2536);
    } catch (...) {
      refused = true;
    }
    Check(refused, "enroll REFUSES a grant dipping below the RETIRED index's cursor (was: index-0-only allowed it)");
    std::vector<uint8_t> before_grant;
    Check(read_file(w.vault_path, before_grant), "save the original single-device replica");
    const auto grants = specie::walletd::enroll_device(w, "device-B", 1000);
    Check(grants.size() == 2 && grants[0].grantee.range.lo > 5000,
          "enroll: a safe grant carves both branches, slice ABOVE the retired cursor");
    std::vector<uint8_t> after_grant;
    Check(read_file(w.vault_path, after_grant), "successful grant reached the replica");
    const fs::path peer = de / "B";
    fs::create_directories(peer / "keys");
    fs::copy_file(de / "seed.enc", peer / "seed.enc");
    auto open_peer = [&] {
      auto b = make_ctx(peer);
      b.device_id = "device-B";
      return b;
    };
    auto b = open_peer();
    atomic_write(b.vault_path, after_grant);
    Check(specie::walletd::wallet_unlock(b, PASS, err), "open device B with its assigned ranges");
    if (!b.signer)
      return 1;
    for (const auto& g : grants)
      Check(b.signer->next_leaf_for(g.grantee.change, 0) == g.grantee.range.lo,
            "B starts at the lower end of its grant");
    specie::walletd::wallet_lock(b);
    fs::remove(b.vault_path);
    auto missing = open_peer();
    Check(!specie::walletd::wallet_unlock(missing, PASS, err) && !missing.signer,
          "an enrolled wallet stays locked with its replica missing");
    Check(!specie::walletd::restore_from_mnemonic(missing, mnem, PASS, err) && !missing.signer &&
              err.find(missing.vault_path) != std::string::npos,
          "same-seed import in the enrolled data directory still requires the configured vault");
    atomic_write(b.vault_path, {1, 2, 3});
    auto corrupt = open_peer();
    Check(!specie::walletd::wallet_unlock(corrupt, PASS, err) && !corrupt.signer,
          "an unauthenticated replica cannot authorize self-enrolment");
    atomic_write(b.vault_path, before_grant);
    auto stale = open_peer();
    Check(specie::walletd::wallet_unlock(stale, PASS, err), "merge an older authentic replica with local grants");
    if (!stale.signer)
      return 1;
    for (const auto& g : grants)
      Check(stale.signer->next_leaf_for(g.grantee.change, 0) == g.grantee.range.lo,
            "the stale replica cannot widen or erase B's assignment");
    const LeafRange slice{LEAF_CAPACITY - 50, LEAF_CAPACITY};
    VaultContent concurrent;
    concurrent.ranges = stale.ranges;
    concurrent.ranges.push_back({"device-C", 0, slice});
    atomic_write(stale.vault_path, Vault::seal(stale.vault_key, concurrent));
    std::string grant_error;
    try {
      specie::walletd::enroll_device(stale, "device-D", 50);
    } catch (const UniValue& e) {
      grant_error = e["message"].get_str();
    }
    Check(grant_error.find("recorded locally and in the vault") != std::string::npos &&
              grant_error.find("FROZEN") != std::string::npos,
          "a conflict discovered while saving enrolment reports that the claims were recorded and signing froze");
    auto recorded = [&](const std::vector<RangeRecord>& ranges) {
      std::set<uint32_t> branches;
      for (const auto& r : ranges)
        if (r.device_id == "device-D" && r.range.lo == slice.lo && r.range.hi == slice.hi)
          branches.insert(r.change);
      return branches == std::set<uint32_t>{0, 1};
    };
    std::vector<uint8_t> saved;
    Check(read_file(stale.vault_path, saved), "read the vault after the enrolment error");
    const auto replica = Vault::open(stale.vault_key, saved);
    Check(replica && recorded(replica->ranges), "the vault contains both grants after the enrolment error");
    specie::walletd::wallet_lock(stale);
    atomic_write(stale.vault_path, after_grant);
    auto reopened = open_peer();
    Check(specie::walletd::wallet_unlock(reopened, PASS, err) && reopened.signer,
          "reopen device B with a vault backup from before the enrolment conflict");
    if (!reopened.signer)
      return 1;
    Check(recorded(reopened.ranges) && specie::walletd::frozen_branches_of(reopened) == std::set<uint32_t>{0},
          "both grants survive restart and only the branch with the competing claim is frozen");
    bool signing_frozen = false;
    try {
      reopened.signer->next_leaf_for(0, 0);
    } catch (const std::runtime_error&) {
      signing_frozen = true;
    }
    Check(signing_frozen, "the reopened signer refuses a leaf on the frozen branch");
    Check(reopened.signer->next_leaf_for(1, 0) == grants[1].grantee.range.lo,
          "the reopened signer can still use its range on the unaffected branch");
    specie::walletd::wallet_lock(reopened);
    atomic_write((peer / "keys" / "ranges.dat").string(), {0});
    auto bad_local = open_peer();
    Check(!specie::walletd::wallet_unlock(bad_local, PASS, err) && !bad_local.signer,
          "a malformed local range record refuses signing even with a valid replica");
    fs::remove(w.vault_path);
    fs::create_directory(w.vault_path);
    bool write_refused = false;
    try {
      (void)specie::walletd::enroll_device(w, "device-D", 100);
    } catch (const std::exception&) {
      write_refused = true;
    }
    Check(write_refused && !w.signer, "failed grant replication returns no grant and locks the signer");
    specie::walletd::wallet_lock(w);
    fs::remove_all(de);
  }

  {
    using specie::wallet::RangeRecord;
    using specie::wallet::LeafRange;
    using specie::wallet::VaultContent;
    const fs::path dv = fs::temp_directory_path() / ("specie_vimport_" + std::to_string(::getpid()));
    fs::remove_all(dv);
    fs::create_directories(dv / "keys");
    const std::string mnem = bip39_generate(256);
    {
      std::vector<uint8_t> pl{'M'};
      pl.insert(pl.end(), mnem.begin(), mnem.end());
      at_rest_write((dv / "seed.enc").string(), PASS, pl);
    }
    std::string err;
    auto w = make_ctx(dv);
    w.device_id = "device-A";
    VaultContent initial;
    initial.ranges.push_back(RangeRecord{"device-A", 0, LeafRange{0, 30000}});
    initial.ranges.push_back(RangeRecord{"device-A", 1, LeafRange{0, 30000}});
    atomic_write(w.vault_path, Vault::seal(derive_vault_key(bip39_to_seed(mnem)), initial));
    Check(specie::walletd::wallet_unlock(w, PASS, err), "vimport: unlock with the assigned ranges");
    VaultContent disj;
    disj.ranges.push_back(RangeRecord{"device-B", 0, LeafRange{30000, LEAF_CAPACITY}});
    const auto vr1 = specie::walletd::import_vault(w, specie::wallet::Vault::seal(w.vault_key, disj));
    (void)vr1;
    bool has_peer = false;
    for (const auto& r : w.ranges)
      if (r.device_id == "device-B" && r.change == 0 && r.range.lo == 30000)
        has_peer = true;
    Check(has_peer, "vaultimport MERGES a disjoint peer range into w.ranges (union; handler wiring)");
    VaultContent ov;
    ov.ranges.push_back(RangeRecord{"device-C", 0, LeafRange{20000, 40000}});
    const auto vr2 = specie::walletd::import_vault(w, specie::wallet::Vault::seal(w.vault_key, ov));
    (void)vr2;
    size_t br0_claims = 0, br1_claims = 0;
    for (const auto& r : w.ranges)
      (r.change == 0 ? br0_claims : br1_claims)++;
    Check(br0_claims == 3 && br1_claims == 1,
          "vaultimport KEEPS every claim on an overlap (A, B, C on branch 0 = the evidence; none dropped)");
    Check(specie::walletd::frozen_branches_of(w) == std::set<uint32_t>{0}, "branch 0 is FROZEN, branch 1 is not");
    bool usable0 = false, usable1 = false;
    for (const auto& r : specie::walletd::usable_ranges(w))
      (r.change == 0 ? usable0 : usable1) = true;
    Check(!usable0 && usable1,
          "the usable set holds nothing on the frozen branch and keeps the other (spec: freeze the AFFECTED branch)");
    bool refused0 = false;
    try {
      (void)w.signer->next_leaf_for(0, 0);
    } catch (const specie::wallet::NoLeafRange&) {
      refused0 = true;
    }
    Check(refused0, "the signer refuses a leaf on the frozen branch (NoLeafRange through the live range callback)");
    Check(w.signer->next_leaf_for(1, 0) < 30000, "the signer still hands out leaves on the unfrozen branch");
    {
      std::vector<uint8_t> blob;
      Check(specie::wallet::read_file(w.vault_path, blob) && !blob.empty(), "vimport: replica autosaved");
      auto disk = specie::wallet::Vault::open(w.vault_key, blob);
      size_t disk_c = 0;
      if (disk)
        for (const auto& r : disk->ranges)
          if (r.device_id == "device-C")
            disk_c++;
      Check(disk && disk_c == 1, "the OVERLAPPING claim is in the on-disk replica (the freeze survives a restart)");
    }
    specie::walletd::wallet_lock(w);
    fs::remove_all(dv);
  }

  {
    const fs::path alarm_dir = dir / "save-conflict";
    fs::create_directories(alarm_dir / "keys");
    seal_seed((alarm_dir / "seed.enc").string(), PASS, seed);
    auto w = make_ctx(alarm_dir);
    w.device_id = "device-A";
    std::string err;
    Check(specie::walletd::wallet_unlock(w, PASS, err), "open wallet for write-merge");
    const Path bound{1, 0, 0};
    Binding local;
    local.dig = dig1;
    w.signer->adopt_bindings({{bound, local}});
    VaultContent peer;
    peer.ranges.push_back({"device-B", 0, {0, LEAF_CAPACITY}});
    peer.bindings[bound] = local;
    peer.bindings[bound].dig = dig2;
    specie::wallet::atomic_write(w.vault_path, Vault::seal(w.vault_key, peer));
    specie::walletd::autosave_vault(w);
    auto check_freezes = [&](auto& wallet) {
      Check(wallet.signer->frozen_branches() == std::set<uint32_t>{0}, "overlapping range freezes branch zero");
      Check(wallet.signer->owner_conflicted(1, 0), "different binding freezes the affected address tree");
      for (Path path : {Path{0, 2, 1}, Path{1, 0, 1}}) {
        bool refused = false;
        try {
          wallet.signer->next_leaf_for(path.change, path.index);
        } catch (const std::runtime_error&) {
          refused = true;
        }
        Check(refused, "no leaf can be selected on an alarmed tree");
        refused = false;
        try {
          wallet.signer->bind_and_sign(path, dig1, local.replay, true);
        } catch (const std::runtime_error&) {
          refused = true;
        }
        Check(refused && !wallet.signer->replay_of(path), "direct signing also refuses a new binding");
      }
      bool replay_refused = false;
      try {
        wallet.signer->resign(bound);
      } catch (const std::runtime_error&) {
        replay_refused = true;
      }
      Check(replay_refused, "an alarmed address cannot regenerate a signature");
      Check(wallet.signer->next_leaf_for(1, 1) == 0, "another address on the unaffected branch remains usable");
    };
    check_freezes(w);
    VaultContent old_replica;
    old_replica.ranges = w.ranges;
    specie::wallet::atomic_write(w.vault_path, Vault::seal(w.vault_key, old_replica));
    specie::walletd::wallet_lock(w);
    auto reopened = make_ctx(alarm_dir);
    reopened.device_id = w.device_id;
    Check(specie::walletd::wallet_unlock(reopened, PASS, err), "cold start with an older vault replica");
    check_freezes(reopened);
    specie::walletd::wallet_lock(reopened);
    fs::remove_all(alarm_dir);
  }

  std::printf(g_fail ? "FAILED (%d)\n" : "OK\n", g_fail);
  return g_fail ? 1 : 0;
}
