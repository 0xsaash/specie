// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests KeyManager: deterministic per-address roots, synchronous generate, pre-generate
// and rotate, persistence, and exhaustion-driven retirement of receive and change addresses.
// Also covers restore fences, hostile or tampered keychain and tree-cursor files (sealed body,
// keyed MAC, seed fingerprint, empty cursor fails closed), and crash-ordering of adopt_recovered.
// Mock-backed: generate() is synchronous, so the mock keygen returns in one call.

#include <unistd.h>

#include <algorithm>
#include <array>
#include <filesystem>
#include <fstream>
#include <string>
#include <vector>

#include "specie/wallet/testutil/tx_sign_rawleaf.h"
#include "test_util.h"
#include "specie/wallet/address.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/binding.h"
#include "specie/wallet/key_manager.h"
#include "specie/wallet/leaf_cursor.h"
#include "specie/wallet/sha256.h"
#include "specie/wallet/wallet_mac.h"

namespace fs = std::filesystem;
using namespace specie::wallet;

static Bip39Seed mkseed(uint8_t b) {
  Bip39Seed s{};
  s[0] = b;
  return s;
}
static bool is_zero(const OwnerRoot& o) {
  for (auto x : o)
    if (x)
      return false;
  return true;
}

int main() {
  fs::path base = fs::temp_directory_path() / ("ucw_km_" + std::to_string(::getpid()));
  fs::create_directories(base);
  const Bip39Seed SEED = mkseed(0x42);

  OwnerRoot owner0, owner1;

  {
    std::string d = (base / "a").string();
    fs::create_directories(d);
    KeyManager km = KeyManager::open(d, SEED, 0);
    owner0 = km.generate(0);
    CHECK(!is_zero(owner0));
    CHECK(km.active_index() == 0);
    CHECK(km.active_root() == owner0);

    OwnerRoot o1 = km.generate(1);
    owner1 = o1;
    CHECK(o1 != owner0);

    OwnerRoot o2 = km.generate(2);
    CHECK(!is_zero(o2));
    CHECK(o2 != owner0 && o2 != owner1);

    KeychainManifest man = km.export_manifest(Network::Regtest);
    CHECK(man.account == 0);
    CHECK(man.active_index == km.active_index());
    CHECK(man.roots.size() == 3);
    CHECK(man.roots[0].index == 0 && man.roots[0].owner == owner0);
    auto mback = deserialize_manifest(serialize_manifest(man));
    CHECK(mback.has_value());
    CHECK(mback && mback->roots.size() == 3 && mback->active_index == man.active_index);
  }

  {
    std::string d = (base / "b").string();
    fs::create_directories(d);
    KeyManager km = KeyManager::open(d, SEED, 0);
    CHECK(km.generate(0) == owner0);
    std::string d2 = (base / "c").string();
    fs::create_directories(d2);
    KeyManager km2 = KeyManager::open(d2, SEED, 1);
    CHECK(km2.generate(0) != owner0);
  }

  {
    std::string d = (base / "rot").string();
    fs::create_directories(d);
    {
      KeyManager km = KeyManager::open(d, SEED, 0);
      km.generate(0);
      CHECK(km.active_index() == 0);
      OwnerRoot nxt = km.pregenerate_next();
      CHECK(km.next_ready());
      CHECK(km.active_receive_address([] {}, true) == nxt);
      CHECK(km.active_index() == 1);
      CHECK(km.active_root() == nxt);
    }
    {
      KeyManager km = KeyManager::open(d, SEED, 0);
      CHECK(km.active_index() == 1);
      CHECK(km.has_root(0));
      CHECK(km.has_root(1));
    }
  }

  {
    std::string d = (base / "chg").string();
    fs::create_directories(d);
    OwnerRoot committed;
    {
      KeyManager km = KeyManager::open(d, SEED, 0);
      OwnerRoot recv = km.generate(0);
      OwnerRoot peek1 = km.peek_change_address();
      OwnerRoot peek2 = km.peek_change_address();
      CHECK(peek1 == peek2);
      CHECK(!is_zero(peek1) && peek1 != recv);
      CHECK(km.change_active_index() == 0);

      committed = km.commit_change_address();
      CHECK(committed == peek1);
      CHECK(km.change_active_index() == 0);
      CHECK(km.peek_change_address() == committed);

      Msg msg{};
      msg[0] = 7;
      auto sig = unsafe_sign_leaf0(km, committed, msg);
      CHECK(!sig.empty());
    }
    {
      KeyManager km = KeyManager::open(d, SEED, 0);
      CHECK(km.change_active_index() == 0);
      Msg msg{};
      msg[0] = 7;
      auto sig = unsafe_sign_leaf0(km, committed, msg);
      CHECK(!sig.empty());
    }
  }

  fs::remove_all(base);
  {
    const fs::path d2 = fs::temp_directory_path() / ("specie-km-fence-" + std::to_string(::getpid()));
    fs::remove_all(d2);
    fs::create_directories(d2);
    KeyManager km = KeyManager::open(d2.string(), SEED, 0);
    CHECK(km.tree_for(0, 0).cursor() == 0);
    CHECK_MSG(km.apply_leaf_fence(0, 0, 100), "fence advances the cursor forward");
    CHECK_MSG(km.tree_for(0, 0).cursor() == 100, "cursor is now fenced at 100");
    CHECK_MSG(!km.apply_leaf_fence(0, 0, 50), "a BACKWARD fence is ignored (stale backup cannot rewind)");
    CHECK_MSG(km.tree_for(0, 0).cursor() == 100, "cursor unchanged by the backward fence");
    KeyManager km2 = KeyManager::open(d2.string(), SEED, 0);
    CHECK_MSG(km2.tree_for(0, 0).cursor() == 100, "the fence survives restart (persisted BDS state)");

    {
      const std::string tp = d2.string() + "/tree0";
      std::vector<uint8_t> raw;
      {
        std::ifstream f(tp, std::ios::binary);
        raw.assign(std::istreambuf_iterator<char>(f), std::istreambuf_iterator<char>());
      }
      CHECK_MSG(!raw.empty() && raw.size() > 8 + 32, "tree0 cursor file exists and is framed");
      raw.back() ^= 0x01;
      {
        std::ofstream f(tp, std::ios::binary | std::ios::trunc);
        f.write(reinterpret_cast<const char*>(raw.data()), std::streamsize(raw.size()));
      }
      KeyManager km3 = KeyManager::open(d2.string(), SEED, 0);
      bool threw = false;
      try {
        (void)km3.tree_for(0, 0);
      } catch (const std::exception&) {
        threw = true;
      }
      CHECK_MSG(threw, "a tree cursor file with a broken MAC is REJECTED on reload (was: no trailer -> trusted)");
    }
    fs::remove_all(d2);
  }

  {
    const fs::path d3 = fs::temp_directory_path() / ("specie-km-retire-" + std::to_string(::getpid()));
    fs::remove_all(d3);
    fs::create_directories(d3);
    KeyManager km = KeyManager::open(d3.string(), SEED, 0);
    const OwnerRoot a0 = km.active_receive_address();
    CHECK_MSG(km.active_index() == 0, "fresh wallet: active receive index is 0");
    CHECK_MSG(km.active_receive_address() == a0 && km.active_index() == 0,
              "a non-exhausted address is STABLE across calls (reusable)");

    CHECK(km.apply_leaf_fence(0, 0, SWEEP_LEAF_BEGIN));
    CHECK_MSG(km.leaves_remaining_at(0, 0) == LEAF_CAPACITY - SWEEP_LEAF_BEGIN,
              "address 0 is now at its reserve boundary");

    bool checked_receipt = false;
    const OwnerRoot a1 = km.active_receive_address([&] { checked_receipt = true; });
    CHECK_MSG(checked_receipt, "reserve retirement checks receipt evidence before advancing");
    CHECK_MSG(km.active_index() == 1, "at the reserve boundary the active index ADVANCES (retire)");
    CHECK_MSG(a1 != a0, "the retired address is replaced by a DIFFERENT (fresh) address");
    CHECK_MSG(km.active_receive_address() == a1 && km.active_index() == 1,
              "the fresh address is stable (full capacity -> no immediate re-retire)");
    CHECK_MSG(km.leaves_remaining_at(0, 1) == LEAF_CAPACITY, "the fresh tree has all 2^16 leaves");
    CHECK_MSG(km.leaves_remaining_at(0, 0) == LEAF_CAPACITY - SWEEP_LEAF_BEGIN,
              "the retired address keeps its reserve leaves (for sweeping its own coins out)");

    KeyManager km2 = KeyManager::open(d3.string(), SEED, 0);
    CHECK_MSG(km2.active_index() == 1, "the retirement (advanced active index) survives restart");
    CHECK_MSG(km2.active_receive_address() == a1, "and still returns the fresh address");
    fs::remove_all(d3);
  }

  {
    const fs::path dc = base / "chg-retire";
    fs::create_directories(dc);
    KeyManager km = KeyManager::open(dc.string(), SEED, 0);
    const OwnerRoot c0 = km.commit_change_address();
    CHECK_MSG(km.change_active_index() == 0, "fresh wallet: change active index is 0");
    CHECK_MSG(km.peek_change_address() == c0, "peek == commit while the change address is not exhausted");
    CHECK(km.apply_leaf_fence(1, 0, SWEEP_LEAF_BEGIN));
    const OwnerRoot c1 = km.commit_change_address();
    CHECK_MSG(km.change_active_index() == 1, "the change branch RETIRES at the reserve (was: terminal)");
    CHECK_MSG(c1 != c0, "the retired change address is replaced by a fresh one");
    CHECK_MSG(km.peek_change_address() == c1, "peek previews the fresh change address, agreeing with commit");
    fs::remove_all(dc);
  }

  {
    const fs::path d = base / "alloc";
    fs::create_directories(d);
    KeyManager km = KeyManager::open(d.string(), SEED, 0);
    km.generate(0);
    km.generate(1);
    km.generate(2);
    auto ix = km.allocated_indices(0);
    std::sort(ix.begin(), ix.end());
    CHECK_MSG(ix.size() == 3 && ix[0] == 0 && ix[1] == 1 && ix[2] == 2,
              "allocated_indices(receive) lists all allocated indices (enrollment floor = max over these)");
    CHECK_MSG(km.allocated_indices(1).empty(), "no change indices allocated yet");
    fs::remove_all(d);
  }

  {
    const fs::path d = base / "oob";
    fs::create_directories(d);
    KeyManager km = KeyManager::open(d.string(), SEED, 0);
    std::vector<uint8_t> raw;
    {
      std::ifstream in((d / "keychain").string(), std::ios::binary);
      raw.assign(std::istreambuf_iterator<char>(in), std::istreambuf_iterator<char>());
    }
    CHECK_MSG(raw.size() > 52 + WALLET_MAC_LEN, "sanity: the keychain has the expected header layout");
    raw.resize(raw.size() - WALLET_MAC_LEN);
    for (int i = 0; i < 4; i++)
      raw[52 + i] = 0xFF;
    auto seed_fn = [&](const Path& p) -> Seed { return km.derive_path_seed(p.change, p.index); };
    wallet_mac_append(raw, seed_fn);
    {
      std::ofstream o((d / "keychain").string(), std::ios::binary);
      o.write(reinterpret_cast<const char*>(raw.data()), std::streamsize(raw.size()));
    }

    std::string what;
    try {
      KeyManager::open(d.string(), SEED, 0);
    } catch (const std::exception& e) {
      what = e.what();
    }
    CHECK_MSG(what.find("truncated") != std::string::npos,
              "a hostile record count reaches + is REFUSED by the bounded loader ('truncated', not the MAC gate)");
    fs::remove_all(d);
  }

  {
    const fs::path de = base / "fence-exhaust";
    fs::create_directories(de);
    KeyManager km = KeyManager::open(de.string(), SEED, 0);
    bool threw = false;
    bool moved = false;
    try {
      moved = km.apply_leaf_fence(0, 0, LEAF_CAPACITY);
    } catch (...) {
      threw = true;
    }
    CHECK_MSG(!threw, "a fence of exactly 2^H completes (was: TreeExhausted crashed the restore)");
    CHECK_MSG(moved, "the exhaustion fence advanced the cursor");
    CHECK_MSG(km.leaves_remaining_at(0, 0) == 0, "the exhausted address has ZERO leaves left (no sweep reuse)");
    CHECK_MSG(km.tree_for(0, 0).cursor() == LEAF_CAPACITY, "cursor reached exhaustion (2^H)");
    fs::remove_all(de);
  }

  {
    const fs::path df = base / "tree-fp";
    fs::create_directories(df);
    {
      KeyManager kmA = KeyManager::open(df.string(), mkseed(0x42), 0);
      (void)kmA.tree_for(0, 0);
    }
    bool refused = false;
    try {
      KeyManager kmB = KeyManager::open(df.string(), mkseed(0x99), 0);
      (void)kmB.tree_for(0, 0);
    } catch (const std::exception&) {
      refused = true;
    }
    CHECK_MSG(refused, "tree cursor from a DIFFERENT seed is REFUSED (was: resumed at a foreign cursor -> reuse)");
    bool ok = false;
    try {
      KeyManager kmA2 = KeyManager::open(df.string(), mkseed(0x42), 0);
      (void)kmA2.tree_for(0, 0);
      ok = true;
    } catch (...) {
      ok = false;
    }
    CHECK_MSG(ok, "same-seed cursor load still succeeds (fingerprint matches)");
    fs::remove_all(df);
  }

  {
    const fs::path s1 = base / "seal1", s2 = base / "seal2";
    fs::create_directories(s1);
    fs::create_directories(s2);
    {
      KeyManager k1 = KeyManager::open(s1.string(), mkseed(0x42), 0);
      (void)k1.tree_for(0, 0);
    }
    {
      KeyManager k2 = KeyManager::open(s2.string(), mkseed(0x42), 0);
      (void)k2.tree_for(0, 0);
    }
    auto slurp = [](const fs::path& p) {
      std::ifstream f(p, std::ios::binary);
      return std::vector<uint8_t>(std::istreambuf_iterator<char>(f), std::istreambuf_iterator<char>());
    };
    const auto f1 = slurp(s1 / "tree0"), f2 = slurp(s2 / "tree0");
    CHECK_MSG(!f1.empty() && !f2.empty() && f1.size() > 8 + 32, "both tree cursor files persisted + framed");
    CHECK_MSG(f1 != f2, "the tree body is AEAD-sealed (fresh nonce per seal), NOT cleartext state");
    KeyManager k3 = KeyManager::open(s1.string(), mkseed(0x42), 0);
    CHECK_MSG(k3.tree_for(0, 0).cursor() == 0, "the sealed cursor decrypts + resumes on reload");
    fs::remove_all(s1);
    fs::remove_all(s2);
  }

  {
    const fs::path ds = base / "aad-swap";
    fs::create_directories(ds);
    {
      KeyManager km = KeyManager::open(ds.string(), mkseed(0x42), 0);
      (void)km.tree_for(0, 0);
      (void)km.tree_for(1, 0);
    }
    auto slurp = [](const fs::path& p) {
      std::ifstream f(p, std::ios::binary);
      return std::vector<uint8_t>(std::istreambuf_iterator<char>(f), std::istreambuf_iterator<char>());
    };
    auto dump = [](const fs::path& p, const std::vector<uint8_t>& v) {
      std::ofstream f(p, std::ios::binary | std::ios::trunc);
      f.write(reinterpret_cast<const char*>(v.data()), std::streamsize(v.size()));
    };
    const auto t0 = slurp(ds / "tree0"), t1 = slurp(ds / "tree1");
    CHECK_MSG(!t0.empty() && !t1.empty() && t0 != t1, "both tree files persisted + distinct");
    dump(ds / "tree0", t1);
    dump(ds / "tree1", t0);
    KeyManager km2 = KeyManager::open(ds.string(), mkseed(0x42), 0);
    bool refused = false;
    try {
      (void)km2.tree_for(0, 0);
    } catch (const std::exception&) {
      refused = true;
    }
    CHECK_MSG(refused, "AAD: a cursor swapped from address (1,0) FAILS to load as (0,0) — no cross-file swap");
    fs::remove_all(ds);
  }

  {
    const fs::path dh = base / "keychain-forge";
    fs::create_directories(dh);
    {
      KeyManager km = KeyManager::open(dh.string(), mkseed(0x42), 0);
      (void)km.generate(0);
    }
    std::vector<uint8_t> raw;
    {
      std::ifstream f((dh / "keychain").string(), std::ios::binary);
      raw.assign(std::istreambuf_iterator<char>(f), std::istreambuf_iterator<char>());
    }
    CHECK_MSG(raw.size() > 8 + 32 + WALLET_MAC_LEN + 4, "keychain persisted + framed");
    std::vector<uint8_t> forged(raw.begin(), raw.end() - WALLET_MAC_LEN);
    forged.back() ^= 0xFF;
    const auto ck = sha256(forged);
    forged.insert(forged.end(), ck.begin(), ck.end());
    {
      std::ofstream f((dh / "keychain").string(), std::ios::binary | std::ios::trunc);
      f.write(reinterpret_cast<const char*>(forged.data()), std::streamsize(forged.size()));
    }
    bool refused = false;
    try {
      KeyManager km2 = KeyManager::open(dh.string(), mkseed(0x42), 0);
      (void)km2;
    } catch (const std::exception&) {
      refused = true;
    }
    CHECK_MSG(
        refused,
        "a self-checksummed forged keychain is REJECTED by the keyed MAC (was: accepted -> receive-address substitution)");
    fs::remove_all(dh);
  }

  {
    const fs::path de = base / "tree-empty";
    fs::create_directories(de);
    {
      std::ofstream f((de / "tree0").string(), std::ios::binary | std::ios::trunc);
    }
    CHECK(fs::exists(de / "tree0") && fs::file_size(de / "tree0") == 0);
    KeyManager kmE = KeyManager::open(de.string(), mkseed(0x42), 0);
    bool refused = false;
    try {
      (void)kmE.tree_for(0, 0);
    } catch (const std::exception&) {
      refused = true;
    }
    CHECK_MSG(refused, "existing-but-EMPTY tree cursor is REFUSED (was: fell through to a leaf-0 rebuild -> reuse)");
    fs::remove_all(de);
    const fs::path dn = base / "tree-none";
    fs::create_directories(dn);
    bool ok = false;
    try {
      KeyManager kmN = KeyManager::open(dn.string(), mkseed(0x42), 0);
      (void)kmN.tree_for(0, 0);
      ok = true;
    } catch (...) {
      ok = false;
    }
    CHECK_MSG(ok, "absent cursor (genuine first use) still folds a fresh tree — the fix must not break first use");
    fs::remove_all(dn);
  }

  {
    const fs::path dk = base / "key-fp";
    fs::create_directories(dk);
    {
      KeyManager kmA = KeyManager::open(dk.string(), mkseed(0x42), 0);
      kmA.generate(0);
    }
    bool refused = false;
    try {
      KeyManager kmB = KeyManager::open(dk.string(), mkseed(0x99), 0);
    } catch (const std::exception&) {
      refused = true;
    }
    CHECK_MSG(refused, "keychain from a DIFFERENT seed is REFUSED on open (was: another seed's addresses loaded)");
    bool ok = false;
    try {
      KeyManager kmA2 = KeyManager::open(dk.string(), mkseed(0x42), 0);
      ok = true;
    } catch (...) {
      ok = false;
    }
    CHECK_MSG(ok, "same-seed keychain opens (fingerprint matches)");
    fs::remove_all(dk);
  }

  {
    const std::string dm = (base / "m1-fence-order").string();
    fs::create_directories(dm);
    const uint32_t IDX = 3;
    const uint64_t FENCE = 5;
    OwnerRoot owner;
    {
      KeyManager pre = KeyManager::open(dm, SEED, 0);
      owner = pre.tree_for(0, IDX).root();
    }

    RecoveryResult r;
    r.spendable.push_back(RecoveredCoin{0, 0, IDX, owner, 1000});
    r.leaf_fence[FenceKey{0, 0, IDX}] = FENCE;

    {
      KeyManager km = KeyManager::open(dm, SEED, 0);
      (void)km.leaves_remaining_at(0, IDX);
      int writes = 0;
      set_crash_hook([&](const char* pt) {
        if (std::string(pt) == "pre_rename" && ++writes == 2)
          throw std::runtime_error("injected 2nd-write crash");
      });
      bool threw = false;
      try {
        km.adopt_recovered(r);
      } catch (...) {
        threw = true;
      }
      clear_crash_hook();
      CHECK_MSG(threw, "the injected 2nd-persist crash propagates out of adopt_recovered");
    }

    KeyManager km2 = KeyManager::open(dm, SEED, 0);
    const bool signable = km2.has_root(IDX);
    const bool fenced = km2.leaves_remaining_at(0, IDX) <= LEAF_CAPACITY - FENCE;
    CHECK_MSG(!(signable && !fenced),
              "a mid-adopt crash must not leave a SIGNABLE root on a STALE cursor (double-sign window)");
    fs::remove_all(dm);
  }

  {
    const std::string dr = (base / "m1-residual-inmem").string();
    fs::create_directories(dr);
    const uint32_t IDX = 4;
    OwnerRoot owner;
    {
      KeyManager pre = KeyManager::open(dr, SEED, 0);
      owner = pre.tree_for(0, IDX).root();
    }

    RecoveryResult r;
    r.spendable.push_back(RecoveredCoin{0, 0, IDX, owner, 1000});
    r.leaf_fence[FenceKey{0, 0, IDX}] = 5;

    KeyManager km = KeyManager::open(dr, SEED, 0);
    (void)km.leaves_remaining_at(0, IDX);
    set_crash_hook([](const char* pt) {
      if (std::string(pt) == "pre_rename")
        throw std::runtime_error("injected fence-write crash");
    });
    bool threw = false;
    try {
      km.adopt_recovered(r);
    } catch (...) {
      threw = true;
    }
    clear_crash_hook();
    CHECK_MSG(threw, "the fence-write crash propagates");
    CHECK_MSG(!km.has_root(IDX),
              "a fence throw leaves NO signable root in the live KeyManager (roots recorded after fences)");
    fs::remove_all(dr);
  }

  {
    const fs::path dm7 = fs::temp_directory_path() / ("specie-km-m7-" + std::to_string(::getpid()));
    fs::remove_all(dm7);
    fs::create_directories(dm7);
    const std::string d = dm7.string();
    {
      KeyManager km = KeyManager::open(d, SEED, 0);
      const size_t f0 = km.fold_count();
      const auto p1 = km.peek_change();
      CHECK_MSG(km.fold_count() == f0 + 1, "the first peek of a change index folds once");
      const auto p2 = km.peek_change();
      CHECK_MSG(km.fold_count() == f0 + 1 && p2.owner == p1.owner && p2.index == p1.index,
                "a re-peek folds NOTHING and agrees with the first");
      const OwnerRoot c1 = km.commit_change_address();
      CHECK_MSG(km.fold_count() == f0 + 1 && c1 == p1.owner,
                "the commit after a peek folds NOTHING and commits the peeked owner");
      const OwnerRoot c2 = km.commit_change_address();
      CHECK_MSG(km.fold_count() == f0 + 1 && c2 == c1, "re-committing the same (unretired) index folds NOTHING");
      CHECK_MSG(km.locate_owner(c1).has_value(), "the committed change owner is locatable (recorded + persisted)");
    }
    {
      KeyManager km = KeyManager::open(d, SEED, 0);
      const size_t f0 = km.fold_count();
      const auto p = km.peek_change();
      CHECK_MSG(km.fold_count() == f0 && km.locate_owner(p.owner).has_value(),
                "after a reopen, peek reads the PERSISTED root: zero folds");
      (void)km.commit_change_address();
      CHECK_MSG(km.fold_count() == f0, "... and the commit after it: zero folds");
      (void)km.generate_change(7);
      CHECK_MSG(km.fold_count() == f0 + 1, "a genuinely new change index (7) folds exactly once");
      (void)km.generate_change(7);
      CHECK_MSG(km.fold_count() == f0 + 1, "... and generating it again folds nothing");
    }
    fs::remove_all(dm7);
  }

  {
    // A MAC-authentic keychain with a non-canonical receive or change root must be refused.
    const fs::path dnc = fs::temp_directory_path() / ("specie-km-noncanon-" + std::to_string(::getpid()));
    fs::remove_all(dnc);
    fs::create_directories(dnc);
    KeyManager km = KeyManager::open(dnc.string(), SEED, 0);
    (void)km.generate(0);
    (void)km.commit_change_address();

    std::vector<uint8_t> orig;
    {
      std::ifstream in((dnc / "keychain").string(), std::ios::binary);
      orig.assign(std::istreambuf_iterator<char>(in), std::istreambuf_iterator<char>());
    }
    auto seed_fn = [&](const Path& p) -> Seed { return km.derive_path_seed(p.change, p.index); };
    // Layout: magic(8) + fp(32) + acct(4) + active(4) + chg_active(4) + n_recv(4) + idx(4) +
    // recv_owner(48) + n_chg(4) + idx(4) + chg_owner(48) + mac(32).
    constexpr size_t kRecvOwnerOff = 8 + 32 + 4 + 4 + 4 + 4 + 4;
    constexpr size_t kChgOwnerOff = kRecvOwnerOff + 48 + 4 + 4;
    CHECK_MSG(orig.size() == kChgOwnerOff + 48 + WALLET_MAC_LEN, "keychain has expected 1-recv/1-chg layout");

    for (const auto& [off, label] : std::vector<std::pair<size_t, const char*>>{
             {kRecvOwnerOff, "non-canonical receive root in keychain is refused with clear error"},
             {kChgOwnerOff, "non-canonical change root in keychain is refused with clear error"}}) {
      std::vector<uint8_t> bad = orig;
      bad.resize(bad.size() - WALLET_MAC_LEN);
      for (int b = 0; b < 4; ++b)
        bad[off + b] = uint8_t(WORD_FIELD_PRIME >> (8 * b));
      wallet_mac_append(bad, seed_fn);
      {
        std::ofstream o((dnc / "keychain").string(), std::ios::binary | std::ios::trunc);
        o.write(reinterpret_cast<const char*>(bad.data()), std::streamsize(bad.size()));
      }
      std::string what;
      try {
        (void)KeyManager::open(dnc.string(), SEED, 0);
      } catch (const std::exception& e) {
        what = e.what();
      }
      CHECK_MSG(what.find("non-canonical") != std::string::npos, label);
    }
    fs::remove_all(dnc);
  }

  TU_DONE();
}
