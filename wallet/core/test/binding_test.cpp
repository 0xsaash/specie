// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the bind-once signer, which binds a signing path to one digest, plus the replay blob
// encoding. Safety-critical: a bug here means one-time-key reuse, which discloses the key.
// Scenarios:
//   - crash between bind and emit: the binding is durable; a fresh signer re-signs byte-identically.
//   - bound, same digest: re-sign is byte-identical, no refusal.
//   - bound, different digest: AlreadyBoundToOther, no override.
//   - re-sign of an unbound path: Unbound.
// The replay blob is pinned to the vendored wallet KAT file (SPECIE_WALLET_KATS) so its wire
// encoding cannot drift from the frozen value.

#include <unistd.h>

#include <array>
#include <filesystem>
#include <fstream>
#include <map>
#include <memory>
#include <optional>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

#include "test_util.h"
#include "specie/wallet/abi.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/binding.h"
#include "specie/wallet/testutil/binding_trees.h"
#include "specie/wallet/sha256.h"
#include "specie/wallet/xmss_tree.h"
#include "specie/wallet/wallet_mac.h"

namespace fs = std::filesystem;
using namespace specie::wallet;

namespace {
Seed seed_for(const Path& p) {
  std::array<uint8_t, 64> bip39{};
  bip39[0] = 0x42;
  Seed s{};
  specie_derive_seed(bip39.data(), 0, p.change, p.index, s.data());
  return s;
}
Seed seed_for_other(const Path& p) {
  std::array<uint8_t, 64> bip39{};
  bip39[0] = 0x99;
  Seed s{};
  specie_derive_seed(bip39.data(), 0, p.change, p.index, s.data());
  return s;
}
Msg mkdig(uint8_t b) {
  Msg m{};
  m[0] = b;
  m[1] = 0x11;
  return m;
}
bool back_pair_roundtrip(const ReplayBlob& r) {
  auto back = ReplayBlob::deserialize(r.serialize());
  if (!back || back->network_id != r.network_id || back->fork_id != r.fork_id)
    return false;
  ReplayBlob other = r;
  other.fork_id ^= 1;
  return !(other == r) && (*back == r);
}
ReplayBlob mkreplay(uint64_t fee) {
  ReplayBlob r;
  r.version = 1;
  r.fee_max = fee;
  r.network_id = 3;
  r.fork_id = 0x0605;
  r.expiry_height = 1000000;
  Hash c{};
  c[0] = 0xCC;
  r.inputs.push_back(c);
  TxOut a;
  a.amount = 1000;
  a.owner[0] = 0xAA;
  a.salt[0] = 0xBB;
  TxOut b;
  b.owner[0] = 0xDD;
  b.salt[0] = 0xEE;
  r.outputs = {a, b};
  return r;
}
std::vector<uint8_t> unhex(const std::string& h) {
  auto nib = [](char c) { return c <= '9' ? c - '0' : (c | 32) - 'a' + 10; };
  std::vector<uint8_t> v;
  for (size_t i = 0; i + 1 < h.size(); i += 2)
    v.push_back(uint8_t(nib(h[i]) * 16 + nib(h[i + 1])));
  return v;
}
std::string tohex(const std::vector<uint8_t>& b) {
  static const char* d = "0123456789abcdef";
  std::string s;
  for (uint8_t x : b) {
    s += d[x >> 4];
    s += d[x & 15];
  }
  return s;
}
#ifdef SPECIE_WALLET_KATS
std::string json_str(const std::string& doc, const std::string& key) {
  auto k = doc.find("\"" + key + "\"");
  if (k == std::string::npos)
    return "";
  auto q1 = doc.find('"', doc.find(':', k) + 1);
  auto q2 = doc.find('"', q1 + 1);
  return doc.substr(q1 + 1, q2 - q1 - 1);
}
#endif
}

int main() {
  {
    ReplayBlob r = mkreplay(0x04030201ull);
    auto b = r.serialize();
    CHECK(b.size() == 1 + 4 + 4 + 8 + 8 + 1 + 48 + 1 + (48 + 48 + 8) + (48 + 48));
    CHECK(b[0] == 1);
    CHECK(b[1] == 0x03 && b[2] == 0x00 && b[3] == 0x00 && b[4] == 0x00);
    CHECK(b[5] == 0x05 && b[6] == 0x06 && b[7] == 0x00 && b[8] == 0x00);
    CHECK(b[9] == 0x01 && b[12] == 0x04 && b[13] == 0x00 && b[16] == 0x00);
    CHECK(b[17] == 0x40 && b[18] == 0x42 && b[19] == 0x0f && b[24] == 0x00);
    CHECK(b[25] == 1);
    CHECK_MSG(back_pair_roundtrip(r), "the stored (network_id, fork_id) pair round-trips and participates in ==");
    auto back = ReplayBlob::deserialize(b);
    CHECK(back.has_value() && *back == r);
    ReplayBlob invalid = r;
    invalid.version = 3;
    CHECK(!ReplayBlob::deserialize(invalid.serialize()));
    invalid.version = TX_VERSION_V2;
    invalid.mint_selector = 0x7f000001;
    CHECK(!ReplayBlob::deserialize(invalid.serialize()));
    --invalid.mint_selector;
    CHECK(ReplayBlob::deserialize(invalid.serialize()));
    for (Hash* word : {&invalid.chain_id,
                       &invalid.dest,
                       &invalid.nonce,
                       &invalid.inputs.front(),
                       &invalid.outputs.front().owner,
                       &invalid.outputs.back().salt}) {
      const auto original = *word;
      word->back() = 0xff;
      CHECK(!ReplayBlob::deserialize(invalid.serialize()));
      *word = original;
    }

    auto b2 = b;
    b2.push_back(0);
    CHECK(!ReplayBlob::deserialize(b2).has_value());

    {
      auto over = b;
      for (int k = 9; k <= 16; ++k)
        over[k] = 0;
      over[13] = 0x01;
      CHECK_MSG(!ReplayBlob::deserialize(over).has_value(), "fee_max = 2^32 rejected on decode");
    }
    {
      auto over = b;
      const size_t amt_off = 1 + 4 + 4 + 8 + 8 + 1 + 48 + 1 + 48 + 48;
      for (int k = 0; k < 8; ++k)
        over[amt_off + k] = 0;
      over[amt_off + 4] = 0x01;
      CHECK_MSG(!ReplayBlob::deserialize(over).has_value(), "output amount = 2^32 rejected on decode");
    }
    {
      auto over = b;
      for (int k = 0; k < 8; ++k)
        over[1 + 4 + 4 + 8 + k] = 0;
      over[1 + 4 + 4 + 8 + 4] = 0x01;
      CHECK_MSG(!ReplayBlob::deserialize(over).has_value(), "expiry_height = 2^32 rejected on decode");
    }
  }

#ifdef SPECIE_WALLET_KATS
  {
    std::ifstream f(SPECIE_WALLET_KATS);
    if (f) {
      std::stringstream ss;
      ss << f.rdbuf();
      const std::string hexv = json_str(ss.str(), "replay_blob_hex");
      CHECK_MSG(!hexv.empty(), "replay_blob_hex present in wallet_kats.json");
      auto rb = ReplayBlob::deserialize(unhex(hexv));
      CHECK_MSG(rb.has_value(), "deserialize the frozen replay_blob");
      CHECK_MSG(rb && tohex(rb->serialize()) == hexv, "re-serialize == frozen replay_blob_hex (no drift)");

      const std::string hv2 = json_str(ss.str(), "replay_blob_bridge_lock_hex");
      CHECK_MSG(!hv2.empty(), "replay_blob_bridge_lock_hex present in wallet_kats.json");
      auto rb2 = ReplayBlob::deserialize(unhex(hv2));
      CHECK_MSG(rb2.has_value(), "deserialize the frozen v2 replay_blob");
      CHECK_MSG(rb2 && tohex(rb2->serialize()) == hv2, "re-serialize == frozen replay_blob_bridge_lock_hex (no drift)");
      CHECK_MSG(rb2 && rb2->version == 2, "v2 replay parses version 2");
      CHECK_MSG(rb2 && rb2->a_lock == 250000, "v2 a_lock parsed (0x03d090 = 250000)");
      CHECK_MSG(
          rb2 && rb2->chain_id != Hash{} && rb2->mint_selector != 0 && rb2->dest != Hash{} && rb2->nonce != Hash{},
          "v2 opening (chain_id + mint_selector + dest + nonce) parsed non-zero (lock blob present, not folded into inputs)");
      CHECK_MSG(rb2 && rb2->mint_selector == 7, "v2 mint_selector parsed (KAT mint_selector == 7)");
      CHECK_MSG(rb && (rb->network_id == 1 || rb->network_id == 2 || rb->network_id == 3),
                "frozen replay_blob carries a designated network_id");
    } else {
      std::printf("  [SKIP] wallet_kats.json not found at %s\n", SPECIE_WALLET_KATS);
    }
  }
#endif

  const fs::path dir = fs::temp_directory_path() / ("specie_bind_" + std::to_string(::getpid()));
  fs::remove_all(dir);
  fs::create_directories(dir);
  const std::string store = (dir / "bindings.dat").string();

  const Path pA{0, 0}, pB{0, 1}, pC{1, 0}, pD{1, 5};
  const Msg dig1 = mkdig(0x01), dig2 = mkdig(0x02);
  const ReplayBlob rb = mkreplay(500);

  {
    const Path path{0, 0, 3};
    const auto file = (dir / "signature-check.dat").string();
    XmssTree other_tree(seed_for_other(path));
    const auto owner = XmssTree::owner_root_for_seed(seed_for(path));
    auto expected = owner;
    other_tree.skip_to(path.leaf);
    auto configure = [&](BindOnceSigner& signer) {
      signer.set_freshness([] { return true; });
      signer.set_tree_provider([&](uint32_t, uint32_t) -> XmssTree& { return other_tree; },
                               [](uint32_t, uint32_t, const std::vector<uint8_t>&) {},
                               [&](uint32_t, uint32_t) { return expected; });
    };
    auto verification_refused = [](auto sign) {
      try {
        sign();
      } catch (const std::runtime_error& e) {
        return std::string(e.what()).find("SIGNATURE_VERIFICATION_FAILED") != std::string::npos;
      }
      return false;
    };
    {
      BindOnceSigner signer(seed_for, file);
      configure(signer);
      CHECK(verification_refused([&] { signer.bind_and_sign(path, dig1, rb); }));
      CHECK(signer.is_bound(path) == dig1);
      CHECK(other_tree.cursor() == path.leaf + 1);
      bool conflicting_digest_refused = false;
      try {
        signer.bind_and_sign(path, dig2, rb);
      } catch (const AlreadyBoundToOther&) {
        conflicting_digest_refused = true;
      }
      CHECK(conflicting_digest_refused);
      // A retry must regenerate under the correct seed, even in the same process.
      const auto sig = signer.resign(path);
      CHECK(specie_sig_verify(owner.data(), dig1.data(), sig.data(), sig.size()) == SPECIE_SIG_VALID);
    }
    {
      BindOnceSigner reopened(seed_for, file);
      configure(reopened);
      expected = other_tree.root();
      CHECK(verification_refused([&] { reopened.resign(path); }));
      expected = owner;
      const auto sig = reopened.resign(path);
      CHECK(specie_sig_verify(owner.data(), dig1.data(), sig.data(), sig.size()) == SPECIE_SIG_VALID);
      expected = other_tree.root();
      CHECK(verification_refused([&] { reopened.resign(path); }));
      CHECK(verification_refused([&] { verify_signed_leaf(owner, dig2, path.leaf, sig, sig.size()); }));
      CHECK(verification_refused([&] { verify_signed_leaf(owner, dig1, path.leaf + 1, sig, sig.size()); }));
      CHECK(verification_refused([&] { verify_signed_leaf(owner, dig1, path.leaf, sig, sig.size() - 1); }));
    }
  }

  {
    BindOnceSigner unconfigured(seed_for, "");
    bool refused = false;
    try {
      unconfigured.bind_and_sign(pA, dig1, rb);
    } catch (const CursorUnavailable&) {
      refused = true;
    }
    CHECK(refused && unconfigured.size() == 0);
    unconfigured.adopt_bindings({{pA, Binding{dig1, rb}}});
    refused = false;
    try {
      unconfigured.resign(pA);
    } catch (const CursorUnavailable&) {
      refused = true;
    }
    CHECK(refused);

    test::SignerWithTrees signer(seed_for, "");
    signer.set_device("local", [] { return std::vector<RangeRecord>{{"local", 0, {8, 12}}}; });
    for (uint32_t leaf : {0u, 9u, 12u}) {
      bool rejected = false;
      try {
        signer.bind_and_sign({0, 0, leaf}, dig1, rb);
      } catch (const std::runtime_error&) {
        rejected = true;
      }
      CHECK(rejected && signer.size() == 0 && signer.next_leaf_for(0, 0) == 8);
    }
    signer.set_freshness({});
    refused = false;
    try {
      signer.bind_and_sign({0, 0, 8}, dig1, rb);
    } catch (const StaleFreshness&) {
      refused = true;
    }
    CHECK(refused && signer.size() == 0);
    signer.set_freshness([] { return true; });
    CHECK(!signer.bind_and_sign({0, 0, 8}, dig1, rb).empty());
    const uint32_t reserve = SWEEP_LEAF_BEGIN;
    signer.set_device("local", [reserve] { return std::vector<RangeRecord>{{"local", 0, {reserve, LEAF_CAPACITY}}}; });
    refused = false;
    try {
      signer.bind_and_sign({0, 0, reserve}, dig2, rb);
    } catch (const AddressSweepOnly&) {
      refused = true;
    }
    CHECK(refused && signer.size() == 1);
  }

  std::vector<uint8_t> sigA;
  {
    test::SignerWithTrees s(seed_for, store);
    CHECK(!s.is_bound(pA).has_value());

    ReplayBlob malformed = rb;
    malformed.outputs.front().salt.fill(0xff);
    bool malformed_refused = false;
    try {
      s.bind_and_sign(pA, dig1, malformed);
    } catch (const std::invalid_argument&) {
      malformed_refused = true;
    }
    CHECK(malformed_refused && !s.is_bound(pA).has_value());

    sigA = s.bind_and_sign(pA, dig1, rb);
    CHECK(!sigA.empty());
    CHECK(s.is_bound(pA).has_value() && *s.is_bound(pA) == dig1);
    CHECK(s.replay_of(pA).has_value() && *s.replay_of(pA) == rb);

    auto sigA2 = s.bind_and_sign(pA, dig1, rb);
    CHECK_MSG(sigA2 == sigA, "bound same dig -> byte-identical resign");

    bool refused = false;
    try {
      s.bind_and_sign(pA, dig2, rb);
    } catch (const AlreadyBoundToOther& e) {
      refused = true;
      CHECK(e.other == dig1);
    }
    CHECK_MSG(refused, "bound different dig -> AlreadyBoundToOther");

    bool unbound = false;
    try {
      s.resign(pB);
    } catch (const Unbound&) {
      unbound = true;
    }
    CHECK_MSG(unbound, "resign(unbound) -> Unbound");

    ReplayBlob v2 = mkreplay(1);
    v2.version = 2;
    auto sigB2 = s.bind_and_sign(pB, dig1, v2);
    CHECK_MSG(!sigB2.empty() && s.is_bound(pB).has_value(), "v2 BINDS (does not escape the leaf discipline)");
    bool v2reuse = false;
    try {
      s.bind_and_sign(pB, dig2, v2);
    } catch (const AlreadyBoundToOther&) {
      v2reuse = true;
    }
    CHECK_MSG(v2reuse, "a different dig under a bound v2 path -> AlreadyBoundToOther (no key disclosure)");
    ReplayBlob vX = mkreplay(1);
    vX.version = 99;
    bool badver = false;
    try {
      s.bind_and_sign(pD, dig1, vX);
    } catch (const UnbindableVersion&) {
      badver = true;
    }
    CHECK_MSG(badver, "an UNKNOWN version -> UnbindableVersion (nothing bound)");
    CHECK(!s.is_bound(pD).has_value());

    auto sigC = s.bind_and_sign(pC, dig2, rb);
    CHECK(!sigC.empty() && sigC != sigA);
    CHECK(s.size() == 3);
  }

  {
    test::SignerWithTrees s(seed_for, store);
    CHECK_MSG(s.is_bound(pA).has_value() && *s.is_bound(pA) == dig1, "binding survived reopen");
    CHECK_MSG(s.replay_of(pA).has_value() && *s.replay_of(pA) == rb, "replay_blob survived reopen");
    CHECK_MSG(s.resign(pA) == sigA, "resign after reload == original sigma");
    bool refused = false;
    try {
      s.bind_and_sign(pA, dig2, rb);
    } catch (const AlreadyBoundToOther&) {
      refused = true;
    }
    CHECK_MSG(refused, "reload still refuses a different dig");
  }

  {
    test::SignerWithTrees s(seed_for, store);
    bool stale = true;
    s.set_freshness([&] { return !stale; });

    bool gated = false;
    try {
      s.bind_and_sign(pD, dig1, rb);
    } catch (const StaleFreshness&) {
      gated = true;
    }
    CHECK_MSG(gated, "stale vault refuses a NEW binding");
    CHECK(!s.is_bound(pD).has_value());

    CHECK_MSG(s.resign(pA) == sigA, "resign is freshness-exempt (offline replay stays legal)");
    CHECK(s.bind_and_sign(pA, dig1, rb) == sigA);

    stale = false;
    CHECK(!s.bind_and_sign(pB, dig1, rb).empty());
    CHECK(s.is_bound(pB).has_value());
  }

  {
    const std::string oldstore = (dir / "bindings_old.dat").string();
    std::vector<uint8_t> v = {'S', 'P', 'C', 'B', 'I', 'N', 'D', '1'};
    auto pu32 = [&](uint32_t x) {
      for (int i = 0; i < 4; i++)
        v.push_back(uint8_t(x >> (8 * i)));
    };
    pu32(0);
    const auto ck = sha256(v);
    v.insert(v.end(), ck.begin(), ck.end());
    {
      std::ofstream f(oldstore, std::ios::binary);
      f.write(reinterpret_cast<const char*>(v.data()), v.size());
    }

    bool refused = false;
    try {
      BindOnceSigner s(seed_for, oldstore);
    } catch (const std::exception&) {
      refused = true;
    }
    CHECK_MSG(refused, "an old-magic (non-current) binding store is REFUSED — no migration, single format");
  }

  {
    BindOnceSigner s(seed_for, "");
    std::map<Path, Binding> incoming;
    incoming[Path{0, 3, 5}] = Binding{mkdig(0x77), mkreplay(10)};
    CHECK(s.adopt_bindings(incoming) == 1);
    CHECK_MSG(!s.is_bound(Path{0, 3, 0}).has_value(), "leaf 0 of the address is NOT bound (the trap)");
    CHECK_MSG(s.is_address_used(0, 3), "is_address_used: a bound leaf 5 marks address (0,3) used");
    CHECK_MSG(!s.is_address_used(0, 2), "a different address index on the branch is NOT used");
    CHECK_MSG(!s.is_address_used(0, 4), "another different address index is NOT used");
    CHECK_MSG(!s.is_address_used(1, 3), "the same index on a DIFFERENT branch is NOT used");
  }

  {
    const std::string fpstore = (dir / "bindings_fp.dat").string();
    {
      BindOnceSigner a(seed_for, fpstore);
      a.adopt_bindings({{Path{0, 0, 3}, Binding{dig1, rb}}});
    }
    {
      char magic[8] = {};
      std::ifstream rf(fpstore, std::ios::binary);
      rf.read(magic, 8);
      CHECK_MSG(std::string(magic, 8) == "SPCBINDP", "a fresh persist writes the fingerprinted magic");
    }
    {
      BindOnceSigner ok(seed_for, fpstore);
      CHECK_MSG(ok.is_bound(Path{0, 0, 3}).has_value(), "same-seed load succeeds (fingerprint matches)");
    }
    bool refused = false;
    try {
      BindOnceSigner bad(seed_for_other, fpstore);
    } catch (const std::exception&) {
      refused = true;
    }
    CHECK_MSG(refused, "different-seed load is REFUSED (was: silently loaded the wrong freeze -> reuse risk)");
  }

  {
    const std::string tstore = (dir / "bindings_tamper.dat").string();
    {
      BindOnceSigner a(seed_for, tstore);
      a.adopt_bindings({{Path{0, 0, 7}, Binding{dig1, rb}}});
    }
    auto slurp = [&] {
      std::ifstream f(tstore, std::ios::binary);
      return std::vector<uint8_t>((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
    };
    auto spew = [&](const std::vector<uint8_t>& v) {
      std::ofstream f(tstore, std::ios::binary);
      f.write(reinterpret_cast<const char*>(v.data()), std::streamsize(v.size()));
    };
    const std::vector<uint8_t> good = slurp();

    {
      BindOnceSigner ok(seed_for, tstore);
      CHECK_MSG(ok.is_bound(Path{0, 0, 7}).has_value(), "control: untampered store loads");
    }

    auto rejects = [&](std::vector<uint8_t> v, const char* what) {
      spew(v);
      bool threw = false;
      try {
        BindOnceSigner b(seed_for, tstore);
      } catch (const std::exception&) {
        threw = true;
      }
      CHECK_MSG(threw, what);
    };
    {
      auto v = good;
      v[8 + 32 + 4] ^= 0x01;
      rejects(v, "tampered body (a self-checksummed record edit) is REJECTED");
    }
    {
      auto v = good;
      v.back() ^= 0x01;
      rejects(v, "tampered MAC trailer is REJECTED");
    }
    {
      auto v = good;
      v.pop_back();
      rejects(v, "truncated store is REJECTED");
    }
    {
      auto body = good;
      CHECK(wallet_mac_verify_strip(body, seed_for));
      auto trailing = body;
      trailing.push_back(1);
      wallet_mac_append(trailing, seed_for);
      rejects(trailing, "an authenticated store must end after its records");

      const size_t count_offset = 8 + 32;
      const size_t record_offset = count_offset + 4;
      auto duplicate = body;
      duplicate[count_offset] = 2;
      const size_t record_length = 12 + 48 + 4 + rb.serialize().size();
      duplicate.insert(duplicate.begin() + record_offset,
                       body.begin() + record_offset,
                       body.begin() + record_offset + record_length);
      wallet_mac_append(duplicate, seed_for);
      rejects(duplicate, "an authenticated store contains each signing path only once");
    }
    spew(good);
  }

  {
    const std::string jstore = (dir / "bindings_h8.dat").string();
    test::SignerWithTrees s(seed_for, jstore);
    const Path pJ{0, 0, 0};
    set_crash_hook([](const char* point) {
      if (std::string(point) == "pre_rename")
        throw std::runtime_error("injected persist failure");
    });
    bool threw = false;
    try {
      (void)s.bind_and_sign(pJ, dig1, rb);
    } catch (const std::exception&) {
      threw = true;
    }
    clear_crash_hook();
    CHECK_MSG(threw, "the injected persist failure propagates to the caller");
    bool blocked = false;
    try {
      s.resign(pJ);
    } catch (const std::runtime_error&) {
      blocked = true;
    }
    CHECK_MSG(blocked, "a failed store write blocks signature release until reopen");
    test::SignerWithTrees retry(seed_for, jstore);
    CHECK(!retry.is_bound(pJ));
    CHECK(!retry.bind_and_sign(pJ, dig2, rb).empty());
    bool refused3 = false;
    try {
      (void)retry.bind_and_sign(pJ, mkdig(0x33), rb);
    } catch (const AlreadyBoundToOther&) {
      refused3 = true;
    }
    CHECK_MSG(refused3, "once durably bound, a different dig is still refused");
  }

  {
    const std::string tstore = (dir / "tristate.dat").string();
    {
      BindOnceSigner s(seed_for, tstore);
      s.adopt_bindings({{Path{0, 0}, Binding{mkdig(0x55), mkreplay(1)}}});
    }
    CHECK_MSG(binding_store_seed_matches(tstore, seed_for) == SeedStoreMatch::Match,
              "MATCH: a store sealed under this seed");
    CHECK_MSG(binding_store_seed_matches(tstore, seed_for_other) == SeedStoreMatch::Foreign,
              "FOREIGN: a store under a DIFFERENT seed's fingerprint");
    CHECK_MSG(binding_store_seed_matches((dir / "nope.dat").string(), seed_for) == SeedStoreMatch::Absent,
              "ABSENT: no file (a fresh restore — nothing to lose)");
    std::vector<uint8_t> damaged;
    CHECK_MSG(read_file(tstore, damaged), "read the authenticated binding store");
    damaged.back() ^= 1;
    atomic_write(tstore, damaged);
    CHECK_MSG(binding_store_seed_matches(tstore, seed_for) == SeedStoreMatch::Unreadable,
              "a matching header with a damaged MAC cannot authorize import");
    const std::string trunc = (dir / "truncated.dat").string();
    {
      std::ofstream f(trunc, std::ios::binary);
      f << "short";
    }
    CHECK_MSG(
        binding_store_seed_matches(trunc, seed_for) == SeedStoreMatch::Unreadable,
        "UNREADABLE: present-but-truncated is Unreadable, NOT Foreign (a transient IO error must not read as a different seed)");
  }

  fs::remove_all(dir);
  {
    const fs::path d = fs::temp_directory_path() / ("specie_bind_crashorder_" + std::to_string(::getpid()));
    fs::remove_all(d);
    fs::create_directories(d);
    const std::string bstore = (d / "bindings.dat").string();
    auto tpath = [d](uint32_t c, uint32_t i) {
      return (d / ("tree_" + std::to_string(c) + "_" + std::to_string(i) + ".dat")).string();
    };
    auto make_tree_for = [&](std::map<std::pair<uint32_t, uint32_t>, std::unique_ptr<XmssTree>>& trees) {
      return [&trees, tpath](uint32_t c, uint32_t i) -> XmssTree& {
        const auto key = std::make_pair(c, i);
        auto it = trees.find(key);
        if (it == trees.end()) {
          std::vector<uint8_t> st;
          std::unique_ptr<XmssTree> t;
          if (read_file(tpath(c, i), st)) {
            auto loaded = XmssTree::from_state(st);
            CHECK_MSG(loaded.has_value(), "the persisted tree state reloads");
            t = std::make_unique<XmssTree>(std::move(*loaded));
          } else {
            t = std::make_unique<XmssTree>(seed_for(Path{c, i, 0}));
          }
          it = trees.emplace(key, std::move(t)).first;
        }
        return *it->second;
      };
    };
    auto persist_state = [tpath](uint32_t c, uint32_t i, const std::vector<uint8_t>& s) {
      atomic_write(tpath(c, i), s);
    };

    {
      std::map<std::pair<uint32_t, uint32_t>, std::unique_ptr<XmssTree>> trees;
      auto tree_for = make_tree_for(trees);
      BindOnceSigner s(seed_for, bstore);
      s.set_freshness([] { return true; });
      s.set_tree_provider(tree_for, persist_state);

      const uint64_t leaf0 = s.next_leaf_for(0, 0);
      CHECK_MSG(leaf0 == 0, "fresh address -> next leaf 0");
      (void)s.bind_and_sign(Path{0, 0, uint32_t(leaf0)}, mkdig(0x71), mkreplay(10));
      CHECK_MSG(s.next_leaf_for(0, 0) == 1, "after signing leaf 0 the cursor is 1");

      const uint64_t leaf1 = s.next_leaf_for(0, 0);
      int writes = 0;
      set_crash_hook([&writes](const char* pt) {
        if (std::string(pt) == "pre_rename" && ++writes == 2)
          throw std::runtime_error("crash after bindings persisted, before tree cursor");
      });
      bool threw = false;
      try {
        (void)s.bind_and_sign(Path{0, 0, uint32_t(leaf1)}, mkdig(0x72), mkreplay(20));
      } catch (...) {
        threw = true;
      }
      clear_crash_hook();
      CHECK_MSG(threw, "the injected tree-persist crash propagates out of bind_and_sign");
      CHECK(s.is_bound({0, 0, uint32_t(leaf1)}) == mkdig(0x72));
      s.adopt_bindings({{Path{1, 0, 0}, Binding{dig1, rb}}});
      bool still_blocked = false;
      try {
        (void)s.next_leaf_for(0, 0);
      } catch (const std::runtime_error& e) {
        still_blocked = std::string(e.what()).find("storage write failed") != std::string::npos;
      }
      CHECK_MSG(still_blocked, "a successful reservation import cannot re-enable signing after a failed cursor write");
    }

    {
      std::map<std::pair<uint32_t, uint32_t>, std::unique_ptr<XmssTree>> trees;
      auto tree_for = make_tree_for(trees);
      BindOnceSigner s2(seed_for, bstore);
      s2.set_freshness([] { return true; });
      s2.set_tree_provider(tree_for, persist_state);

      CHECK_MSG(tree_for(0, 0).cursor() == 1, "the tree cursor on disk is STALE at 1 (the crash lost the advance)");
      CHECK_MSG(s2.is_bound(Path{0, 0, 1}).has_value(), "the leaf-1 binding is DURABLE across the crash");
      CHECK_MSG(s2.next_leaf_for(0, 0) == 2,
                "next_leaf = max(stale cursor, highest-bound+1) = 2 — the durable binding blocks leaf-1 REUSE");
      bool refused = false;
      try {
        (void)s2.bind_and_sign(Path{0, 0, 1}, mkdig(0x99), mkreplay(30));
      } catch (const AlreadyBoundToOther&) {
        refused = true;
      }
      CHECK_MSG(refused, "a second, different dig at the crash-bound leaf 1 -> AlreadyBoundToOther (no disclosure)");
    }
    fs::remove_all(d);
  }

  {
    const fs::path d2 = fs::temp_directory_path() / ("specie_bind_issue25_" + std::to_string(::getpid()));
    fs::remove_all(d2);
    fs::create_directories(d2);
    const std::string bstore2 = (d2 / "bindings.dat").string();
    auto tpath2 = [d2](uint32_t c, uint32_t i) {
      return (d2 / ("tree_" + std::to_string(c) + "_" + std::to_string(i) + ".dat")).string();
    };
    auto make_tree_for2 = [&](std::map<std::pair<uint32_t, uint32_t>, std::unique_ptr<XmssTree>>& trees) {
      return [&trees, tpath2](uint32_t c, uint32_t i) -> XmssTree& {
        const auto key = std::make_pair(c, i);
        auto it = trees.find(key);
        if (it == trees.end()) {
          std::vector<uint8_t> st;
          std::unique_ptr<XmssTree> t;
          if (read_file(tpath2(c, i), st)) {
            auto loaded = XmssTree::from_state(st);
            CHECK_MSG(loaded.has_value(), "persisted tree state reloads");
            t = std::make_unique<XmssTree>(std::move(*loaded));
          } else {
            t = std::make_unique<XmssTree>(seed_for(Path{c, i, 0}));
          }
          it = trees.emplace(key, std::move(t)).first;
        }
        return *it->second;
      };
    };
    auto persist_state2 = [tpath2](uint32_t c, uint32_t i, const std::vector<uint8_t>& s) {
      atomic_write(tpath2(c, i), s);
    };

    {
      std::map<std::pair<uint32_t, uint32_t>, std::unique_ptr<XmssTree>> trees;
      auto tree_for = make_tree_for2(trees);
      BindOnceSigner s(seed_for, bstore2);
      s.set_freshness([] { return true; });
      s.set_tree_provider(tree_for, persist_state2);
      (void)s.bind_and_sign(Path{0, 0, 0}, mkdig(0x71), mkreplay(10));
      CHECK_MSG(s.next_leaf_for(0, 0) == 1, "cursor 1 after a clean leaf-0 sign");

      int writes = 0;
      set_crash_hook([&writes](const char* pt) {
        if (std::string(pt) == "pre_rename" && ++writes == 1)
          throw std::runtime_error("crash before the binding journal rename");
      });
      bool threw = false;
      try {
        (void)s.bind_and_sign(Path{0, 0, 1}, mkdig(0x72), mkreplay(20));
      } catch (...) {
        threw = true;
      }
      clear_crash_hook();
      CHECK_MSG(threw, "the pre-persist crash propagates (no signature was ever returned)");
    }

    {
      std::map<std::pair<uint32_t, uint32_t>, std::unique_ptr<XmssTree>> trees;
      auto tree_for = make_tree_for2(trees);
      BindOnceSigner s2(seed_for, bstore2);
      s2.set_freshness([] { return true; });
      s2.set_tree_provider(tree_for, persist_state2);
      CHECK_MSG(!s2.is_bound(Path{0, 0, 1}).has_value(), "NO binding for leaf 1 (the crash persisted nothing)");
      CHECK_MSG(tree_for(0, 0).cursor() == 1, "tree cursor still 1 (the RAM advance died with the process)");
      CHECK_MSG(s2.next_leaf_for(0, 0) == 1, "leaf 1 is PRISTINE and re-offered (max(cursor 1, no bound) = 1)");
      std::vector<uint8_t> sig;
      bool ok = true;
      try {
        sig = s2.bind_and_sign(Path{0, 0, 1}, mkdig(0x73), mkreplay(30));
      } catch (...) {
        ok = false;
      }
      CHECK_MSG(ok && !sig.empty(),
                "the retry signs leaf 1 as a clean FIRST use under a new digest (no reuse, no freeze)");
      CHECK_MSG(s2.next_leaf_for(0, 0) == 2, "after the clean retry the cursor advances to 2");
    }
    fs::remove_all(d2);
  }

  TU_DONE();
}
