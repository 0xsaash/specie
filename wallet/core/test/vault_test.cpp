// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the binding vault, which records the signed digest and replay data per key path.
// Checks vault key derivation (structure only; the frozen value is checked where real consensus
// crypto is available), the AEAD seal/open round trip with tamper and wrong-key rejection, and
// that merging vaults is a set union that detects double signing.

#include <algorithm>
#include <array>
#include <map>
#include <vector>

#include <sodium.h>

#include "test_util.h"
#include "specie/wallet/binding.h"
#include "specie/wallet/secure_wipe.h"
#include "specie/wallet/sha256.h"
#include "specie/wallet/vault.h"

using namespace specie::wallet;

namespace {
std::array<uint8_t, 64> mkseed(uint8_t b) {
  std::array<uint8_t, 64> s{};
  for (auto& x : s)
    x = b;
  return s;
}
Msg mkdig(uint8_t b) {
  Msg m{};
  m[0] = b;
  m[1] = 0x22;
  return m;
}
ReplayBlob mkreplay(uint64_t fee) {
  ReplayBlob r;
  r.version = 1;
  r.fee_max = fee;
  Hash c{};
  c[0] = 0xC1;
  r.inputs.push_back(c);
  TxOut a;
  a.amount = 900;
  a.owner[0] = 0xA1;
  a.salt[0] = 0xB1;
  TxOut z;
  z.owner[0] = 0xD1;
  z.salt[0] = 0xE1;
  r.outputs = {a, z};
  return r;
}
bool same_content(const VaultContent& x, const VaultContent& y) {
  if (x.recovery_leaves != y.recovery_leaves || x.bindings.size() != y.bindings.size() ||
      x.pending_allocs.size() != y.pending_allocs.size())
    return false;
  for (const auto& [p, b] : x.bindings) {
    auto it = y.bindings.find(p);
    if (it == y.bindings.end() || it->second.dig != b.dig || !(it->second.replay == b.replay) ||
        it->second.input_slots != b.input_slots || it->second.request != b.request)
      return false;
  }
  for (size_t i = 0; i < x.pending_allocs.size(); i++)
    if (!(x.pending_allocs[i] == y.pending_allocs[i]))
      return false;
  return true;
}
}

static constexpr VaultScope test_scope{{}, Network::Regtest, 0};

// Build the documented header independently for authenticated plaintext fixtures.
static std::vector<uint8_t> vault_header(const Seed& key, VaultScope scope, const uint8_t* nonce) {
  std::vector<uint8_t> header{'S', 'P', 'C', 'V', 'A', 'U', 'L', '2'};
  header.insert(header.end(), nonce, nonce + crypto_aead_xchacha20poly1305_ietf_NPUBBYTES);
  auto identity = header;
  identity.insert(identity.end(), scope.fingerprint.begin(), scope.fingerprint.end());
  identity.push_back(static_cast<uint8_t>(scope.network));
  for (int i = 0; i < 4; ++i)
    identity.push_back(uint8_t(scope.account >> (8 * i)));
  std::array<uint8_t, 16> tag;
  CHECK(crypto_generichash(tag.data(), tag.size(), identity.data(), identity.size(), key.data(), key.size()) == 0);
  header.insert(header.end(), tag.begin(), tag.end());
  return header;
}

int main() {
  {
    auto k1 = derive_vault_key(mkseed(0x11));
    auto k2 = derive_vault_key(mkseed(0x11));
    CHECK_MSG(k1 == k2, "vault_key deterministic from seed");
    CHECK_MSG(derive_vault_key(mkseed(0x22)) != k1, "different seed -> different vault_key");
    auto s = mkseed(0x11);
    s[0] ^= 0xFF;
    s[31] ^= 0xFF;
    CHECK_MSG(derive_vault_key(s) == k1, "vault_key ignores the first seed half (keyed on [32:64])");
    auto s2 = mkseed(0x11);
    s2[32] ^= 0xFF;
    CHECK_MSG(derive_vault_key(s2) != k1, "vault_key changes with the second seed half");
  }

  const auto vkey = derive_vault_key(mkseed(0x11));

  {
    VaultContent c;
    c.writer = VaultWriter{"test-writer", 1};
    c.bindings[Path{0, 0}] = Binding{mkdig(0x01), mkreplay(100)};
    c.bindings.at(Path{0, 0}).input_slots.assign(c.bindings.at(Path{0, 0}).replay.inputs.size(), 17);
    c.bindings[Path{1, 3}] = Binding{mkdig(0x02), mkreplay(200)};
    PaymentRequest request;
    request.id[0] = 9;
    request.terms[0] = 41;
    c.bindings.at(Path{0, 0}).request = request;
    c.pending_allocs = {Path{0, 5}, Path{1, 4}};

    c.recovery_leaves[{0, 3}].set(0).set(16383);
    c.recovery_leaves[{1, 0}].set(7).set(8);
    auto blob = Vault::seal(vkey, test_scope, c);
    auto back = Vault::open(vkey, test_scope, blob);
    CHECK_MSG(back.has_value() && same_content(*back, c), "seal -> open round-trips the content");

    auto malformed = c;
    malformed.bindings.at(Path{0, 0}).input_slots.push_back(18);
    bool refused = false;
    try {
      (void)Vault::seal(vkey, test_scope, malformed);
    } catch (const std::invalid_argument&) {
      refused = true;
    }
    CHECK_MSG(refused, "a placement list cannot describe more inputs than its replay record");

    auto reserved = c;
    reserved.bindings.emplace(Path{0, 3, 49153}, c.bindings.begin()->second);
    reserved.pending_allocs.emplace_back(Path{1, 0, 0});
    const auto restored = Vault::open(vkey, test_scope, Vault::seal(vkey, test_scope, reserved));
    CHECK_MSG(restored && restored->recovery_leaves.at({0, 3}).test(1) &&
                  restored->recovery_leaves.at({1, 0}) == c.recovery_leaves.at({1, 0}) &&
                  restored->bindings.size() == reserved.bindings.size(),
              "a binding reserves its recovery leaf and a pending address does not imply signing");
    for (const auto path : {Path{0, 0, 65536}, Path{2, 0, 0}, Path{0, 0, 49152}}) {
      auto invalid = c;
      invalid.pending_allocs = {path};
      bool refused_path = false;
      try {
        (void)Vault::seal(vkey, test_scope, invalid);
      } catch (const std::invalid_argument&) {
        refused_path = true;
      }
      CHECK_MSG(refused_path, "an invalid or ambiguous pending address allocation cannot become a backup record");
    }

    auto blob2 = Vault::seal(vkey, test_scope, c);
    CHECK(blob2 != blob);
    CHECK(Vault::open(vkey, test_scope, blob2).has_value());

    auto t = blob;
    t.back() ^= 1;
    CHECK_MSG(!Vault::open(vkey, test_scope, t).has_value(), "tampered blob rejected");
    auto t2 = blob;
    t2[10] ^= 1;
    CHECK_MSG(!Vault::open(vkey, test_scope, t2).has_value(), "header/nonce tamper rejected");
    CHECK_MSG(!Vault::open(derive_vault_key(mkseed(0x99)), test_scope, blob).has_value(), "wrong key rejected");
  }

  {
    const Path p00{0, 0}, p01{0, 1}, p02{0, 2}, p09{0, 9};
    VaultContent local;
    local.bindings[p00] = Binding{mkdig(0x01), mkreplay(100)};
    local.bindings[p01] = Binding{mkdig(0x0A), mkreplay(111)};

    VaultContent incoming;
    incoming.bindings[p00] = Binding{mkdig(0x01), mkreplay(100)};
    incoming.bindings[p02] = Binding{mkdig(0x0B), mkreplay(222)};
    incoming.bindings[p01] = Binding{mkdig(0xFF), mkreplay(999)};
    incoming.pending_allocs = {p09};

    auto conflicts = Vault::merge(local, incoming);

    CHECK_MSG(local.freezes.owners.count({p01.change, p01.index}) == 1,
              "the merged snapshot retains the affected owner when it keeps only the local binding");
    CHECK_MSG(conflicts.size() == 1, "one double-sign conflict");
    const bool conflict_ok =
        conflicts[0].path == p01 && conflicts[0].local == mkdig(0x0A) && conflicts[0].incoming == mkdig(0xFF);
    CHECK(conflict_ok);
    CHECK(local.bindings.size() == 3);
    CHECK(local.bindings.at(p01).dig == mkdig(0x0A));
    CHECK(local.bindings.count(p02) == 1);
    CHECK(local.pending_allocs.size() == 1 && local.pending_allocs[0] == p09);

    PaymentRequest request;
    request.id[0] = 23;
    incoming.bindings.at(p00).request = request;
    incoming.bindings.at(p00).input_slots = {9};
    Vault::merge(local, incoming);
    CHECK_MSG(local.bindings.at(p00).request == request &&
                  local.bindings.at(p00).input_slots == std::vector<uint32_t>{9},
              "matching authenticated bindings contribute the caller ID and input placement");
    for (int field = 0; field < 3; ++field) {
      auto bad = incoming;
      const Path extra{0, 0, 77};
      bad.bindings.emplace(extra, bad.bindings.at(p00));
      auto& record = bad.bindings.at(p00);
      if (field == 0)
        record.input_slots = {10};
      else if (field == 1)
        record.request->terms[1] = 5;
      else
        record.replay.fee_max += 1;
      bool refused = false;
      try {
        Vault::merge(local, bad);
      } catch (const std::runtime_error& e) {
        refused = std::string(e.what()).starts_with("VAULT_REPLAY_CONFLICT");
      }
      CHECK_MSG(refused && !local.bindings.contains(extra),
                "contradictory replay details reject the entire binding import");
    }

    auto again = Vault::merge(local, incoming);
    CHECK(again.size() == 1 && local.bindings.size() == 3);
  }

  {
    const std::array<uint8_t, 48> k{};
    VaultContent c;
    c.writer = VaultWriter{"test-writer", 1};
    c.ranges.push_back(RangeRecord{"phoneA", 0, {0, 32768}});
    c.ranges.push_back(RangeRecord{"phoneB", 0, {32768, 65536}});
    const auto blob = Vault::seal(k, test_scope, c);
    const auto back = Vault::open(k, test_scope, blob);
    const VaultScope other_account{{}, Network::Regtest, 1};
    const auto again = Vault::seal(k, test_scope, c);
    CHECK_MSG(!std::equal(blob.begin() + 32, blob.begin() + 48, again.begin() + 32),
              "separate exports have independent public scope tags");
    CHECK_MSG(!Vault::open(k, other_account, blob), "same seed cannot open a different account's vault");
    auto relabelled = blob;
    const auto header = vault_header(k, other_account, blob.data() + 8);
    std::copy(header.begin(), header.end(), relabelled.begin());
    CHECK_MSG(Vault::scope_match(k, other_account, relabelled) == VaultScopeMatch::Matching &&
                  !Vault::open(k, other_account, relabelled),
              "the AEAD authenticates the claimed scope");
    CHECK_MSG(back && back->ranges.size() == 2, "ranges survive seal/open");
    CHECK_MSG(back->ranges[0].device_id == "phoneA" && back->ranges[0].range.hi == 32768, "range fields round-trip");

    VaultContent none_enrolled;

    none_enrolled.writer = VaultWriter{"test-writer", 1};
    none_enrolled.pending_allocs.push_back(Path{0, 3});
    const auto none_blob = Vault::seal(k, test_scope, none_enrolled);
    const auto none_back = Vault::open(k, test_scope, none_blob);
    CHECK_MSG(none_back && none_back->ranges.empty(), "explicit zero-count range section opens with no ranges");
    if (sodium_init() >= 0) {
      std::vector<uint8_t> pt = {'S', 'P', 'C', 'V', 'L', 'T', 'P', 'F'};
      auto pu32 = [&](uint32_t x) {
        for (int i = 0; i < 4; i++)
          pt.push_back(uint8_t(x >> (8 * i)));
      };
      pu32(0);
      pu32(1);
      pu32(0);
      pu32(3);
      pu32(0);
      const auto key = sha256(std::vector<uint8_t>(k.begin(), k.end()));
      unsigned char nonce[crypto_aead_xchacha20poly1305_ietf_NPUBBYTES] = {0};
      auto blob = vault_header(k, test_scope, nonce);
      std::vector<uint8_t> ct(pt.size() + crypto_aead_xchacha20poly1305_ietf_ABYTES);
      unsigned long long ctlen = 0;
      crypto_aead_xchacha20poly1305_ietf_encrypt(ct.data(),
                                                 &ctlen,
                                                 pt.data(),
                                                 pt.size(),
                                                 blob.data(),
                                                 blob.size(),
                                                 nullptr,
                                                 nonce,
                                                 key.data());
      ct.resize(ctlen);
      blob.insert(blob.end(), ct.begin(), ct.end());
      CHECK_MSG(!Vault::open(k, test_scope, blob).has_value(),
                "a plaintext that ends before the range section is REFUSED (malformed, not 'no ranges')");
      pu32(0);
      nonce[0] = 1;
      auto blob2 = vault_header(k, test_scope, nonce);
      std::vector<uint8_t> ct2(pt.size() + crypto_aead_xchacha20poly1305_ietf_ABYTES);
      unsigned long long ctlen2 = 0;
      crypto_aead_xchacha20poly1305_ietf_encrypt(ct2.data(),
                                                 &ctlen2,
                                                 pt.data(),
                                                 pt.size(),
                                                 blob2.data(),
                                                 blob2.size(),
                                                 nullptr,
                                                 nonce,
                                                 key.data());
      ct2.resize(ctlen2);
      blob2.insert(blob2.end(), ct2.begin(), ct2.end());
      const auto ctrl = Vault::open(k, test_scope, blob2);
      CHECK_MSG(!ctrl, "an authenticated snapshot with no writer is refused even with a complete range section");
    }

    VaultContent local;
    local.ranges.push_back(RangeRecord{"phoneA", 0, {0, 32768}});
    VaultContent peer;
    peer.ranges.push_back(RangeRecord{"phoneB", 0, {32768, 65536}});
    std::vector<RangeConflict> rc;
    Vault::merge(local, peer, &rc);
    CHECK_MSG(rc.empty() && local.ranges.size() == 2, "disjoint ranges merge cleanly (union)");

    VaultContent l2;
    l2.ranges.push_back(RangeRecord{"phoneA", 0, {0, 32768}});
    VaultContent bad;
    bad.ranges.push_back(RangeRecord{"phoneC", 0, {30000, 40000}});
    std::vector<RangeConflict> rc2;
    Vault::merge(l2, bad, &rc2);
    CHECK_MSG(rc2.size() == 1 && rc2[0].change == 0, "overlapping ranges surface a conflict");
    CHECK_MSG(l2.ranges.size() == 2, "merge still COMPLETES (peer facts not discarded)");

    VaultContent l3;
    l3.ranges.push_back(RangeRecord{"phoneA", 0, {0, 32768}});
    VaultContent rewrite;
    rewrite.ranges.push_back(RangeRecord{"phoneA", 0, {0, 65536}});
    std::vector<RangeConflict> rc3;
    Vault::merge(l3, rewrite, &rc3);
    CHECK_MSG(rc3.size() == 1, "rewriting an existing interval is a conflict (write-once)");
    CHECK_MSG(l3.ranges.size() == 2 && l3.ranges[0].range.hi == 32768 && l3.ranges[1].range.hi == 65536,
              "the existing record is never altered, and the rewrite is kept beside it as the evidence (the "
              "freeze must survive a cold start, so the conflicting record has to reach the replica)");
    CHECK_MSG(Vault::usable_after_conflicts(l3.ranges, rc3).empty(),
              "with the rewrite on record the branch has no usable claim");
    VaultContent l3b;
    l3b.ranges.push_back(RangeRecord{"phoneA", 0, {1000, 2000}});
    VaultContent second;
    second.ranges.push_back(RangeRecord{"phoneA", 0, {50000, 51000}});
    std::vector<RangeConflict> rc3b;
    Vault::merge(l3b, second, &rc3b);
    CHECK_MSG(rc3b.empty() && l3b.ranges.size() == 2,
              "a disjoint second record for one device merges as a second grant");

    VaultContent l4;
    l4.ranges.push_back(RangeRecord{"phoneA", 0, {0, 65536}});
    VaultContent other;
    other.ranges.push_back(RangeRecord{"phoneA", 1, {0, 65536}});
    std::vector<RangeConflict> rc4;
    Vault::merge(l4, other, &rc4);
    CHECK_MSG(rc4.empty() && l4.ranges.size() == 2, "same interval on a DIFFERENT branch is fine");

    VaultContent l5;
    l5.ranges.push_back(RangeRecord{"phoneA", 0, {0, 32768}});
    VaultContent bad5;
    bad5.ranges.push_back(RangeRecord{"phoneC", 0, {30000, 40000}});
    bool threw = false;
    try {
      Vault::merge(l5, bad5);
    } catch (const UnhandledRangeConflict&) {
      threw = true;
    }
    CHECK_MSG(threw, "merge with no sink THROWS on a range conflict (never silent)");
  }

  {
    VaultContent l;
    l.ranges.push_back(RangeRecord{"A", 0, {0, 32768}});
    VaultContent peer;
    peer.ranges.push_back(RangeRecord{"B", 0, {1000, 2000}});
    std::vector<RangeConflict> rc;
    Vault::merge(l, peer, &rc);
    CHECK_MSG(rc.empty(), "a peer record NESTED inside ours is a grant, not a conflict");
    const LeafRange* ours = nullptr;
    for (const auto& r : l.ranges)
      if (r.device_id == "A")
        ours = &r.range;
    CHECK_MSG(ours && ours->lo == 0 && ours->hi == 32768,
              "our record is UNCHANGED (a trim would show 0..1000); effective_range derives the remainder");
    CHECK_MSG(l.ranges.size() == 2, "the nested record is unioned in");

    VaultContent l2;
    l2.ranges.push_back(RangeRecord{"A", 0, {100, 200}});
    VaultContent p2;
    p2.ranges.push_back(RangeRecord{"B", 0, {150, 300}});
    std::vector<RangeConflict> rc2;
    Vault::merge(l2, p2, &rc2);
    CHECK_MSG(rc2.size() == 1, "a partial overlap is a conflict");
    const LeafRange *a2 = nullptr, *b2 = nullptr;
    for (const auto& r : l2.ranges) {
      if (r.device_id == "A")
        a2 = &r.range;
      if (r.device_id == "B")
        b2 = &r.range;
    }
    CHECK_MSG(a2 && a2->lo == 100 && a2->hi == 200, "our end is not clipped");
    CHECK_MSG(b2 && b2->lo == 150 && b2->hi == 300, "the peer's claim is recorded VERBATIM, not clipped");

    std::vector<RangeRecord> claims{{"A", 0, {0, 32768}}, {"A", 1, {0, 65536}}};
    std::vector<RangeConflict> conf{{0, "A", "B", {0, 32768}, {1000, 2000}}};
    const auto usable = Vault::usable_after_conflicts(claims, conf);
    bool has0 = false, has1 = false;
    for (const auto& r : usable) {
      if (r.change == 0)
        has0 = true;
      if (r.change == 1)
        has1 = true;
    }
    CHECK_MSG(!has0, "the CONFLICTED branch loses its authority (signing there freezes)");
    CHECK_MSG(has1, "an UNAFFECTED branch keeps signing (freeze is scoped, not wallet-wide)");
    CHECK_MSG(Vault::usable_after_conflicts(claims, {}).size() == 2, "no conflicts -> nothing frozen");

    bool refused = false;
    try {
      range_for(usable, "A", 0);
    } catch (const NoLeafRange&) {
      refused = true;
    }
    CHECK_MSG(refused, "after the freeze, the affected branch REFUSES to select a leaf");
    CHECK_MSG(range_for(usable, "A", 1).hi == 65536, "the unaffected branch still selects normally");
  }

  {
    const std::array<uint8_t, 48> key{};
    VaultContent snapshot;
    snapshot.writer = VaultWriter{"device", UINT64_MAX, 42};
    snapshot.writer->scanned_hash.back() = 0xa5;
    const auto back = Vault::open(key, test_scope, Vault::seal(key, test_scope, snapshot));
    CHECK_MSG(back && back->writer && back->writer->device_id == "device" && back->writer->sequence == UINT64_MAX &&
                  back->writer->scanned_height == 42 && back->writer->scanned_hash == snapshot.writer->scanned_hash,
              "writer header preserves the full sequence and hash");
    snapshot.writer->sequence = 0;
    bool refused = false;
    try {
      (void)Vault::seal(key, test_scope, snapshot);
    } catch (const std::invalid_argument&) {
      refused = true;
    }
    CHECK_MSG(refused, "zero is not an issued writer sequence");
    const VaultSequences expected{{"a", 9}, {"b", UINT64_MAX}};
    VaultSequences seen;
    auto record = Vault::encode_ranges({}, expected);
    CHECK_MSG(Vault::decode_ranges(record, seen) && seen == expected,
              "writer floors survive a local record round trip");
    record.pop_back();
    CHECK_MSG(!Vault::decode_ranges(record, seen), "truncated local writer record fails closed");
  }

  {
    if (sodium_init() >= 0) {
      const std::array<uint8_t, 48> vk{};
      std::vector<uint8_t> pt = {'S', 'P', 'C', 'V', 'L', 'T', 'P', '1'};
      auto pu32 = [&](uint32_t x) {
        for (int i = 0; i < 4; i++)
          pt.push_back(uint8_t(x >> (8 * i)));
      };
      pu32(0);
      pu32(0);
      pu32(0);
      const auto key = sha256(std::vector<uint8_t>(vk.begin(), vk.end()));
      unsigned char nonce[crypto_aead_xchacha20poly1305_ietf_NPUBBYTES] = {0};
      auto blob = vault_header(vk, test_scope, nonce);
      std::vector<uint8_t> ct(pt.size() + crypto_aead_xchacha20poly1305_ietf_ABYTES);
      unsigned long long ctlen = 0;
      crypto_aead_xchacha20poly1305_ietf_encrypt(ct.data(),
                                                 &ctlen,
                                                 pt.data(),
                                                 pt.size(),
                                                 blob.data(),
                                                 blob.size(),
                                                 nullptr,
                                                 nonce,
                                                 key.data());
      ct.resize(ctlen);
      blob.insert(blob.end(), ct.begin(), ct.end());

      const auto back = Vault::open(vk, test_scope, blob);
      CHECK_MSG(!back.has_value(), "a vault with an OLD content magic is REFUSED (no migration, single format)");
    }
  }

  {
    std::array<uint8_t, 48> a;
    a.fill(0xAB);
    secure_wipe(a);
    bool zeroed = true;
    for (auto x : a)
      if (x)
        zeroed = false;
    CHECK_MSG(zeroed, "secure_wipe zeroes a byte buffer");

    std::array<uint32_t, 12> w;
    w.fill(0xDEADBEEF);
    secure_wipe(w);
    bool wz = true;
    for (auto x : w)
      if (x)
        wz = false;
    CHECK_MSG(wz, "secure_wipe zeroes a WORD (uint32) buffer by bytes");

    std::array<uint8_t, 32> b;
    b.fill(0xCD);
    {
      ScopeWipe guard(b);
    }
    bool bz = true;
    for (auto x : b)
      if (x)
        bz = false;
    CHECK_MSG(bz, "ScopeWipe zeroes its buffer when the scope exits");
  }

  TU_DONE();
}
