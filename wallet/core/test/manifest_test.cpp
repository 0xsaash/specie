// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the public backup / watch-only keychain manifest codec.
// Checks deterministic serialization, round-trip of network, account, device range and roots,
// and rejection of tampered, truncated and junk input, including an unknown network byte whose
// checksum is recomputed so only the network decode can catch it.
// Pure value logic: no keygen and no ABI.

#include "specie/wallet/address.h"
#include "specie/wallet/keychain_manifest.h"
#include "specie/wallet/sha256.h"

#include <algorithm>
#include <cstdio>

using namespace specie::wallet;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

int main() {
  KeychainManifest m;
  m.net = Network::Mainnet;
  m.account = 2;
  m.active_index = 3;
  m.range_lo = 10;
  m.range_hi = (1ull << 20);
  for (uint32_t i = 0; i < 3; i++) {
    ManifestRoot r;
    r.index = i;
    r.owner.fill(uint8_t(0x10 + i));
    m.roots.push_back(r);
  }

  const auto bytes = serialize_manifest(m);
  Check(serialize_manifest(m) == bytes, "serialize is deterministic");

  const auto back = deserialize_manifest(bytes);
  Check(back.has_value(), "round-trips (deserializes)");
  if (back) {
    Check(back->net == Network::Mainnet && back->account == 2 && back->active_index == 3, "scalar fields round-trip");
    Check(back->range_lo == 10 && back->range_hi == (1ull << 20), "device range round-trips");
    Check(back->roots.size() == 3 && back->roots[2].index == 2 && back->roots[2].owner[0] == 0x12,
          "roots round-trip (index + owner)");
  }

  auto t = bytes;
  t[20] ^= 0xFF;
  Check(!deserialize_manifest(t).has_value(), "tampered byte -> rejected (checksum)");

  auto tr = bytes;
  tr.resize(bytes.size() - 1);
  Check(!deserialize_manifest(tr).has_value(), "truncated -> rejected");

  Check(!deserialize_manifest(std::vector<uint8_t>(80, 0xAB)).has_value(), "bad magic / junk -> rejected");

  {
    auto recsum = [](std::vector<uint8_t>& v) {
      const auto ck = sha256(std::vector<uint8_t>(v.begin(), v.end() - 32));
      std::copy(ck.begin(), ck.end(), v.end() - 32);
    };
    auto bad = bytes;
    bad[9] = 3;
    recsum(bad);
    Check(!deserialize_manifest(bad).has_value(), "unknown network byte (3) -> REJECTED (was: silently Regtest)");
    auto rg = bytes;
    rg[9] = 2;
    recsum(rg);
    const auto rgk = deserialize_manifest(rg);
    Check(rgk.has_value() && rgk->net == Network::Regtest, "network byte 2 stays valid (Regtest)");
  }

  {
    auto branches = m;
    auto change = m.roots.front();
    change.change = 1;
    branches.roots.push_back(change);
    const auto both = deserialize_manifest(serialize_manifest(branches));
    Check(both && both->roots.back().change == 1, "receive and change at the same index survive");
    branches.roots.push_back(change);
    Check(!deserialize_manifest(serialize_manifest(branches)), "duplicate branch and index refused");
    branches.roots.pop_back();
    branches.roots.back().change = 2;
    Check(!deserialize_manifest(serialize_manifest(branches)), "unknown address branch refused");
  }

  KeychainManifest e;
  const auto eb = serialize_manifest(e);
  const auto ebk = deserialize_manifest(eb);
  Check(ebk.has_value() && ebk->roots.empty() && ebk->net == Network::Regtest, "empty-roots round-trip");

  {
    KeychainManifest bad = m;
    for (int b = 0; b < 4; ++b)
      bad.roots[1].owner[b] = uint8_t(WORD_FIELD_PRIME >> (8 * b));
    Check(!deserialize_manifest(serialize_manifest(bad)).has_value(),
          "non-canonical owner root (limb == P) -> rejected even with valid checksum");

    KeychainManifest ok = m;
    const uint32_t max_canon = WORD_FIELD_PRIME - 1;
    for (int b = 0; b < 4; ++b)
      ok.roots[1].owner[b] = uint8_t(max_canon >> (8 * b));
    Check(deserialize_manifest(serialize_manifest(ok)).has_value(),
          "canonical owner root (limb == P - 1) -> accepted (control)");
  }

  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
