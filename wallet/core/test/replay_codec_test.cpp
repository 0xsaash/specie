// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Check the unsigned replay record against its frozen payment and bridge vectors.
#include "binding_replay_fixture.h"
#include "test_util.h"
#include <fstream>
#include <sstream>

using namespace specie::wallet;
using specie::wallet::test::mkreplay;
namespace {
bool back_pair_roundtrip(const ReplayBlob& r) {
  auto back = ReplayBlob::deserialize(r.serialize());
  if (!back || back->network_id != r.network_id || back->fork_id != r.fork_id)
    return false;
  ReplayBlob other = r;
  other.fork_id ^= 1;
  return !(other == r) && (*back == r);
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

  {
    ReplayBlob full = mkreplay(500);
    full.inputs.resize(MAX_INPUTS);
    full.outputs.resize(MAX_OUTPUTS);
    const auto bytes = full.serialize();
    CHECK(ReplayBlob::deserialize(bytes) == std::optional<ReplayBlob>{full});
    for (bool inputs : {true, false}) {
      auto over = full;
      if (inputs)
        over.inputs.emplace_back();
      else
        over.outputs.emplace_back();
      bool refused = false;
      try {
        (void)over.serialize();
      } catch (const std::invalid_argument&) {
        refused = true;
      }
      CHECK_MSG(refused, "an oversized payment cannot be written into a signing journal or backup");
      auto stored = bytes;
      const size_t count = inputs ? 25 : 26 + MAX_INPUTS * Hash{}.size();
      ++stored[count];
      // A complete extra input or fixed output, so the count alone makes this record invalid.
      stored.insert(stored.begin() + count + 1, inputs ? Hash{}.size() : 2 * Hash{}.size() + 8, 0);
      CHECK_MSG(!ReplayBlob::deserialize(stored), "a complete oversized replay record is rejected on read");
    }
  }
  TU_DONE();
}
