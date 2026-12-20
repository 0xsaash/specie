// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks that wallet-built transactions match the node's consensus serialization and digest.
// Builds a wallet Tx, maps it to the node transaction type with node_serialize, round-trips it
// through the node's canonical Deserialize, and confirms node_digest equals specie::tx::Txid.
// Also checks the signing domain: the digest binds the network and fork pair the Tx carries,
// unstamped or unknown pairs are refused, and sig/input count mismatches are refused.
// No key generation is needed, so the test is fast.

#include "node_tx.hpp"

#include <tx/transaction.hpp>

#include "specie/wallet/address.h"
#include "specie/wallet/tx_builder.h"
#include "specie/wallet/tx_sign.h"

#include <cstdio>
#include <cstring>
#include <optional>
#include <string>
#include <vector>

using namespace specie::wallet;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

class CounterSalt : public SaltSource {
public:
  Salt next() override {
    Salt s{};
    uint32_t v = ++ctr_;
    for (int b = 0; b < 4; b++)
      s[b] = uint8_t(v >> (8 * b));
    return s;
  }
  uint32_t ctr_ = 0;
};
static OwnerRoot mkowner(uint8_t b) {
  OwnerRoot o{};
  o[0] = b;
  return o;
}
static Coin mkcoin(uint64_t amount, uint8_t id, const OwnerRoot& owner) {
  Coin c;
  c.slot = id;
  c.amount = amount;
  c.owner = owner;
  c.salt[0] = id;
  c.commitment[0] = id;
  return c;
}

int main() {
  CounterSalt salts;
  TxBuilder builder(salts);
  const OwnerRoot mine = mkowner(0xA1), recipient = mkowner(0x99);

  Tx tx = builder.build({mkcoin(5'000'000, 1, mine)}, BuildRequest{recipient, 1'000'000, mine, std::nullopt, 0});
  Check(tx.inputs.size() == 1 && tx.outputs.size() == 2, "built 1-in/2-out tx");

  {
    bool threw = false;
    try {
      (void)specie::walletd::node_digest(tx);
    } catch (const std::exception&) {
      threw = true;
    }
    Check(threw, "node_digest REFUSES an unstamped tx (network_id 0 is not a designated network)");
  }
  specie::walletd::stamp_signing_domain(tx, Network::Regtest, 0);
  Check(tx.network_id == 3 && tx.fork_id == 0, "regtest tip 0 stamps (network 3, fork 0 — the launch schedule entry)");

  auto missing = tx;
  missing.inputs.front().coin.slot.reset();
  for (bool serialize : {false, true}) {
    bool refused = false;
    try {
      if (serialize) {
        SignedTx unsigned_tx{missing, {}, {}};
        unsigned_tx.sigs.resize(missing.inputs.size());
        specie::walletd::node_serialize(unsigned_tx);
      } else {
        specie::walletd::node_digest(missing);
      }
    } catch (const std::invalid_argument& e) {
      refused = std::string_view(e.what()).starts_with("INPUT_SLOT_REQUIRED");
    }
    Check(refused, "unknown placement cannot be digested or serialized as slot zero");
  }
  tx.inputs.front().coin.slot = 0;
  SignedTx st;
  st.tx = tx;
  st.sigs.resize(tx.inputs.size());
  st.txid = specie::walletd::node_digest(tx);

  const std::vector<uint8_t> wire = specie::walletd::node_serialize(st);
  specie::tx::SpecieTransaction back;
  Check(specie::tx::Deserialize(wire, back), "node Deserialize accepts the builder's serialized tx");
  Check(back.inputs.size() == tx.inputs.size() && back.outputs.size() == tx.outputs.size(), "in/out counts round-trip");

  auto eqw = [](const specie::tx::Word& nw, const auto& ww) { return std::memcmp(nw.data(), ww.data(), 48) == 0; };
  bool fields_ok = back.inputs[0].amount == tx.inputs[0].coin.amount &&
                   eqw(back.inputs[0].owner, tx.inputs[0].coin.owner) &&
                   back.outputs[0].amount == tx.outputs[0].amount && eqw(back.outputs[0].owner, tx.outputs[0].owner) &&
                   eqw(back.outputs[0].salt, tx.outputs[0].salt) && back.outputs[1].amount == tx.outputs[1].amount;
  Check(fields_ok, "amounts/owner/salt round-trip");

  Check(specie::walletd::node_digest(tx) == st.txid, "node_digest deterministic");
  specie::tx::Word d{};
  Check(specie::tx::Txid(back, 3u, 1u, d), "specie::tx::Txid on reconstructed tx");
  Hash dh{};
  std::copy(d.begin(), d.end(), dh.begin());
  Check(dh == st.txid, "node_digest(tx) == specie::tx::Txid(deserialize(serialize(tx)), regtest, tip+1)");

  {
    auto digest_under = [&](Network n) {
      Tx t = tx;
      specie::walletd::stamp_signing_domain(t, n, 0);
      return specie::walletd::node_digest(t);
    };
    auto node_under = [&](uint32_t net) {
      specie::tx::Word w{};
      Hash h{};
      if (!specie::tx::Txid(back, net, 1u, w))
        return h;
      std::copy(w.begin(), w.end(), h.begin());
      return h;
    };
    const Hash d_main = digest_under(Network::Mainnet), d_test = digest_under(Network::Testnet),
               d_reg = digest_under(Network::Regtest);
    Check(d_main != d_test && d_test != d_reg && d_main != d_reg,
          "mainnet / testnet / regtest digests of one tx are pairwise distinct");
    Check(d_main == node_under(1u), "wallet digest under mainnet == node Txid(net 1, tip+1)");
    Check(d_test == node_under(2u), "wallet digest under testnet == node Txid(net 2, tip+1)");
    Check(d_reg == node_under(3u), "wallet digest under regtest == node Txid(net 3, tip+1)");
    Check(specie::walletd::signing_network_id(Network::Mainnet) == 1 &&
              specie::walletd::signing_network_id(Network::Testnet) == 2 &&
              specie::walletd::signing_network_id(Network::Regtest) == 3,
          "designations mainnet 1 / testnet 2 / regtest 3");
    Check(std::string(specie::walletd::node_chain_name(Network::Mainnet)) == "main" &&
              std::string(specie::walletd::node_chain_name(Network::Testnet)) == "test" &&
              std::string(specie::walletd::node_chain_name(Network::Regtest)) == "regtest",
          "node chain names main / test / regtest");
    Tx unknown = tx;
    unknown.fork_id = 0xFFFFu;
    bool threw = false;
    try {
      (void)specie::walletd::node_digest(unknown);
    } catch (const std::exception&) {
      threw = true;
    }
    Check(threw, "a stored fork_id absent from the schedule is REFUSED");
  }

  {
    auto serialize_throws = [&](size_t n_sigs) {
      SignedTx bad;
      bad.tx = tx;
      bad.txid = st.txid;
      bad.sigs.resize(n_sigs);
      try {
        specie::walletd::node_serialize(bad);
        return false;
      } catch (const std::exception&) {
        return true;
      }
    };
    Check(serialize_throws(0), "to_node_tx REFUSES 0 sigs for a 1-input tx (count mismatch)");
    Check(serialize_throws(2), "to_node_tx REFUSES 2 sigs for a 1-input tx (count mismatch)");
    Check(!serialize_throws(1), "to_node_tx ACCEPTS exactly one sig per input (control)");
  }

  {
    // Non-canonical words (limb >= WORD_FIELD_PRIME) must be rejected before Txid/commitment.
    std::array<uint8_t, 48> bad_word{};
    for (int b = 0; b < 4; ++b)
      bad_word[b] = uint8_t(WORD_FIELD_PRIME >> (8 * b));

    auto expect_noncanon = [&](const Tx& t, const char* label) {
      std::string what;
      try {
        (void)specie::walletd::node_digest(t);
      } catch (const std::exception& e) {
        what = e.what();
      }
      Check(what.find("non-canonical") != std::string::npos, label);
    };

    {
      Tx bad = tx;
      bad.inputs[0].coin.owner = bad_word;
      expect_noncanon(bad, "node_digest rejects non-canonical input owner");
    }
    {
      Tx bad = tx;
      bad.inputs[0].coin.salt = bad_word;
      expect_noncanon(bad, "node_digest rejects non-canonical input salt");
    }
    {
      Tx bad = tx;
      bad.outputs[0].owner = bad_word;
      expect_noncanon(bad, "node_digest rejects non-canonical output owner");
    }
    {
      Tx bad = tx;
      bad.outputs[0].salt = bad_word;
      expect_noncanon(bad, "node_digest rejects non-canonical output salt");
    }

    Tx v2 = tx;
    v2.version = TX_VERSION_V2;
    v2.outputs.resize(1);
    v2.chain_id = mkowner(0x21);
    v2.a_lock = 100'000;
    v2.mint_selector = 7;
    v2.dest = mkowner(0x22);
    v2.nonce = mkowner(0x23);
    bool v2_ok = false;
    try {
      (void)specie::walletd::node_digest(v2);
      v2_ok = true;
    } catch (const std::exception&) {
      v2_ok = false;
    }
    Check(v2_ok, "node_digest accepts canonical v2 bridge-lock tx (control)");

    {
      Tx bad = v2;
      bad.chain_id = bad_word;
      expect_noncanon(bad, "node_digest rejects non-canonical v2 chain_id");
    }
    {
      Tx bad = v2;
      bad.dest = bad_word;
      expect_noncanon(bad, "node_digest rejects non-canonical v2 dest");
    }
    {
      Tx bad = v2;
      bad.nonce = bad_word;
      expect_noncanon(bad, "node_digest rejects non-canonical v2 nonce");
    }
    {
      Tx bad = v2;
      bad.mint_selector = WORD_FIELD_PRIME;
      expect_noncanon(bad, "node_digest rejects non-canonical v2 mint_selector");
    }
  }

  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
