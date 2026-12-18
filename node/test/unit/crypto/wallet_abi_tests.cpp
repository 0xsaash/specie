// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Behaviour checks for the deployed C++ consensus crypto primitives (suite consensus_crypto).
// Covers the poseidon2 commitment (determinism, dependence on every input, the amount upper bound),
// the active-scheme signature verifier reached through the sig_scheme seam, and CoinState
// membership lookups. The verifier is first shown to accept the conformance signature, so each
// rejection (garbage, wrong length, every null pointer, wrong message) is measured against a
// verifier that does accept a valid input.
// The full positive and negative signature known-answer tests live in the WOTS+ KAT suite; byte
// identity of poseidon2 is gated by the equivalence and state KAT tests.

#include <tx/transaction.hpp>
#include <chainstate/wallet_abi.h>
#include <wallet/core/include/specie/wallet/specie_wallet.h>
#include <ledger/sig_scheme.h>
#include <ledger/coin_state.hpp>
#include <ledger/word_codec.h>

#include <univalue.h>
#include <boost/test/unit_test.hpp>

#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

using specie::tx::Word;
using specie::tx::Commitment;
using specie::ledger::CoinState;
using specie::ledger::CoinStateStatus;

namespace {
Word Wd(uint8_t base) {
  Word w{};
  for (int i = 0; i < 8; ++i)
    w[i * 4] = base + i;
  return w;
}

// Reads a 12-limb Word written as 96 hex digits, eight per limb.
Word WordFromLimbHex(const std::string& s) {
  BOOST_REQUIRE_EQUAL(s.size(), 96u);
  uint32_t limbs[12];
  for (int i = 0; i < 12; ++i)
    limbs[i] = static_cast<uint32_t>(std::strtoul(s.substr(i * 8, 8).c_str(), nullptr, 16));
  Word w{};
  specie::ledger::WordToBytes(limbs, w.data());
  return w;
}

std::vector<uint8_t> BytesFromHex(const std::string& s) {
  BOOST_REQUIRE(s.size() % 2 == 0);
  std::vector<uint8_t> b(s.size() / 2);
  for (size_t i = 0; i < b.size(); ++i)
    b[i] = static_cast<uint8_t>(std::strtoul(s.substr(i * 2, 2).c_str(), nullptr, 16));
  return b;
}
}

BOOST_AUTO_TEST_SUITE(consensus_crypto)

BOOST_AUTO_TEST_CASE(commitment_determinism_and_a_max) {
  const auto owner = Wd(0x20), salt = Wd(0x55), owner2 = Wd(0x21), salt2 = Wd(0x56);
  Word c1{}, c2{};
  BOOST_REQUIRE_MESSAGE(Commitment(100, owner, salt, c1), "commit ok");
  BOOST_REQUIRE(Commitment(100, owner, salt, c2));
  BOOST_CHECK_MESSAGE(c1 == c2, "commit deterministic");

  Word c{};
  BOOST_CHECK_MESSAGE(Commitment(101, owner, salt, c) && c != c1, "commit depends on amount");
  BOOST_CHECK_MESSAGE(Commitment(100, owner2, salt, c) && c != c1, "commit depends on owner");
  BOOST_CHECK_MESSAGE(Commitment(100, owner, salt2, c) && c != c1, "commit depends on salt");

  BOOST_CHECK_EQUAL(specie::tx::A_MAX, 0xFFFFFFFFull);
  BOOST_CHECK_MESSAGE(Commitment(specie::tx::A_MAX, owner, salt, c), "commit at A_MAX (2^32-1) ok");
  BOOST_CHECK_MESSAGE(!Commitment(specie::tx::A_MAX + 1, owner, salt, c), "amount > A_MAX -> rejected");
}

BOOST_AUTO_TEST_CASE(sig_verify_rejects_garbage) {
  using specie::ledger::VerifyTxSig;
  const auto owner = Wd(1), msg = Wd(2);
  const std::vector<uint8_t> junk(specie::ledger::kSigBytes, 0x09);
  BOOST_CHECK_MESSAGE(!VerifyTxSig(owner.data(), msg.data(), junk.data(), junk.size()),
                      "verify(garbage, correct length) -> reject");
  BOOST_CHECK_MESSAGE(!VerifyTxSig(owner.data(), msg.data(), junk.data(), 10), "verify(wrong length) -> reject");
  BOOST_CHECK_MESSAGE(!VerifyTxSig(nullptr, msg.data(), junk.data(), junk.size()), "verify(null owner) -> reject");
}

BOOST_AUTO_TEST_CASE(sig_verify_accepts_the_conformance_signature_and_rejects_each_defect) {
  using specie::ledger::VerifyTxSig;
  std::ifstream f("conformance/xmss_signature_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/xmss_signature_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE(j.read(ss.str()));
  const UniValue& v = j["vector"];
  BOOST_REQUIRE(v["verify"].get_bool());
  const Word owner = WordFromLimbHex(v["owner_root"].get_str());
  Word msg = WordFromLimbHex(v["message"].get_str());
  const auto sig = BytesFromHex(v["sig_wire_hex"].get_str());
  BOOST_REQUIRE_EQUAL(sig.size(), specie::ledger::kSigBytes);

  BOOST_REQUIRE_MESSAGE(VerifyTxSig(owner.data(), msg.data(), sig.data(), sig.size()),
                        "the conformance signature verifies through the consensus seam");
  BOOST_CHECK(!VerifyTxSig(nullptr, msg.data(), sig.data(), sig.size()));
  BOOST_CHECK(!VerifyTxSig(owner.data(), nullptr, sig.data(), sig.size()));
  BOOST_CHECK(!VerifyTxSig(owner.data(), msg.data(), nullptr, sig.size()));
  BOOST_CHECK(!VerifyTxSig(owner.data(), msg.data(), sig.data(), sig.size() - 1));
  auto longer = sig;
  longer.push_back(0x00);
  BOOST_CHECK_MESSAGE(!VerifyTxSig(owner.data(), msg.data(), longer.data(), longer.size()),
                      "a valid signature with one trailing byte is rejected: the length is exact");
  msg[0] ^= 0x01;
  BOOST_CHECK_MESSAGE(!VerifyTxSig(owner.data(), msg.data(), sig.data(), sig.size()),
                      "the same signature over a different message is rejected");
}

BOOST_AUTO_TEST_CASE(engine_membership) {
  CoinState eng;
  Word coin{};
  BOOST_REQUIRE(Commitment(500, Wd(0x70), Wd(0x90), coin));
  const auto absent = Wd(0xAB);

  BOOST_CHECK_MESSAGE(!eng.Contains(coin.data()), "commitment absent before insert");

  std::vector<uint64_t> slot;
  eng.PeekCreates(1, slot);
  specie::ledger::PlacedBlock b;
  b.txs.push_back({{}, {{coin, slot.empty() ? 0 : slot[0]}}});
  specie::ledger::Word root{};
  std::vector<uint8_t> rec;
  BOOST_CHECK_MESSAGE(eng.ApplyPlaced(b, root, rec) == CoinStateStatus::OK, "apply insert(coin)");
  BOOST_CHECK_MESSAGE(eng.Contains(coin.data()), "commitment live after insert");
  BOOST_CHECK_MESSAGE(!eng.Contains(absent.data()), "unrelated commitment absent");
}

BOOST_AUTO_TEST_CASE(abi_hash_and_commit_reject_noncanonical_limbs) {
  uint8_t canon[48]{}, noncanon_p[48]{}, noncanon_max[48]{}, out[48]{};
  noncanon_p[0] = 0x01;
  noncanon_p[3] = 0x7f;
  noncanon_max[0] = noncanon_max[1] = noncanon_max[2] = noncanon_max[3] = 0xff;

  BOOST_CHECK_EQUAL(specie_hash_h2(canon, canon, out), 1);
  BOOST_CHECK_EQUAL(specie_hash_h2(noncanon_p, canon, out), -1);
  BOOST_CHECK_EQUAL(specie_hash_h2(canon, noncanon_max, out), -1);

  BOOST_CHECK_EQUAL(specie_commit(100, canon, canon, out), 1);
  BOOST_CHECK_EQUAL(specie_commit(100, noncanon_p, canon, out), -1);
  BOOST_CHECK_EQUAL(specie_commit(100, canon, noncanon_max, out), -1);
}

BOOST_AUTO_TEST_CASE(abi_sig_verify_rejects_noncanonical_msg) {
  uint8_t canon[48]{}, noncanon_p[48]{}, noncanon_max[48]{};
  noncanon_p[0] = 0x01;
  noncanon_p[3] = 0x7f;
  noncanon_max[0] = noncanon_max[1] = noncanon_max[2] = noncanon_max[3] = 0xff;
  // All-zero kSigBytes passes XMSS wire deserialization, so msg would reach message_digits -> permute24.
  const std::vector<uint8_t> zero_sig(specie::ledger::kSigBytes, 0);

  BOOST_CHECK_EQUAL(specie_sig_verify(canon, canon, zero_sig.data(), zero_sig.size()), 0);
  BOOST_CHECK_EQUAL(specie_sig_verify(canon, noncanon_p, zero_sig.data(), zero_sig.size()), -1);
  BOOST_CHECK_EQUAL(specie_sig_verify(canon, noncanon_max, zero_sig.data(), zero_sig.size()), -1);
}

BOOST_AUTO_TEST_SUITE_END()
