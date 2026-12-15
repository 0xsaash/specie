// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that the block value rule is enforced when a block connects.
// The rule: coinbase sum equals emission(height) plus the sec fee, inputs are conserved, and the
// realized fee is burned. Neither the coin state tree (opaque commitments, no value accumulator) nor
// the signature gate (a coinbase has no input) limits how much a coinbase mints, so this gate is the
// only supply enforcement.
// Cases: over- and under-emission are refused and exact emission connects; a mined fee-bearing spend
// burns its realized fee; the node recomputes the floating change output at block assembly.
// Each test runs its own node with a private temporary data directory.

#include <node/node_context.hpp>
#include <ledger/ledger_abi.h>
#include <tx/transaction.hpp>
#include <mempool/mempool.hpp>
#include "util/mempool_fixture.hpp"
#include <sync.h>
#include <kernel/cs_main.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <filesystem>
#include <fstream>
#include <vector>

using namespace specie::tx;
using namespace specie::testfix;
using MO = specie::node::NodeContext::MintOutcome;
namespace sfs = std::filesystem;

namespace {
bool CoinLive(const specie::node::NodeContext& node, const Word& owner, uint64_t height, uint64_t amount) {
  Word c{};
  if (!CoinbaseCommitment(height, 0, amount, owner, c))
    return false;
  return node.CoinIsLive(c.data()) == 1;
}
bool LoadFixture(const char* path, Word& owner, std::vector<std::vector<uint8_t>>& sigs) {
  std::ifstream f(path, std::ios::binary);
  if (!f)
    return false;
  f.read(reinterpret_cast<char*>(owner.data()), 48);
  if (f.gcount() != 48)
    return false;
  for (int i = 0; i < FIXTURE_NSIGS; ++i) {
    uint8_t lb[4];
    f.read(reinterpret_cast<char*>(lb), 4);
    if (f.gcount() != 4)
      return false;
    uint32_t len = lb[0] | (lb[1] << 8) | (lb[2] << 16) | (uint32_t(lb[3]) << 24);
    std::vector<uint8_t> s(len);
    f.read(reinterpret_cast<char*>(s.data()), len);
    if ((uint32_t)f.gcount() != len)
      return false;
    sigs.push_back(std::move(s));
  }
  return true;
}

constexpr int REGTEST_MATURITY = 8;
}

BOOST_AUTO_TEST_SUITE(ledger_value_gate)

// spec: rule:coinbase
BOOST_AUTO_TEST_CASE(coinbase_emission_exact_or_rejected) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-ledger-value-gate";
  sfs::remove_all(dir);

  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE_MESSAGE(node->Startup(), "regtest node Startup (genesis @ 0)");

  Word owner{};
  owner[0] = 0x11;
  const uint64_t emis = Emission(1);
  BOOST_REQUIRE_MESSAGE(emis > 2, "emission(1) > 0");

  BOOST_CHECK_MESSAGE(!node->ConnectCoinbaseBlock({{emis * 10, owner}}), "coinbase = 10x emission -> connect refused");
  BOOST_CHECK_MESSAGE(node->Height() == 0, "tip NOT advanced");
  BOOST_CHECK_MESSAGE(!CoinLive(*node, owner, 1, emis * 10), "inflated coin NOT live");

  BOOST_CHECK_MESSAGE(!node->ConnectCoinbaseBlock({{emis - 1, owner}}), "coinbase = emission-1 -> connect refused");
  BOOST_CHECK_MESSAGE(node->Height() == 0, "tip NOT advanced");

  BOOST_CHECK_MESSAGE(node->ConnectCoinbaseBlock({{emis, owner}}), "coinbase = emission(1) -> connected");
  BOOST_CHECK_MESSAGE(node->Height() == 1, "tip advanced to 1");
  BOOST_CHECK_MESSAGE(!CoinLive(*node, owner, 1, emis), "minted coin NOT yet live (immature — regtest maturity=1)");

  BOOST_CHECK_MESSAGE(!node->ConnectCoinbaseBlock({{Emission(2) + 1, owner}}), "h2 over-emission -> refused");
  BOOST_CHECK_MESSAGE(node->Height() == 1, "tip still 1");
  BOOST_CHECK_MESSAGE(node->ConnectCoinbaseBlock({{Emission(2), owner}}) && node->Height() == 2,
                      "h2 exact emission -> connected");
  BOOST_CHECK_MESSAGE(!CoinLive(*node, owner, 1, emis), "h1 coin still immature at h2 (matures at h1+MATURITY)");

  for (int h = 3; h <= 1 + REGTEST_MATURITY; ++h)
    BOOST_REQUIRE_MESSAGE(node->ConnectCoinbaseBlock({{Emission((uint64_t)h), owner}}), "mine exact-emission coinbase");
  BOOST_CHECK_MESSAGE(node->Height() == 1 + REGTEST_MATURITY, "tip at h1+MATURITY");
  BOOST_CHECK_MESSAGE(CoinLive(*node, owner, 1, emis), "h1 coin live in R after maturing at h1+MATURITY");

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(coinbase_burns_realized_fee) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-ledger-fee-conservation";
  sfs::remove_all(dir);

  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE_MESSAGE(node->Startup(), "regtest node Startup");

  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadFixture("node/test/fixtures/mempool_keys.bin", owner, sigs) &&
                            (int)sigs.size() == FIXTURE_NSIGS,
                        "load signature fixture (run gen_mempool_fixture)");
  MechanicsTxs m = BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];

  BOOST_REQUIRE_MESSAGE(node->ConnectCoinbaseBlock({{COIN1_AMOUNT, owner}}) && node->Height() == 1,
                        "coin1 coinbase (h1)");
  for (int hh = 2; hh <= 1 + REGTEST_MATURITY; ++hh)
    BOOST_REQUIRE_MESSAGE(node->ConnectCoinbaseBlock({{Emission((uint64_t)hh), owner}}),
                          "mine exact-emission coinbase to mature coin1");
  Word coin1{};
  BOOST_REQUIRE_MESSAGE(Commitment(COIN1_AMOUNT, owner, Coin1Salt(), coin1), "coin1 commitment");
  BOOST_REQUIRE_MESSAGE(node->CoinIsLive(coin1.data()) == 1, "coin1 live + mature (at h1+MATURITY)");

  {
    LOCK(::cs_main);
    BOOST_REQUIRE_MESSAGE(node->Mempool().Accept(m.t1) == specie::mempool::AcceptResult::ACCEPTED,
                          "fee-bearing spend accepted");
  }
  const int spend_h = 2 + REGTEST_MATURITY;
  std::string hash;
  BOOST_REQUIRE_MESSAGE(node->GenerateBlock(owner, {}, hash) == MO::Connected && node->Height() == spend_h,
                        "GenerateBlock mines coinbase + t1");

  BlockBody body;
  int h = 0;
  BOOST_REQUIRE_MESSAGE(node->GetBlockBody(hash, body, h) && h == spend_h, "read connected block body");
  BOOST_REQUIRE_MESSAGE(body.coinbase.size() == 1 && body.txs.size() == 1,
                        "block has 1 coinbase + the 1 fee-bearing tx");
  const uint64_t sec_cb = specie_sec_fee((uint64_t)spend_h, COIN1_AMOUNT);
  BOOST_CHECK_MESSAGE(body.coinbase[0].amount == Emission((uint64_t)spend_h) + sec_cb,
                      "coinbase == emission + sec (weld 7); the realized fee is still BURNED, not absorbed — got "
                          << body.coinbase[0].amount << " want " << (Emission((uint64_t)spend_h) + sec_cb));

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(node_recomputes_floating_change_at_assembly) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-ledger-floating-change";
  sfs::remove_all(dir);

  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE_MESSAGE(node->Startup(), "regtest node Startup");

  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadFixture("node/test/fixtures/mempool_keys.bin", owner, sigs) &&
                            (int)sigs.size() == FIXTURE_NSIGS,
                        "load fixture");
  MechanicsTxs m = BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];

  const uint64_t submitted = m.t1.outputs.back().amount;
  m.t1.outputs.back().amount = submitted - 500;

  BOOST_REQUIRE_MESSAGE(node->ConnectCoinbaseBlock({{COIN1_AMOUNT, owner}}) && node->Height() == 1,
                        "coin1 coinbase (h1)");
  for (int hh = 2; hh <= 1 + REGTEST_MATURITY; ++hh)
    BOOST_REQUIRE_MESSAGE(node->ConnectCoinbaseBlock({{Emission((uint64_t)hh), owner}}),
                          "mine exact-emission coinbase to mature coin1");
  Word coin1{};
  BOOST_REQUIRE_MESSAGE(Commitment(COIN1_AMOUNT, owner, Coin1Salt(), coin1) && node->CoinIsLive(coin1.data()) == 1,
                        "coin1 live");

  {
    LOCK(::cs_main);
    BOOST_REQUIRE_MESSAGE(node->Mempool().Accept(m.t1) == specie::mempool::AcceptResult::ACCEPTED,
                          "wrong-change spend admitted (dig excludes change)");
  }
  const int spend_h = 2 + REGTEST_MATURITY;
  std::string hash;
  BOOST_REQUIRE_MESSAGE(node->GenerateBlock(owner, {}, hash) == MO::Connected && node->Height() == spend_h,
                        "block connects — node recomputed the change (else BadConservation)");

  BlockBody body;
  int h = 0;
  BOOST_REQUIRE_MESSAGE(node->GetBlockBody(hash, body, h) && h == spend_h && body.txs.size() == 1, "read the mined tx");
  const uint64_t sec_ch = specie_sec_fee((uint64_t)spend_h, COIN1_AMOUNT);
  BOOST_CHECK_MESSAGE(body.txs[0].outputs.back().amount == submitted - sec_ch,
                      "mined change == Σin − realized − sec (recomputed), NOT the −500 we submitted — got "
                          << body.txs[0].outputs.back().amount << " want " << (submitted - sec_ch));

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
