// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Unit tests for specie-miner's extraNonce PoW midstate, height-based owner rotation, template
// parsing, and real-PoW regtest block submission.

#include <chainstate/blake3_pow.hpp>
#include <chainstate/block.hpp>
#include <chainstate/block_submit_outcome.h>
#include <chainstate/chainparams.hpp>
#include <chainstate/pow.hpp>
#include <miner_core.hpp>
#include <node/node_context.hpp>
#include <tinyformat.h>
#include <univalue.h>
#include <util/strencodings.h>

#include <boost/test/unit_test.hpp>

#include <array>
#include <atomic>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <limits>
#include <string>
#include <vector>

namespace {

CBlockHeader MakeCanonicalHeader() {
  CBlockHeader h;
  h.SetNull();
  h.nVersion = 1;
  for (size_t i = 0; i < 32; ++i) {
    h.hashPrevBlock.begin()[i] = static_cast<uint8_t>(0x10 + i);
    h.payloadRoot.begin()[i] = static_cast<uint8_t>(0xA0 + i);
  }
  h.nTime = 1893456789u;
  h.nBits = 0x207fffffu;
  h.nNonce = 0x01020304u;
  h.rulesVersion = 1;
  h.extraNonce = 0;
  h.baseFee = 0x0011223344556677ULL;
  auto fill_canon = [](uint384& w, uint8_t seed) {
    for (int limb = 0; limb < 12; ++limb) {
      const uint32_t v = (static_cast<uint32_t>(seed) << 20u) | static_cast<uint32_t>(limb * 0x10203u);
      w.begin()[limb * 4 + 0] = static_cast<uint8_t>(v & 0xFFu);
      w.begin()[limb * 4 + 1] = static_cast<uint8_t>((v >> 8u) & 0xFFu);
      w.begin()[limb * 4 + 2] = static_cast<uint8_t>((v >> 16u) & 0xFFu);
      w.begin()[limb * 4 + 3] = static_cast<uint8_t>((v >> 24u) & 0x3Fu);
    }
  };
  fill_canon(h.stateRoot, 0x11);
  fill_canon(h.ringRoot, 0x22);
  fill_canon(h.executionRoot, 0x33);
  fill_canon(h.bridgeRoot, 0x44);
  return h;
}

std::string CanonicalOwnerHex(uint8_t tag) {
  std::array<uint8_t, 48> raw{};
  for (int limb = 0; limb < 12; ++limb)
    raw[limb * 4] = static_cast<uint8_t>(tag + limb);
  return HexStr(raw);
}

}

BOOST_AUTO_TEST_SUITE(specie_miner_tests)

BOOST_AUTO_TEST_CASE(midstate_matches_pow_hash_across_extra_nonces) {
  CBlockHeader base = MakeCanonicalHeader();
  const auto ms = specie::crypto::PrepareExtraNonceMidstate(base);
  BOOST_REQUIRE(ms.has_value());

  const uint64_t samples[] = {
      0ULL,
      1ULL,
      0xFFFFULL,
      0x10000ULL,
      0xFFFFFFFFULL,
      0x100000000ULL,
      0x123456789ABCDEF0ULL,
      0xFEDCBA9876543210ULL,
      std::numeric_limits<uint64_t>::max(),
  };
  for (const uint64_t xn : samples) {
    CBlockHeader h = base;
    h.extraNonce = xn;
    const auto full = specie::crypto::PowHash(h);
    BOOST_REQUIRE(full.has_value());
    const uint256 fast = specie::crypto::HashWithExtraNonce(*ms, xn);
    BOOST_CHECK_MESSAGE(fast == *full, "midstate mismatch for extraNonce=" << std::hex << xn);
  }

  for (uint64_t i = 0; i < 64; ++i) {
    const uint64_t xn = i * 0x0101010101010101ULL ^ 0x5A5A5A5A5A5A5A5AULL;
    CBlockHeader h = base;
    h.extraNonce = xn;
    const auto full = specie::crypto::PowHash(h);
    BOOST_REQUIRE(full.has_value());
    BOOST_CHECK(specie::crypto::HashWithExtraNonce(*ms, xn) == *full);
  }

  CBlockHeader bad = base;
  bad.bridgeRoot.begin()[0] = 0x01;
  bad.bridgeRoot.begin()[1] = 0x00;
  bad.bridgeRoot.begin()[2] = 0x00;
  bad.bridgeRoot.begin()[3] = 0x7F;
  BOOST_CHECK(!specie::crypto::PrepareExtraNonceMidstate(bad).has_value());
}

BOOST_AUTO_TEST_CASE(owner_validation_file_loading_and_rotation) {
  std::string err;
  const std::string o1 = CanonicalOwnerHex(0x10);
  const std::string o2 = CanonicalOwnerHex(0x40);
  BOOST_CHECK(specie::miner::ValidateOwnerHex(o1, err));
  BOOST_CHECK(specie::miner::ValidateOwnerHex(o2, err));

  {
    std::array<uint8_t, 48> raw{};
    raw[0] = 0x00;
    raw[1] = 0x00;
    raw[2] = 0x00;
    raw[3] = 0x7F;
    BOOST_CHECK(specie::miner::ValidateOwnerHex(HexStr(raw), err));
    raw[0] = 0x01;
    BOOST_CHECK(!specie::miner::ValidateOwnerHex(HexStr(raw), err));
  }
  BOOST_CHECK(!specie::miner::ValidateOwnerHex("", err));
  BOOST_CHECK(!specie::miner::ValidateOwnerHex("abcd", err));
  BOOST_CHECK(!specie::miner::ValidateOwnerHex(std::string(96, 'g'), err));

  namespace sfs = std::filesystem;
  const sfs::path fpath = sfs::temp_directory_path() / "specie-miner-owners-test.txt";
  {
    std::ofstream out(fpath);
    out << "# comment line\n\n  " << o1 << "  # first address\n" << o2 << "\n";
  }
  std::vector<std::string> loaded;
  BOOST_REQUIRE_MESSAGE(specie::miner::LoadOwnerFile(fpath, loaded, err), err);
  BOOST_REQUIRE_EQUAL(loaded.size(), 2u);
  BOOST_CHECK_EQUAL(loaded[0], o1);
  BOOST_CHECK_EQUAL(loaded[1], o2);
  sfs::remove(fpath);

  specie::miner::OwnerRotator rot(loaded, 2);
  BOOST_CHECK_EQUAL(rot.CurrentForHeight(1), o1);
  BOOST_CHECK_EQUAL(rot.CurrentForHeight(2), o1);
  BOOST_CHECK(!rot.HasWrappedForHeight(2));
  BOOST_CHECK_EQUAL(rot.CurrentForHeight(3), o2);
  BOOST_CHECK_EQUAL(rot.CurrentForHeight(4), o2);
  BOOST_CHECK(!rot.HasWrappedForHeight(4));
  BOOST_CHECK_EQUAL(rot.CurrentForHeight(5), o1);
  BOOST_CHECK(rot.HasWrappedForHeight(5));
}

BOOST_AUTO_TEST_CASE(parse_template_and_mine_real_regtest_block) {
  namespace sfs = std::filesystem;
  const sfs::path dir = sfs::temp_directory_path() / "specie-miner-real-gbt";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 0x21;
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  const auto tmpl_opt = node.GetBlockTemplate(owner);
  BOOST_REQUIRE(tmpl_opt.has_value());
  BOOST_CHECK(!tmpl_opt->split_applied);

  UniValue gbt(UniValue::VOBJ);
  gbt.pushKV("previousblockhash", tmpl_opt->prev_hash_hex);
  gbt.pushKV("height", tmpl_opt->height);
  gbt.pushKV("bits", strprintf("%08x", static_cast<uint32_t>(tmpl_opt->bits)));
  gbt.pushKV("curtime", static_cast<int64_t>(tmpl_opt->curtime));
  gbt.pushKV("stateroot", tmpl_opt->stateroot_hex);
  gbt.pushKV("payloadroot", tmpl_opt->payloadroot_hex);
  gbt.pushKV("ringroot", tmpl_opt->ringroot_hex);
  gbt.pushKV("executionroot", tmpl_opt->executionroot_hex);
  gbt.pushKV("bridgeroot", tmpl_opt->bridgeroot_hex);
  gbt.pushKV("coinbasevalue", static_cast<int64_t>(tmpl_opt->coinbase_value));
  gbt.pushKV("split_applied", tmpl_opt->split_applied);
  gbt.pushKV("basefee", static_cast<int64_t>(tmpl_opt->base_fee));
  gbt.pushKV("body", tmpl_opt->body_hex);
  gbt.pushKV("transactions", UniValue(UniValue::VARR));

  specie::miner::ParsedTemplate parsed;
  std::string err;
  BOOST_REQUIRE_MESSAGE(specie::miner::ParseBlockTemplate(gbt, parsed, err), err);
  BOOST_CHECK(!parsed.split_applied);
  BOOST_CHECK_EQUAL(parsed.height, 1);

  {
    UniValue bad = gbt;
    bad.pushKV("bridgeroot", "");
    specie::miner::ParsedTemplate tmp;
    BOOST_CHECK(!specie::miner::ParseBlockTemplate(bad, tmp, err));
  }
  {
    UniValue bad = gbt;
    bad.pushKV("body", "");
    specie::miner::ParsedTemplate tmp;
    BOOST_CHECK(!specie::miner::ParseBlockTemplate(bad, tmp, err));
  }

  std::atomic<bool> stop{false};
  std::atomic<uint64_t> attempts{0};
  uint64_t found_xn = 0;
  uint256 found_hash;
  const uint64_t start_xn = 0x0000123400000001ULL;
  BOOST_REQUIRE(
      specie::miner::MineRange(parsed.midstate, parsed.target, start_xn, 200000, stop, found_xn, found_hash, attempts));
  BOOST_CHECK_GT(attempts.load(), 0u);
  BOOST_CHECK_GE(found_xn, start_xn);

  const std::vector<uint8_t> solved = specie::miner::AssembleSolvedBlock(parsed, found_xn);
  CBlockHeader verify_hdr;
  BOOST_REQUIRE(verify_hdr.Deserialize(solved.data(), CBlockHeader::HEADER_SIZE));
  BOOST_CHECK_EQUAL(verify_hdr.extraNonce, found_xn);
  BOOST_CHECK(verify_hdr.GetHash() == found_hash);

  BOOST_CHECK(node.SubmitBlock(solved) == specie::chainstate::BlockSubmitOutcome::CONNECTED);
  BOOST_CHECK_EQUAL(node.Height(), 1);

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(coinbase_split_math_and_edge_cases) {
  specie::tx::Word primary{};
  specie::tx::Word secondary{};
  primary[0] = 0x11;
  secondary[0] = 0x22;
  const uint64_t a_max = static_cast<uint64_t>(specie::tx::A_MAX);

  // Normal 2% (200 bps) and 2.5% (250 bps) splits on 50-coin subsidy (50,000,000 units).
  {
    std::vector<specie::tx::CoinbaseOutput> cb;
    specie::node::AppendCoinbaseOutputs(cb, 50'000'000ULL, primary, {secondary, 200});
    BOOST_REQUIRE_EQUAL(cb.size(), 2u);
    BOOST_CHECK_EQUAL(cb[0].amount, 49'000'000ULL);
    BOOST_CHECK(cb[0].owner == primary);
    BOOST_CHECK_EQUAL(cb[1].amount, 1'000'000ULL);
    BOOST_CHECK(cb[1].owner == secondary);
  }
  {
    std::vector<specie::tx::CoinbaseOutput> cb;
    specie::node::AppendCoinbaseOutputs(cb, 50'000'000ULL, primary, {secondary, 250});
    BOOST_REQUIRE_EQUAL(cb.size(), 2u);
    BOOST_CHECK_EQUAL(cb[0].amount, 48'750'000ULL);
    BOOST_CHECK_EQUAL(cb[1].amount, 1'250'000ULL);
  }
  // Same owner collapses to one output.
  {
    std::vector<specie::tx::CoinbaseOutput> cb;
    specie::node::AppendCoinbaseOutputs(cb, 50'000'000ULL, primary, {primary, 200});
    BOOST_REQUIRE_EQUAL(cb.size(), 1u);
    BOOST_CHECK_EQUAL(cb[0].amount, 50'000'000ULL);
    BOOST_CHECK(cb[0].owner == primary);
  }
  // Rounding to zero secondary collapses to one output (never emits a 0-value coinbase).
  {
    std::vector<specie::tx::CoinbaseOutput> cb;
    specie::node::AppendCoinbaseOutputs(cb, 10ULL, primary, {secondary, 100});
    BOOST_REQUIRE_EQUAL(cb.size(), 1u);
    BOOST_CHECK_EQUAL(cb[0].amount, 10ULL);
  }
  // Out-of-range bps falls back cleanly.
  {
    std::vector<specie::tx::CoinbaseOutput> cb;
    specie::node::AppendCoinbaseOutputs(cb, 50'000'000ULL, primary, {secondary, 10000});
    BOOST_REQUIRE_EQUAL(cb.size(), 1u);
    BOOST_CHECK_EQUAL(cb[0].amount, 50'000'000ULL);
  }
  // Huge reward where primary alone exceeds A_MAX falls back to two primary outputs (never >2 outputs).
  {
    const uint64_t huge = a_max + 200'000'000ULL;
    std::vector<specie::tx::CoinbaseOutput> cb;
    specie::node::AppendCoinbaseOutputs(cb, huge, primary, {secondary, 200});
    BOOST_REQUIRE_EQUAL(cb.size(), 2u);
    BOOST_CHECK_EQUAL(cb[0].amount + cb[1].amount, huge);
    BOOST_CHECK_LE(cb[0].amount, a_max);
    BOOST_CHECK_LE(cb[1].amount, a_max);
    BOOST_CHECK(cb[0].owner == primary);
    BOOST_CHECK(cb[1].owner == primary);
  }
  // Huge reward where a 50/50 split keeps both outputs <= A_MAX still splits cleanly.
  {
    const uint64_t huge = a_max + 200ULL;
    std::vector<specie::tx::CoinbaseOutput> cb;
    specie::node::AppendCoinbaseOutputs(cb, huge, primary, {secondary, 5000});
    BOOST_REQUIRE_EQUAL(cb.size(), 2u);
    BOOST_CHECK_EQUAL(cb[0].amount + cb[1].amount, huge);
    BOOST_CHECK_LE(cb[0].amount, a_max);
    BOOST_CHECK_LE(cb[1].amount, a_max);
    BOOST_CHECK(cb[0].owner == primary);
    BOOST_CHECK(cb[1].owner == secondary);
  }
}

BOOST_AUTO_TEST_CASE(split_coinbase_template_mines_and_connects_two_outputs) {
  namespace sfs = std::filesystem;
  const sfs::path dir = sfs::temp_directory_path() / "specie-miner-split-gbt";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  specie::tx::Word split_owner{};
  owner[0] = 0x21;
  split_owner[0] = 0x42;
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  // Non-canonical split owner and out-of-range bps are refused.
  specie::tx::Word bad_owner{};
  bad_owner[0] = 0x01;
  bad_owner[3] = 0x7F;
  BOOST_CHECK(!node.GetBlockTemplate(owner, {bad_owner, 200}).has_value());
  BOOST_CHECK(!node.GetBlockTemplate(owner, {split_owner, 10000}).has_value());

  const auto same_owner_tmpl = node.GetBlockTemplate(owner, {owner, 250});
  BOOST_REQUIRE(same_owner_tmpl.has_value());
  BOOST_CHECK(!same_owner_tmpl->split_applied);

  const auto tmpl_opt = node.GetBlockTemplate(owner, {split_owner, 250});
  BOOST_REQUIRE(tmpl_opt.has_value());
  BOOST_CHECK(tmpl_opt->split_applied);

  const auto raw_body = TryParseHex<uint8_t>(tmpl_opt->body_hex);
  BOOST_REQUIRE(raw_body.has_value());
  specie::tx::BlockBody decoded;
  BOOST_REQUIRE(specie::tx::DeserializeBlockBody(*raw_body, decoded));
  BOOST_REQUIRE_EQUAL(decoded.coinbase.size(), 2u);
  const uint64_t expected_secondary = (tmpl_opt->coinbase_value * 250ULL) / 10000ULL;
  BOOST_CHECK_EQUAL(decoded.coinbase[0].amount, tmpl_opt->coinbase_value - expected_secondary);
  BOOST_CHECK(decoded.coinbase[0].owner == owner);
  BOOST_CHECK_EQUAL(decoded.coinbase[1].amount, expected_secondary);
  BOOST_CHECK(decoded.coinbase[1].owner == split_owner);

  UniValue gbt(UniValue::VOBJ);
  gbt.pushKV("previousblockhash", tmpl_opt->prev_hash_hex);
  gbt.pushKV("height", tmpl_opt->height);
  gbt.pushKV("bits", strprintf("%08x", static_cast<uint32_t>(tmpl_opt->bits)));
  gbt.pushKV("curtime", static_cast<int64_t>(tmpl_opt->curtime));
  gbt.pushKV("stateroot", tmpl_opt->stateroot_hex);
  gbt.pushKV("payloadroot", tmpl_opt->payloadroot_hex);
  gbt.pushKV("ringroot", tmpl_opt->ringroot_hex);
  gbt.pushKV("executionroot", tmpl_opt->executionroot_hex);
  gbt.pushKV("bridgeroot", tmpl_opt->bridgeroot_hex);
  gbt.pushKV("coinbasevalue", static_cast<int64_t>(tmpl_opt->coinbase_value));
  gbt.pushKV("split_applied", tmpl_opt->split_applied);
  gbt.pushKV("basefee", static_cast<int64_t>(tmpl_opt->base_fee));
  gbt.pushKV("body", tmpl_opt->body_hex);
  gbt.pushKV("transactions", UniValue(UniValue::VARR));

  specie::miner::ParsedTemplate parsed;
  std::string err;
  BOOST_REQUIRE_MESSAGE(specie::miner::ParseBlockTemplate(gbt, parsed, err), err);
  BOOST_CHECK(parsed.split_applied);

  std::atomic<bool> stop{false};
  std::atomic<uint64_t> attempts{0};
  uint64_t found_xn = 0;
  uint256 found_hash;
  BOOST_REQUIRE(
      specie::miner::MineRange(parsed.midstate, parsed.target, 1, 200000, stop, found_xn, found_hash, attempts));

  const std::vector<uint8_t> solved = specie::miner::AssembleSolvedBlock(parsed, found_xn);
  BOOST_CHECK(node.SubmitBlock(solved) == specie::chainstate::BlockSubmitOutcome::CONNECTED);
  BOOST_CHECK_EQUAL(node.Height(), 1);

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
