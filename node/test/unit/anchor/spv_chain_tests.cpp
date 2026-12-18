// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests SpvHeaderChain, the Bitcoin header-chain tracker used by anchoring (spec section 12 item
// 4). Real headers cannot be mined in a unit test, so synthetic headers are mined at an easy
// target and drive the real tracker logic: accept and link, proof of work and retarget rule
// rejection, most-work fork choice with reorg, exact cumulative work, a checkpoint above height 0,
// and the depth gate requiring an anchor to be buried deep enough on the active chain. Retarget math is checked against real
// Bitcoin in bitcoin_spv_tests; here a small interval makes a boundary reachable. Also checks that
// the shipped mainnet default checkpoint is valid.

#include "anchor/spv_chain.h"
#include "anchor/bitcoin_spv.h"
#include "chainstate/chainparams.hpp"

#include <arith_uint256.h>
#include <uint256.h>
#include <util/strencodings.h>

#include <boost/test/unit_test.hpp>

#include <span>

using namespace specie::spv;

namespace {
const uint32_t kEasyBits = 0x2000ffff;

uint256 PowLimitFor(uint32_t bits) {
  arith_uint256 t;
  t.SetCompact(bits);
  return ArithToUint256(t);
}

uint256 SaltRoot(uint64_t salt) {
  return ArithToUint256(arith_uint256{salt});
}

BtcHeader Mine(const uint256& prev, uint32_t bits, uint32_t time, uint64_t salt, const uint256& powlimit) {
  BtcHeader h;
  h.version = 0x20000000;
  h.hashPrev = prev;
  h.merkleRoot = SaltRoot(salt);
  h.time = time;
  h.bits = bits;
  h.nonce = 0;
  while (!CheckHeaderPoW(h, powlimit))
    ++h.nonce;
  return h;
}

BtcHeader MineFailing(const uint256& prev, uint32_t bits, uint32_t time, uint64_t salt, const uint256& powlimit) {
  BtcHeader h;
  h.version = 0x20000000;
  h.hashPrev = prev;
  h.merkleRoot = SaltRoot(salt);
  h.time = time;
  h.bits = bits;
  h.nonce = 0;
  while (CheckHeaderPoW(h, powlimit))
    ++h.nonce;
  return h;
}

BtcHeader Checkpoint(const uint256& powlimit) {
  return Mine(uint256::FromHex(std::string(64, '0')).value(), kEasyBits, 1000000, 1, powlimit);
}
}

BOOST_AUTO_TEST_SUITE(spv_chain)

BOOST_AUTO_TEST_CASE(ctor_rejects_offboundary_and_bad_checkpoint) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = Checkpoint(pl);

  BOOST_CHECK_THROW(SpvHeaderChain(cp, 5, SpvChainParams{pl, 4}), std::invalid_argument);
  BtcHeader bad = MineFailing(uint256::FromHex(std::string(64, '0')).value(), kEasyBits, 1000000, 7, pl);
  BOOST_CHECK_THROW(SpvHeaderChain(bad, 0, SpvChainParams{pl, 4}), std::invalid_argument);
  BOOST_CHECK_NO_THROW(SpvHeaderChain(cp, 0, SpvChainParams{pl, 4}));
  BOOST_CHECK_THROW(SpvHeaderChain(cp, 0, SpvChainParams{pl, 0}), std::invalid_argument);
  BOOST_CHECK_THROW(SpvHeaderChain(cp, 0, SpvChainParams{pl, -4}), std::invalid_argument);
  BOOST_CHECK_NO_THROW(SpvHeaderChain(cp, 8, SpvChainParams{pl, 4}));
}

BOOST_AUTO_TEST_CASE(linear_extend_and_depth) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = Checkpoint(pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});

  BOOST_CHECK_EQUAL(chain.Size(), 1u);
  BOOST_CHECK_EQUAL(chain.TipHeight(), 0);
  BOOST_CHECK(chain.Tip() == cp.Hash());
  // Each block at kEasyBits earns exactly 0x100 work.
  BOOST_CHECK(chain.TipWork() == arith_uint256(0x100));

  const BtcHeader b1 = Mine(cp.Hash(), kEasyBits, 1000600, 11, pl);
  const BtcHeader b2 = Mine(b1.Hash(), kEasyBits, 1001200, 12, pl);
  const BtcHeader b3 = Mine(b2.Hash(), kEasyBits, 1001800, 13, pl);

  BOOST_CHECK(chain.AddHeader(b1) == SpvHeaderChain::Accept::Accepted);
  BOOST_CHECK(chain.AddHeader(b2) == SpvHeaderChain::Accept::Accepted);
  BOOST_CHECK(chain.AddHeader(b3) == SpvHeaderChain::Accept::Accepted);

  BOOST_CHECK_EQUAL(chain.TipHeight(), 3);
  BOOST_CHECK(chain.Tip() == b3.Hash());
  BOOST_CHECK(chain.TipWork() == arith_uint256(4 * 0x100));
  BOOST_CHECK_EQUAL(chain.Size(), 4u);
  BOOST_CHECK_EQUAL(chain.HeightOf(b2.Hash()).value(), 2);
  BOOST_CHECK(chain.OnActiveChain(b1.Hash()));
  BOOST_CHECK(chain.ActiveHashAt(2).value() == b2.Hash());
  BOOST_CHECK(chain.ActiveHashAt(0).value() == cp.Hash());
  BOOST_CHECK(chain.ActiveHashAt(3).value() == b3.Hash());
  BOOST_CHECK(!chain.ActiveHashAt(4).has_value());
  BOOST_CHECK(!chain.ActiveHashAt(-1).has_value());

  BOOST_CHECK_EQUAL(chain.Depth(b3.Hash()).value(), 1);
  BOOST_CHECK_EQUAL(chain.Depth(b1.Hash()).value(), 3);
  BOOST_CHECK_EQUAL(chain.Depth(cp.Hash()).value(), 4);
  BOOST_CHECK(chain.IsBuried(b1.Hash(), 3));
  BOOST_CHECK(!chain.IsBuried(b1.Hash(), 4));
  BOOST_CHECK(!chain.IsBuried(b3.Hash(), 2));
  BOOST_CHECK(!chain.Depth(SaltRoot(999)).has_value());
}

BOOST_AUTO_TEST_CASE(reject_duplicate_orphan_badbits_badpow) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = Checkpoint(pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});

  const BtcHeader b1 = Mine(cp.Hash(), kEasyBits, 1000600, 21, pl);
  BOOST_CHECK(chain.AddHeader(b1) == SpvHeaderChain::Accept::Accepted);
  BOOST_CHECK(chain.AddHeader(b1) == SpvHeaderChain::Accept::Duplicate);

  const BtcHeader orphan = Mine(SaltRoot(0xdead), kEasyBits, 1000600, 22, pl);
  BOOST_CHECK(chain.AddHeader(orphan) == SpvHeaderChain::Accept::NoParent);

  BtcHeader badbits = Mine(b1.Hash(), 0x2000fffe, 1001200, 23, PowLimitFor(0x2000fffe));
  BOOST_CHECK(chain.AddHeader(badbits) == SpvHeaderChain::Accept::BadBits);

  const BtcHeader badpow = MineFailing(b1.Hash(), kEasyBits, 1001200, 24, pl);
  BOOST_CHECK(chain.AddHeader(badpow) == SpvHeaderChain::Accept::BadPoW);

  BOOST_CHECK(chain.Tip() == b1.Hash());
  BOOST_CHECK_EQUAL(chain.TipHeight(), 1);
}

BOOST_AUTO_TEST_CASE(most_work_reorg) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = Checkpoint(pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});

  const BtcHeader a1 = Mine(cp.Hash(), kEasyBits, 1000600, 31, pl);
  const BtcHeader a2 = Mine(a1.Hash(), kEasyBits, 1001200, 32, pl);
  const BtcHeader a3 = Mine(a2.Hash(), kEasyBits, 1001800, 33, pl);
  chain.AddHeader(a1);
  chain.AddHeader(a2);
  chain.AddHeader(a3);
  BOOST_CHECK(chain.Tip() == a3.Hash());

  const BtcHeader b1 = Mine(cp.Hash(), kEasyBits, 1000601, 41, pl);
  const BtcHeader b2 = Mine(b1.Hash(), kEasyBits, 1001201, 42, pl);
  const BtcHeader b3 = Mine(b2.Hash(), kEasyBits, 1001801, 43, pl);
  chain.AddHeader(b1);
  chain.AddHeader(b2);
  BOOST_CHECK(chain.AddHeader(b3) == SpvHeaderChain::Accept::Accepted);
  BOOST_CHECK(chain.Tip() == a3.Hash());
  BOOST_CHECK(chain.OnActiveChain(a2.Hash()));
  BOOST_CHECK(!chain.OnActiveChain(b2.Hash()));

  const BtcHeader b4 = Mine(b3.Hash(), kEasyBits, 1002401, 44, pl);
  BOOST_CHECK(chain.AddHeader(b4) == SpvHeaderChain::Accept::Accepted);
  BOOST_CHECK(chain.Tip() == b4.Hash());
  BOOST_CHECK_EQUAL(chain.TipHeight(), 4);

  BOOST_CHECK(chain.OnActiveChain(b1.Hash()));
  BOOST_CHECK(chain.OnActiveChain(b4.Hash()));
  BOOST_CHECK(!chain.OnActiveChain(a1.Hash()));
  BOOST_CHECK(!chain.OnActiveChain(a3.Hash()));
  BOOST_CHECK(!chain.Depth(a2.Hash()).has_value());
  BOOST_CHECK(chain.ActiveHashAt(1).value() == b1.Hash());
  BOOST_CHECK_EQUAL(chain.Depth(b1.Hash()).value(), 4);
}

BOOST_AUTO_TEST_CASE(applies_retarget_at_boundary) {
  const uint32_t interval = 4;
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = Checkpoint(pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, interval});

  const BtcHeader h1 = Mine(cp.Hash(), kEasyBits, 1000600, 51, pl);
  const BtcHeader h2 = Mine(h1.Hash(), kEasyBits, 1001200, 52, pl);
  const BtcHeader h3 = Mine(h2.Hash(), kEasyBits, 1001800, 53, pl);
  BOOST_CHECK(chain.AddHeader(h1) == SpvHeaderChain::Accept::Accepted);
  BOOST_CHECK(chain.AddHeader(h2) == SpvHeaderChain::Accept::Accepted);
  BOOST_CHECK(chain.AddHeader(h3) == SpvHeaderChain::Accept::Accepted);

  const uint32_t want = CalcNextWorkRequired(h3.bits, h3.time, cp.time, pl);
  BOOST_CHECK(want != kEasyBits);

  const BtcHeader stale = Mine(h3.Hash(), kEasyBits, 1002400, 54, pl);
  BOOST_CHECK(chain.AddHeader(stale) == SpvHeaderChain::Accept::BadBits);

  const BtcHeader h4 = Mine(h3.Hash(), want, 1002400, 55, PowLimitFor(want));
  BOOST_CHECK(chain.AddHeader(h4) == SpvHeaderChain::Accept::Accepted);
  BOOST_CHECK(chain.Tip() == h4.Hash());
  BOOST_CHECK_EQUAL(chain.TipHeight(), 4);
}

// With no_retargeting, as on Bitcoin regtest, a boundary header keeps its parent's bits even when
// the period was fast enough to retarget; the same chain without it is refused at the boundary.
BOOST_AUTO_TEST_CASE(no_retargeting_keeps_the_parent_bits_at_a_boundary) {
  const uint32_t interval = 4;
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = Checkpoint(pl);
  const BtcHeader h1 = Mine(cp.Hash(), kEasyBits, 1000600, 61, pl);
  const BtcHeader h2 = Mine(h1.Hash(), kEasyBits, 1001200, 62, pl);
  const BtcHeader h3 = Mine(h2.Hash(), kEasyBits, 1001800, 63, pl);
  const BtcHeader h4 = Mine(h3.Hash(), kEasyBits, 1002400, 64, pl);
  BOOST_REQUIRE(CalcNextWorkRequired(h3.bits, h3.time, cp.time, pl) != kEasyBits);

  SpvChainParams fixed{pl, interval};
  fixed.no_retargeting = true;
  SpvHeaderChain regtest(cp, 0, fixed);
  for (const BtcHeader* h : {&h1, &h2, &h3, &h4})
    BOOST_CHECK(regtest.AddHeader(*h) == SpvHeaderChain::Accept::Accepted);
  BOOST_CHECK_EQUAL(regtest.TipHeight(), 4);
  BOOST_CHECK(regtest.Tip() == h4.Hash());

  SpvHeaderChain retargeting(cp, 0, SpvChainParams{pl, interval});
  for (const BtcHeader* h : {&h1, &h2, &h3})
    BOOST_CHECK(retargeting.AddHeader(*h) == SpvHeaderChain::Accept::Accepted);
  BOOST_CHECK(retargeting.AddHeader(h4) == SpvHeaderChain::Accept::BadBits);
}

BOOST_AUTO_TEST_CASE(checkpoint_above_genesis_offsets_heights_and_depths) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = Checkpoint(pl);
  SpvHeaderChain chain(cp, 8, SpvChainParams{pl, 4});
  BOOST_CHECK_EQUAL(chain.CheckpointHeight(), 8);
  BOOST_CHECK_EQUAL(chain.TipHeight(), 8);

  const BtcHeader c9 = Mine(cp.Hash(), kEasyBits, 1000600, 81, pl);
  const BtcHeader c10 = Mine(c9.Hash(), kEasyBits, 1001200, 82, pl);
  BOOST_REQUIRE(chain.AddHeader(c9) == SpvHeaderChain::Accept::Accepted);
  BOOST_REQUIRE(chain.AddHeader(c10) == SpvHeaderChain::Accept::Accepted);
  BOOST_CHECK_EQUAL(chain.TipHeight(), 10);
  BOOST_CHECK_EQUAL(chain.HeightOf(c9.Hash()).value(), 9);
  BOOST_CHECK(chain.ActiveHashAt(8).value() == cp.Hash());
  BOOST_CHECK(chain.ActiveHashAt(10).value() == c10.Hash());
  BOOST_CHECK(!chain.ActiveHashAt(7).has_value());
  BOOST_CHECK(!chain.ActiveHashAt(0).has_value());
  BOOST_CHECK(!chain.ActiveHashAt(11).has_value());
  BOOST_CHECK_EQUAL(chain.Depth(c9.Hash()).value(), 2);
  BOOST_CHECK_EQUAL(chain.Depth(cp.Hash()).value(), 3);
}

BOOST_AUTO_TEST_CASE(mainnet_default_anchor_checkpoint_is_a_valid_root) {
  const auto params = specie::chainstate::ChainParams::CreateMainNet();
  const std::string hex = params->BtcAnchorCheckpointHex();
  const int64_t height = params->BtcAnchorCheckpointHeight();
  BOOST_REQUIRE_MESSAGE(!hex.empty(), "mainnet ships a default Bitcoin anchor checkpoint");
  BOOST_CHECK_EQUAL(height, 977760);
  BOOST_CHECK_EQUAL(height % 2016, 0);

  const auto bytes = ParseHex(hex);
  const auto cp = BtcHeaderFromBytes(std::span<const uint8_t>(bytes.data(), bytes.size()));
  BOOST_REQUIRE_MESSAGE(cp.has_value(), "the default checkpoint is exactly 80 bytes (160 hex)");

  BOOST_REQUIRE_NO_THROW(SpvHeaderChain(*cp, height));
  SpvHeaderChain chain(*cp, height);
  BOOST_CHECK_EQUAL(chain.CheckpointHeight(), height);
  BOOST_CHECK_EQUAL(chain.TipHeight(), height);
}

BOOST_AUTO_TEST_CASE(rejects_bad_version_mtp_and_future_time_allows_mainnet_retarget_rollback) {
  const uint32_t interval = 4;
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = Checkpoint(pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, interval});
  const int64_t now = 1005000;

  // Version < 4 is rejected as BadVersion.
  BtcHeader bad_ver = Mine(cp.Hash(), kEasyBits, 1000600, 91, pl);
  bad_ver.version = 3;
  bad_ver.nonce = 0;
  while (!CheckHeaderPoW(bad_ver, pl))
    ++bad_ver.nonce;
  BOOST_CHECK(chain.AddHeader(bad_ver, now) == SpvHeaderChain::Accept::BadVersion);

  // Timestamp <= MTP (checkpoint time = 1000000) is rejected as BadTime.
  const BtcHeader bad_mtp = Mine(cp.Hash(), kEasyBits, 1000000, 92, pl);
  BOOST_CHECK(chain.AddHeader(bad_mtp, now) == SpvHeaderChain::Accept::BadTime);

  // Timestamp > now + 2h is rejected as BadTime (blocks single-boundary far-future 4x easing).
  const BtcHeader bad_future =
      Mine(cp.Hash(), kEasyBits, static_cast<uint32_t>(now + kMaxFutureBlockTimeSeconds + 1), 93, pl);
  BOOST_CHECK(chain.AddHeader(bad_future, now) == SpvHeaderChain::Accept::BadTime);

  // Build 3 valid headers up to the retarget boundary, with h3 advanced so MTP(h3) < h3.time - 600.
  const BtcHeader h1 = Mine(cp.Hash(), kEasyBits, 1000600, 94, pl);
  const BtcHeader h2 = Mine(h1.Hash(), kEasyBits, 1001200, 95, pl);
  const BtcHeader h3 = Mine(h2.Hash(), kEasyBits, 1003000, 96, pl);
  BOOST_REQUIRE(chain.AddHeader(h1, now) == SpvHeaderChain::Accept::Accepted);
  BOOST_REQUIRE(chain.AddHeader(h2, now) == SpvHeaderChain::Accept::Accepted);
  BOOST_REQUIRE(chain.AddHeader(h3, now) == SpvHeaderChain::Accept::Accepted);

  // Bitcoin mainnet does not enforce BIP94's 600s retarget-boundary rule: a boundary header with
  // time > MTP(h3) (1001200) and < h3.time - 600 (1002400) is valid on mainnet and must be accepted.
  const uint32_t want = CalcNextWorkRequired(h3.bits, h3.time, cp.time, pl);
  const BtcHeader rollback = Mine(h3.Hash(), want, 1002000, 97, PowLimitFor(want));
  BOOST_CHECK(chain.AddHeader(rollback, now) == SpvHeaderChain::Accept::Accepted);
}

BOOST_AUTO_TEST_CASE(persists_and_reloads_spv_chain_file) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = Checkpoint(pl);
  const auto path = std::filesystem::temp_directory_path() / "specie-spv-chain-persist-test.bin";
  std::filesystem::remove(path);

  SpvHeaderChain src(cp, 0, SpvChainParams{pl, 2016});
  const BtcHeader b1 = Mine(cp.Hash(), kEasyBits, 1000600, 101, pl);
  const BtcHeader b2 = Mine(b1.Hash(), kEasyBits, 1001200, 102, pl);
  const BtcHeader b3 = Mine(b2.Hash(), kEasyBits, 1001800, 103, pl);
  BOOST_REQUIRE(src.AddHeader(b1, 1005000) == SpvHeaderChain::Accept::Accepted);
  BOOST_REQUIRE(src.AddHeader(b2, 1005000) == SpvHeaderChain::Accept::Accepted);
  BOOST_REQUIRE(src.AddHeader(b3, 1005000) == SpvHeaderChain::Accept::Accepted);
  BOOST_REQUIRE(SaveSpvChainToFile(src, path));

  SpvHeaderChain dst(cp, 0, SpvChainParams{pl, 2016});
  BOOST_CHECK_EQUAL(LoadSpvChainFromFile(dst, path, 1005000), 3u);
  BOOST_CHECK_EQUAL(dst.TipHeight(), 3);
  BOOST_CHECK(dst.Tip() == b3.Hash());
  BOOST_CHECK(dst.TipWork() == src.TipWork());
  BOOST_CHECK_EQUAL(dst.TipTime(), b3.time);

  // A chain rooted at a different checkpoint ignores the file.
  const BtcHeader other_cp = Mine(uint256::FromHex(std::string(64, '0')).value(), kEasyBits, 1000000, 2, pl);
  SpvHeaderChain other(other_cp, 0, SpvChainParams{pl, 2016});
  BOOST_CHECK_EQUAL(LoadSpvChainFromFile(other, path, 1005000), 0u);
  BOOST_CHECK_EQUAL(other.TipHeight(), 0);

  std::filesystem::remove(path);
}

BOOST_AUTO_TEST_SUITE_END()
