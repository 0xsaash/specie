// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks the Bitcoin SPV primitives against real Bitcoin testnet headers (offline KATs). The data
// is a full-difficulty block and a minimum-difficulty (20-minute rule) block, hardcoded from a
// public explorer. Verifies block hashing, header proof of work, Merkle inclusion and Merkle
// branch construction against the real chain, and that tampering is rejected. Testnet3 and mainnet
// share the same powLimit, so the mainnet bound is correct for both here. Only per-header checks
// are made: SpvHeaderChain does not implement the testnet minimum-difficulty rule, so a
// minimum-difficulty block mid-period would be refused there as BadBits.

#include "anchor/bitcoin_spv.h"

#include <uint256.h>
#include <util/strencodings.h>

#include <boost/test/unit_test.hpp>

using namespace specie::spv;

namespace {
BtcHeader ParseHdr(const char* hex80) {
  const auto b = ParseHex(hex80);
  return BtcHeaderFromBytes(std::span<const uint8_t>(b.data(), b.size())).value();
}
uint256 U(const char* display_hex) {
  return uint256::FromHex(display_hex).value();
}
}

BOOST_AUTO_TEST_SUITE(bitcoin_spv_testnet)

BOOST_AUTO_TEST_CASE(real_testnet_full_difficulty_block) {
  const BtcHeader h =
      ParseHdr("00c04e238095fc3de26f088bf9e6efc1ee92109d3f73fad809c747476e00000000000000"
               "e9b17699f2dab3f21896ac1f75574e33963bf57c3f6a09c433a81c477d164a64ec10516afcff031a9acb0348");

  BOOST_CHECK(h.Hash() == U("00000000000000948288301fc7fc70c91ae8b5b04fb5eb8f4ed76485019cce0a"));
  BOOST_CHECK(CheckHeaderPoW(h, MainnetPowLimit()));

  const uint256 txid = U("5768c74d576a4865b766b94a3a2cbf203d17ba18214cfbdc0fe7fd36acbf3f30");
  const std::vector<uint256> branch = {
      U("043110260363d4071ecd1c78b07ab48cc80aca85900c7a7f202b956c30caae92"),
      U("136ada4e16618a97fc34b32b690b09aab1486d32b2394d3525632e26afeaff3a"),
      U("46e117bf9217e08c40e79b7aeebe443ed4c10dc0b7e1463e01e83e6c13388d71"),
  };
  const uint256 root = U("644a167d471ca833c4096a3f7cf53b96334e57751fac9618f2b3daf29976b1e9");
  BOOST_CHECK(root == h.merkleRoot);
  BOOST_CHECK(VerifyTxInclusion(txid, branch, 1, root));

  const std::vector<uint256> txids = {
      U("043110260363d4071ecd1c78b07ab48cc80aca85900c7a7f202b956c30caae92"),
      U("5768c74d576a4865b766b94a3a2cbf203d17ba18214cfbdc0fe7fd36acbf3f30"),
      U("a4020c9a94db1f285e784b81228e216a51a40b16f7b43057b7f3da1b15619d96"),
      U("8f512c9a29d45f981d465fbcec1b1c0e4a519d04f497007cf52c137e44f4d474"),
      U("eb244819665de85698bc2a7abcbe95b2de788c8e11217a0acfe40779d43ae4e4"),
      U("823706edc62219347874417c9723382abf0541f560d0e564beb05db5f66b09f0"),
  };
  BOOST_CHECK(ComputeMerkleBranch(txids, 1) == branch);

  BOOST_CHECK(!VerifyTxInclusion(txid, branch, 0, root));
  BtcHeader tampered = h;
  tampered.nonce ^= 1;
  BOOST_CHECK(!CheckHeaderPoW(tampered, MainnetPowLimit()));
}

BOOST_AUTO_TEST_CASE(real_testnet_min_difficulty_block) {
  const BtcHeader h =
      ParseHdr("00000020c114b25f6ca0b6e5b3261cc2f9358be3b581beb85bfafd37d502000000000000"
               "3a7fe0da6332b1794750a20b12370f110df055124ce159f757c36f0beddd5ebfb424516affff001dea0c1d04");
  BOOST_CHECK(h.Hash() == U("00000000e2e881ad195cb2c9d09d663aa0047bb1104447a09108ca27794978d6"));
  BOOST_CHECK_EQUAL(h.bits, 0x1d00ffffu);
  BOOST_CHECK(CheckHeaderPoW(h, MainnetPowLimit()));
}

BOOST_AUTO_TEST_SUITE_END()
