// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for CompressedHeader, the compact form of a block header kept during headers sync.
// It drops only hashPrevBlock, which the chain link re-supplies, and must rebuild every other
// field of the header bit for bit. Its in-memory size is an input to the headers-sync memory
// bound, so the 264-byte record size is pinned here.

#include <boost/test/unit_test.hpp>

#include <headerssync.h>
#include <chainstate/block.hpp>
#include <uint256.h>

#include <array>
#include <cstddef>
#include <cstdint>

BOOST_AUTO_TEST_SUITE(compressed_header_tests)

namespace {
CBlockHeader SampleHeader() {
  CBlockHeader::HeaderBytes raw{};
  for (std::size_t i = 0; i < raw.size(); ++i)
    raw[i] = static_cast<uint8_t>((i * 11 + 3) & 0xff);
  for (std::size_t off :
       {CBlockHeader::OFF_STATE, CBlockHeader::OFF_RING, CBlockHeader::OFF_EXEC, CBlockHeader::OFF_BRIDGE})
    for (int g = 0; g < 12; ++g)
      raw[off + 4 * g + 3] = 0;
  CBlockHeader h;
  BOOST_REQUIRE(h.Deserialize(raw.data(), raw.size()));
  return h;
}
}

BOOST_AUTO_TEST_CASE(getfullheader_is_bit_exact) {
  const CBlockHeader h = SampleHeader();

  const CompressedHeader c{h};
  const CBlockHeader back = c.GetFullHeader(h.hashPrevBlock);

  const auto a = h.Serialize();
  const auto b = back.Serialize();
  BOOST_CHECK_EQUAL(a.size(), std::size_t{292});
  BOOST_CHECK_EQUAL(b.size(), std::size_t{292});
  BOOST_CHECK_MESSAGE(std::equal(a.begin(), a.end(), b.begin()),
                      "GetFullHeader(CompressedHeader(h), h.hashPrevBlock) must reproduce h byte-for-byte");
  BOOST_CHECK(back.GetHash() == h.GetHash());
  BOOST_CHECK(!back.GetHash().IsNull());

  uint256 other = h.hashPrevBlock;
  other.begin()[0] ^= 0xff;
  const CBlockHeader back2 = c.GetFullHeader(other);
  BOOST_CHECK(back2.hashPrevBlock == other);
  BOOST_CHECK_MESSAGE(!std::equal(a.begin(), a.end(), back2.Serialize().begin()),
                      "a different hashPrevBlock must yield a different full header");
}

BOOST_AUTO_TEST_CASE(compressed_record_is_264_bytes) {
  BOOST_CHECK_EQUAL(sizeof(CompressedHeader), std::size_t{264});
}

BOOST_AUTO_TEST_SUITE_END()
