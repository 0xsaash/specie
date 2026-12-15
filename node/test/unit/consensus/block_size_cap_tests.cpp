// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the consensus block-body cap MAX_PAYLOAD and the transport limits that keep it relayable
// (rule:bodysize).
// The universal serialization bound MAX_SIZE is 32 MiB, so a full 32 MiB body would make the framed
// block (header, CompactSize, body) exceed it and be impossible to relay. MAX_PAYLOAD is therefore
// MAX_SIZE minus 64 KiB, and MAX_PROTOCOL_MESSAGE_LENGTH must be large enough to carry a full block.
// The tests pin all three so that editing one cannot silently reintroduce the mismatch.

#include <consensus/consensus_constants.h>
#include <chainstate/block.hpp>
#include <serialize.h>
#include <net.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>

BOOST_AUTO_TEST_SUITE(block_size_cap)

namespace {
constexpr int64_t kMaxCompactSize = 9;
constexpr int64_t MaxBlockWireBytes() {
  return static_cast<int64_t>(CBlockHeader::HEADER_SIZE) + kMaxCompactSize + specie::consensus::MAX_PAYLOAD_BYTES;
}
}

// spec: rule:bodysize
BOOST_AUTO_TEST_CASE(max_payload_value) {
  BOOST_CHECK_EQUAL(specie::consensus::MAX_PAYLOAD_BYTES, 33488896);
  BOOST_CHECK_EQUAL(specie::consensus::MAX_PAYLOAD_BYTES, static_cast<int64_t>(MAX_SIZE) - 65536);
}

BOOST_AUTO_TEST_CASE(max_block_fits_max_size) {
  BOOST_CHECK_MESSAGE(MaxBlockWireBytes() <= static_cast<int64_t>(MAX_SIZE),
                      "a full MAX_PAYLOAD block (header+framing+body) must fit within serialize.h MAX_SIZE");
  BOOST_CHECK_LT(MaxBlockWireBytes(), static_cast<int64_t>(MAX_SIZE));
}

BOOST_AUTO_TEST_CASE(transport_carries_max_block) {
  BOOST_CHECK_MESSAGE(
      static_cast<int64_t>(MAX_PROTOCOL_MESSAGE_LENGTH) >= MaxBlockWireBytes(),
      "MAX_PROTOCOL_MESSAGE_LENGTH must carry a full MAX_PAYLOAD block (else valid blocks can't relay)");
}

BOOST_AUTO_TEST_SUITE_END()
