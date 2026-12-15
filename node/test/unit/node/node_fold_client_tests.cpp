// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Unit tests for the node side of the prove-bundle request to the fold daemon.
// They check the OP_PROVE_BUNDLE request framing byte for byte and the derivation of the capacity
// class (load_class) from a block wire, which must count matured-coinbase inserts so a block at a
// class boundary is not under-sized. Unusable block wires must fail closed with a retriable error,
// never a halt. A real prove needs the daemon and the baked verifying keys, so only the pure pieces
// are covered here.

#include <node/node_fold_client.hpp>
#include <node/producer_body.hpp>
#include <consensus/fold/prover_client.hpp>
#include <consensus/fold/stateless_fold.hpp>
#include <consensus/consensus_constants.h>
#include <ledger/ledger_abi.h>
#include <tx/transaction.hpp>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <cstdint>
#include <span>
#include <vector>

using namespace specie::consensus::fold;
using specie::node::NodeFoldClient;
using specie::node::DeriveLoadClassFromBlockWire;
using specie::node::SerializeProducerBody;

namespace {
constexpr size_t H = static_cast<size_t>(specie::consensus::HEADER_BYTES);

std::vector<uint8_t> CoinbaseOnlyBlockWire() {
  specie::tx::BlockBody bb;
  specie::tx::Word owner{};
  bb.coinbase.push_back({5000, owner});
  std::vector<uint8_t> wire(H, 0x00);
  const auto body = SerializeProducerBody(bb);
  wire.insert(wire.end(), body.begin(), body.end());
  return wire;
}

std::vector<uint8_t> BoundaryBlockWire() {
  specie::tx::BlockBody bb;
  specie::tx::Word z{};
  bb.coinbase.push_back({5000, z});
  auto mk_tx = [&](int n_out) {
    specie::tx::SpecieTransaction t;
    t.version = 1;
    t.fee_max = 1000;
    t.expiry_height = 4'000'000'000ull;
    t.inputs.push_back({1000, z, z, {}});
    for (int i = 0; i < n_out; ++i)
      t.outputs.push_back({1, z, z});
    return t;
  };
  for (int i = 0; i < 30; ++i)
    bb.txs.push_back(mk_tx(32));
  bb.txs.push_back(mk_tx(31));
  std::vector<uint8_t> wire(H, 0x00);
  const auto body = SerializeProducerBody(bb);
  wire.insert(wire.end(), body.begin(), body.end());
  return wire;
}

// Block wire with n_cb coinbase outputs, 31 single-input txs carrying total_out outputs between them,
// and n_rel releases in one batch. Segments = n_cb + 31 + total_out + n_rel (+ matured at derive time).
std::vector<uint8_t> ShapedBlockWire(uint32_t n_cb, uint32_t total_out, uint32_t n_rel) {
  specie::tx::BlockBody bb;
  specie::tx::Word z{};
  for (uint32_t c = 0; c < n_cb; ++c)
    bb.coinbase.push_back({1000, z});
  uint32_t left = total_out;
  for (int i = 0; i < 31; ++i) {
    specie::tx::SpecieTransaction t;
    t.version = 1;
    t.fee_max = 1000;
    t.expiry_height = 4'000'000'000ull;
    t.inputs.push_back({1000, z, z, {}});
    const uint32_t n = std::min<uint32_t>(left, 32u);
    for (uint32_t k = 0; k < n; ++k)
      t.outputs.push_back({1, z, z});
    left -= n;
    bb.txs.push_back(t);
  }
  BOOST_REQUIRE_EQUAL(left, 0u);
  for (uint32_t r = 0; r < n_rel; ++r) {
    specie::tx::BlockRelease rel{};
    rel.gross = 40000;
    rel.chain_id[0] = 0x11;
    rel.dest[0] = static_cast<uint8_t>(0x20 + r);
    rel.nf[0] = static_cast<uint8_t>(0x40 + r);
    bb.releases.push_back(rel);
  }
  if (n_rel > 0) {
    specie::tx::ReleaseWitness w;
    w.b_cnt = n_rel;
    bb.witnesses.push_back(w);
  }
  std::vector<uint8_t> wire(H, 0x00);
  const auto body = SerializeProducerBody(bb);
  wire.insert(wire.end(), body.begin(), body.end());
  return wire;
}

uint64_t DeriveOrZero(const std::vector<uint8_t>& wire, uint64_t n_matured) {
  uint64_t cls = 0;
  if (!DeriveLoadClassFromBlockWire(wire, n_matured, cls))
    return 0;
  return cls;
}

uint32_t rd_u32(const std::vector<uint8_t>& b, size_t off) {
  return uint32_t(b[off]) | uint32_t(b[off + 1]) << 8 | uint32_t(b[off + 2]) << 16 | uint32_t(b[off + 3]) << 24;
}
uint64_t rd_u64(const std::vector<uint8_t>& b, size_t off) {
  uint64_t v = 0;
  for (int i = 0; i < 8; ++i)
    v |= uint64_t(b[off + i]) << (8 * i);
  return v;
}
}

BOOST_AUTO_TEST_SUITE(node_fold_client)

BOOST_AUTO_TEST_CASE(derive_load_class_matches_capacity_class) {
  const auto wire = CoinbaseOnlyBlockWire();
  uint64_t got = 0;
  BOOST_REQUIRE(DeriveLoadClassFromBlockWire(wire, 0, got));
  const uint64_t want = specie_block_capacity_class(1, 0, 0, 0, 0, 0, 0);
  BOOST_REQUIRE_GT(want, 0u);
  BOOST_CHECK_EQUAL(got, want);
}

BOOST_AUTO_TEST_CASE(derive_load_class_counts_matured_inserts_across_the_boundary) {
  const auto wire = BoundaryBlockWire();
  uint64_t at0 = 0, at1 = 0;
  BOOST_REQUIRE(DeriveLoadClassFromBlockWire(wire, 0, at0));
  BOOST_REQUIRE(DeriveLoadClassFromBlockWire(wire, 1, at1));
  BOOST_REQUIRE_EQUAL(at0, 128u);
  BOOST_CHECK_EQUAL(at1, 256u);
  BOOST_CHECK_EQUAL(at1, specie_block_capacity_class(1, 31, 991, 0, 0, 1, 0));
  BOOST_CHECK_MESSAGE(
      at1 != at0,
      "the matured count MUST move the class here — passing 0 (the bug) pads the S-stream to class 128, "
      "witness assembly overflows, and coverage stalls on a valid block");
}

// Class 128 holds at most 1023 segments; one more moves the block to class 256. Each argument of the
// derivation (coinbase outputs, matured count, releases) is moved across that edge on its own.
BOOST_AUTO_TEST_CASE(derive_load_class_counts_releases_and_coinbase_outputs_across_the_boundary) {
  BOOST_REQUIRE_EQUAL(DeriveOrZero(ShapedBlockWire(1, 990, 1), 0), 128u);
  BOOST_CHECK_EQUAL(DeriveOrZero(ShapedBlockWire(1, 990, 2), 0), 256u);
  BOOST_CHECK_EQUAL(DeriveOrZero(ShapedBlockWire(1, 990, 1), 1), 256u);

  BOOST_REQUIRE_EQUAL(DeriveOrZero(ShapedBlockWire(2, 990, 0), 0), 128u);
  BOOST_CHECK_EQUAL(DeriveOrZero(ShapedBlockWire(2, 991, 0), 0), 256u);
  BOOST_CHECK_EQUAL(DeriveOrZero(ShapedBlockWire(2, 990, 0), 1), 256u);

  BOOST_CHECK_EQUAL(DeriveOrZero(ShapedBlockWire(1, 991, 0), 0), 128u);
  BOOST_CHECK_EQUAL(DeriveOrZero(ShapedBlockWire(1, 991, 0), 1), 256u);
}

// The top class is 512: 4095 segments fit and 4096 do not, so the derivation refuses the block.
BOOST_AUTO_TEST_CASE(derive_load_class_refuses_a_block_past_the_top_class) {
  uint64_t cls = 77;
  const auto at_top = ShapedBlockWire(1, 992, 0);
  BOOST_REQUIRE(DeriveLoadClassFromBlockWire(at_top, 3071, cls));
  BOOST_CHECK_EQUAL(cls, 512u);
  cls = 77;
  BOOST_CHECK(!DeriveLoadClassFromBlockWire(at_top, 3072, cls));
  BOOST_CHECK_EQUAL(cls, 77u);
}

BOOST_AUTO_TEST_CASE(derive_load_class_refuses_short_or_unparseable) {
  uint64_t cls = 123;
  BOOST_CHECK(!DeriveLoadClassFromBlockWire(std::vector<uint8_t>(H - 1, 0), 0, cls));
  BOOST_CHECK(!DeriveLoadClassFromBlockWire(std::vector<uint8_t>(H, 0), 0, cls));
}

BOOST_AUTO_TEST_CASE(prove_bundle_request_framing) {
  const std::vector<uint8_t> prev(7, 0xA1);
  const std::vector<uint8_t> header(H, 0xB2);
  const std::vector<uint8_t> body(5, 0xC3);
  const std::vector<uint8_t> bundle(9, 0xD4);
  const uint64_t load_class = 0x0102030405060708ull;

  const auto p = BuildProveBundleRequest(prev, header, body, bundle, load_class);

  size_t off = 0;
  BOOST_CHECK_EQUAL(p[off], OP_PROVE_BUNDLE);
  off += 1;
  BOOST_CHECK_EQUAL(rd_u32(p, off), prev.size());
  off += 4;
  BOOST_CHECK(std::equal(prev.begin(), prev.end(), p.begin() + off));
  off += prev.size();
  BOOST_CHECK(std::equal(header.begin(), header.end(), p.begin() + off));
  off += H;
  BOOST_CHECK_EQUAL(rd_u32(p, off), body.size());
  off += 4;
  BOOST_CHECK(std::equal(body.begin(), body.end(), p.begin() + off));
  off += body.size();
  BOOST_CHECK_EQUAL(rd_u32(p, off), bundle.size());
  off += 4;
  BOOST_CHECK(std::equal(bundle.begin(), bundle.end(), p.begin() + off));
  off += bundle.size();
  BOOST_CHECK_EQUAL(rd_u64(p, off), load_class);
  off += 8;
  BOOST_CHECK_EQUAL(off, p.size());
}

BOOST_AUTO_TEST_CASE(bundle_decode_is_retriable_never_halt) {
  BOOST_CHECK_LT(kFoldBundleDecode, 0);
  BOOST_CHECK(ClassifyFold(kFoldBundleDecode) == FoldDisposition::BundleDecode);
  BOOST_CHECK(ClassifyFold(kFoldBundleDecode) != FoldDisposition::Permanent);
}

BOOST_AUTO_TEST_SUITE_END()
