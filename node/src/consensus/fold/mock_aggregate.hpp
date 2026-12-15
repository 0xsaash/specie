// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Regtest-only stand-in for the fold aggregate, so tests can mine through the aggregate-proof gate
// without minute-scale proving. Installed only by NodeContext::EnableMockProof, which refuses any
// network other than regtest.
//
// The mock aggregate is a 32-byte sentinel binding the ancestor's header and the genesis constants.
// It exercises the real plumbing (derive, store keyed by ancestor, fetch, verify the fetched aggregate
// binds the ancestor the gate resolved) but not proof soundness or the cum_work/height binding.
// It is not a proof: a real verifier on any other network rejects a block carrying the sentinel.

#ifndef SPECIE_CONSENSUS_FOLD_MOCK_AGGREGATE_HPP
#define SPECIE_CONSENSUS_FOLD_MOCK_AGGREGATE_HPP

#include <consensus/fold/aggregate_verifier.hpp>
#include <consensus/fold/stateless_fold.hpp>
#include <consensus/genesis_roots.h>
#include <consensus/consensus_constants.h>

#include <blake3.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <span>
#include <vector>

namespace specie::consensus::fold {

// Domain-separated BLAKE3 sentinel over the header and genesis constants both sides share.
inline std::array<uint8_t, 32> MockAggregateSentinel(std::span<const uint8_t> header,
                                                     std::span<const uint8_t> groot,
                                                     std::span<const uint8_t> gid) {
  static constexpr char kDomain[] = "specie.mock.aggregate.v1";
  blake3_hasher h;
  blake3_hasher_init(&h);
  blake3_hasher_update(&h, kDomain, sizeof(kDomain) - 1);
  blake3_hasher_update(&h, header.data(), header.size());
  blake3_hasher_update(&h, groot.data(), groot.size());
  blake3_hasher_update(&h, gid.data(), gid.size());
  std::array<uint8_t, 32> out{};
  blake3_hasher_finalize(&h, out.data(), out.size());
  return out;
}

// Accepts an aggregate only if it equals the recomputed sentinel; otherwise returns rc 5.
struct MockAggregateVerifier final : AggregateVerifier {
  int32_t Verify(uint32_t,
                 std::span<const uint8_t> header,
                 uint64_t,
                 std::span<const uint8_t>,
                 std::span<const uint8_t> groot,
                 std::span<const uint8_t> gid,
                 std::span<const uint8_t> agg) override {
    const auto s = MockAggregateSentinel(header, groot, gid);
    if (agg.size() != s.size())
      return 5;
    return std::equal(s.begin(), s.end(), agg.begin()) ? 0 : 5;
  }
};

// Mock fold that stamps the sentinel for a block's header, so the real producer machine runs.
struct MockFoldClient final : IStatelessFold {
  std::array<uint8_t, 32> gid{};
  explicit MockFoldClient(std::array<uint8_t, 32> genesis_id) : gid(genesis_id) {}
  int32_t Fold(std::span<const uint8_t>,
               std::span<const uint8_t> block_wire,
               std::span<const uint8_t>,
               std::vector<uint8_t>& out_agg) override {
    if (block_wire.size() < static_cast<size_t>(specie::consensus::HEADER_BYTES))
      return kFoldBundleDecode;
    const std::array<uint8_t, 48> groot = specie::consensus::RGenesisStateRootBytes();
    const auto s =
        MockAggregateSentinel(block_wire.subspan(0, static_cast<size_t>(specie::consensus::HEADER_BYTES)), groot, gid);
    out_agg.assign(s.begin(), s.end());
    return kFoldSuccess;
  }
};

}
#endif
