// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Declares ComputePayloadRoot, the consensus binder from a parsed block body to header.payloadRoot.
// It builds the per-item leaf bytes (coinbase leaf, matured-slot leaf, each transaction's wire
// serialization, then one release leaf per bridge release) and folds them through the vendored
// RFC-6962 Merkle tree hash. Leaf layout is pinned to conformance/payload_kats.json::body_vector and
// ::body_vector_release (test/unit/consensus/payload_body_vector_tests.cpp).
// No rule logic lives here, only the producer and the spec's leaf assembly.

#pragma once

#include <tx/transaction.hpp>

#include <array>
#include <cstdint>
#include <vector>

namespace specie::ledger {

// Returns the payloadRoot over [coinbase?, matured, txs, releases]; an empty body has one leaf.
std::array<uint8_t, 32> ComputePayloadRoot(const specie::tx::BlockBody& body);

// One release leaf: chain_id, net, dest, nf, then sha256 of the witness; exposed for KATs.
std::vector<uint8_t> ReleaseLeaf(const specie::tx::BlockRelease& r, const specie::tx::ReleaseWitness& w);

// The matured-slot section as one leaf (count and placements); always present, even when empty.
std::vector<uint8_t> MaturedLeaf(const specie::tx::BlockBody& body);

}
