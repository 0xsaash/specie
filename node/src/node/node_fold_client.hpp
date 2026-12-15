// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// NodeFoldClient, the IStatelessFold that the producer driver folds against.
//
// It forwards each fold to the out-of-process prover daemon through ProverClient::ProveBundle. It
// splits block_wire into header and body and derives the load class from the body with
// specie_block_capacity_class, the same derivation the witness emitter uses, so the fold is called
// with the class the witness stream was padded to.
//
// Under -prove this is the live fold seam; -provemock substitutes a mock fold instead.
#ifndef SPECIE_NODE_NODE_FOLD_CLIENT_HPP
#define SPECIE_NODE_NODE_FOLD_CLIENT_HPP

#include <consensus/fold/stateless_fold.hpp>
#include <consensus/fold/prover_client.hpp>
#include <consensus/fold/witness_bundle.hpp>
#include <consensus/block_shape.hpp>
#include <consensus/consensus_constants.h>
#include <ledger/ledger_abi.h>
#include <node/producer_body.hpp>
#include <tx/transaction.hpp>

#include <cstdint>
#include <memory>
#include <span>
#include <vector>

namespace specie::node {

// Derives the fold load class from block_wire and the matured-coinbase count; false if unprovable.
inline bool DeriveLoadClassFromBlockWire(std::span<const uint8_t> block_wire, uint64_t n_matured, uint64_t& out_class) {
  constexpr size_t H = static_cast<size_t>(specie::consensus::HEADER_BYTES);
  if (block_wire.size() < H)
    return false;
  specie::tx::BlockBody bb;
  if (!DeserializeProducerBody(block_wire.subspan(H), bb))
    return false;
  const uint64_t cls = specie::consensus::BlockCapacityClass(specie::consensus::TallyTxShape(bb.txs),
                                                             bb.coinbase.size(),
                                                             n_matured,
                                                             bb.releases.size());
  if (cls == 0)
    return false;
  out_class = cls;
  return true;
}

// Fold seam that proves a block through the prover daemon.
class NodeFoldClient : public specie::consensus::fold::IStatelessFold {
public:
  explicit NodeFoldClient(std::shared_ptr<specie::consensus::fold::ProverClient> client)
      : m_client(std::move(client)) {}

  int32_t Fold(std::span<const uint8_t> prev_agg,
               std::span<const uint8_t> block_wire,
               std::span<const uint8_t> witness_bundle,
               std::vector<uint8_t>& out_agg) override {
    constexpr size_t H = static_cast<size_t>(specie::consensus::HEADER_BYTES);
    uint64_t load_class = 0;
    specie::consensus::fold::WitnessBundle wb;
    if (specie::consensus::fold::DecodeWitnessBundle(witness_bundle, static_cast<uint8_t>(m_client->RingDepth()), wb) !=
        specie::consensus::fold::BundleDecodeStatus::Ok)
      return specie::consensus::fold::kFoldBundleDecode;
    // The matured-coinbase count is not in the body, so it comes from the decoded bundle. An unparseable
    // input is a local fault and returns the bundle-decode code, never the halt code.
    if (block_wire.size() < H || !DeriveLoadClassFromBlockWire(block_wire, wb.matured.size(), load_class))
      return specie::consensus::fold::kFoldBundleDecode;
    return m_client->ProveBundle(prev_agg,
                                 block_wire.subspan(0, H),
                                 block_wire.subspan(H),
                                 witness_bundle,
                                 load_class,
                                 out_agg,
                                 m_recovery_deadline);
  }

  // Interrupts an in-flight prove so the producer thread can join promptly.
  void InterruptForShutdown() override { m_client->BeginShutdown(); }

  // Bounds how long a fold may wait for a respawned prover daemon.
  void SetRecoveryDeadline(std::chrono::steady_clock::time_point d) override { m_recovery_deadline = d; }

private:
  std::shared_ptr<specie::consensus::fold::ProverClient> m_client;
  std::chrono::steady_clock::time_point m_recovery_deadline{std::chrono::steady_clock::time_point::max()};
};

}

#endif
