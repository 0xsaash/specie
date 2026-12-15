// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Computes header.payloadRoot from a parsed block body.
// The leaves are, in order: the coinbase section (omitted without a coinbase), the always-present
// matured-slot leaf, each transaction's wire serialization, then one release leaf per bridge release.
// They are folded with the vendored RFC-6962 Merkle tree hash (specie_payload::payload_root).
// Leaf encodings delegate to the vendored payload code rather than re-deriving byte layouts here.
// Each release leaf commits gross plus a SHA-256 digest of the batch witness covering it;
// releases in one batch share that digest, so the large proof is bound without bloating the tree.
// See def:releaseleaf.

#include "payload_root.hpp"

#include <consensus/payload.hpp>
#include "word_codec.h"

#include <array>
#include <vector>

namespace specie::ledger {

namespace {

std::array<uint32_t, 12> ToLimbs(const specie::tx::Word& w) {
  return WordFromBytes(w.data());
}

}

// Builds the payloadRoot leaf for one release: statement bytes plus a digest of its batch witness.
std::vector<uint8_t> ReleaseLeaf(const specie::tx::BlockRelease& r, const specie::tx::ReleaseWitness& w) {
  // spec: def:releaseleaf
  std::vector<std::array<uint32_t, 12>> params;
  params.reserve(w.params.size());
  for (const auto& pw : w.params)
    params.push_back(ToLimbs(pw));
  const specie_payload::Hash wh = specie_payload::batch_witness_digest(w.b_cnt, w.proof, w.vk, params);

  return specie_payload::release_leaf(ToLimbs(r.chain_id), r.gross, ToLimbs(r.dest), ToLimbs(r.nf), r.index, wh);
}

// Builds the matured-slot leaf: u32 LE count then each slot, as SerializeBlockBody emits it.
std::vector<uint8_t> MaturedLeaf(const specie::tx::BlockBody& body) {
  std::vector<uint8_t> leaf;
  leaf.reserve(specie::tx::BODY_MATURED_COUNT_BYTES + body.matured_slots.size() * 4);
  const auto put_u32le = [&leaf](uint32_t v) {
    leaf.push_back(uint8_t(v & 0xFF));
    leaf.push_back(uint8_t((v >> 8) & 0xFF));
    leaf.push_back(uint8_t((v >> 16) & 0xFF));
    leaf.push_back(uint8_t((v >> 24) & 0xFF));
  };
  put_u32le(static_cast<uint32_t>(body.matured_slots.size()));
  for (uint32_t slot : body.matured_slots)
    put_u32le(slot);
  return leaf;
}

// Returns the RFC-6962 payloadRoot over the body's coinbase, matured, tx and release leaves.
std::array<uint8_t, 32> ComputePayloadRoot(const specie::tx::BlockBody& body) {
  std::vector<std::vector<uint8_t>> leaves;

  // The coinbase leaf is the body minus its trailing empty matured and tx-count fields.
  if (!body.coinbase.empty()) {
    const std::vector<uint8_t> cb_body = specie::tx::SerializeBlockBody(specie::tx::BlockBody{body.coinbase, {}});
    leaves.emplace_back(cb_body.begin(),
                        cb_body.end() - specie::tx::BODY_MATURED_COUNT_BYTES - specie::tx::BODY_TXCOUNT_BYTES);
  }

  // Always present, even when empty, so a tampered matured section changes the root.
  leaves.push_back(MaturedLeaf(body));

  for (const auto& tx : body.txs)
    leaves.push_back(specie::tx::Serialize(tx));

  // spec: def:releaseleaf
  size_t cursor = 0;
  for (const auto& w : body.witnesses) {
    std::vector<std::array<uint32_t, 12>> params;
    params.reserve(w.params.size());
    for (const auto& pw : w.params)
      params.push_back(ToLimbs(pw));
    const specie_payload::Hash wh = specie_payload::batch_witness_digest(w.b_cnt, w.proof, w.vk, params);
    const size_t end = std::min(body.releases.size(), cursor + static_cast<size_t>(w.b_cnt));
    for (; cursor < end; ++cursor) {
      const auto& r = body.releases[cursor];
      leaves.push_back(
          specie_payload::release_leaf(ToLimbs(r.chain_id), r.gross, ToLimbs(r.dest), ToLimbs(r.nf), r.index, wh));
    }
  }
  if (cursor < body.releases.size()) {
    static const specie::tx::ReleaseWitness kEmpty{};
    for (; cursor < body.releases.size(); ++cursor) {
      leaves.push_back(ReleaseLeaf(body.releases[cursor], kEmpty));
    }
  }

  return specie_payload::payload_root(leaves);
}

}
