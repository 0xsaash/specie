// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implementation of the ledger C ABI declared in ledger_abi.h.
// It is the only translation unit that includes the vendored specie_core ledger headers, so
// specie_core symbols stay contained here and never meet the node's own tx and consensus names.
// Static assertions pin the node's consensus constants to the vendored ones.

#include "ledger_abi.h"

#include <consensus/ledger.hpp>

#include <vector>

#include <ledger/word_codec.h>
#include <consensus/consensus_constants.h>

static_assert(static_cast<uint64_t>(specie::consensus::AGG_LAG) == specie_core::AGG_LAG,
              "native specie::consensus::AGG_LAG must equal the vendored specie_core::AGG_LAG");

static_assert(static_cast<uint64_t>(specie::consensus::F_FEE_UNITS) == specie_core::F_FEE,
              "native F_FEE_UNITS must equal the vendored specie_core::F_FEE");
static_assert(static_cast<uint64_t>(specie::consensus::FLOOR_UNITS) == specie_core::FLOOR,
              "native FLOOR_UNITS must equal the vendored specie_core::FLOOR");
static_assert(static_cast<uint64_t>(specie::consensus::VSIZE_REF) == specie_core::VSIZE_REF,
              "native VSIZE_REF must equal the vendored specie_core::VSIZE_REF");
static_assert(static_cast<uint64_t>(specie::consensus::REGISTRATION_FEE_UNITS) == specie_core::REGISTRATION_FEE,
              "native REGISTRATION_FEE_UNITS must equal the vendored specie_core::REGISTRATION_FEE");
static_assert(static_cast<uint64_t>(specie::consensus::MIN_LOCK_AMOUNT_UNITS) == specie_core::MIN_LOCK_AMOUNT,
              "native MIN_LOCK_AMOUNT_UNITS must equal the vendored specie_core::MIN_LOCK_AMOUNT");
static_assert(static_cast<uint64_t>(specie::consensus::MAX_RELEASE_AMOUNT_UNITS) == specie_core::MAX_RELEASE_AMOUNT,
              "native MAX_RELEASE_AMOUNT_UNITS must equal the vendored specie_core::MAX_RELEASE_AMOUNT");
static_assert(static_cast<uint64_t>(specie::consensus::RELEASE_VBYTES) == specie_core::RELEASE_VBYTES,
              "native RELEASE_VBYTES must equal the vendored specie_core::RELEASE_VBYTES");

namespace {
using specie_core::W12;
using specie_core::Output;
using specie_core::Tx;
using specie_core::StateTree;
using specie_core::Params;
using specie_core::Reject;
using specie_core::BlockReject;

constexpr int LEDGER_TREE_DEPTH = 372;

inline W12 RdW12(const uint8_t* p) {
  return specie::ledger::WordFromBytes(p);
}

inline void W12ToBytes(const W12& c, uint8_t* out) {
  specie::ledger::WordToBytes(c, out);
}

int32_t ValidateAssembled(const std::vector<Output>& coinbase,
                          const std::vector<Tx>& txs,
                          uint64_t height,
                          uint64_t base_fee,
                          specie_is_live_fn is_live,
                          void* ctx,
                          int32_t* out_sub,
                          const void* registry,
                          uint64_t total_release_fees) {
  StateTree st(LEDGER_TREE_DEPTH);
  bool oracle_error = false;
  auto seed = [&](const Output& o) {
    if (oracle_error || !is_live)
      return;
    const W12 c = o.commit();
    uint8_t cb[48];
    W12ToBytes(c, cb);
    const int live = is_live(cb, ctx);
    if (live < 0) {
      oracle_error = true;
      return;
    }
    if (live > 0)
      st.insert(c);
  };
  for (const auto& o : coinbase)
    seed(o);
  for (const auto& tx : txs) {
    for (const auto& i : tx.inputs)
      seed(i);
    for (const auto& o : tx.outputs)
      seed(o);
  }
  if (oracle_error)
    return -2;

  const Params params{specie_core::F_FEE, specie_core::FLOOR};
  const specie_core::FeeCtx fx{base_fee, height};
  Reject sub = Reject::None;
  const auto* reg = static_cast<const specie_core::RegistryTree*>(registry);
  const BlockReject r = specie_core::validate_block(coinbase, txs, st, params, fx, &sub, reg, total_release_fees);
  if (out_sub)
    *out_sub = (int32_t)sub;
  return (int32_t)r;
}

inline Output OutputFromView(const SpecieOutputView& v) {
  Output o;
  o.amount = v.amount;
  o.owner = RdW12(v.owner);
  o.salt = RdW12(v.salt);
  o.index = v.index;
  return o;
}
}

int32_t specie_ledger_check_block_view(const SpecieBlockView* view,
                                       uint64_t height,
                                       uint64_t base_fee,
                                       specie_is_live_fn is_live,
                                       void* ctx,
                                       int32_t* out_sub,
                                       const void* registry,
                                       uint64_t total_release_fees) {
  if (!view)
    return -1;
  if ((!view->coinbase && view->n_coinbase) || (!view->txs && view->n_txs))
    return -1;
  std::vector<Output> coinbase;
  coinbase.reserve(view->n_coinbase);
  for (size_t j = 0; j < view->n_coinbase; ++j)
    coinbase.push_back(OutputFromView(view->coinbase[j]));
  std::vector<Tx> txs;
  txs.reserve(view->n_txs);
  for (size_t t = 0; t < view->n_txs; ++t) {
    const SpecieTxView& tv = view->txs[t];
    if ((!tv.inputs && tv.n_in) || (!tv.outputs && tv.n_out))
      return -1;
    Tx tx;
    if (tv.version > 0xFFu)
      return -1;
    tx.version = static_cast<uint8_t>(tv.version);
    tx.fee_max = tv.fee_max;
    tx.expiry_height = tv.expiry_height;
    tx.chain_id = RdW12(tv.chain_id);
    tx.a_lock = tv.a_lock;
    if (tx.version == 2 && tv.mint_selector >= specie_core::KB::P)
      return -1;
    tx.mint_selector = tv.mint_selector;
    tx.dest = RdW12(tv.dest);
    tx.nonce = RdW12(tv.nonce);
    tx.inputs.reserve(tv.n_in);
    for (size_t k = 0; k < tv.n_in; ++k)
      tx.inputs.push_back(OutputFromView(tv.inputs[k]));
    tx.outputs.reserve(tv.n_out);
    for (size_t k = 0; k < tv.n_out; ++k)
      tx.outputs.push_back(OutputFromView(tv.outputs[k]));
    txs.push_back(std::move(tx));
  }
  return ValidateAssembled(coinbase, txs, height, base_fee, is_live, ctx, out_sub, registry, total_release_fees);
}

uint64_t specie_realized_fee(uint64_t base_fee, uint8_t version, uint32_t n_in, uint32_t n_out) {
  return specie_core::realized_fee(base_fee, specie_core::vsize(version, n_in, n_out));
}

uint64_t specie_base_fee_next(uint64_t b, uint64_t payload_len, uint64_t load) {
  return specie_core::base_fee_next(b, payload_len, load);
}

uint64_t specie_sec_fee(uint64_t height, uint64_t sum_in) {
  return specie_core::sec_fee(height, sum_in);
}

uint64_t specie_release_fee_bps(uint64_t height) {
  return specie_core::release_fee_bps(height);
}

uint64_t specie_release_fee(uint64_t height, uint64_t gross) {
  return specie_core::release_fee(height, gross);
}

int32_t specie_release_net(uint64_t height, uint64_t gross, uint64_t* out_net) {
  return specie_core::release_net(height, gross, out_net) ? 1 : 0;
}

uint64_t specie_block_capacity_class(uint64_t n_coinbase_outputs,
                                     uint64_t total_inputs,
                                     uint64_t total_outputs,
                                     uint64_t n_v2_txs,
                                     uint64_t n_v3_txs,
                                     uint64_t n_matured,
                                     uint64_t n_releases) {
  const uint64_t cap_load = specie_core::block_capacity_load(n_coinbase_outputs,
                                                             total_inputs,
                                                             total_outputs,
                                                             n_v2_txs,
                                                             n_v3_txs,
                                                             n_matured,
                                                             n_releases);
  return specie_core::block_capacity_class(cap_load);
}

uint64_t specie_block_load(uint64_t n_coinbase_outputs,
                           uint64_t total_inputs,
                           uint64_t total_outputs,
                           uint64_t n_v2_txs,
                           uint64_t n_v3_txs,
                           uint64_t n_releases) {
  return specie_core::block_load(n_coinbase_outputs, total_inputs, total_outputs, n_v2_txs, n_v3_txs, n_releases);
}

uint64_t specie_tx_vsize(uint8_t version, uint32_t n_in, uint32_t n_out) {
  return specie_core::vsize(version, n_in, n_out);
}

uint64_t specie_payload_vbytes(uint64_t n_coinbase_outputs, uint64_t sum_tx_vsize, uint64_t n_release) {
  return specie_core::payload_vbytes(n_coinbase_outputs, sum_tx_vsize, n_release);
}

uint64_t specie_block_segment_count(uint64_t n_coinbase_outputs,
                                    uint64_t total_inputs,
                                    uint64_t total_outputs,
                                    uint64_t n_v2_txs,
                                    uint64_t n_v3_txs,
                                    uint64_t n_releases) {
  return specie_core::block_segment_count(n_coinbase_outputs,
                                          total_inputs,
                                          total_outputs,
                                          n_v2_txs,
                                          n_v3_txs,
                                          n_releases);
}

uint64_t specie_emission(uint64_t height) {
  return specie_core::emission(height);
}
