// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// C ABI over the canonical C++ ledger (validate_block, vendored).
// It is the single implementation of the block value rules: per-tx conservation, fee and floor,
// in-block input disjointness, coinbase salt derivation, and coinbase total equal to
// emission(height) plus fees. The node tree holds no copy of these rules; it marshals the block
// and calls here. Two identical new outputs are connect-valid (the state tree is a multimap).
//
// rule:indep clause (i): every transaction validates against the same R_prev (the parent
// header's stateRoot) and the including block's base fee. Liveness is therefore resolved through
// one is_live oracle over the confirmed state, not a state mutated as the block is walked.
#ifndef SPECIE_LEDGER_ABI_H
#define SPECIE_LEDGER_ABI_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

// Liveness oracle: 1 if live in the confirmed state, 0 if absent, negative on error.
typedef int32_t (*specie_is_live_fn)(const uint8_t* commitment48, void* ctx);

typedef struct {
  uint64_t amount;
  uint8_t owner[48];
  uint8_t salt[48];
  uint32_t index;
  // Plain view of an output, with its placement slot index.
} SpecieOutputView;

typedef struct {
  uint32_t version;
  uint64_t fee_max;
  uint64_t expiry_height;
  uint8_t chain_id[48];
  uint64_t a_lock;
  uint32_t mint_selector;
  uint8_t dest[48];
  uint8_t nonce[48];
  const SpecieOutputView* inputs;
  size_t n_in;
  const SpecieOutputView* outputs;
  size_t n_out;
  // Plain view of a transaction's fields with its input and output arrays.
} SpecieTxView;

typedef struct {
  const SpecieOutputView* coinbase;
  size_t n_coinbase;
  const SpecieTxView* txs;
  size_t n_txs;
  // Plain view of a block: coinbase outputs plus transactions.
} SpecieBlockView;

// Validates a block's value rules; returns the reject code (0 accepts), negative on ABI error.
int32_t specie_ledger_check_block_view(const SpecieBlockView* view,
                                       uint64_t height,
                                       uint64_t base_fee,
                                       specie_is_live_fn is_live,
                                       void* ctx,
                                       int32_t* out_sub,
                                       const void* registry,
                                       uint64_t total_release_fees);

// spec: rule:validtx
// Burned congestion fee for a tx shape at base_fee.
uint64_t specie_realized_fee(uint64_t base_fee, uint8_t version, uint32_t n_in, uint32_t n_out);

// spec: rule:secfee
// Security fee paid to the coinbase for a tx spending sum_in at height.
uint64_t specie_sec_fee(uint64_t height, uint64_t sum_in);

// Release-fee rate in basis points at height: twice the security-fee rate.
uint64_t specie_release_fee_bps(uint64_t height);

// Protocol fee paid to coinbase for one release: max(F_FEE, floor of rate times gross).
uint64_t specie_release_fee(uint64_t height, uint64_t gross);

// 1 if gross is in range and net meets FLOOR, writing net; 0 otherwise.
int32_t specie_release_net(uint64_t height, uint64_t gross, uint64_t* out_net);

// spec: def:capclass, rule:aggproof
// Smallest capacity class covering the block's segments, or 0 if it exceeds the top class.
uint64_t specie_block_capacity_class(uint64_t n_coinbase_outputs,
                                     uint64_t total_inputs,
                                     uint64_t total_outputs,
                                     uint64_t n_v2_txs,
                                     uint64_t n_v3_txs,
                                     uint64_t n_matured,
                                     uint64_t n_releases);

// Signature-equivalent load of a block, the resource the capacity class keys on.
uint64_t specie_block_load(uint64_t n_coinbase_outputs,
                           uint64_t total_inputs,
                           uint64_t total_outputs,
                           uint64_t n_v2_txs,
                           uint64_t n_v3_txs,
                           uint64_t n_releases);

// spec: def:vsize
// Virtual size of one transaction from its version and input and output counts.
uint64_t specie_tx_vsize(uint8_t version, uint32_t n_in, uint32_t n_out);

// Count-determined payload vbytes that the base-fee update charges, not the serialized length.
uint64_t specie_payload_vbytes(uint64_t n_coinbase_outputs, uint64_t sum_tx_vsize, uint64_t n_release);

// spec: rule:basefee
// Base fee of the child block given the parent's base fee, payload and load.
uint64_t specie_base_fee_next(uint64_t b, uint64_t payload_len, uint64_t load);

// Raw state-tree operation count of a block, from which the load is derived.
uint64_t specie_block_segment_count(uint64_t n_coinbase_outputs,
                                    uint64_t total_inputs,
                                    uint64_t total_outputs,
                                    uint64_t n_v2_txs,
                                    uint64_t n_v3_txs,
                                    uint64_t n_releases);

// Block emission in units at height under the flat halving schedule.
uint64_t specie_emission(uint64_t height);

#ifdef __cplusplus
}
#endif

#endif
