// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Reserve-ledger value rules: validate-and-apply of a block over the KoalaBear state tree.
// Covers input/output independence, spend as deletion, in-block input disjointness, fee and
// coinbase conservation, bridge lock/register transactions, slot placement, and the reject taxonomy.
// This is the authoritative implementation; the Rust port in the prover is the differential oracle,
// and the spec's reject-reason list is normative. The node calls it through the ledger C ABI.
// Fees: sum(in) - sum(out) equals realized_fee (burned) plus sec_fee (paid to the coinbase).
// The coinbase pays emission(height) + sum of sec fees + each release's protocol fee.
// Amounts use 6 decimals: 1 coin is 1e6 units.
#pragma once

#include "ring.hpp"
#include "state_tree.hpp"
#include "registry_tree.hpp"
#include "indexed_ledger.hpp"

#include <cstdint>
#include <set>
#include <vector>

namespace specie_core {

static const uint64_t F_FEE = 2;
static const uint64_t FLOOR = 21000;
// Smallest lock whose net still meets FLOOR at the terminal 40 bps release-fee rate.
static const uint64_t MIN_LOCK_AMOUNT = 21084;
// Per-release gross cap (1,000 coins).
static const uint64_t MAX_RELEASE_AMOUNT = 1000000000ull;
static const uint64_t REGISTRATION_FEE = 10 * FLOOR;
static const uint64_t EMISSION_INITIAL = 50000000;
static const uint64_t HALVING_INTERVAL = 210000;
static const uint64_t AGG_LAG = 6;

// Block subsidy at a height, halving every HALVING_INTERVAL blocks.
inline uint64_t emission(uint64_t height) {
  uint64_t era = height / HALVING_INTERVAL;
  return era >= 64 ? 0 : (EMISSION_INITIAL >> era);
}

// spec: def:capclass
static const uint64_t SEG_PER_SIG_EQUIV = 8;
static const uint64_t SIG_CLASSES[3] = {128, 256, 512};
static const uint64_t TOP_SIG_CLASS = 512;

// Segments used: coinbase outputs, inputs, outputs, lock txs, register txs, and releases.
inline uint64_t block_segment_count(uint64_t n_coinbase_outputs,
                                    uint64_t total_inputs,
                                    uint64_t total_outputs,
                                    uint64_t n_bridge_lock_txs,
                                    uint64_t n_bridge_register_txs,
                                    uint64_t n_releases = 0) {
  return n_coinbase_outputs + total_inputs + total_outputs + n_bridge_lock_txs + n_bridge_register_txs + n_releases;
}
// Block load in signature equivalents: the larger of the input count and ceil(segments / 8).
inline uint64_t block_load(uint64_t n_coinbase_outputs,
                           uint64_t total_inputs,
                           uint64_t total_outputs,
                           uint64_t n_bridge_lock_txs,
                           uint64_t n_bridge_register_txs,
                           uint64_t n_releases = 0) {
  uint64_t segs = block_segment_count(n_coinbase_outputs,
                                      total_inputs,
                                      total_outputs,
                                      n_bridge_lock_txs,
                                      n_bridge_register_txs,
                                      n_releases);
  uint64_t seg_load = segs / SEG_PER_SIG_EQUIV + (segs % SEG_PER_SIG_EQUIV != 0 ? 1 : 0);
  return total_inputs > seg_load ? total_inputs : seg_load;
}
inline uint64_t block_capacity_segs(uint64_t n_coinbase_outputs,
                                    uint64_t total_inputs,
                                    uint64_t total_outputs,
                                    uint64_t n_bridge_lock_txs,
                                    uint64_t n_bridge_register_txs,
                                    uint64_t n_matured,
                                    uint64_t n_releases) {
  return block_segment_count(n_coinbase_outputs,
                             total_inputs,
                             total_outputs,
                             n_bridge_lock_txs,
                             n_bridge_register_txs,
                             n_releases) +
         n_matured;
}
inline uint64_t block_capacity_load(uint64_t n_coinbase_outputs,
                                    uint64_t total_inputs,
                                    uint64_t total_outputs,
                                    uint64_t n_bridge_lock_txs,
                                    uint64_t n_bridge_register_txs,
                                    uint64_t n_matured,
                                    uint64_t n_releases) {
  uint64_t s_real = block_capacity_segs(n_coinbase_outputs,
                                        total_inputs,
                                        total_outputs,
                                        n_bridge_lock_txs,
                                        n_bridge_register_txs,
                                        n_matured,
                                        n_releases);
  uint64_t seg_load = s_real / SEG_PER_SIG_EQUIV + 1;
  return total_inputs > seg_load ? total_inputs : seg_load;
}
// Smallest signature class that fits the load, or 0 if it exceeds the top class.
inline uint64_t block_capacity_class(uint64_t load) {
  for (uint64_t c : SIG_CLASSES)
    if (c >= load)
      return c;
  return 0;
}

static const uint64_t MAX_PAYLOAD = 33488896;
static const uint64_t TARGET_PAYLOAD = MAX_PAYLOAD / 2;
static const uint64_t TARGET_LOAD = TOP_SIG_CLASS / 2;
static const uint64_t BASE_FEE_MAX_CHANGE_DENOM = 8;
static const uint64_t BASE_FEE_GENESIS = F_FEE;
static const uint64_t BASE_FEE_MAX = 4294967295ull;

// spec: rule:basefee
// Next block's base fee from the current one and the block's payload and load usage.
inline uint64_t base_fee_next(uint64_t b, uint64_t payload_len, uint64_t load) {
  unsigned __int128 used, tau;
  if ((unsigned __int128)payload_len * TARGET_LOAD >= (unsigned __int128)load * TARGET_PAYLOAD) {
    used = payload_len;
    tau = TARGET_PAYLOAD;
  } else {
    used = load;
    tau = TARGET_LOAD;
  }
  unsigned __int128 d = BASE_FEE_MAX_CHANGE_DENOM, bb = b;
  uint64_t next;
  if (used == tau) {
    next = b;
  } else if (used > tau) {
    unsigned __int128 delta = bb * (used - tau) / (tau * d);
    if (delta < 1)
      delta = 1;
    unsigned __int128 sum = bb + delta;
    next = sum > BASE_FEE_MAX ? BASE_FEE_MAX : (uint64_t)sum;
  } else {
    unsigned __int128 delta = bb * (tau - used) / (tau * d);
    if (delta < 1)
      delta = 1;
    next = (uint64_t)(delta >= bb ? 0 : bb - delta);
  }
  if (next < F_FEE)
    next = F_FEE;
  if (next > BASE_FEE_MAX)
    next = BASE_FEE_MAX;
  return next;
}

// spec: rule:secfee
static const uint64_t SEC_FEE_BPS[11] = {4, 4, 4, 4, 4, 4, 4, 12, 16, 18, 19};
static const uint64_t SEC_FEE_BPS_MAX = 20;

// Security-fee rate in basis points at height.
inline uint64_t sec_fee_bps(uint64_t height) {
  uint64_t k = height / HALVING_INTERVAL;
  return k >= 11 ? SEC_FEE_BPS_MAX : SEC_FEE_BPS[k];
}

// Security fee: input value times the basis-point rate of the height's epoch.
inline uint64_t sec_fee(uint64_t height, uint64_t sum_in) {
  uint64_t bps = sec_fee_bps(height);
  return (uint64_t)((unsigned __int128)sum_in * bps / 10000);
}

// Release-fee rate in basis points at height: twice the security-fee rate.
inline uint64_t release_fee_bps(uint64_t height) {
  return 2 * sec_fee_bps(height);
}

// Protocol fee paid to coinbase for one release: max(F_FEE, floor of rate times gross).
inline uint64_t release_fee(uint64_t height, uint64_t gross) {
  uint64_t ad_valorem = (uint64_t)((unsigned __int128)gross * release_fee_bps(height) / 10000);
  return ad_valorem < F_FEE ? F_FEE : ad_valorem;
}

// True iff gross is in range and net = gross minus fee meets FLOOR; writes net and fee.
inline bool release_net(uint64_t height, uint64_t gross, uint64_t* out_net = nullptr, uint64_t* out_fee = nullptr) {
  if (gross > A_MAX || gross > MAX_RELEASE_AMOUNT)
    return false;
  uint64_t fee = release_fee(height, gross);
  if (gross < fee || gross - fee < FLOOR)
    return false;
  if (out_net)
    *out_net = gross - fee;
  if (out_fee)
    *out_fee = fee;
  return true;
}

static const uint64_t WIRE_SIG_LEN = 7192;
static const uint64_t WIRE_PER_INPUT = 8 + 48 + 48 + 4 + WIRE_SIG_LEN;
static const uint64_t WIRE_PER_OUTPUT = 8 + 48 + 48;
static const uint64_t WIRE_FIXED = 1 + 1 + 1 + 8 + 8;  // spec: def:txexpiry
static const uint64_t WIRE_V2_EXTRA = 48 + 8 + 4 + 48 + 48;
static const uint64_t WIRE_V3_EXTRA = 4 * 48 + 2 * 4;

// Virtual size in bytes of a transaction of the given version and input/output counts.
inline uint64_t vsize(uint8_t version, size_t n_in, size_t n_out) {
  uint64_t extra = version == 2 ? WIRE_V2_EXTRA : (version == 3 ? WIRE_V3_EXTRA : 0);
  return WIRE_FIXED + extra + WIRE_PER_INPUT * n_in + WIRE_PER_OUTPUT * n_out;
}

// spec: rule:basefee
static const uint64_t BODY_FRAMING_BYTES = 8 + 1 + 4;
static const uint64_t COINBASE_OUTPUT_VBYTES = 8 + 48;
static const uint64_t RELEASE_VBYTES = 48 + 8 + 48 + 48;
// Virtual payload size of a block body used by the base-fee rule.
inline uint64_t payload_vbytes(uint64_t n_coinbase_outputs, uint64_t sum_tx_vsize, uint64_t n_release) {
  return BODY_FRAMING_BYTES + COINBASE_OUTPUT_VBYTES * n_coinbase_outputs + sum_tx_vsize + RELEASE_VBYTES * n_release;
}
static const uint64_t VSIZE_REF = WIRE_FIXED + WIRE_PER_INPUT + 2 * WIRE_PER_OUTPUT;

// spec: rule:validtx
// Burned fee: floor(base_fee * vsize / VSIZE_REF).
inline uint64_t realized_fee(uint64_t b, uint64_t vsz) {
  return (uint64_t)((unsigned __int128)b * vsz / VSIZE_REF);
}

// Reasons a single transaction is rejected.
enum class Reject {
  None,
  MalformedNoInputs,
  MalformedNoOutputs,
  MalformedDuplicateInput,
  BelowFloor,
  UnknownInput,
  ChainedSpendNotAllowed,
  DoubleSpendInBatch,
  DuplicateNewCommitment,
  BadConservation,
  AmountOverflow,
  TooManyInputs,
  TooManyOutputs,
  FeeBelowMinimum,
  FeeCeilingExceeded,
  BadSignature,
  CommitmentIsEmpty,
  // spec: def:bridgelock
  BridgeLockInvalidOutputs,
  BridgeLockAmountOutOfRange,  // spec: def:bridgelock
  BridgeLockChainIdMismatch,
  BridgeLockReserveMismatch,
  BridgeLockFieldsInV1,
  BridgeLockMalformedCommitment,
  UnsupportedTxVersion,
  // spec: def:txexpiry
  ExpiredTx,
  // spec: def:register
  BridgeRegisterInvalidOutputs,
  // spec: def:bridgelock
  BridgeLockUnregisteredChain,
  // spec: def:placement
  IndexOutOfRange,
  InputSlotMismatch,
  InputSlotConsumed,
  OutputSlotOccupied
};

// Reasons a block is rejected.
enum class BlockReject {
  None,
  CoinbaseWrongEmission,
  CoinbaseBelowFloor,
  CoinbaseDuplicateCommitment,
  InputReusedInBlock,
  TxInvalid,
  CoinbaseBadSalt,
  // spec: rule:basefee
  BaseFeeWrong,
  ReleaseBeforeAggLag,
  ReleaseAtRampHeight,
  MaturedCountMismatch,
  ExecRootMismatch,
  BodyMalformed,
  // spec: rule:bridgeposition
  BridgeTxNotLast
};

static const size_t MAX_INPUTS = 32, MAX_OUTPUTS = 32;

static const size_t MAXCB = 2;
static_assert(MAXCB == RING_SLOT_LANES,
              "MAXCB changed: the consensus-layer ring slot leaf needs one lane per coinbase output");

struct Params {
  uint64_t f_fee, floor;
};

// A coin: amount, owner and salt, plus its slot index in the state tree.
struct Output {
  uint64_t amount;
  W12 owner, salt;
  // spec: def:placement
  uint32_t index = 0;

  W12 commit() const {
    W12 o;
    commitment_12(amount, owner.data(), salt.data(), o.data());
    return o;
  }
};

// A transaction; version 1 is a transfer, 2 a bridge lock, 3 a bridge register.
struct Tx {
  std::vector<Output> inputs, outputs;
  uint8_t version = 1;
  uint64_t fee_max = A_MAX;
  // spec: def:bridgelock
  W12 chain_id{};
  uint64_t a_lock = 0;
  uint32_t mint_selector = 0;
  W12 dest{};
  W12 nonce{};
  W12 derived_mint_commitment() const {
    W12 m{};
    mint_commitment_12(chain_id.data(), mint_selector, dest.data(), nonce.data(), m.data());
    return m;
  }
  // spec: def:txexpiry
  uint64_t expiry_height = A_MAX;
};

// Base fee and height a transaction is validated against.
struct FeeCtx {
  uint64_t base_fee, height;
};

inline Reject validate_inner(const std::vector<Output>& inputs,
                             const std::vector<Output>& outputs,
                             const StateTree& st,
                             const Params& p,
                             const FeeCtx& fx,
                             uint64_t fee_max,
                             uint64_t vsz,
                             const std::set<uint32_t>& consumed,
                             const std::set<uint32_t>& created,
                             uint64_t extra_out,
                             bool floor_exempt_single_output = true) {
  if (inputs.empty())
    return Reject::MalformedNoInputs;
  if (inputs.size() > MAX_INPUTS)
    return Reject::TooManyInputs;
  if (outputs.size() > MAX_OUTPUTS)
    return Reject::TooManyOutputs;

  for (auto& i : inputs)
    if (i.amount > A_MAX)
      return Reject::AmountOverflow;
  for (auto& o : outputs)
    if (o.amount > A_MAX)
      return Reject::AmountOverflow;

  {
    std::set<uint32_t> seen;
    for (auto& i : inputs)
      if (!seen.insert(i.index).second)
        return Reject::MalformedDuplicateInput;
  }

  // spec: rule:validtx
  if (outputs.size() >= 2 || !floor_exempt_single_output)
    for (auto& o : outputs)
      if (o.amount < p.floor)
        return Reject::BelowFloor;

  for (auto& i : inputs) {
    if (consumed.count(i.index))
      return Reject::DoubleSpendInBatch;
    if (created.count(i.index))
      return Reject::ChainedSpendNotAllowed;
    if (!st.contains(i.commit()))
      return Reject::UnknownInput;
  }

  // spec: def:bridgelock
  __int128 sin = 0, sout = 0;
  for (auto& i : inputs)
    sin += i.amount;
  for (auto& o : outputs)
    sout += o.amount;
  sout += extra_out;
  if (fee_max > A_MAX)
    return Reject::AmountOverflow;
  if (fx.base_fee < p.f_fee)
    return Reject::FeeBelowMinimum;
  if (sout >= sin)
    return Reject::FeeBelowMinimum;
  uint64_t realized = realized_fee(fx.base_fee, vsz);
  uint64_t sec = sec_fee(fx.height, (uint64_t)sin);
  if ((__int128)realized + (__int128)sec > (__int128)fee_max)
    return Reject::FeeCeilingExceeded;
  if (sin - sout != (__int128)realized + (__int128)sec)
    return Reject::BadConservation;

  // spec: def:placement
  for (auto& o : outputs) {
    if (o.commit() == W12{})
      return Reject::CommitmentIsEmpty;
  }

  return Reject::None;
}

// Validates a version-1 transfer against the state tree and the in-block consumed/created slots.
inline Reject validate(const Tx& tx,
                       const StateTree& st,
                       const Params& p,
                       const FeeCtx& fx,
                       const std::set<uint32_t>& consumed,
                       const std::set<uint32_t>& created) {
  if (tx.outputs.empty())
    return Reject::MalformedNoOutputs;
  // spec: def:txexpiry
  if (tx.expiry_height > A_MAX)
    return Reject::AmountOverflow;
  // spec: def:txexpiry
  if (tx.expiry_height == 0 || fx.height > tx.expiry_height)
    return Reject::ExpiredTx;
  uint64_t vsz = vsize(tx.version, tx.inputs.size(), tx.outputs.size());
  return validate_inner(tx.inputs, tx.outputs, st, p, fx, tx.fee_max, vsz, consumed, created, 0);
}

// spec: def:bridgelock
// Validates a bridge lock: one output, amount in range, chain registered now or earlier in the block.
inline Reject validate_bridge_lock(const std::vector<Output>& inputs,
                                   const std::vector<Output>& outputs,
                                   const W12& chain_id,
                                   uint64_t a_lock,
                                   uint32_t mint_selector,
                                   const StateTree& st,
                                   const RegistryTree& reg,
                                   const Params& p,
                                   const FeeCtx& fx,
                                   uint64_t fee_max,
                                   const std::set<uint32_t>& consumed,
                                   const std::set<uint32_t>& created,
                                   const std::set<W12>* block_registered = nullptr) {
  // spec: def:bridgelock
  if (outputs.size() != 1)
    return Reject::BridgeLockInvalidOutputs;
  // mint_selector >= KB::P is rejected at wire decode and ABI ingest; ordinal 22 stays reserved.
  (void)mint_selector;
  if (a_lock < MIN_LOCK_AMOUNT || a_lock > A_MAX)
    return Reject::BridgeLockAmountOutOfRange;
  // spec: def:bridgelock
  if (!reg.contains(chain_id) && !(block_registered && block_registered->count(chain_id)))
    return Reject::BridgeLockUnregisteredChain;

  uint64_t vsz = vsize(2, inputs.size(), outputs.size());
  return validate_inner(inputs, outputs, st, p, fx, fee_max, vsz, consumed, created, a_lock, false);
}

// spec: def:register, rule:bridgeregister
// Validates a bridge register tx, which burns REGISTRATION_FEE in addition to fees.
inline Reject validate_bridge_register(const std::vector<Output>& inputs,
                                       const std::vector<Output>& outputs,
                                       const StateTree& st,
                                       const Params& p,
                                       const FeeCtx& fx,
                                       uint64_t fee_max,
                                       const std::set<uint32_t>& consumed,
                                       const std::set<uint32_t>& created) {
  // spec: def:register
  if (outputs.size() != 1)
    return Reject::BridgeRegisterInvalidOutputs;
  uint64_t vsz = vsize(3, inputs.size(), outputs.size());
  return validate_inner(inputs, outputs, st, p, fx, fee_max, vsz, consumed, created, REGISTRATION_FEE);
}

inline uint64_t sec_fee_of(const Tx& tx, uint64_t height) {
  uint64_t sin = 0;
  for (auto& i : tx.inputs)
    sin += i.amount;
  return sec_fee(height, sin);
}

// Validates a block's coinbase and transactions against the state tree; reports the cause in sub.
inline BlockReject validate_block(const std::vector<Output>& coinbase,
                                  const std::vector<Tx>& txs,
                                  const StateTree& st,
                                  const Params& p,
                                  const FeeCtx& fx,
                                  Reject* sub = nullptr,
                                  const RegistryTree* reg = nullptr,
                                  uint64_t total_release_fees = 0) {
  const uint64_t height = fx.height;
  // spec: rule:releaseheight
  const RegistryTree kEmptyRegistry;
  const RegistryTree& reg_ref = reg ? *reg : kEmptyRegistry;
  {
    auto over = [](uint64_t a) { return a > A_MAX; };
    for (const auto& o : coinbase)
      if (over(o.amount)) {
        if (sub)
          *sub = Reject::AmountOverflow;
        return BlockReject::TxInvalid;
      }
    for (const auto& tx : txs) {
      for (const auto& i : tx.inputs)
        if (over(i.amount)) {
          if (sub)
            *sub = Reject::AmountOverflow;
          return BlockReject::TxInvalid;
        }
      for (const auto& o : tx.outputs)
        if (over(o.amount)) {
          if (sub)
            *sub = Reject::AmountOverflow;
          return BlockReject::TxInvalid;
        }
    }
  }
  if (coinbase.size() < 1 || coinbase.size() > MAXCB)
    return BlockReject::CoinbaseWrongEmission;
  for (size_t idx = 0; idx < coinbase.size(); idx++) {
    const Output& o = coinbase[idx];
    if (o.amount > A_MAX) {
      if (sub)
        *sub = Reject::AmountOverflow;
      return BlockReject::TxInvalid;
    }
    W12 ds;
    coinbase_salt_12(height, idx, ds.data());
    if (o.salt != ds)
      return BlockReject::CoinbaseBadSalt;
    W12 k = o.commit();
    if (k == W12{}) {
      if (sub)
        *sub = Reject::CommitmentIsEmpty;
      return BlockReject::TxInvalid;
    }
  }

  {
    std::set<uint32_t> bi;
    for (auto& tx : txs)
      for (auto& i : tx.inputs)
        if (!bi.insert(i.index).second)
          return BlockReject::InputReusedInBlock;
  }

  // spec: rule:bridgeposition
  {
    bool seen_bridge = false;
    for (const auto& tx : txs) {
      // No ordinary transaction may follow a bridge lock or register in the block.
      if (tx.version == 2 || tx.version == 3) {
        seen_bridge = true;
      } else if (seen_bridge) {
        return BlockReject::BridgeTxNotLast;
      }
    }
  }

  std::set<uint32_t> consumed, created;
  std::set<W12> block_registered;
  __int128 sec_fees = 0;
  for (auto& tx : txs) {
    if (tx.version != 1 && tx.version != 2 && tx.version != 3) {
      if (sub)
        *sub = Reject::UnsupportedTxVersion;
      return BlockReject::TxInvalid;
    }
    if (tx.version != 1 && tx.expiry_height > A_MAX) {
      if (sub)
        *sub = Reject::AmountOverflow;
      return BlockReject::TxInvalid;
    }
    if (tx.version != 1 && (tx.expiry_height == 0 || fx.height > tx.expiry_height)) {
      if (sub)
        *sub = Reject::ExpiredTx;
      return BlockReject::TxInvalid;
    }
    Reject r = (tx.version == 2) ? validate_bridge_lock(tx.inputs,
                                                        tx.outputs,
                                                        tx.chain_id,
                                                        tx.a_lock,
                                                        tx.mint_selector,
                                                        st,
                                                        reg_ref,
                                                        p,
                                                        fx,
                                                        tx.fee_max,
                                                        consumed,
                                                        created,
                                                        &block_registered)
               : (tx.version == 3)
                   ? validate_bridge_register(tx.inputs, tx.outputs, st, p, fx, tx.fee_max, consumed, created)
                   : validate(tx, st, p, fx, consumed, created);
    if (r != Reject::None) {
      if (sub)
        *sub = r;
      return BlockReject::TxInvalid;
    }
    if (tx.version == 3 && tx.chain_id != W12{}) {
      block_registered.insert(tx.chain_id);
    }
    sec_fees += sec_fee_of(tx, height);
    for (auto& i : tx.inputs)
      consumed.insert(i.index);
    for (auto& o : tx.outputs)
      created.insert(o.index);
  }

  // spec: rule:coinbase
  __int128 cbsum = 0;
  for (auto& o : coinbase)
    cbsum += o.amount;
  const __int128 required_cb = (__int128)emission(height) + sec_fees + (__int128)total_release_fees;
  if (required_cb > (__int128)MAXCB * (__int128)A_MAX || cbsum != required_cb)
    return BlockReject::CoinbaseWrongEmission;

  return BlockReject::None;
}

// spec: def:placement
// Checks that every spent and created slot matches the previous ledger state and is unoccupied.
inline BlockReject validate_placement(const LedgerState& prev,
                                      const std::vector<std::pair<W12, uint32_t>>& matured,
                                      size_t expected_matured,
                                      const std::vector<Tx>& txs,
                                      const std::vector<std::pair<W12, uint32_t>>& releases,
                                      Reject* sub = nullptr) {
  if (matured.size() != expected_matured || matured.size() > MAXCB)
    return BlockReject::MaturedCountMismatch;
  std::set<uint32_t> consumed, created;
  auto fail = [&](Reject r) {
    if (sub)
      *sub = r;
    return BlockReject::TxInvalid;
  };
  auto spend = [&](const W12& c, uint32_t i) -> Reject {
    if (i >= LEDGER_CAPACITY)
      return Reject::IndexOutOfRange;
    if (consumed.count(i))
      return Reject::InputSlotConsumed;
    if (created.count(i))
      return Reject::InputSlotMismatch;
    if (c == W12ZERO || prev.tree.get(i) != c)
      return Reject::InputSlotMismatch;
    consumed.insert(i);
    return Reject::None;
  };
  auto create = [&](const W12& c, uint32_t i) -> Reject {
    if (c == W12ZERO)
      return Reject::CommitmentIsEmpty;
    if (i >= LEDGER_CAPACITY)
      return Reject::IndexOutOfRange;
    if (consumed.count(i) || created.count(i))
      return Reject::OutputSlotOccupied;
    if (prev.tree.get(i) != W12ZERO)
      return Reject::OutputSlotOccupied;
    created.insert(i);
    return Reject::None;
  };
  Reject r;
  for (auto& [c, i] : matured)
    if ((r = create(c, i)) != Reject::None)
      return fail(r);
  for (auto& tx : txs) {
    for (auto& in : tx.inputs)
      if ((r = spend(in.commit(), in.index)) != Reject::None)
        return fail(r);
    for (auto& o : tx.outputs)
      if ((r = create(o.commit(), o.index)) != Reject::None)
        return fail(r);
  }
  for (auto& [c, i] : releases)
    if ((r = create(c, i)) != Reject::None)
      return fail(r);
  return BlockReject::None;
}

// Total units burned by a block's transactions (realized fees and registration fees).
inline uint64_t block_burned(const std::vector<Tx>& txs, const FeeCtx& fx) {
  uint64_t b = 0;
  for (auto& tx : txs) {
    b += realized_fee(fx.base_fee, vsize(tx.version, tx.inputs.size(), tx.outputs.size()));
    if (tx.version == 3)
      b += REGISTRATION_FEE;
  }
  return b;
}

// Applies a validated block: spends inputs, creates outputs, matures and pushes coinbases.
inline void apply_block(StateTree& st,
                        CoinbaseRing& ring,
                        uint64_t height,
                        const std::vector<Output>& coinbase,
                        const std::vector<Tx>& txs) {
  size_t slot = ring.slot_of(height);
  std::vector<W12> matured = ring.pop(slot);

  for (auto& tx : txs)
    for (auto& i : tx.inputs)
      st.remove(i.commit());
  for (auto& tx : txs)
    for (auto& o : tx.outputs)
      st.insert(o.commit());
  for (auto& cm : matured)
    st.insert(cm);

  std::vector<W12> coins;
  for (auto& o : coinbase)
    coins.push_back(o.commit());
  ring.push(slot, coins);
}

}
