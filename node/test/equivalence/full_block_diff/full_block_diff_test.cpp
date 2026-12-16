// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// In-process full-block C++ <-> Rust consensus differential harness and optional libFuzzer target.
//
// Bridges the full-block consensus seams between unmodified C++ node code
// (`node/consensus/{ledger,indexed_ledger,exec_root}.hpp`, `node/src/tx/transaction.cpp`,
// `node/src/chainstate/block_transition.cpp`) and unmodified Rust `specie-prover`:
//   1. Placed-block lifecycle: `ledger_assign_placement`, `ledger_apply_block_placed`,
//      `validate_placement`, `ledger_revert_placed` vs Rust `indexed_tree_w24`.
//   2. Full BlockBody + bridge-in suffix wire codec + `BuildBlockOps` -> `ComputeExecutionRoot`
//      and `ComputeBridgeOpDigest` vs Rust `tx_wire::deserialize_producer_body_batch_v2`,
//      `exec_root_w24`, and `air::block_tx24::bridge_op_digest_of_slots` (ramp & post-ramp).
//   3. Full `validate_block` rule matrix vs Rust `state_machine` rules & `payload_vbytes`.
//   4. In-circuit AIR `base_fee_next_model::{witness, check}` vs C++ `specie_core::base_fee_next`.

#include "chainstate/block_transition.hpp"
#include "consensus/indexed_ledger.hpp"
#include "consensus/ledger.hpp"
#include "consensus/registry_tree.hpp"
#include "tx/transaction.hpp"
#include "util/logging.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

namespace specie::util {
void ChainLogEmit(ChainLogLevel, std::string) noexcept {}
bool LogEnabled(ChainLogLevel) noexcept {
  return false;
}
}

extern "C" {

struct FbPlacedItem {
  uint8_t com[48];
  uint64_t slot;
};

struct FbPlacedResult {
  int32_t rc;
  uint8_t root[48];
  uint64_t h;
  uint64_t free_len;
  uint8_t reverted_root[48];
  uint64_t reverted_h;
  uint64_t reverted_free_len;
};

int32_t fb_rust_parse_bridge_in_suffix(const uint8_t* bytes,
                                       size_t len,
                                       uint32_t* n_rel_out,
                                       uint32_t* n_wit_out,
                                       uint8_t* reenc_out,
                                       size_t reenc_cap,
                                       size_t* reenc_len_out);

int32_t fb_rust_producer_body_exec_and_bridge(const uint8_t* body_bytes,
                                              size_t body_len,
                                              const uint8_t* matured_coms_48,
                                              size_t n_matured,
                                              uint64_t height,
                                              uint8_t* exec_root_out48,
                                              uint8_t* bridge_digest_out48,
                                              uint64_t* vbytes_out);

void fb_rust_placed_block_check(const uint8_t* init_coms_48,
                                size_t n_init,
                                const uint8_t* seed_spend_coms_48,
                                size_t n_seed_spend,
                                const FbPlacedItem* matured,
                                size_t n_matured,
                                const FbPlacedItem* inputs,
                                size_t n_in,
                                const FbPlacedItem* outputs,
                                size_t n_out,
                                uint8_t use_auto_assign,
                                uint64_t* assigned_slots_out,
                                FbPlacedResult* res_out);

void fb_rust_state_machine_checks(uint64_t height,
                                  uint64_t base_fee,
                                  const uint64_t* cb_amts,
                                  size_t n_cb,
                                  uint64_t required_cb,
                                  const uint32_t* tx_vers,
                                  size_t n_tx,
                                  uint64_t expiry_h,
                                  uint64_t v2_change,
                                  uint8_t vsize_ver,
                                  size_t vsize_in,
                                  size_t vsize_out,
                                  uint64_t sin_for_sec,
                                  uint32_t* out_flags,
                                  uint64_t* out_realized,
                                  uint64_t* out_sec,
                                  uint64_t* out_emis);

int32_t fb_rust_air_base_fee_next(uint64_t b, uint64_t payload_len, uint64_t load, uint64_t* out_next);
}

namespace {

using W12 = specie_core::W12;
using Word48 = specie::tx::Word;
constexpr uint32_t kPrime = 2130706433u;
uint64_t g_checks = 0;

[[noreturn]] void Diverge(const char* what, const std::string& detail) {
  std::fprintf(stderr, "DIVERGENCE [%s]: %s\n", what, detail.c_str());
  std::abort();
}

struct Rng {
  uint64_t s;
  explicit Rng(uint64_t seed) : s(seed) {}
  uint64_t u64() {
    uint64_t z = (s += 0x9E3779B97F4A7C15ull);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
    return z ^ (z >> 31);
  }
  uint32_t u32() { return static_cast<uint32_t>(u64()); }
  W12 w12() {
    W12 w{};
    for (int i = 0; i < 12; ++i)
      w[i] = u32() % kPrime;
    if (w == specie_core::W12ZERO)
      w[0] = 1;
    return w;
  }
  Word48 word48() {
    W12 w = w12();
    Word48 b{};
    for (int i = 0; i < 12; ++i) {
      b[4 * i + 0] = static_cast<uint8_t>(w[i] & 0xffu);
      b[4 * i + 1] = static_cast<uint8_t>((w[i] >> 8) & 0xffu);
      b[4 * i + 2] = static_cast<uint8_t>((w[i] >> 16) & 0xffu);
      b[4 * i + 3] = static_cast<uint8_t>((w[i] >> 24) & 0xffu);
    }
    return b;
  }
};

Word48 W12ToWord48(const W12& w) {
  Word48 b{};
  for (int i = 0; i < 12; ++i) {
    b[4 * i + 0] = static_cast<uint8_t>(w[i] & 0xffu);
    b[4 * i + 1] = static_cast<uint8_t>((w[i] >> 8) & 0xffu);
    b[4 * i + 2] = static_cast<uint8_t>((w[i] >> 16) & 0xffu);
    b[4 * i + 3] = static_cast<uint8_t>((w[i] >> 24) & 0xffu);
  }
  return b;
}

W12 Word48ToW12(const Word48& b) {
  W12 w{};
  for (int i = 0; i < 12; ++i) {
    w[i] = static_cast<uint32_t>(b[4 * i + 0]) | (static_cast<uint32_t>(b[4 * i + 1]) << 8) |
           (static_cast<uint32_t>(b[4 * i + 2]) << 16) | (static_cast<uint32_t>(b[4 * i + 3]) << 24);
  }
  return w;
}

void PutU32LE(std::vector<uint8_t>& out, uint32_t v) {
  for (int i = 0; i < 4; ++i)
    out.push_back(static_cast<uint8_t>((v >> (8 * i)) & 0xffu));
}

void PutU64LE(std::vector<uint8_t>& out, uint64_t v) {
  for (int i = 0; i < 8; ++i)
    out.push_back(static_cast<uint8_t>((v >> (8 * i)) & 0xffu));
}

int32_t CppRejectCode(specie_core::LedgerReject r) {
  return static_cast<int32_t>(r);
}

// =========================================================================
// 1. Placed-block lifecycle: assign_placement + apply_block_placed + revert
// =========================================================================

void CheckPlacedBlockCase(const std::vector<W12>& init_coms,
                          const std::vector<W12>& seed_spends,
                          const specie_core::PlacedLedgerBlock& pb,
                          bool use_auto_assign,
                          const char* tag) {
  ++g_checks;
  specie_core::LedgerState st;
  if (!init_coms.empty()) {
    specie_core::LedgerBlock sb;
    sb.coinbase_matured = init_coms;
    std::vector<specie_core::LedgerJournal> j;
    if (specie_core::ledger_apply_block(st, sb, j) != specie_core::LedgerReject::Ok)
      Diverge("placed_seed_init", tag);
  }
  if (!seed_spends.empty()) {
    specie_core::LedgerBlock sb;
    sb.txs.push_back({seed_spends, {}});
    std::vector<specie_core::LedgerJournal> j;
    if (specie_core::ledger_apply_block(st, sb, j) != specie_core::LedgerReject::Ok)
      Diverge("placed_seed_spend", tag);
    W12 r_after = st.root();
    specie_core::ledger_revert(st, j);
    if (specie_core::ledger_apply_block(st, sb, j) != specie_core::LedgerReject::Ok || st.root() != r_after)
      Diverge("placed_cpp_revert_reapply", tag);
  }

  std::vector<uint8_t> init_raw(init_coms.size() * 48);
  for (size_t i = 0; i < init_coms.size(); ++i) {
    auto b = W12ToWord48(init_coms[i]);
    std::memcpy(init_raw.data() + i * 48, b.data(), 48);
  }
  std::vector<uint8_t> spend_raw(seed_spends.size() * 48);
  for (size_t i = 0; i < seed_spends.size(); ++i) {
    auto b = W12ToWord48(seed_spends[i]);
    std::memcpy(spend_raw.data() + i * 48, b.data(), 48);
  }

  std::vector<FbPlacedItem> r_mat, r_in, r_out;
  for (auto& [c, s] : pb.coinbase_matured) {
    FbPlacedItem it{};
    auto b = W12ToWord48(c);
    std::memcpy(it.com, b.data(), 48);
    it.slot = s;
    r_mat.push_back(it);
  }
  if (!pb.txs.empty()) {
    for (auto& [c, s] : pb.txs[0].inputs) {
      FbPlacedItem it{};
      auto b = W12ToWord48(c);
      std::memcpy(it.com, b.data(), 48);
      it.slot = s;
      r_in.push_back(it);
    }
    for (auto& [c, s] : pb.txs[0].outputs) {
      FbPlacedItem it{};
      auto b = W12ToWord48(c);
      std::memcpy(it.com, b.data(), 48);
      it.slot = s;
      r_out.push_back(it);
    }
  }

  specie_core::PlacedLedgerBlock c_pb = pb;
  std::vector<uint64_t> c_slots;
  std::vector<uint64_t> r_slots(r_mat.size() + r_in.size() + r_out.size(), 0);
  specie_core::LedgerReject c_rc = specie_core::LedgerReject::Ok;
  if (use_auto_assign) {
    specie_core::LedgerBlock lb;
    for (auto& [c, _] : pb.coinbase_matured)
      lb.coinbase_matured.push_back(c);
    if (!pb.txs.empty()) {
      specie_core::LedgerBlock::Tx tx;
      for (auto& [c, _] : pb.txs[0].inputs)
        tx.inputs.push_back(c);
      for (auto& [c, _] : pb.txs[0].outputs)
        tx.outputs.push_back(c);
      lb.txs.push_back(std::move(tx));
    }
    c_rc = specie_core::ledger_assign_placement(st, lb, c_pb);
    if (c_rc == specie_core::LedgerReject::Ok) {
      for (auto& [_, s] : c_pb.coinbase_matured)
        c_slots.push_back(s);
      for (auto& tx : c_pb.txs) {
        for (auto& [_, s] : tx.inputs)
          c_slots.push_back(s);
        for (auto& [_, s] : tx.outputs)
          c_slots.push_back(s);
      }
    }
  }

  FbPlacedResult rr{};
  fb_rust_placed_block_check(init_raw.data(),
                             init_coms.size(),
                             spend_raw.data(),
                             seed_spends.size(),
                             r_mat.data(),
                             r_mat.size(),
                             r_in.data(),
                             r_in.size(),
                             r_out.data(),
                             r_out.size(),
                             use_auto_assign ? 1 : 0,
                             r_slots.data(),
                             &rr);

  std::vector<specie_core::PlacedJournal> cj;
  if (c_rc == specie_core::LedgerReject::Ok)
    c_rc = specie_core::ledger_apply_block_placed(st, c_pb, cj);

  if (CppRejectCode(c_rc) != rr.rc)
    Diverge("placed_reject_code",
            std::string(tag) + " cpp=" + std::to_string(CppRejectCode(c_rc)) + " rs=" + std::to_string(rr.rc));

  if (use_auto_assign && c_rc == specie_core::LedgerReject::Ok && c_slots != r_slots)
    Diverge("placed_assign_slots", tag);

  auto c_post_root = W12ToWord48(st.root());
  if (std::memcmp(c_post_root.data(), rr.root, 48) != 0 || st.alloc.h != rr.h || st.alloc.free.size() != rr.free_len)
    Diverge("placed_post_state", tag);

  if (c_rc == specie_core::LedgerReject::Ok) {
    specie_core::ledger_revert_placed(st, cj);
    auto c_rev_root = W12ToWord48(st.root());
    if (std::memcmp(c_rev_root.data(), rr.reverted_root, 48) != 0 || st.alloc.h != rr.reverted_h ||
        st.alloc.free.size() != rr.reverted_free_len)
      Diverge("placed_revert_state", tag);
  }
}

void RunPlacedBlockMutations(Rng& rng) {
  std::vector<W12> init(8);
  for (auto& w : init)
    w = rng.w12();
  // Spend slots 1 and 4 so the free-set is non-empty and recycling is exercised.
  std::vector<W12> seed_spends = {init[1], init[4]};

  // 1a. Auto-assign valid block (exercises recycling slots 1, 4 then fresh slots 8, 9).
  {
    specie_core::PlacedLedgerBlock pb;
    pb.coinbase_matured = {{rng.w12(), 0}, {rng.w12(), 0}};
    pb.txs.push_back({{{init[0], 0}, {init[3], 0}}, {{rng.w12(), 0}, {rng.w12(), 0}}});
    CheckPlacedBlockCase(init, seed_spends, pb, true, "auto_assign_valid");
  }
  // 1b. Auto-assign with unknown input -> InputNotInState.
  {
    specie_core::PlacedLedgerBlock pb;
    pb.txs.push_back({{{rng.w12(), 0}}, {{rng.w12(), 0}}});
    CheckPlacedBlockCase(init, seed_spends, pb, true, "auto_assign_unknown_in");
  }
  // 1c. Auto-assign with empty output commitment -> CommitmentIsEmpty.
  {
    specie_core::PlacedLedgerBlock pb;
    pb.txs.push_back({{{init[2], 0}}, {{specie_core::W12ZERO, 0}}});
    CheckPlacedBlockCase(init, seed_spends, pb, true, "auto_assign_empty_out");
  }
  // 1d. Explicit valid placement using arbitrary high slots + recycled slots.
  {
    specie_core::PlacedLedgerBlock pb;
    pb.coinbase_matured = {{rng.w12(), 1}};
    pb.txs.push_back({{{init[2], 2}, {init[5], 5}}, {{rng.w12(), 4}, {rng.w12(), 100}}});
    CheckPlacedBlockCase(init, seed_spends, pb, false, "explicit_valid");
  }
  // 1e. IndexOutOfRange on input and on output.
  {
    specie_core::PlacedLedgerBlock pb;
    pb.txs.push_back({{{init[2], specie_core::LEDGER_CAPACITY}}, {{rng.w12(), 1}}});
    CheckPlacedBlockCase(init, seed_spends, pb, false, "explicit_in_oob");
  }
  {
    specie_core::PlacedLedgerBlock pb;
    pb.txs.push_back({{{init[2], 2}}, {{rng.w12(), specie_core::LEDGER_CAPACITY}}});
    CheckPlacedBlockCase(init, seed_spends, pb, false, "explicit_out_oob");
  }
  // 1f. InputSlotConsumed (double-spend same slot in one block).
  {
    specie_core::PlacedLedgerBlock pb;
    pb.txs.push_back({{{init[2], 2}, {init[2], 2}}, {{rng.w12(), 1}}});
    CheckPlacedBlockCase(init, seed_spends, pb, false, "explicit_slot_consumed");
  }
  // 1g. InputSlotMismatch (wrong commitment at live slot, AND spending a same-block matured slot).
  {
    specie_core::PlacedLedgerBlock pb;
    pb.txs.push_back({{{rng.w12(), 2}}, {{rng.w12(), 1}}});
    CheckPlacedBlockCase(init, seed_spends, pb, false, "explicit_slot_mismatch_wrong_com");
  }
  {
    W12 mat = rng.w12();
    specie_core::PlacedLedgerBlock pb;
    pb.coinbase_matured = {{mat, 1}};
    pb.txs.push_back({{{mat, 1}}, {{rng.w12(), 4}}});
    CheckPlacedBlockCase(init, seed_spends, pb, false, "explicit_slot_mismatch_same_block");
  }
  // 1h. OutputSlotOccupied (live slot, AND slot spent earlier in the same block).
  {
    specie_core::PlacedLedgerBlock pb;
    pb.txs.push_back({{{init[2], 2}}, {{rng.w12(), 3}}});
    CheckPlacedBlockCase(init, seed_spends, pb, false, "explicit_out_occupied_live");
  }
  {
    specie_core::PlacedLedgerBlock pb;
    pb.txs.push_back({{{init[2], 2}}, {{rng.w12(), 2}}});
    CheckPlacedBlockCase(init, seed_spends, pb, false, "explicit_out_occupied_spent");
  }
  // 1i. CommitmentIsEmpty on matured coinbase.
  {
    specie_core::PlacedLedgerBlock pb;
    pb.coinbase_matured = {{specie_core::W12ZERO, 1}};
    CheckPlacedBlockCase(init, seed_spends, pb, false, "explicit_empty_matured");
  }
}

// =========================================================================
// 2. Full BlockBody + Bridge-In Wire + BuildBlockOps -> execRoot & bridgeOpDigest
// =========================================================================

std::vector<uint8_t> BuildProducerBodyBytes(const specie::tx::BlockBody& bb) {
  uint64_t emis = 0;
  for (const auto& cb : bb.coinbase)
    emis += cb.amount;
  std::vector<uint8_t> out;
  PutU64LE(out, emis);
  out.push_back(static_cast<uint8_t>(bb.coinbase.size()));
  for (const auto& cb : bb.coinbase) {
    PutU64LE(out, cb.amount);
    out.insert(out.end(), cb.owner.begin(), cb.owner.end());
  }
  PutU32LE(out, static_cast<uint32_t>(bb.matured_slots.size()));
  for (uint32_t s : bb.matured_slots)
    PutU32LE(out, s);
  PutU32LE(out, static_cast<uint32_t>(bb.txs.size()));
  for (const auto& tx : bb.txs) {
    auto s = specie::tx::Serialize(tx);
    out.insert(out.end(), s.begin(), s.end());
  }
  specie::tx::AppendBridgeInSections(out, bb);
  return out;
}

void CheckBridgeInSuffixBytes(const std::vector<uint8_t>& raw) {
  ++g_checks;
  specie::tx::BlockBody c_bb;
  size_t off = 0;
  bool c_ok = specie::tx::ParseBridgeInSections(raw, off, c_bb) && (off == raw.size());
  uint32_t r_nrel = 0, r_nwit = 0;
  std::vector<uint8_t> r_enc(raw.size() + 64);
  size_t r_len = 0;
  int32_t r_rc =
      fb_rust_parse_bridge_in_suffix(raw.data(), raw.size(), &r_nrel, &r_nwit, r_enc.data(), r_enc.size(), &r_len);
  bool r_ok = (r_rc == 1);
  if (c_ok != r_ok)
    Diverge("bridge_in_suffix_accept",
            "cpp=" + std::to_string(c_ok) + " rs=" + std::to_string(r_rc) + " len=" + std::to_string(raw.size()));
  if (c_ok) {
    if (c_bb.releases.size() != r_nrel || c_bb.witnesses.size() != r_nwit)
      Diverge("bridge_in_suffix_counts", "nrel/nwit mismatch");
    std::vector<uint8_t> c_enc;
    specie::tx::AppendBridgeInSections(c_enc, c_bb);
    if (c_enc.size() != r_len || std::memcmp(c_enc.data(), r_enc.data(), r_len) != 0)
      Diverge("bridge_in_suffix_reenc", "canonical re-encode bytes differ");
  }
}

specie::tx::SpecieTransaction MakeWireTx(Rng& rng, uint8_t ver, uint32_t& slot_cursor) {
  specie::tx::SpecieTransaction tx;
  tx.version = ver;
  tx.fee_max = 1000000;
  tx.expiry_height = 500;
  size_t nin = 1 + (rng.u32() % 2);
  size_t nout = (ver == 1) ? (1 + (rng.u32() % 2)) : 1;
  for (size_t i = 0; i < nin; ++i) {
    specie::tx::TxInput in{};
    in.amount = 10000000;
    in.owner = rng.word48();
    in.salt = rng.word48();
    in.index = slot_cursor++;
    in.sig.resize(specie_core::WIRE_SIG_LEN, static_cast<uint8_t>(rng.u32() & 0xffu));
    tx.inputs.push_back(std::move(in));
  }
  for (size_t i = 0; i < nout; ++i) {
    specie::tx::TxOutput o{};
    o.amount = 50000;
    o.owner = rng.word48();
    o.salt = rng.word48();
    o.index = slot_cursor++;
    tx.outputs.push_back(o);
  }
  if (ver == 2) {
    tx.chain_id = rng.word48();
    tx.a_lock = specie_core::MIN_LOCK_AMOUNT + (rng.u32() % 100000);
    tx.mint_selector = rng.u32() % kPrime;
    tx.dest = rng.word48();
    tx.nonce = rng.word48();
  } else if (ver == 3) {
    tx.reg_params.burn_contract = rng.word48();
    tx.reg_params.anchor_genesis = rng.word48();
    tx.reg_params.recovery_rule = rng.word48();
    tx.reg_params.release_vk_commit = rng.word48();
    tx.reg_params.envelope_version = 1 + (rng.u32() % 3);
    tx.reg_params.staleness_window = 10 + (rng.u32() % 1000);
  }
  return tx;
}

void CheckFullBlockTransition(Rng& rng, uint64_t height) {
  ++g_checks;
  specie::tx::BlockBody bb;
  size_t n_cb = 1 + (rng.u32() % 2);
  for (size_t i = 0; i < n_cb; ++i)
    bb.coinbase.push_back({100000 + i, rng.word48()});

  size_t n_mat = rng.u32() % 3;
  std::vector<Word48> matured_coms;
  std::vector<uint8_t> matured_raw(n_mat * 48);
  uint32_t slot_cursor = 1;
  for (size_t i = 0; i < n_mat; ++i) {
    bb.matured_slots.push_back(slot_cursor++);
    auto mc = rng.word48();
    matured_coms.push_back(mc);
    std::memcpy(matured_raw.data() + i * 48, mc.data(), 48);
  }

  // Canonical order: ordinary v1 txs first, then v2/v3 bridge txs.
  size_t n_v1 = rng.u32() % 3;
  for (size_t i = 0; i < n_v1; ++i)
    bb.txs.push_back(MakeWireTx(rng, 1, slot_cursor));
  if (rng.u32() % 2 == 0)
    bb.txs.push_back(MakeWireTx(rng, 3, slot_cursor));
  if (rng.u32() % 2 == 0)
    bb.txs.push_back(MakeWireTx(rng, 2, slot_cursor));

  size_t n_rel = rng.u32() % 4;
  if (n_rel > 0) {
    for (size_t i = 0; i < n_rel; ++i) {
      specie::tx::BlockRelease rel{};
      rel.chain_id = rng.word48();
      rel.gross = specie_core::MIN_LOCK_AMOUNT + (rng.u32() % 500000);
      rel.dest = rng.word48();
      rel.nf = rng.word48();
      rel.index = slot_cursor++;
      bb.releases.push_back(rel);
    }
    specie::tx::ReleaseWitness wit{};
    wit.b_cnt = static_cast<uint32_t>(n_rel);
    wit.proof.resize(16 + (rng.u32() % 64), static_cast<uint8_t>(rng.u32()));
    wit.vk.resize(16 + (rng.u32() % 64), static_cast<uint8_t>(rng.u32()));
    for (auto& p : wit.params)
      p = rng.word48();
    bb.witnesses.push_back(std::move(wit));
  }

  // 2a. C++ BlockBody wire round-trip + shared bridge-in suffix differential check.
  auto node_bytes = specie::tx::SerializeBlockBody(bb);
  specie::tx::BlockBody parsed_bb;
  if (!specie::tx::DeserializeBlockBody(node_bytes, parsed_bb))
    Diverge("cpp_deserialize_block_body", "valid block body failed to parse");

  std::vector<uint8_t> suffix;
  specie::tx::AppendBridgeInSections(suffix, bb);
  CheckBridgeInSuffixBytes(suffix);
  if (!suffix.empty()) {
    auto mut = suffix;
    mut[rng.u32() % mut.size()] ^= static_cast<uint8_t>(1u << (rng.u32() % 8));
    CheckBridgeInSuffixBytes(mut);
    auto trunc = std::vector<uint8_t>(suffix.begin(), suffix.end() - 1);
    CheckBridgeInSuffixBytes(trunc);
    auto trail = suffix;
    trail.push_back(0x42);
    CheckBridgeInSuffixBytes(trail);
  }

  // 2b. C++ BuildBlockOps -> ComputeExecutionRoot & ComputeBridgeOpDigest vs Rust.
  std::vector<specie::chainstate::TransitionOp> ops;
  if (!specie::chainstate::BuildBlockOps(matured_coms, parsed_bb, height, ops))
    Diverge("cpp_build_block_ops", "height=" + std::to_string(height));
  Word48 c_exec = specie::chainstate::ComputeExecutionRoot(ops, height);
  Word48 c_bd = specie::chainstate::ComputeBridgeOpDigest(ops);

  auto prod_bytes = BuildProducerBodyBytes(bb);
  uint8_t r_exec[48]{}, r_bd[48]{};
  uint64_t r_vbytes = 0;
  int32_t r_ok = fb_rust_producer_body_exec_and_bridge(prod_bytes.data(),
                                                       prod_bytes.size(),
                                                       matured_raw.data(),
                                                       n_mat,
                                                       height,
                                                       r_exec,
                                                       r_bd,
                                                       &r_vbytes);
  if (r_ok != 1)
    Diverge("rust_producer_body_parse", "height=" + std::to_string(height));
  if (std::memcmp(c_exec.data(), r_exec, 48) != 0)
    Diverge("execution_root_mismatch", "height=" + std::to_string(height));
  if (std::memcmp(c_bd.data(), r_bd, 48) != 0)
    Diverge("bridge_op_digest_mismatch", "height=" + std::to_string(height));

  uint64_t sum_tx_vsz = 0;
  for (const auto& t : bb.txs)
    sum_tx_vsz += specie_core::vsize(t.version, t.inputs.size(), t.outputs.size());
  uint64_t c_vbytes = specie_core::payload_vbytes(bb.coinbase.size(), sum_tx_vsz, bb.releases.size());
  if (c_vbytes != r_vbytes)
    Diverge("payload_vbytes_mismatch", "cpp=" + std::to_string(c_vbytes) + " rs=" + std::to_string(r_vbytes));
}

// =========================================================================
// 3. Full validate_block rule matrix vs Rust state_machine rules
// =========================================================================

void CheckValidateBlockMatrix(Rng& rng) {
  ++g_checks;
  const uint64_t height = 100 + (rng.u64() % 5000);
  const uint64_t base_fee = specie_core::F_FEE + (rng.u64() % 500);
  specie_core::Params params{specie_core::F_FEE, specie_core::FLOOR};
  specie_core::FeeCtx fx{base_fee, height};

  specie_core::StateTree st(32);
  specie_core::RegistryTree reg;
  W12 reg_cid = rng.w12();
  W12 reg_params_hash = rng.w12();
  reg.register_chain(reg_cid, reg_params_hash);

  // Seed 4 spendable coins in StateTree.
  std::vector<specie_core::Output> coins(4);
  for (size_t i = 0; i < 4; ++i) {
    coins[i].amount = 50000000;
    coins[i].owner = rng.w12();
    coins[i].salt = rng.w12();
    coins[i].index = static_cast<uint32_t>(i + 1);
    st.insert(coins[i].commit());
  }

  auto make_valid_tx = [&](uint8_t ver, size_t coin_i, W12 cid_for_lock) -> specie_core::Tx {
    specie_core::Tx tx{};
    tx.version = ver;
    tx.expiry_height = height + 10;
    tx.inputs.push_back(coins[coin_i]);
    uint64_t sin = coins[coin_i].amount;
    uint64_t vsz = specie_core::vsize(ver, 1, 1);
    uint64_t rf = specie_core::realized_fee(base_fee, vsz);
    uint64_t sf = specie_core::sec_fee(height, sin);
    uint64_t extra = (ver == 2) ? specie_core::MIN_LOCK_AMOUNT : ((ver == 3) ? specie_core::REGISTRATION_FEE : 0);
    tx.fee_max = rf + sf + 100;
    specie_core::Output o{};
    o.amount = sin - rf - sf - extra;
    o.owner = rng.w12();
    o.salt = rng.w12();
    o.index = 100 + static_cast<uint32_t>(coin_i);
    tx.outputs.push_back(o);
    if (ver == 2) {
      tx.chain_id = cid_for_lock;
      tx.a_lock = extra;
      tx.mint_selector = 1;
    } else if (ver == 3) {
      tx.chain_id = cid_for_lock;
    }
    return tx;
  };

  auto make_cb = [&](uint64_t total) {
    specie_core::Output cb{};
    cb.amount = total;
    cb.owner = rng.w12();
    specie_core::coinbase_salt_12(height, 0, cb.salt.data());
    return std::vector<specie_core::Output>{cb};
  };

  // Valid block: v1 + v3 (registering new_cid) + v2 (locking onto new_cid in same block!).
  W12 new_cid = rng.w12();
  std::vector<specie_core::Tx> good_txs = {
      make_valid_tx(1, 0, W12{}),
      make_valid_tx(3, 1, new_cid),
      make_valid_tx(2, 2, new_cid),
  };
  uint64_t total_sec = 0;
  for (const auto& t : good_txs)
    total_sec += specie_core::sec_fee_of(t, height);
  uint64_t req_cb = specie_core::emission(height) + total_sec;
  auto good_cb = make_cb(req_cb);

  specie_core::Reject sub = specie_core::Reject::None;
  auto br = specie_core::validate_block(good_cb, good_txs, st, params, fx, &sub, &reg);
  if (br != specie_core::BlockReject::None)
    Diverge("validate_block_valid",
            "br=" + std::to_string(static_cast<int>(br)) + " sub=" + std::to_string(static_cast<int>(sub)));

  // Cross-check Rust state_machine rules on the exact same parameters.
  uint64_t cb_amts[1] = {good_cb[0].amount};
  uint32_t good_vers[3] = {1, 3, 2};
  uint32_t flags = 0;
  uint64_t r_rf = 0, r_sf = 0, r_em = 0;
  fb_rust_state_machine_checks(height,
                               base_fee,
                               cb_amts,
                               1,
                               req_cb,
                               good_vers,
                               3,
                               height + 10,
                               good_txs[2].outputs[0].amount,
                               2,
                               1,
                               1,
                               coins[2].amount,
                               &flags,
                               &r_rf,
                               &r_sf,
                               &r_em);
  if (flags != 0b1101u)
    Diverge("rust_state_machine_good_flags", "flags=" + std::to_string(flags));
  if (r_em != specie_core::emission(height) || r_sf != specie_core::sec_fee(height, coins[2].amount) ||
      r_rf != specie_core::realized_fee(base_fee, specie_core::vsize(2, 1, 1)))
    Diverge("rust_state_machine_econ_match", "height=" + std::to_string(height));

  // Negative case 1: BridgeTxNotLast (v1 after v2) -> both C++ and Rust must reject.
  {
    std::vector<specie_core::Tx> bad_txs = {good_txs[1], good_txs[0]};
    uint32_t bad_vers[2] = {3, 1};
    auto c_br = specie_core::validate_block(make_cb(specie_core::emission(height) +
                                                    specie_core::sec_fee_of(bad_txs[0], height) +
                                                    specie_core::sec_fee_of(bad_txs[1], height)),
                                            bad_txs,
                                            st,
                                            params,
                                            fx,
                                            &sub,
                                            &reg);
    fb_rust_state_machine_checks(height,
                                 base_fee,
                                 cb_amts,
                                 1,
                                 req_cb + 1,
                                 bad_vers,
                                 2,
                                 height - 1,
                                 specie_core::FLOOR - 1,
                                 2,
                                 1,
                                 1,
                                 coins[2].amount,
                                 &flags,
                                 &r_rf,
                                 &r_sf,
                                 &r_em);
    if (c_br != specie_core::BlockReject::BridgeTxNotLast || (flags & (1u << 1)) == 0)
      Diverge("bridge_tx_not_last_agree", "c_br=" + std::to_string(static_cast<int>(c_br)));
    // Also verify Rust rejected bad coinbase sum, expired height, and v2 change below floor.
    if ((flags & (1u << 0)) != 0 || (flags & (1u << 2)) != 0 || (flags & (1u << 3)) != 0)
      Diverge("rust_state_machine_bad_flags", "flags=" + std::to_string(flags));
  }

  // Negative case 2: bad coinbase emission/salt, expired tx, low v2 change, unregistered chain.
  {
    if (specie_core::validate_block(make_cb(req_cb + 1), good_txs, st, params, fx, &sub, &reg) !=
        specie_core::BlockReject::CoinbaseWrongEmission)
      Diverge("cpp_bad_cb_emission", "expected CoinbaseWrongEmission");
    auto bad_salt_cb = good_cb;
    bad_salt_cb[0].salt[0] ^= 1;
    if (specie_core::validate_block(bad_salt_cb, good_txs, st, params, fx, &sub, &reg) !=
        specie_core::BlockReject::CoinbaseBadSalt)
      Diverge("cpp_bad_cb_salt", "expected CoinbaseBadSalt");
    auto exp_txs = good_txs;
    exp_txs[2].expiry_height = height - 1;
    if (specie_core::validate_block(good_cb, exp_txs, st, params, fx, &sub, &reg) !=
            specie_core::BlockReject::TxInvalid ||
        sub != specie_core::Reject::ExpiredTx)
      Diverge("cpp_expired_tx", "expected ExpiredTx");
    auto unreg_txs = good_txs;
    unreg_txs[2].chain_id = rng.w12();
    if (specie_core::validate_block(good_cb, unreg_txs, st, params, fx, &sub, &reg) !=
            specie_core::BlockReject::TxInvalid ||
        sub != specie_core::Reject::BridgeLockUnregisteredChain)
      Diverge("cpp_unreg_chain", "expected BridgeLockUnregisteredChain");
    auto low_chg = make_valid_tx(2, 3, reg_cid);
    low_chg.outputs[0].amount = specie_core::FLOOR - 1;
    if (specie_core::validate_block(make_cb(specie_core::emission(height) + specie_core::sec_fee_of(low_chg, height)),
                                    {low_chg},
                                    st,
                                    params,
                                    fx,
                                    &sub,
                                    &reg) != specie_core::BlockReject::TxInvalid ||
        sub != specie_core::Reject::BelowFloor)
      Diverge("cpp_v2_low_change", "expected BelowFloor");
  }
}

// =========================================================================
// 4. In-circuit AIR base_fee_next_model::{witness, check} vs C++ base_fee_next
// =========================================================================

void CheckAirBaseFee(uint64_t b, uint64_t payload_len, uint64_t load) {
  ++g_checks;
  uint64_t c_next = specie_core::base_fee_next(b, payload_len, load);
  uint64_t r_next = 0;
  int32_t rc = fb_rust_air_base_fee_next(b, payload_len, load, &r_next);
  if (rc != 0 || c_next != r_next)
    Diverge("air_base_fee_next",
            "b=" + std::to_string(b) + " pl=" + std::to_string(payload_len) + " ld=" + std::to_string(load) +
                " rc=" + std::to_string(rc) + " cpp=" + std::to_string(c_next) + " air=" + std::to_string(r_next));
}

}

#ifdef SPECIE_LIBFUZZER

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size) {
  if (size < 2)
    return 0;
  uint8_t mode = data[0] % 4;
  const uint8_t* body = data + 1;
  size_t blen = size - 1;
  if (mode == 0) {
    CheckBridgeInSuffixBytes(std::vector<uint8_t>(body, body + blen));
  } else if (mode == 1 && blen >= 24) {
    uint64_t v[3];
    std::memcpy(v, body, 24);
    uint64_t b = specie_core::F_FEE + (v[0] % (specie_core::BASE_FEE_MAX - specie_core::F_FEE + 1));
    uint64_t pl = v[1] % (specie_core::MAX_PAYLOAD + 1);
    uint64_t ld = v[2] % (specie_core::TOP_SIG_CLASS + 1);
    CheckAirBaseFee(b, pl, ld);
  } else if (mode == 2 && blen >= 16) {
    uint64_t seed[2];
    std::memcpy(seed, body, 16);
    Rng rng(seed[0]);
    uint64_t h = (seed[1] & 1) ? (seed[1] % 10) : (10 + (seed[1] % 500000));
    CheckFullBlockTransition(rng, h);
  } else if (mode == 3 && blen >= 8) {
    uint64_t seed = 0;
    std::memcpy(&seed, body, 8);
    Rng rng(seed);
    RunPlacedBlockMutations(rng);
    CheckValidateBlockMatrix(rng);
  }
  return 0;
}

#else

int main() {
  uint64_t scale = 1;
  if (const char* env = std::getenv("SPECIE_DIFF_SCALE")) {
    uint64_t v = std::strtoull(env, nullptr, 10);
    if (v > 0)
      scale = v;
  }
  uint64_t seed = 0x46554C4C424C4B31ull;
  if (const char* env = std::getenv("SPECIE_DIFF_SEED"))
    seed = std::strtoull(env, nullptr, 0);
  Rng rng(seed);

  // 1. Placed-block lifecycle & all reject codes (auto-assign + explicit + rollback).
  for (uint64_t i = 0; i < 100 * scale; ++i)
    RunPlacedBlockMutations(rng);

  // 2. Full BlockBody + bridge-in wire + BuildBlockOps -> execRoot & bridgeOpDigest.
  for (uint64_t h : {uint64_t{0}, uint64_t{1}, uint64_t{6}, uint64_t{7}, uint64_t{100}, uint64_t{210000}})
    CheckFullBlockTransition(rng, h);
  for (uint64_t i = 0; i < 400 * scale; ++i) {
    uint64_t h = (i % 4 == 0) ? (i % 7) : (7 + (rng.u64() % 500000));
    CheckFullBlockTransition(rng, h);
  }

  // 3. Full validate_block rule matrix vs Rust state_machine rules.
  for (uint64_t i = 0; i < 200 * scale; ++i)
    CheckValidateBlockMatrix(rng);

  // 4. In-circuit AIR base_fee_next_model vs C++ base_fee_next (edges + random).
  const uint64_t b_edges[] =
      {specie_core::F_FEE, 3, 100, 65535, 65536, 1000000, specie_core::BASE_FEE_MAX - 1, specie_core::BASE_FEE_MAX};
  const uint64_t pl_edges[] = {0,
                               1,
                               specie_core::TARGET_PAYLOAD - 1,
                               specie_core::TARGET_PAYLOAD,
                               specie_core::TARGET_PAYLOAD + 1,
                               specie_core::MAX_PAYLOAD};
  const uint64_t ld_edges[] = {0,
                               1,
                               specie_core::TARGET_LOAD - 1,
                               specie_core::TARGET_LOAD,
                               specie_core::TARGET_LOAD + 1,
                               specie_core::TOP_SIG_CLASS};
  for (uint64_t b : b_edges)
    for (uint64_t pl : pl_edges)
      for (uint64_t ld : ld_edges)
        CheckAirBaseFee(b, pl, ld);
  for (uint64_t i = 0; i < 50000 * scale; ++i) {
    uint64_t b = specie_core::F_FEE + (rng.u64() % (specie_core::BASE_FEE_MAX - specie_core::F_FEE + 1));
    uint64_t pl = rng.u64() % (specie_core::MAX_PAYLOAD + 1);
    uint64_t ld = rng.u64() % (specie_core::TOP_SIG_CLASS + 1);
    CheckAirBaseFee(b, pl, ld);
  }

  std::printf("OK: full_block_diff_test passed %llu cross-language C++ <-> Rust/AIR checks (0 divergences)\n",
              static_cast<unsigned long long>(g_checks));
  return 0;
}

#endif
