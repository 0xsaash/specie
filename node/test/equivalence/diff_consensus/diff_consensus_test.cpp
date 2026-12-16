// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// In-process C++ <-> Rust consensus differential harness and optional libFuzzer target.
//
// Links unmodified C++ consensus/node code alongside unmodified Rust `specie-prover` and
// `specie-relayer` in one process and aborts on any 1-bit divergence across:
//   1. Pure consensus math: emission, base_fee_next, sec_fee, release_fee, release_net,
//      vsize, block_load, block_capacity_class, signing_domain, ring slot_of,
//      target_from_nbits, nbits_from_target, and ASERT difficulty.
//   2. Wire codecs & digests: 292-byte header serialize/pow_words/pow_hash, v1/v2/v3 tx
//      deserialize + canonical re-encode + txid, and RELBATCH unplaced encode/decode/batch_id.
//   3. Stateful consensus transitions: HistFrontier MMR, NullifierTree, RegistryTree +
//      apply_releases (including atomic rollback), and LedgerState slot allocator.
//
// Build/run via run.sh (standalone deterministic battery or --fuzz with libFuzzer).

#include "chainstate/arith_uint512.hpp"
#include "chainstate/blake3_pow.hpp"
#include "chainstate/block.hpp"
#include "chainstate/pow.hpp"
#include "consensus/bridge_release.hpp"
#include "consensus/history_w24.hpp"
#include "consensus/indexed_ledger.hpp"
#include "consensus/ledger.hpp"
#include "consensus/nullifier_tree.hpp"
#include "consensus/registry_tree.hpp"
#include "consensus/ring.hpp"
#include "consensus/signing_domain.hpp"
#include "tx/release_batch.hpp"
#include "tx/transaction.hpp"
#include "util/logging.hpp"

#include <arith_uint256.h>
#include <uint256.h>

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <thread>
#include <vector>

// Minimal no-op sinks so pow.cpp links without pulling in the full Bitcoin Core log daemon.
namespace specie::util {
void ChainLogEmit(ChainLogLevel, std::string) noexcept {}
bool LogEnabled(ChainLogLevel) noexcept {
  return false;
}
}

extern "C" {
uint64_t diff_rust_emission(uint64_t height);
uint64_t diff_rust_base_fee_next(uint64_t b, uint64_t payload_len, uint64_t load);
uint64_t diff_rust_sec_fee_bps(uint64_t height);
uint64_t diff_rust_sec_fee(uint64_t height, uint64_t sum_in);
uint64_t diff_rust_release_fee_bps(uint64_t height);
uint64_t diff_rust_release_fee(uint64_t height, uint64_t gross);
int32_t diff_rust_check_release_amount(uint64_t height, uint64_t gross, uint64_t* net, uint64_t* fee);
uint64_t diff_rust_vsize(uint8_t version, size_t n_in, size_t n_out);
uint64_t diff_rust_block_load(uint64_t n_cb,
                              uint64_t n_in,
                              uint64_t n_out,
                              uint64_t n_lock,
                              uint64_t n_reg,
                              uint64_t n_rel);
uint64_t diff_rust_block_capacity_class(uint64_t load);
int32_t diff_rust_target_from_nbits(uint32_t nbits, uint8_t* out32);
uint32_t diff_rust_nbits_from_target(const uint8_t* t32);
void diff_rust_asert_target(uint64_t anchor_h,
                            int64_t anchor_t,
                            const uint8_t* anchor_t32,
                            uint64_t height,
                            int64_t parent_t,
                            const uint8_t* max_t32,
                            uint8_t* out32);
int32_t diff_rust_signing_domain(uint32_t net_id, uint64_t height, uint32_t* out4);
size_t diff_rust_ring_slot_of(size_t depth, uint64_t height);

int32_t diff_rust_header_check(const uint8_t* hdr292,
                               uint8_t* out_reenc292,
                               uint32_t* out_pow_limbs108,
                               uint8_t* out_pow_hash32);
int32_t diff_rust_tx_decode_and_digest(const uint8_t* raw,
                                       size_t len,
                                       uint32_t net_id,
                                       uint64_t height,
                                       uint8_t* out_dig48,
                                       int32_t* out_reenc_eq);
int32_t diff_rust_relbatch_encode(const uint8_t* items_raw,
                                  size_t n_items,
                                  const uint8_t* proof,
                                  size_t proof_len,
                                  const uint8_t* vk,
                                  size_t vk_len,
                                  const uint8_t* pws240,
                                  uint8_t* out_buf,
                                  size_t out_cap,
                                  size_t* out_len,
                                  uint8_t* out_id32);

int32_t diff_rust_history_mmr(const uint8_t* ids32, size_t n_ids, uint8_t* out_root48);
int32_t diff_rust_nullifier_replay(const uint8_t* ops96, size_t n_ops, uint8_t* out_ok, uint8_t* out_root48);
uint8_t diff_rust_zero_chain(uint64_t amount,
                             uint64_t height,
                             const uint8_t* nf48,
                             uint8_t* reg_root48,
                             uint8_t* nul_root48);
int32_t diff_rust_bridge_release_replay(const uint8_t* reg56,
                                        size_t n_reg,
                                        const uint8_t* pre_nf96,
                                        size_t n_pre_nf,
                                        const uint8_t* rel104,
                                        size_t n_rel,
                                        uint64_t height,
                                        uint8_t* out_reg_root48,
                                        uint8_t* out_nul_root48);
struct ChainBlockStep {
  uint64_t height;
  uint64_t payload_len;
  uint64_t load;
  uint32_t n_cb;
  uint32_t n_spend;
  uint32_t n_create;
  uint32_t do_register;
  uint64_t lock_amount;
  uint32_t n_rel;
  uint32_t _pad;
  uint8_t cb_words[2][48];
  uint8_t spend_words[3][48];
  uint8_t create_words[3][48];
  uint8_t reg_cid[48];
  uint8_t lock_cid[48];
  uint8_t rel_cids[3][48];
  uint64_t rel_amts[3];
  uint8_t rel_nfs[3][48];
  uint8_t hdr_id[32];
};

struct ChainBlockSnap {
  uint8_t state_root[48];
  uint8_t ring_root[48];
  uint8_t reg_root[48];
  uint8_t nul_root[48];
  uint8_t hist_root[48];
  uint64_t next_base_fee;
  int32_t release_rc;
  int32_t _pad;
};

int32_t diff_rust_state_tree_replay(size_t depth,
                                    const uint8_t* kinds,
                                    const uint8_t* words48,
                                    size_t n_ops,
                                    uint64_t* out_indices,
                                    uint8_t* out_root48);
int32_t diff_rust_chain_replay(size_t ring_depth,
                               size_t state_depth,
                               uint64_t init_base_fee,
                               const ChainBlockStep* steps,
                               size_t n_blocks,
                               ChainBlockSnap* out_snaps);
}

namespace {

using Word48 = std::array<uint8_t, 48>;
using specie_core::W12;

constexpr uint32_t kPrime = specie_core::KB::P;
uint64_t g_checks = 0;

[[noreturn]] void Diverge(const char* what, const std::string& detail = {}) {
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
  W12 canon_w12() {
    W12 w{};
    for (int i = 0; i < 12; ++i)
      w[i] = u32() % kPrime;
    return w;
  }
};

Word48 W12ToBytes(const W12& w) {
  Word48 b{};
  for (int i = 0; i < 12; ++i) {
    uint32_t v = w[i];
    b[4 * i + 0] = static_cast<uint8_t>(v & 0xffu);
    b[4 * i + 1] = static_cast<uint8_t>((v >> 8) & 0xffu);
    b[4 * i + 2] = static_cast<uint8_t>((v >> 16) & 0xffu);
    b[4 * i + 3] = static_cast<uint8_t>((v >> 24) & 0xffu);
  }
  return b;
}

std::array<uint8_t, 32> ArithToBe32(const arith_uint256& x) {
  uint256 u = ArithToUint256(x);
  std::array<uint8_t, 32> be{};
  for (int i = 0; i < 32; ++i)
    be[i] = u.begin()[31 - i];
  return be;
}

arith_uint256 Be32ToArith(const std::array<uint8_t, 32>& be) {
  uint256 u;
  for (int i = 0; i < 32; ++i)
    u.begin()[i] = be[31 - i];
  return UintToArith256(u);
}

void PutU64LE(uint8_t* p, uint64_t v) {
  for (int i = 0; i < 8; ++i)
    p[i] = static_cast<uint8_t>((v >> (8 * i)) & 0xffu);
}

// =========================================================================
// 1. Pure consensus math
// =========================================================================

void CheckMathSample(uint64_t h, uint64_t b, uint64_t payload, uint64_t load, uint64_t amt) {
  ++g_checks;
  if (specie_core::emission(h) != diff_rust_emission(h))
    Diverge("emission", "h=" + std::to_string(h));
  if (specie_core::base_fee_next(b, payload, load) != diff_rust_base_fee_next(b, payload, load))
    Diverge("base_fee_next", "b=" + std::to_string(b));
  if (specie_core::sec_fee_bps(h) != diff_rust_sec_fee_bps(h))
    Diverge("sec_fee_bps", "h=" + std::to_string(h));
  if (specie_core::sec_fee(h, amt) != diff_rust_sec_fee(h, amt))
    Diverge("sec_fee", "h=" + std::to_string(h) + " amt=" + std::to_string(amt));
  if (specie_core::release_fee_bps(h) != diff_rust_release_fee_bps(h))
    Diverge("release_fee_bps", "h=" + std::to_string(h));
  if (specie_core::release_fee(h, amt) != diff_rust_release_fee(h, amt))
    Diverge("release_fee", "h=" + std::to_string(h) + " amt=" + std::to_string(amt));

  uint64_t cn = 0, cf = 0, rn = 0, rf = 0;
  bool cok = specie_core::release_net(h, amt, &cn, &cf);
  int32_t rrc = diff_rust_check_release_amount(h, amt, &rn, &rf);
  if (cok != (rrc == 0) || (cok && (cn != rn || cf != rf)))
    Diverge("release_net", "h=" + std::to_string(h) + " amt=" + std::to_string(amt));

  for (uint8_t ver : {uint8_t{1}, uint8_t{2}, uint8_t{3}}) {
    size_t nin = static_cast<size_t>(payload % 33);
    size_t nout = static_cast<size_t>(load % 33);
    if (specie_core::vsize(ver, nin, nout) != diff_rust_vsize(ver, nin, nout))
      Diverge("vsize", "ver=" + std::to_string(ver));
  }

  uint64_t bl_cpp = specie_core::block_load(h % 3, payload % 64, load % 64, h % 5, b % 5, amt % 33);
  uint64_t bl_rs = diff_rust_block_load(h % 3, payload % 64, load % 64, h % 5, b % 5, amt % 33);
  if (bl_cpp != bl_rs)
    Diverge("block_load", "cpp=" + std::to_string(bl_cpp) + " rs=" + std::to_string(bl_rs));

  if (specie_core::block_capacity_class(load % 600) != diff_rust_block_capacity_class(load % 600))
    Diverge("block_capacity_class", "load=" + std::to_string(load % 600));

  for (uint32_t net : {1u, 2u, 3u}) {
    uint32_t cd[4]{}, rd[4]{};
    specie_core::domain_limbs(net, h, cd);
    int32_t rok = diff_rust_signing_domain(net, h, rd);
    if (rok != 1 || std::memcmp(cd, rd, sizeof(cd)) != 0)
      Diverge("signing_domain", "net=" + std::to_string(net) + " h=" + std::to_string(h));
  }

  size_t depth = 1 + static_cast<size_t>(h % 12);
  if (specie_core::CoinbaseRing(depth).slot_of(b) != diff_rust_ring_slot_of(depth, b))
    Diverge("ring_slot_of", "depth=" + std::to_string(depth));
}

void CheckNBitsSample(uint32_t nbits) {
  ++g_checks;
  uint8_t r_be[32]{};
  int32_t r_ok = diff_rust_target_from_nbits(nbits, r_be);
  const uint8_t zero32[32]{};
  bool r_nonzero = (r_ok == 1) && (std::memcmp(r_be, zero32, 32) != 0);
  arith_uint256 c_t = specie::consensus::GetTargetFromBits(nbits);
  bool c_nonzero = (c_t != 0);
  // Rust header::target_from_nbits intentionally rejects every exp > 32 (all exceed any powLimit)
  // and returns Some([0; 32]) for zero targets where C++ GetTargetFromBits returns 0.
  uint32_t exp = nbits >> 24;
  if (exp <= 32) {
    if (c_nonzero != r_nonzero)
      Diverge("target_from_nbits_valid", "nbits=" + std::to_string(nbits));
    if (c_nonzero) {
      auto c_be = ArithToBe32(c_t);
      if (std::memcmp(c_be.data(), r_be, 32) != 0)
        Diverge("target_from_nbits_bytes", "nbits=" + std::to_string(nbits));
      uint32_t c_back = c_t.GetCompact();
      uint32_t r_back = diff_rust_nbits_from_target(c_be.data());
      if (c_back != r_back)
        Diverge("nbits_from_target", "nbits=" + std::to_string(nbits));
    }
  } else if (r_ok != 0) {
    Diverge("target_from_nbits_exp_gt_32", "nbits=" + std::to_string(nbits));
  }
}

void CheckAsertSample(uint64_t anchor_h,
                      int64_t anchor_t,
                      const arith_uint256& anchor_target,
                      uint64_t height,
                      int64_t parent_t,
                      const arith_uint256& pow_limit) {
  if (height <= anchor_h || anchor_target == 0 || anchor_target > pow_limit)
    return;
  constexpr int64_t kSpacing = 600;
  constexpr int64_t kHalfLife = 2 * 24 * 3600;
  int64_t nHeightDiff = static_cast<int64_t>(height - 1 - anchor_h);
  int64_t nTimeDiff = parent_t - anchor_t + kSpacing;
  // Respect the shared ASERT precondition on elapsed time delta.
  if (std::llabs(nTimeDiff - kSpacing * nHeightDiff) >= (1ll << 46))
    return;
  ++g_checks;
  arith_uint256 c_out =
      specie::consensus::CalculateASERT(anchor_target, kSpacing, nTimeDiff, nHeightDiff, pow_limit, kHalfLife);
  auto c_be = ArithToBe32(c_out);
  auto a_be = ArithToBe32(anchor_target);
  auto m_be = ArithToBe32(pow_limit);
  uint8_t r_be[32]{};
  diff_rust_asert_target(anchor_h, anchor_t, a_be.data(), height, parent_t, m_be.data(), r_be);
  if (std::memcmp(c_be.data(), r_be, 32) != 0)
    Diverge("asert_target", "h=" + std::to_string(height));
  if (c_out.GetCompact() != diff_rust_nbits_from_target(r_be))
    Diverge("asert_nbits", "h=" + std::to_string(height));
}

// =========================================================================
// 2. Wire codecs & digests (Header, Tx, RELBATCH)
// =========================================================================

void CheckHeaderBytes(const uint8_t hdr[292]) {
  ++g_checks;
  CBlockHeader ch;
  if (!ch.Deserialize(hdr, CBlockHeader::HEADER_SIZE))
    Diverge("header_deserialize", "C++ failed on 292B");
  auto c_reenc = ch.Serialize();
  uint8_t r_reenc[292]{};
  uint32_t r_limbs[108]{};
  uint8_t r_hash[32]{};
  int32_t r_ok = diff_rust_header_check(hdr, r_reenc, r_limbs, r_hash);
  if (std::memcmp(c_reenc.data(), r_reenc, 292) != 0)
    Diverge("header_reencode", "bytes differ");

  auto c_words = specie::crypto::PowWords(ch);
  auto c_hash = specie::crypto::PowHash(ch);
  if (c_words.has_value() != (r_ok == 1) || c_hash.has_value() != (r_ok == 1))
    Diverge("header_canonicality", "C++ vs Rust disagree");
  if (r_ok == 1) {
    if (std::memcmp(c_words->data(), r_limbs, 108 * sizeof(uint32_t)) != 0)
      Diverge("header_pow_words", "limb stream differs");
    if (std::memcmp(c_hash->begin(), r_hash, 32) != 0)
      Diverge("header_pow_hash", "block id / pow hash differs");
  }
}

void CheckTxBytes(const std::vector<uint8_t>& raw, uint32_t net_id, uint64_t height) {
  ++g_checks;
  specie::tx::SpecieTransaction ctx;
  bool c_ok = specie::tx::Deserialize(raw, ctx);
  // C++ ReadTxFrom permits n_out == 0 on v2/v3 at parse time (rejected later in ledger.hpp),
  // whereas Rust parse_tx enforces n_out == 1 at parse time. Normalize that known boundary here.
  if (c_ok && (ctx.version == 2 || ctx.version == 3) && ctx.outputs.size() != 1)
    c_ok = false;

  uint8_t r_dig[48]{};
  int32_t r_reenc_eq = 0;
  int32_t r_ok = diff_rust_tx_decode_and_digest(raw.data(), raw.size(), net_id, height, r_dig, &r_reenc_eq);
  if (c_ok != (r_ok == 1))
    Diverge("tx_deserialize_accept", "c_ok=" + std::to_string(c_ok) + " r_ok=" + std::to_string(r_ok));
  if (c_ok) {
    auto c_reenc = specie::tx::Serialize(ctx);
    if (c_reenc != raw || r_reenc_eq != 1)
      Diverge("tx_reencode", "non-canonical round-trip");
    specie::tx::Word c_dig{};
    bool cd_ok = specie::tx::Txid(ctx, net_id, height, c_dig);
    if (!cd_ok || std::memcmp(c_dig.data(), r_dig, 48) != 0)
      Diverge("tx_digest", "txid differs");
  }
}

void CheckRelbatchSample(Rng& rng, size_t n_items, size_t proof_len, size_t vk_len) {
  ++g_checks;
  specie::tx::ReleaseBatch batch;
  batch.witness.b_cnt = static_cast<uint32_t>(n_items);
  std::vector<uint8_t> items_raw(n_items * 152);
  for (size_t i = 0; i < n_items; ++i) {
    W12 cid = rng.canon_w12();
    W12 dst = rng.canon_w12();
    W12 nf = rng.canon_w12();
    uint64_t gross = 21084 + (rng.u64() % 1000000);
    Word48 bc = W12ToBytes(cid), bd = W12ToBytes(dst), bn = W12ToBytes(nf);
    batch.records.push_back({bc, gross, bd, bn});
    uint8_t* p = items_raw.data() + i * 152;
    std::memcpy(p, bc.data(), 48);
    PutU64LE(p + 48, gross);
    std::memcpy(p + 56, bd.data(), 48);
    std::memcpy(p + 104, bn.data(), 48);
  }
  batch.witness.proof.resize(proof_len);
  for (auto& b : batch.witness.proof)
    b = static_cast<uint8_t>(rng.u32());
  batch.witness.vk.resize(vk_len);
  for (auto& b : batch.witness.vk)
    b = static_cast<uint8_t>(rng.u32());
  uint8_t pws_raw[240]{};
  for (size_t i = 0; i < 5; ++i) {
    auto bp = W12ToBytes(rng.canon_w12());
    batch.witness.params[i] = bp;
    std::memcpy(pws_raw + i * 48, bp.data(), 48);
  }

  auto c_enc = specie::tx::SerializeUnplaced(batch);
  auto c_id = specie::tx::ComputeBatchId(c_enc);

  std::vector<uint8_t> r_enc(c_enc.size() + 64);
  size_t r_len = 0;
  uint8_t r_id[32]{};
  int32_t rok = diff_rust_relbatch_encode(items_raw.data(),
                                          n_items,
                                          batch.witness.proof.data(),
                                          proof_len,
                                          batch.witness.vk.data(),
                                          vk_len,
                                          pws_raw,
                                          r_enc.data(),
                                          r_enc.size(),
                                          &r_len,
                                          r_id);
  if (rok != 1 || r_len != c_enc.size() || std::memcmp(c_enc.data(), r_enc.data(), r_len) != 0)
    Diverge("relbatch_encode", "wire bytes differ");
  if (std::memcmp(c_id.data(), r_id, 32) != 0)
    Diverge("relbatch_id", "batch_id differs");

  specie::tx::ReleaseBatch dec;
  if (!specie::tx::DeserializeUnplaced(std::span<const uint8_t>(r_enc.data(), r_len), dec))
    Diverge("relbatch_cpp_decode", "C++ rejected Rust-encoded batch");
  if (specie::tx::ComputeBatchId(dec) != c_id)
    Diverge("relbatch_roundtrip", "round-trip batch_id differs");
}

// =========================================================================
// 3. Stateful transitions (MMR, Nullifier, Bridge Release, LedgerState)
// =========================================================================

void CheckHistoryMmr(const std::vector<std::array<uint8_t, 32>>& ids) {
  ++g_checks;
  specie_core::HistFrontier cf;
  std::vector<uint8_t> flat(ids.size() * 32);
  for (size_t i = 0; i < ids.size(); ++i) {
    std::memcpy(flat.data() + i * 32, ids[i].data(), 32);
    uint32_t lf[12]{};
    specie_core::hist_leaf(ids[i].data(), lf);
    if (!cf.append(lf))
      Diverge("mmr_cpp_append", "unexpected append failure");
  }
  Word48 c_root = W12ToBytes(cf.root());
  uint8_t r_root[48]{};
  if (diff_rust_history_mmr(flat.data(), ids.size(), r_root) != 1)
    Diverge("mmr_rust_append", "Rust append failed");
  if (std::memcmp(c_root.data(), r_root, 48) != 0)
    Diverge("mmr_root", "n=" + std::to_string(ids.size()));
}

void CheckNullifierReplay(Rng& rng, size_t n_ops) {
  ++g_checks;
  std::vector<W12> pool_c = {rng.canon_w12(), rng.canon_w12(), rng.canon_w12()};
  std::vector<W12> pool_n;
  for (int i = 0; i < 6; ++i)
    pool_n.push_back(rng.canon_w12());

  specie_core::NullifierTree cn;
  std::vector<uint8_t> ops(n_ops * 96);
  std::vector<uint8_t> c_ok(n_ops), r_ok(n_ops);
  for (size_t i = 0; i < n_ops; ++i) {
    W12 cid = pool_c[rng.u32() % pool_c.size()];
    W12 nf = pool_n[rng.u32() % pool_n.size()];
    auto bc = W12ToBytes(cid), bn = W12ToBytes(nf);
    std::memcpy(ops.data() + i * 96, bc.data(), 48);
    std::memcpy(ops.data() + i * 96 + 48, bn.data(), 48);
    c_ok[i] = (cn.insert(cid, nf) != UINT64_MAX) ? 1 : 0;
  }
  Word48 c_root = W12ToBytes(cn.root());
  uint8_t r_root[48]{};
  if (diff_rust_nullifier_replay(ops.data(), n_ops, r_ok.data(), r_root) != 1)
    Diverge("nullifier_rust", "bad input");
  if (c_ok != r_ok || std::memcmp(c_root.data(), r_root, 48) != 0)
    Diverge("nullifier_replay", "n_ops=" + std::to_string(n_ops));
}

void CheckZeroChainId(Rng& rng) {
  ++g_checks;
  specie_core::RegistryTree reg;
  specie_core::NullifierTree nul;
  const auto reg_before = W12ToBytes(reg.root());
  const auto nul_before = W12ToBytes(nul.root());
  const uint64_t amount = 40002 + (rng.u32() % 1000);
  const uint64_t height = 100 + (rng.u32() % 1000);
  const auto nf = rng.canon_w12();
  const auto nf_bytes = W12ToBytes(nf);
  const auto& zero = specie_core::W12ZERO;
  if (reg.register_chain(zero, zero) != UINT64_MAX ||
      reg.credit(zero, amount) != specie_core::RegistryTree::Err::NotRegistered ||
      specie_core::apply_releases(reg, nul, {{zero, amount, nf}}, height) != specie_core::ReleaseError::NotRegistered)
    Diverge("zero_chain_cpp", "expected register, lock and release rejection");

  Word48 rust_reg{}, rust_nul{};
  if (diff_rust_zero_chain(amount, height, nf_bytes.data(), rust_reg.data(), rust_nul.data()) != 7)
    Diverge("zero_chain_rust", "expected register, lock and release rejection");
  if (W12ToBytes(reg.root()) != reg_before || rust_reg != reg_before || W12ToBytes(nul.root()) != nul_before ||
      rust_nul != nul_before)
    Diverge("zero_chain_roots", "rejection changed registry or nullifier root");
}

void CheckBridgeReleaseReplay(Rng& rng) {
  ++g_checks;
  size_t n_reg = 1 + (rng.u32() % 3);
  std::vector<W12> cids;
  for (size_t i = 0; i < n_reg + 1; ++i)
    cids.push_back(rng.canon_w12());

  specie_core::RegistryTree cr;
  std::vector<uint8_t> reg_buf(n_reg * 56);
  for (size_t i = 0; i < n_reg; ++i) {
    uint64_t bal = rng.u64() % 500000;
    cr.register_chain(cids[i], specie_core::W12ZERO);
    if (bal > 0)
      cr.credit(cids[i], bal);
    auto bc = W12ToBytes(cids[i]);
    std::memcpy(reg_buf.data() + i * 56, bc.data(), 48);
    PutU64LE(reg_buf.data() + i * 56 + 48, bal);
  }

  specie_core::NullifierTree cn;
  size_t n_pre = rng.u32() % 4;
  std::vector<W12> nfs;
  for (int i = 0; i < 6; ++i)
    nfs.push_back(rng.canon_w12());
  std::vector<uint8_t> pre_buf(n_pre * 96);
  for (size_t i = 0; i < n_pre; ++i) {
    W12 cid = cids[rng.u32() % n_reg];
    W12 nf = nfs[rng.u32() % nfs.size()];
    (void)cn.insert(cid, nf);
    auto bc = W12ToBytes(cid), bn = W12ToBytes(nf);
    std::memcpy(pre_buf.data() + i * 96, bc.data(), 48);
    std::memcpy(pre_buf.data() + i * 96 + 48, bn.data(), 48);
  }

  size_t n_rel = 1 + (rng.u32() % 5);
  std::vector<specie_core::Release> crels;
  std::vector<uint8_t> rel_buf(n_rel * 104);
  for (size_t i = 0; i < n_rel; ++i) {
    // Occasionally pick unregistered chain cids[n_reg].
    W12 cid = cids[rng.u32() % cids.size()];
    uint64_t amt = 1 + (rng.u64() % 300000);
    W12 nf = nfs[rng.u32() % nfs.size()];
    crels.push_back({cid, amt, nf});
    auto bc = W12ToBytes(cid), bn = W12ToBytes(nf);
    std::memcpy(rel_buf.data() + i * 104, bc.data(), 48);
    PutU64LE(rel_buf.data() + i * 104 + 48, amt);
    std::memcpy(rel_buf.data() + i * 104 + 56, bn.data(), 48);
  }
  uint64_t height = (rng.u32() % 5 == 0) ? (rng.u64() % 7) : (7 + rng.u64() % 100);

  auto cerr = specie_core::apply_releases(cr, cn, crels, height);
  int32_t c_rc = static_cast<int32_t>(cerr);
  Word48 c_rr = W12ToBytes(cr.root());
  Word48 c_nr = W12ToBytes(cn.root());

  uint8_t r_rr[48]{}, r_nr[48]{};
  int32_t r_rc = diff_rust_bridge_release_replay(reg_buf.data(),
                                                 n_reg,
                                                 pre_buf.data(),
                                                 n_pre,
                                                 rel_buf.data(),
                                                 n_rel,
                                                 height,
                                                 r_rr,
                                                 r_nr);
  if (c_rc != r_rc || std::memcmp(c_rr.data(), r_rr, 48) != 0 || std::memcmp(c_nr.data(), r_nr, 48) != 0)
    Diverge("bridge_release", "c_rc=" + std::to_string(c_rc) + " r_rc=" + std::to_string(r_rc));
}

void CheckStateTreeReplay(Rng& rng, size_t n_ops) {
  ++g_checks;
  constexpr int kDepth = 12;
  specie_core::LedgerState cs(kDepth);
  std::vector<W12> live;
  std::vector<uint8_t> kinds(n_ops);
  std::vector<uint8_t> words(n_ops * 48, 0);
  std::vector<uint64_t> c_idx(n_ops, UINT64_MAX), r_idx(n_ops, UINT64_MAX);

  for (size_t i = 0; i < n_ops; ++i) {
    uint32_t r = rng.u32() % 10;
    if (r < 5 || live.empty()) {
      W12 w = rng.canon_w12();
      if (w == specie_core::W12ZERO)
        w[0] = 1;
      specie_core::LedgerJournal j{};
      if (cs.create(w, j) != specie_core::LedgerReject::Ok)
        Diverge("state_cpp_create", "unexpected reject");
      live.push_back(w);
      kinds[i] = 0;
      c_idx[i] = j.index;
      auto bw = W12ToBytes(w);
      std::memcpy(words.data() + i * 48, bw.data(), 48);
    } else if (r < 8) {
      size_t pick = rng.u32() % live.size();
      W12 w = live[pick];
      live.erase(live.begin() + static_cast<ptrdiff_t>(pick));
      specie_core::LedgerJournal j{};
      if (cs.spend(w, j) != specie_core::LedgerReject::Ok)
        Diverge("state_cpp_spend", "unexpected reject");
      kinds[i] = 1;
      auto bw = W12ToBytes(w);
      std::memcpy(words.data() + i * 48, bw.data(), 48);
    } else {
      cs.commit();
      kinds[i] = 2;
    }
  }
  Word48 c_root = W12ToBytes(cs.root());
  uint8_t r_root[48]{};
  if (diff_rust_state_tree_replay(kDepth, kinds.data(), words.data(), n_ops, r_idx.data(), r_root) != 1)
    Diverge("state_rust_replay", "failed");
  if (c_idx != r_idx || std::memcmp(c_root.data(), r_root, 48) != 0)
    Diverge("state_tree_replay", "n_ops=" + std::to_string(n_ops));
}

specie::tx::SpecieTransaction RandomTx(Rng& rng, uint8_t ver) {
  specie::tx::SpecieTransaction tx;
  tx.version = ver;
  tx.fee_max = rng.u64() % (specie_core::A_MAX + 1);
  tx.expiry_height = rng.u64() % (specie_core::A_MAX + 1);
  size_t n_in = rng.u32() % 4;
  size_t n_out = (ver == 1) ? (rng.u32() % 4) : 1;
  if (ver == 2) {
    tx.chain_id = W12ToBytes(rng.canon_w12());
    tx.a_lock = rng.u64() % (specie_core::A_MAX + 1);
    tx.mint_selector = rng.u32() % kPrime;
    tx.dest = W12ToBytes(rng.canon_w12());
    tx.nonce = W12ToBytes(rng.canon_w12());
  } else if (ver == 3) {
    tx.reg_params.burn_contract = W12ToBytes(rng.canon_w12());
    tx.reg_params.anchor_genesis = W12ToBytes(rng.canon_w12());
    tx.reg_params.recovery_rule = W12ToBytes(rng.canon_w12());
    tx.reg_params.release_vk_commit = W12ToBytes(rng.canon_w12());
    tx.reg_params.envelope_version = rng.u32() % kPrime;
    tx.reg_params.staleness_window = rng.u32() % kPrime;
  }
  for (size_t i = 0; i < n_in; ++i) {
    specie::tx::TxInput in;
    in.amount = rng.u64() % (specie_core::A_MAX + 1);
    in.owner = W12ToBytes(rng.canon_w12());
    in.salt = W12ToBytes(rng.canon_w12());
    in.index = static_cast<uint32_t>(rng.u32() % specie_core::LEDGER_CAPACITY);
    in.sig.resize(rng.u32() % 64, 0x5Au);
    tx.inputs.push_back(std::move(in));
  }
  for (size_t i = 0; i < n_out; ++i) {
    specie::tx::TxOutput out;
    out.amount = rng.u64() % (specie_core::A_MAX + 1);
    out.owner = W12ToBytes(rng.canon_w12());
    out.salt = W12ToBytes(rng.canon_w12());
    out.index = static_cast<uint32_t>(rng.u32() % specie_core::LEDGER_CAPACITY);
    tx.outputs.push_back(std::move(out));
  }
  return tx;
}

void CheckMultiBlockChain(Rng& rng, size_t n_blocks) {
  constexpr size_t kRingDepth = 3;
  constexpr int kStateDepth = 12;
  const uint64_t init_bf = 2 + (rng.u64() % 1000);

  specie_core::CoinbaseRing cring(kRingDepth);
  specie_core::LedgerState cst(kStateDepth);
  specie_core::RegistryTree creg;
  specie_core::NullifierTree cnul;
  specie_core::HistFrontier chist;
  uint64_t cbf = init_bf;

  std::vector<W12> live_coins;
  std::vector<W12> cids;
  for (int i = 0; i < 4; ++i)
    cids.push_back(rng.canon_w12());
  std::vector<W12> nfs;
  for (int i = 0; i < 8; ++i)
    nfs.push_back(rng.canon_w12());

  std::vector<ChainBlockStep> steps(n_blocks);
  std::vector<ChainBlockSnap> csnaps(n_blocks);
  std::vector<ChainBlockSnap> rsnaps(n_blocks);

  for (size_t b = 0; b < n_blocks; ++b) {
    ++g_checks;
    ChainBlockStep& s = steps[b];
    std::memset(&s, 0, sizeof(s));
    s.height = static_cast<uint64_t>(b);
    s.payload_len = rng.u64() % (specie_core::MAX_PAYLOAD + 1);
    s.load = rng.u64() % (specie_core::TOP_SIG_CLASS + 1);

    // 1. Coinbase ring pop -> mature into state tree; push new block coinbase outputs.
    size_t slot = cring.slot_of(s.height);
    for (const W12& m : cring.pop(slot)) {
      specie_core::LedgerJournal j{};
      if (cst.create(m, j) != specie_core::LedgerReject::Ok)
        Diverge("chain_cpp_mature", "unexpected create failure");
      live_coins.push_back(m);
    }
    s.n_cb = 1u + (rng.u32() % 2u);
    std::vector<W12> cbs;
    for (uint32_t i = 0; i < s.n_cb; ++i) {
      W12 w = rng.canon_w12();
      if (w == specie_core::W12ZERO)
        w[0] = 1;
      cbs.push_back(w);
      auto bw = W12ToBytes(w);
      std::memcpy(s.cb_words[i], bw.data(), 48);
    }
    cring.push(slot, cbs);

    // 2. Spend live coins, create new outputs, and commit block frees.
    s.n_spend = std::min<uint32_t>(static_cast<uint32_t>(live_coins.size()), rng.u32() % 4u);
    for (uint32_t i = 0; i < s.n_spend; ++i) {
      size_t pick = rng.u32() % live_coins.size();
      W12 w = live_coins[pick];
      live_coins.erase(live_coins.begin() + static_cast<ptrdiff_t>(pick));
      specie_core::LedgerJournal j{};
      if (cst.spend(w, j) != specie_core::LedgerReject::Ok)
        Diverge("chain_cpp_spend", "unexpected spend failure");
      auto bw = W12ToBytes(w);
      std::memcpy(s.spend_words[i], bw.data(), 48);
    }
    s.n_create = rng.u32() % 4u;
    for (uint32_t i = 0; i < s.n_create; ++i) {
      W12 w = rng.canon_w12();
      if (w == specie_core::W12ZERO)
        w[0] = 1;
      specie_core::LedgerJournal j{};
      if (cst.create(w, j) != specie_core::LedgerReject::Ok)
        Diverge("chain_cpp_create", "unexpected create failure");
      live_coins.push_back(w);
      auto bw = W12ToBytes(w);
      std::memcpy(s.create_words[i], bw.data(), 48);
    }
    cst.commit();

    // 3. Bridge register, lock credit, and apply_releases (ramp + active + rollbacks).
    if (b < 3) {
      s.do_register = 1;
      auto bc = W12ToBytes(cids[b]);
      std::memcpy(s.reg_cid, bc.data(), 48);
      (void)creg.register_chain(cids[b], specie_core::W12ZERO);
    }
    if (b >= 1 && (rng.u32() % 2 == 0)) {
      size_t idx = rng.u32() % std::min<size_t>(b, 3);
      s.lock_amount = 25000 + (rng.u64() % 200000);
      auto bc = W12ToBytes(cids[idx]);
      std::memcpy(s.lock_cid, bc.data(), 48);
      (void)creg.credit(cids[idx], s.lock_amount);
    }
    s.n_rel = rng.u32() % 4u;
    std::vector<specie_core::Release> crels;
    for (uint32_t i = 0; i < s.n_rel; ++i) {
      W12 cid = cids[rng.u32() % cids.size()];
      W12 nf = nfs[rng.u32() % nfs.size()];
      uint64_t amt = 21084 + (rng.u64() % 120000);
      crels.push_back({cid, amt, nf});
      auto bc = W12ToBytes(cid), bn = W12ToBytes(nf);
      std::memcpy(s.rel_cids[i], bc.data(), 48);
      s.rel_amts[i] = amt;
      std::memcpy(s.rel_nfs[i], bn.data(), 48);
    }
    auto cerr = specie_core::apply_releases(creg, cnul, crels, s.height);

    // 4. History MMR append and parent->child base_fee_next.
    for (int k = 0; k < 32; ++k)
      s.hdr_id[k] = static_cast<uint8_t>(rng.u32());
    uint32_t lf[12]{};
    specie_core::hist_leaf(s.hdr_id, lf);
    if (!chist.append(lf))
      Diverge("chain_cpp_hist", "unexpected append failure");
    cbf = specie_core::base_fee_next(cbf, s.payload_len, s.load);

    auto sr = W12ToBytes(cst.root());
    auto qr = W12ToBytes(cring.root());
    auto rr = W12ToBytes(creg.root());
    auto nr = W12ToBytes(cnul.root());
    auto hr = W12ToBytes(chist.root());
    std::memcpy(csnaps[b].state_root, sr.data(), 48);
    std::memcpy(csnaps[b].ring_root, qr.data(), 48);
    std::memcpy(csnaps[b].reg_root, rr.data(), 48);
    std::memcpy(csnaps[b].nul_root, nr.data(), 48);
    std::memcpy(csnaps[b].hist_root, hr.data(), 48);
    csnaps[b].next_base_fee = cbf;
    csnaps[b].release_rc = static_cast<int32_t>(cerr);
    csnaps[b]._pad = 0;
  }

  if (diff_rust_chain_replay(kRingDepth, kStateDepth, init_bf, steps.data(), n_blocks, rsnaps.data()) != 1)
    Diverge("chain_rust_replay", "Rust replay failed");

  for (size_t b = 0; b < n_blocks; ++b) {
    if (std::memcmp(&csnaps[b], &rsnaps[b], sizeof(ChainBlockSnap)) != 0)
      Diverge("chain_block_snap", "height=" + std::to_string(b));
  }
}

}  // namespace

#ifdef SPECIE_LIBFUZZER

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size) {
  if (size < 2)
    return 0;
  uint8_t mode = data[0] % 6;
  const uint8_t* body = data + 1;
  size_t blen = size - 1;
  if (mode == 0 && blen >= 40) {
    uint64_t v[5];
    std::memcpy(v, body, 40);
    CheckMathSample(v[0], v[1], v[2], v[3], v[4]);
    CheckNBitsSample(static_cast<uint32_t>(v[0]));
  } else if (mode == 1 && blen >= 292) {
    CheckHeaderBytes(body);
  } else if (mode == 2 && blen >= 1) {
    uint32_t net = 1u + (body[0] % 3u);
    std::vector<uint8_t> raw(body + 1, body + blen);
    CheckTxBytes(raw, net, static_cast<uint64_t>(body[0]));
  } else if (mode == 3 && blen >= 16) {
    uint64_t seed[2];
    std::memcpy(seed, body, 16);
    Rng rng(seed[0] ^ (seed[1] << 1));
    CheckZeroChainId(rng);
    CheckBridgeReleaseReplay(rng);
    CheckNullifierReplay(rng, 1 + (seed[1] % 10));
  } else if (mode == 4 && blen >= 16) {
    uint64_t seed[2];
    std::memcpy(seed, body, 16);
    Rng rng(seed[0]);
    CheckStateTreeReplay(rng, 1 + (seed[1] % 20));
    arith_uint256 lim = arith_uint256(1) << 232;
    arith_uint256 anc = arith_uint256(1) << (180 + (seed[1] % 50));
    int64_t dt = static_cast<int64_t>(seed[0] % 2000000) - 1000000;
    CheckAsertSample(10, 1700000000, anc, 11 + (seed[1] % 5000), 1700000000 + dt, lim);
  } else if (mode == 5 && blen >= 16) {
    uint64_t seed[2];
    std::memcpy(seed, body, 16);
    Rng rng(seed[0]);
    CheckMultiBlockChain(rng, 1 + (seed[1] % 20));
  }
  return 0;
}

#else

int RunExhaustiveNBits(unsigned num_threads) {
  if (num_threads == 0) {
    unsigned hw = std::thread::hardware_concurrency();
    num_threads = hw > 0 ? std::min(hw, 32u) : 1u;
  }
  const auto t0 = std::chrono::steady_clock::now();
  std::atomic<uint32_t> next_exp{0};
  struct Counts {
    uint64_t total = 0;
    uint64_t le32_nonzero = 0;
    uint64_t le32_zero_or_neg = 0;
    uint64_t gt32_rust_rejected = 0;
    uint64_t gt32_cpp_ge_2_240 = 0;
  };
  std::vector<Counts> per_thread(num_threads);
  std::vector<std::thread> workers;
  workers.reserve(num_threads);

  for (unsigned tid = 0; tid < num_threads; ++tid) {
    workers.emplace_back([&, tid]() {
      Counts c{};
      const uint8_t zero32[32]{};
      uint8_t r_be[32]{};
      while (true) {
        uint32_t exp = next_exp.fetch_add(1, std::memory_order_relaxed);
        if (exp >= 256u)
          break;
        const uint32_t base = exp << 24;
        for (uint32_t low = 0; low <= 0x00FFFFFFu; ++low) {
          const uint32_t nbits = base | low;
          ++c.total;
          const int32_t r_ok = diff_rust_target_from_nbits(nbits, r_be);
          const bool r_nonzero = (r_ok == 1) && (std::memcmp(r_be, zero32, 32) != 0);
          const arith_uint256 c_t = specie::consensus::GetTargetFromBits(nbits);
          const bool c_nonzero = (c_t != 0);
          if (exp <= 32u) {
            if (c_nonzero != r_nonzero)
              Diverge("exhaustive_nbits_valid", "nbits=" + std::to_string(nbits));
            if (c_nonzero) {
              ++c.le32_nonzero;
              const auto c_be = ArithToBe32(c_t);
              if (std::memcmp(c_be.data(), r_be, 32) != 0)
                Diverge("exhaustive_nbits_bytes", "nbits=" + std::to_string(nbits));
              const uint32_t c_back = c_t.GetCompact();
              const uint32_t r_back = diff_rust_nbits_from_target(c_be.data());
              if (c_back != r_back)
                Diverge("exhaustive_nbits_roundtrip", "nbits=" + std::to_string(nbits));
            } else {
              ++c.le32_zero_or_neg;
            }
          } else {
            if (r_ok != 0)
              Diverge("exhaustive_nbits_exp_gt_32", "nbits=" + std::to_string(nbits));
            ++c.gt32_rust_rejected;
            if (c_nonzero) {
              const auto c_be = ArithToBe32(c_t);
              if (c_be[0] == 0 && c_be[1] == 0)
                Diverge("exhaustive_nbits_gt32_below_2_240", "nbits=" + std::to_string(nbits));
              ++c.gt32_cpp_ge_2_240;
            }
          }
        }
      }
      per_thread[tid] = c;
    });
  }
  for (auto& w : workers)
    w.join();

  Counts sum{};
  for (const auto& c : per_thread) {
    sum.total += c.total;
    sum.le32_nonzero += c.le32_nonzero;
    sum.le32_zero_or_neg += c.le32_zero_or_neg;
    sum.gt32_rust_rejected += c.gt32_rust_rejected;
    sum.gt32_cpp_ge_2_240 += c.gt32_cpp_ge_2_240;
  }
  const auto elapsed_ms =
      std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0).count();
  if (sum.total != 4294967296ull)
    Diverge("exhaustive_nbits_total", "total=" + std::to_string(sum.total));
  std::printf("OK: exhaustive_nbits checked all %llu uint32 nBits values in %.2fs (%u threads, 0 "
              "divergences)\n"
              "    exp<=32 nonzero exact match + GetCompact/nbits_from_target round-trip: %llu\n"
              "    exp<=32 zero/negative rejected by both:                                %llu\n"
              "    exp>32 rejected by Rust (C++ nonzero targets all >= 2^240 > powLimit): %llu (%llu C++ "
              "nonzero)\n",
              static_cast<unsigned long long>(sum.total),
              static_cast<double>(elapsed_ms) / 1000.0,
              num_threads,
              static_cast<unsigned long long>(sum.le32_nonzero),
              static_cast<unsigned long long>(sum.le32_zero_or_neg),
              static_cast<unsigned long long>(sum.gt32_rust_rejected),
              static_cast<unsigned long long>(sum.gt32_cpp_ge_2_240));
  return 0;
}

int main(int argc, char** argv) {
  if (argc >= 2 && std::strcmp(argv[1], "--exhaustive-nbits") == 0) {
    unsigned threads = 0;
    if (const char* env = std::getenv("SPECIE_DIFF_THREADS"))
      threads = static_cast<unsigned>(std::strtoul(env, nullptr, 10));
    return RunExhaustiveNBits(threads);
  }
  uint64_t scale = 1;
  if (const char* env = std::getenv("SPECIE_DIFF_SCALE")) {
    uint64_t v = std::strtoull(env, nullptr, 10);
    if (v > 0)
      scale = v;
  }
  uint64_t seed = 0x5350454349454449ull;
  if (const char* env = std::getenv("SPECIE_DIFF_SEED"))
    seed = std::strtoull(env, nullptr, 0);

  Rng rng(seed);

  // 1a. Pure math edge matrix + random sweep.
  const uint64_t edges[] = {0,
                            1,
                            2,
                            3,
                            6,
                            7,
                            255,
                            256,
                            257,
                            511,
                            512,
                            513,
                            20999,
                            21000,
                            21083,
                            21084,
                            21085,
                            209999,
                            210000,
                            210001,
                            210000 * 10ull,
                            210000 * 11ull,
                            210000 * 63ull,
                            210000 * 64ull,
                            16744447,
                            16744448,
                            16744449,
                            33488896,
                            1000000000ull,
                            1000000001ull,
                            0xFFFF'FFFFull,
                            1ull << 32,
                            UINT64_MAX};
  for (uint64_t h : edges)
    for (uint64_t amt :
         {0ull, 1ull, 21000ull, 21083ull, 21084ull, 1000000000ull, 1000000001ull, 0xFFFF'FFFFull, 1ull << 32})
      CheckMathSample(h, amt, h, amt % 600, amt);
  for (uint64_t i = 0; i < 100000 * scale; ++i)
    CheckMathSample(rng.u64(), rng.u64(), rng.u64() % 40000000, rng.u64() % 600, rng.u64());

  // 1b. nBits & ASERT edge + random sweep.
  for (uint32_t nb : {0x00000000u,
                      0x01000001u,
                      0x037fffffu,
                      0x03800000u,
                      0x1d00ffffu,
                      0x1e010000u,
                      0x1f00ffffu,
                      0x207fffffu,
                      0x20800000u,
                      0x21000001u,
                      0xff7fffffu})
    CheckNBitsSample(nb);
  for (uint64_t i = 0; i < 50000 * scale; ++i)
    CheckNBitsSample(rng.u32());

  const arith_uint256 pow_limit = arith_uint256(1) << 232;
  for (uint64_t i = 0; i < 20000 * scale; ++i) {
    arith_uint256 anc = arith_uint256(1) << (8 + (rng.u32() % 224));
    anc |= arith_uint256(rng.u64());
    if (anc > pow_limit)
      anc = pow_limit;
    uint64_t ah = rng.u64() % 100000;
    uint64_t dh = 1 + (rng.u64() % 50000);
    int64_t dt = static_cast<int64_t>(rng.u64() % 200000000ull) - 100000000ll;
    CheckAsertSample(ah, 1700000000, anc, ah + dh, 1700000000 + dt, pow_limit);
  }

  // 2a. Header 292B codec, pow_words, pow_hash (canonical + non-canonical root mutations).
  for (uint64_t i = 0; i < 1000 * scale; ++i) {
    uint8_t hdr[292]{};
    for (int k = 0; k < 292; ++k)
      hdr[k] = static_cast<uint8_t>(rng.u32());
    // Force all 4 roots canonical on half the samples, and corrupt 1 limb >= P on the rest.
    const size_t root_offs[4] = {CBlockHeader::OFF_STATE,
                                 CBlockHeader::OFF_RING,
                                 CBlockHeader::OFF_EXEC,
                                 CBlockHeader::OFF_BRIDGE};
    for (size_t off : root_offs) {
      auto bw = W12ToBytes(rng.canon_w12());
      std::memcpy(hdr + off, bw.data(), 48);
    }
    CheckHeaderBytes(hdr);
    if (i % 2 == 0) {
      size_t off = root_offs[rng.u32() % 4] + (rng.u32() % 12) * 4;
      uint32_t bad = kPrime + (rng.u32() % 10);
      hdr[off + 0] = static_cast<uint8_t>(bad & 0xffu);
      hdr[off + 1] = static_cast<uint8_t>((bad >> 8) & 0xffu);
      hdr[off + 2] = static_cast<uint8_t>((bad >> 16) & 0xffu);
      hdr[off + 3] = static_cast<uint8_t>((bad >> 24) & 0xffu);
      CheckHeaderBytes(hdr);
    }
  }

  // 2b. Transaction wire codec + digest (valid v1/v2/v3 + bit-flipped/truncated/trailing fuzz).
  for (uint64_t i = 0; i < 1500 * scale; ++i) {
    uint8_t ver = 1 + static_cast<uint8_t>(i % 3);
    auto tx = RandomTx(rng, ver);
    auto raw = specie::tx::Serialize(tx);
    uint32_t net = 1u + static_cast<uint32_t>(i % 3);
    CheckTxBytes(raw, net, i);
    // Single-byte mutation, truncation, and trailing-byte probes.
    if (!raw.empty()) {
      auto mut = raw;
      mut[rng.u32() % mut.size()] ^= static_cast<uint8_t>(1u << (rng.u32() % 8));
      CheckTxBytes(mut, net, i);
      auto trunc = std::vector<uint8_t>(raw.begin(), raw.end() - 1);
      CheckTxBytes(trunc, net, i);
      auto trail = raw;
      trail.push_back(0);
      CheckTxBytes(trail, net, i);
    }
    // Pure random garbage bytes.
    std::vector<uint8_t> junk(rng.u32() % 128);
    for (auto& b : junk)
      b = static_cast<uint8_t>(rng.u32());
    CheckTxBytes(junk, net, i);
  }

  // 2c. RELBATCH unplaced encode / decode / batch_id.
  for (uint64_t i = 0; i < 300 * scale; ++i) {
    size_t n = 1 + (rng.u32() % 32);
    size_t plen = 1 + (rng.u32() % 512);
    size_t vlen = 1 + (rng.u32() % 256);
    CheckRelbatchSample(rng, n, plen, vlen);
  }

  // 3a. History MMR frontier across powers-of-two and arbitrary counts.
  for (size_t n : {size_t{0},
                   size_t{1},
                   size_t{2},
                   size_t{3},
                   size_t{7},
                   size_t{8},
                   size_t{15},
                   size_t{16},
                   size_t{31},
                   size_t{32},
                   size_t{63},
                   size_t{64}}) {
    std::vector<std::array<uint8_t, 32>> ids(n);
    for (auto& id : ids)
      for (auto& b : id)
        b = static_cast<uint8_t>(rng.u32());
    CheckHistoryMmr(ids);
  }

  CheckZeroChainId(rng);

  // 3b. Nullifier tree, bridge_release (with atomic rollbacks), and LedgerState allocator.
  for (uint64_t i = 0; i < 200 * scale; ++i) {
    CheckNullifierReplay(rng, 1 + (rng.u32() % 16));
    CheckBridgeReleaseReplay(rng);
    CheckStateTreeReplay(rng, 1 + (rng.u32() % 24));
  }

  // 3c. Multi-block chained state replay (ring maturity -> state tree -> bridge -> MMR -> fee).
  for (uint64_t i = 0; i < 40 * scale; ++i)
    CheckMultiBlockChain(rng, 12 + (rng.u32() % 13));

  std::printf("OK: diff_consensus_test passed %llu cross-language C++ <-> Rust checks (0 divergences)\n",
              static_cast<unsigned long long>(g_checks));
  return 0;
}

#endif
