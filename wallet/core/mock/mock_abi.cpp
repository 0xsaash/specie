// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// mock_abi.cpp: a deterministic mock of the wallet C ABI (specie_wallet.h) for unit tests.
// It honors the same ABI shapes as the real signer and hash: 48-byte Words and 7192-byte signatures.
// It is not consensus: the hash is SHA-256, owners are a deterministic fold of the seed, signatures
// are deterministic filler derived from the owner, digest and leaf.
// The XMSS signer mock keeps a real forward-only cursor so leaf-discipline tests are not vacuous.

#include "specie/wallet/abi.h"

#include <array>
#include <atomic>
#include <cstring>
#include <set>
#include <vector>

#include "mock_abi.h"
#include "specie/wallet/consts.h"
#include "specie/wallet/sha256.h"

using specie::wallet::sha256;

namespace {

std::atomic<uint64_t> sign_calls{0};

using Sha = std::array<uint8_t, 32>;
using Word = std::array<uint8_t, 48>;

void expand(const std::vector<uint8_t>& material, uint8_t* out, size_t n) {
  uint32_t ctr = 0;
  size_t off = 0;
  while (off < n) {
    std::vector<uint8_t> m = material;
    for (int i = 0; i < 4; i++)
      m.push_back(uint8_t(ctr >> (8 * i)));
    Sha blk = sha256(m);
    size_t take = std::min<size_t>(32, n - off);
    std::memcpy(out + off, blk.data(), take);
    off += take;
    ctr++;
  }
}

void put_u32(std::vector<uint8_t>& v, uint32_t x) {
  for (int i = 0; i < 4; i++)
    v.push_back(uint8_t(x >> (8 * i)));
}

void mock_signature(const uint8_t owner[48], const uint8_t msg[48], uint32_t leaf, uint8_t* out) {
  std::vector<uint8_t> material(owner, owner + 48);
  material.insert(material.end(), msg, msg + 48);
  put_u32(material, leaf);
  std::memcpy(out, owner, 48);
  expand(material, out + 48, SPECIE_SIG_BYTES - 48);
  for (int i = 0; i < 4; ++i)
    out[SPECIE_SIG_LEAF_OFFSET + i] = uint8_t(leaf >> (8 * i));
}

void canonicalize(uint8_t* b, int limbs) {
  constexpr uint32_t P = 0x7F00'0001;
  for (int i = 0; i < limbs; i++) {
    uint32_t v = uint32_t(b[i * 4]) | (uint32_t(b[i * 4 + 1]) << 8) | (uint32_t(b[i * 4 + 2]) << 16) |
                 (uint32_t(b[i * 4 + 3]) << 24);
    v %= P;
    for (int k = 0; k < 4; k++)
      b[i * 4 + k] = uint8_t(v >> (8 * k));
  }
}

std::set<Word>& live_coins() {
  static std::set<Word> m;
  return m;
}

Word amount_word_bytes(uint64_t amount) {
  Word w{};
  uint32_t lo = uint32_t(amount & 0xFFFF);
  uint32_t hi = uint32_t((amount >> 16) & 0xFFFF);
  for (int i = 0; i < 4; i++)
    w[i] = uint8_t(lo >> (8 * i));
  for (int i = 0; i < 4; i++)
    w[4 + i] = uint8_t(hi >> (8 * i));
  return w;
}

}

namespace specie::wallet::mock {
uint64_t xmss_sign_calls() {
  return sign_calls.load(std::memory_order_relaxed);
}
void engine_insert(const uint8_t commitment[48]) {
  Word k{};
  std::memcpy(k.data(), commitment, 48);
  live_coins().insert(k);
}
void engine_clear() {
  live_coins().clear();
}
}

extern "C" {

int32_t specie_hash_h2(const uint8_t x[48], const uint8_t y[48], uint8_t out[48]) {
  if (!x || !y || !out)
    return SPECIE_SIG_EINVAL;
  std::vector<uint8_t> m(x, x + 48);
  m.insert(m.end(), y, y + 48);
  expand(m, out, 48);
  canonicalize(out, 12);
  return SPECIE_SIG_VALID;
}

int32_t specie_commit(uint64_t amount, const uint8_t owner[48], const uint8_t salt[48], uint8_t out[48]) {
  if (!owner || !salt || !out)
    return SPECIE_SIG_EINVAL;
  // Mirrors the real ABI's amount range so malformed outputs can be exercised in unit tests.
  if (amount > static_cast<uint64_t>(specie::wallet::A_MAX))
    return SPECIE_SIG_EINVAL;
  Word aw = amount_word_bytes(amount);
  uint8_t inner[48];
  specie_hash_h2(aw.data(), owner, inner);
  specie_hash_h2(inner, salt, out);
  return SPECIE_SIG_VALID;
}

int32_t specie_mint_commitment(const uint8_t chain_id[48],
                               uint32_t mint_selector,
                               const uint8_t dest[48],
                               const uint8_t nonce[48],
                               uint8_t out[48]) {
  if (!chain_id || !dest || !nonce || !out)
    return SPECIE_SIG_EINVAL;
  Word tw{};
  auto limb = [&](int i, uint32_t v) {
    for (int k = 0; k < 4; k++)
      tw[i * 4 + k] = uint8_t(v >> (8 * k));
  };
  limb(0, 0x424d4e54u);
  limb(1, mint_selector);
  uint8_t folded[48], inner[48];
  specie_hash_h2(tw.data(), chain_id, folded);
  specie_hash_h2(folded, dest, inner);
  specie_hash_h2(inner, nonce, out);
  return SPECIE_SIG_VALID;
}

int32_t specie_derive_seed(const uint8_t bip39_seed[64],
                           uint32_t account,
                           uint32_t change,
                           uint32_t address_index,
                           uint8_t out_seed[48]) {
  if (!bip39_seed || !out_seed)
    return SPECIE_SIG_EINVAL;
  std::vector<uint8_t> m(bip39_seed, bip39_seed + 64);
  const char* tag = "specie/mock/derive";
  m.insert(m.end(), tag, tag + std::strlen(tag));
  put_u32(m, account);
  put_u32(m, change);
  put_u32(m, address_index);
  expand(m, out_seed, 48);
  canonicalize(out_seed, 12);
  return SPECIE_SIG_VALID;
}

int32_t specie_sig_keygen(const uint8_t seed[48], uint8_t out_owner[48]) {
  if (!seed || !out_owner)
    return SPECIE_SIG_EINVAL;
  std::vector<uint8_t> m(seed, seed + 48);
  const char* t = "specie/mock/wots/owner";
  m.insert(m.end(), t, t + std::strlen(t));
  expand(m, out_owner, 48);
  canonicalize(out_owner, 12);
  return SPECIE_SIG_VALID;
}

int32_t specie_sig_sign(const uint8_t seed[48], const uint8_t msg[48], uint8_t* out_sig, size_t* out_sig_len) {
  if (!seed || !msg || !out_sig_len)
    return SPECIE_SIG_EINVAL;
  if (!out_sig) {
    *out_sig_len = SPECIE_SIG_BYTES;
    return SPECIE_SIG_VALID;
  }
  if (*out_sig_len < SPECIE_SIG_BYTES) {
    *out_sig_len = SPECIE_SIG_BYTES;
    return SPECIE_SIG_EINVAL;
  }
  uint8_t owner[48];
  specie_sig_keygen(seed, owner);
  mock_signature(owner, msg, 0, out_sig);
  *out_sig_len = SPECIE_SIG_BYTES;
  return SPECIE_SIG_VALID;
}

int32_t specie_sig_verify(const uint8_t owner[48], const uint8_t msg[48], const uint8_t* sig, size_t sig_len) {
  if (!owner || !msg || !sig)
    return SPECIE_SIG_EINVAL;
  if (sig_len != SPECIE_SIG_BYTES)
    return SPECIE_SIG_INVALID;
  uint32_t leaf = 0;
  for (int i = 0; i < 4; ++i)
    leaf |= uint32_t(sig[SPECIE_SIG_LEAF_OFFSET + i]) << (8 * i);
  std::array<uint8_t, SPECIE_SIG_BYTES> expected;
  mock_signature(owner, msg, leaf, expected.data());
  return std::memcmp(sig, expected.data(), expected.size()) == 0 ? SPECIE_SIG_VALID : SPECIE_SIG_INVALID;
}

int32_t specie_wots_verify(const uint8_t owner[48], const uint8_t msg[48], const uint8_t* sig, size_t sig_len) {
  if (!owner || !msg || !sig)
    return SPECIE_SIG_EINVAL;
  if (sig_len != SPECIE_SIG_BYTES)
    return SPECIE_SIG_INVALID;
  return std::memcmp(sig, owner, 48) == 0 ? SPECIE_SIG_VALID : SPECIE_SIG_INVALID;
}

namespace {
struct MockTree {
  std::array<uint8_t, 48> seed{};
  uint64_t leaf = 0;
  static constexpr uint64_t CAP = uint64_t(1) << 16;
};
constexpr uint8_t MOCK_STATE_MAGIC[4] = {'M', 'X', 'T', '1'};
}

int32_t specie_xmss_keygen(const uint8_t seed[48], uint8_t out_owner[48], void** out_handle) {
  if (!seed || !out_owner || !out_handle)
    return SPECIE_SIG_EINVAL;
  auto* t = new MockTree();
  std::memcpy(t->seed.data(), seed, 48);
  specie_sig_keygen(seed, out_owner);
  *out_handle = t;
  return SPECIE_SIG_VALID;
}

int32_t specie_xmss_sign(void* handle, const uint8_t msg[48], uint8_t* out_sig, size_t* out_sig_len) {
  sign_calls.fetch_add(1, std::memory_order_relaxed);
  if (!msg || !out_sig_len)
    return SPECIE_SIG_EINVAL;
  if (out_sig == nullptr) {
    *out_sig_len = SPECIE_SIG_BYTES;
    return SPECIE_SIG_VALID;
  }
  auto* t = static_cast<MockTree*>(handle);
  if (!t)
    return SPECIE_SIG_EINVAL;
  if (t->leaf >= MockTree::CAP)
    return SPECIE_SIG_EINVAL;
  if (*out_sig_len < SPECIE_SIG_BYTES) {
    *out_sig_len = SPECIE_SIG_BYTES;
    return SPECIE_SIG_EINVAL;
  }
  Word owner{};
  specie_sig_keygen(t->seed.data(), owner.data());
  mock_signature(owner.data(), msg, uint32_t(t->leaf), out_sig);
  *out_sig_len = SPECIE_SIG_BYTES;
  t->leaf++;
  return SPECIE_SIG_VALID;
}

int64_t specie_xmss_cursor(const void* handle) {
  const auto* t = static_cast<const MockTree*>(handle);
  return t ? (int64_t)t->leaf : -1;
}

int32_t specie_xmss_skip_to(void* handle, uint64_t leaf) {
  auto* t = static_cast<MockTree*>(handle);
  if (!t)
    return SPECIE_SIG_EINVAL;
  if (leaf <= t->leaf || leaf >= MockTree::CAP)
    return SPECIE_SIG_INVALID;
  t->leaf = leaf;
  return SPECIE_SIG_VALID;
}

int32_t specie_xmss_exhaust(void* handle) {
  auto* t = static_cast<MockTree*>(handle);
  if (!t)
    return SPECIE_SIG_EINVAL;
  t->leaf = MockTree::CAP;
  return SPECIE_SIG_VALID;
}

int32_t specie_xmss_state_save(const void* handle, uint8_t* out, size_t* out_len) {
  const auto* t = static_cast<const MockTree*>(handle);
  if (!t || !out_len)
    return SPECIE_SIG_EINVAL;
  const size_t need = 4 + 48 + 8;
  if (out == nullptr) {
    *out_len = need;
    return SPECIE_SIG_VALID;
  }
  if (*out_len < need) {
    *out_len = need;
    return SPECIE_SIG_EINVAL;
  }
  std::memcpy(out, MOCK_STATE_MAGIC, 4);
  std::memcpy(out + 4, t->seed.data(), 48);
  for (int b = 0; b < 8; b++)
    out[52 + b] = uint8_t(t->leaf >> (8 * b));
  *out_len = need;
  return SPECIE_SIG_VALID;
}

int32_t specie_xmss_state_load(const uint8_t* bytes, size_t len, void** out_handle) {
  if (!bytes || !out_handle || len != 4 + 48 + 8)
    return SPECIE_SIG_EINVAL;
  if (std::memcmp(bytes, MOCK_STATE_MAGIC, 4) != 0)
    return SPECIE_SIG_EINVAL;
  auto* t = new MockTree();
  std::memcpy(t->seed.data(), bytes + 4, 48);
  uint64_t leaf = 0;
  for (int b = 0; b < 8; b++)
    leaf |= uint64_t(bytes[52 + b]) << (8 * b);
  if (leaf > MockTree::CAP) {
    delete t;
    return SPECIE_SIG_EINVAL;
  }
  t->leaf = leaf;
  *out_handle = t;
  return SPECIE_SIG_VALID;
}

int32_t specie_xmss_root(const void* handle, uint8_t out_owner[48]) {
  const auto* t = static_cast<const MockTree*>(handle);
  if (!t || !out_owner)
    return SPECIE_SIG_EINVAL;
  return specie_sig_keygen(t->seed.data(), out_owner);
}

void specie_xmss_free(void* handle) {
  delete static_cast<MockTree*>(handle);
}
uint32_t specie_xmss_sig_bytes(void) {
  return SPECIE_SIG_BYTES;
}
uint32_t specie_xmss_height(void) {
  return 16;
}

int32_t specie_engine_lookup(const uint8_t commitment[48]) {
  if (!commitment)
    return SPECIE_SIG_EINVAL;
  Word k{};
  std::memcpy(k.data(), commitment, 48);
  return live_coins().count(k) ? 1 : 0;
}
}
