// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Authenticated storage of allocated addresses and their per-address signing cursors.
#include "specie/wallet/key_manager.h"
#include "specie/wallet/address.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/binding.h"
#include "specie/wallet/sha256.h"
#include "specie/wallet/wallet_mac.h"
#include <cstring>
#include <sodium.h>
#include <stdexcept>

namespace specie::wallet {
namespace {

constexpr char MAGIC[8] = {'S', 'P', 'C', 'K', 'E', 'Y', 'C', 'H'};
constexpr char TREE_MAGIC[8] = {'S', 'P', 'C', 'T', 'R', 'E', 'E', 'F'};
std::array<uint8_t, 32> tree_fp(const std::array<uint8_t, 48>& seed00) {
  std::vector<uint8_t> pre = {'S', 'P', 'C', 'T', 'R', 'E', 'E', 'F', 'P'};
  pre.insert(pre.end(), seed00.begin(), seed00.end());
  const auto h = sha256(pre);
  sodium_memzero(pre.data(), pre.size());
  return h;
}
std::array<uint8_t, 32> key_fp(const std::array<uint8_t, 48>& seed00) {
  std::vector<uint8_t> pre = {'S', 'P', 'C', 'K', 'E', 'Y', 'F', 'P'};
  pre.insert(pre.end(), seed00.begin(), seed00.end());
  const auto h = sha256(pre);
  sodium_memzero(pre.data(), pre.size());
  return h;
}

void put_u32(std::vector<uint8_t>& v, uint32_t x) {
  for (int i = 0; i < 4; i++)
    v.push_back(uint8_t(x >> (8 * i)));
}
uint32_t get_u32(const uint8_t* p) {
  uint32_t x = 0;
  for (int i = 0; i < 4; i++)
    x |= uint32_t(p[i]) << (8 * i);
  return x;
}

}

std::string KeyManager::tree_path(uint32_t change, uint32_t index) const {
  return index == 0 ? dir_ + "/tree" + std::to_string(change)
                    : dir_ + "/tree" + std::to_string(change) + "_" + std::to_string(index);
}

std::unique_ptr<XmssTree> KeyManager::read_tree(uint32_t change, uint32_t index) const {
  const std::string path = tree_path(change, index);
  std::vector<uint8_t> st;
  // Only an absent file is first use; an unreadable or empty one must fail closed, not rebuild
  // at leaf 0.
  const ReadStatus rs = read_file_status(path, st);
  if (rs == ReadStatus::Unreadable)
    throw std::runtime_error("KeyManager: tree state for address (" + std::to_string(change) + "," +
                             std::to_string(index) +
                             ") exists but is UNREADABLE (a symlink, a permission "
                             "denial, or a non-file at the path) — refusing to rebuild a fresh tree at leaf 0 "
                             "over it (that would re-offer consumed one-time leaves). Restore the real file.");
  if (rs == ReadStatus::Ok) {
    auto seed_fn = [this](const Path& p) { return seed_for(p.change, p.index); };
    if (!wallet_mac_verify_strip(st, seed_fn))
      throw std::runtime_error("KeyManager: tree state for address (" + std::to_string(change) + "," +
                               std::to_string(index) +
                               ") failed its keyed MAC — foreign, corrupt, or "
                               "tampered (a forged cursor); refusing to resume signing at an untrusted "
                               "cursor");
    if (st.size() < 8 + 32 || std::memcmp(st.data(), TREE_MAGIC, 8) != 0 ||
        std::memcmp(st.data() + 8, tree_fp(seed_for(0, 0)).data(), 32) != 0)
      throw std::runtime_error("KeyManager: tree state for address (" + std::to_string(change) + "," +
                               std::to_string(index) +
                               ") is unstamped, foreign, or corrupt — refusing "
                               "to resume signing at an untrusted cursor");
    std::vector<uint8_t> aad(st.begin(), st.begin() + 8 + 32);
    put_u32(aad, change);
    put_u32(aad, index);
    std::vector<uint8_t> sealed(st.begin() + 8 + 32, st.end());
    auto body = wallet_open(sealed, seed_fn, aad);
    if (!body)
      throw std::runtime_error("KeyManager: tree state for address (" + std::to_string(change) + "," +
                               std::to_string(index) +
                               ") could not be decrypted — foreign "
                               "seed, corrupt, a cursor swapped from another address, or a "
                               "pre-encryption cleartext cursor; refusing to resume at an untrusted cursor");
    auto loaded = XmssTree::from_state(*body);
    sodium_memzero(body->data(), body->size());
    if (!loaded)
      throw std::runtime_error("KeyManager: tree state for address (" + std::to_string(change) + "," +
                               std::to_string(index) +
                               ") is unreadable — refusing to "
                               "rebuild at leaf 0 (that would re-offer consumed leaves)");
    return std::make_unique<XmssTree>(std::move(*loaded));
  }
  return {};
}

void KeyManager::persist_tree_state(uint32_t change, uint32_t index, const std::vector<uint8_t>& state) {
  std::vector<uint8_t> v(TREE_MAGIC, TREE_MAGIC + 8);
  const auto fp = tree_fp(seed_for(0, 0));
  v.insert(v.end(), fp.begin(), fp.end());
  auto seed_fn = [this](const Path& p) { return seed_for(p.change, p.index); };
  std::vector<uint8_t> aad = v;
  put_u32(aad, change);
  put_u32(aad, index);
  const std::vector<uint8_t> sealed = wallet_seal(state, seed_fn, aad);
  v.insert(v.end(), sealed.begin(), sealed.end());
  wallet_mac_append(v, seed_fn);
  atomic_write(tree_path(change, index), v);
}

void KeyManager::persist() {
  std::vector<uint8_t> v;
  v.insert(v.end(), MAGIC, MAGIC + 8);
  const auto fp = key_fp(seed_for(0, 0));
  v.insert(v.end(), fp.begin(), fp.end());
  put_u32(v, account_);
  put_u32(v, active_);
  put_u32(v, change_active_);
  auto put_roots = [&](const std::map<uint32_t, OwnerRoot>& m) {
    put_u32(v, uint32_t(m.size()));
    for (const auto& [idx, owner] : m) {
      put_u32(v, idx);
      v.insert(v.end(), owner.begin(), owner.end());
    }
  };
  put_roots(roots_);
  put_roots(change_roots_);
  auto seed_fn = [this](const Path& p) { return seed_for(p.change, p.index); };
  wallet_mac_append(v, seed_fn);
  atomic_write(dir_ + "/keychain", v);
}

// Opens the keychain in dir, creating it on first use and refusing any forged or foreign file.
KeyManager KeyManager::open(const std::string& dir, const Bip39Seed& seed, uint32_t account) {
  return open_keychain(dir, seed, account, true);
}

void KeyManager::verify_durable_keychain() const {
  const auto saved = open_keychain(dir_, seed_, account_, false);
  if (saved.active_ != active_ || saved.change_active_ != change_active_ || saved.roots_ != roots_ ||
      saved.change_roots_ != change_roots_)
    throw std::runtime_error("HANDOFF_SOURCE_INCOMPLETE: the saved and live address keychains disagree");
}

KeyManager KeyManager::open_keychain(const std::string& dir,
                                     const Bip39Seed& seed,
                                     uint32_t account,
                                     bool create_if_missing) {
  KeyManager km(dir, seed, account);
  std::vector<uint8_t> raw;
  const ReadStatus krs = read_file_status(dir + "/keychain", raw);
  if (krs == ReadStatus::Unreadable)
    throw std::runtime_error("KeyManager: keychain exists but is UNREADABLE (a symlink, a permission denial, or "
                             "a non-file at the path) — refusing to regenerate over it. Restore the real file.");
  if (krs == ReadStatus::Ok) {
    if (raw.size() < 8 + 32 + 4 + 4 + 4 + 4 + 4 + 32 || std::memcmp(raw.data(), MAGIC, 8) != 0)
      throw std::runtime_error("KeyManager: corrupt keychain");
    auto seed_fn = [&km](const Path& p) { return km.seed_for(p.change, p.index); };
    if (!wallet_mac_verify_strip(raw, seed_fn))
      throw std::runtime_error("KeyManager: keychain failed its keyed MAC — forged, foreign, or corrupt; "
                               "refusing to load (a substituted receive address would divert incoming funds)");
    if (std::memcmp(raw.data() + 8, key_fp(km.seed_for(0, 0)).data(), 32) != 0)
      throw std::runtime_error("KeyManager: keychain seed-fingerprint mismatch — it belongs to a "
                               "different seed (or is corrupt); refusing to load");
    const uint8_t* p = raw.data() + 8 + 32;
    const uint8_t* end = raw.data() + raw.size();
    auto need = [&](size_t k) {
      if (size_t(end - p) < k)
        throw std::runtime_error("KeyManager: truncated keychain");
    };
    need(4);
    uint32_t acct = get_u32(p);
    p += 4;
    if (acct != account)
      throw std::runtime_error("KeyManager: account mismatch");
    need(4);
    km.active_ = get_u32(p);
    p += 4;
    need(4);
    km.change_active_ = get_u32(p);
    p += 4;
    auto read_roots = [&](std::map<uint32_t, OwnerRoot>& m) {
      need(4);
      uint32_t n = get_u32(p);
      p += 4;
      for (uint32_t i = 0; i < n; i++) {
        need(4 + 48);
        uint32_t idx = get_u32(p);
        p += 4;
        OwnerRoot owner{};
        std::memcpy(owner.data(), p, 48);
        p += 48;
        if (!canonical_word(owner))
          throw std::runtime_error(
              "KeyManager: keychain contains a non-canonical owner root (limb >= field prime); refusing to load");
        if (!m.emplace(idx, owner).second)
          throw std::runtime_error("KeyManager: duplicate address index in keychain");
      }
    };
    read_roots(km.roots_);
    read_roots(km.change_roots_);
    if (p != end)
      throw std::runtime_error("KeyManager: trailing bytes in keychain");
  } else if (create_if_missing) {
    km.persist();
  } else {
    throw std::runtime_error("HANDOFF_SOURCE_INCOMPLETE: the saved address keychain is missing");
  }
  return km;
}

}
