// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Key manager: owns the master seed and the per-address XMSS trees of one wallet account.
// It derives seeds per (change, index), persists the keychain (active indices and owner roots) and
// one sealed cursor file per address tree, and hands out receive and change addresses.
// Persisted files carry a seed fingerprint and a seed-keyed MAC; the tree body is also encrypted.
// An absent file means first use; an unreadable, forged or foreign file fails closed, because
// rebuilding a tree at leaf 0 would re-offer consumed one-time leaves and forfeit the address.
// Restoring from chain data first fences each cursor past the highest on-chain leaf.

#include "specie/wallet/key_manager.h"
#include "specie/wallet/xmss_tree.h"

#include <cstring>
#include <stdexcept>
#include <vector>

#include "specie/wallet/abi.h"
#include "specie/wallet/address.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/binding.h"
#include "specie/wallet/leaf_cursor.h"
#include "specie/wallet/sha256.h"
#include "specie/wallet/signer.h"
#include "specie/wallet/wallet_mac.h"

#include <sodium.h>

namespace specie::wallet {

KeyManager::~KeyManager() {
  sodium_munlock(seed_.data(), seed_.size());
}

KeyManager::KeyManager(std::string dir, Bip39Seed seed, uint32_t account)
    : dir_(std::move(dir)), seed_(seed), account_(account) {
  sodium_memzero(seed.data(), seed.size());
}

KeyManager::KeyManager(KeyManager&& o) noexcept
    : dir_(std::move(o.dir_)), seed_(o.seed_), account_(o.account_), active_(o.active_),
      change_active_(o.change_active_), roots_(std::move(o.roots_)), change_roots_(std::move(o.change_roots_)),
      trees_(std::move(o.trees_)), change_root_memo_(std::move(o.change_root_memo_)), folds_(o.folds_),
      mlocked_(o.mlocked_) {
  if (mlocked_)
    sodium_mlock(seed_.data(), seed_.size());
}

void KeyManager::mlock_seed() {
  if (sodium_init() < 0)
    return;
  sodium_mlock(seed_.data(), seed_.size());
  mlocked_ = true;
}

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

SecretSeed KeyManager::seed_for(uint32_t change, uint32_t address_index) const {
  Seed s{};
  ScopeWipe _s(s);
  if (specie_derive_seed(seed_.data(), account_, change, address_index, s.data()) != 1)
    throw std::runtime_error("KeyManager: derive_seed failed");
  return s;
}

std::string KeyManager::tree_path(uint32_t change, uint32_t index) const {
  return index == 0 ? dir_ + "/tree" + std::to_string(change)
                    : dir_ + "/tree" + std::to_string(change) + "_" + std::to_string(index);
}

XmssTree& KeyManager::tree_for(uint32_t change, uint32_t index) {
  return *load_tree(change, index, true);
}

XmssTree* KeyManager::load_tree(uint32_t change, uint32_t index, bool create_if_missing) {
  const auto akey = std::make_pair(change, index);
  auto it = trees_.find(akey);
  if (it != trees_.end())
    return it->second.get();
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
    auto [ins, ok] = trees_.emplace(akey, std::make_unique<XmssTree>(std::move(*loaded)));
    return ins->second.get();
  }
  if (!create_if_missing)
    return nullptr;
  auto fresh = std::make_unique<XmssTree>(seed_for(change, index));
  persist_tree_state(change, index, fresh->save());
  auto [ins, ok] = trees_.emplace(akey, std::move(fresh));
  return ins->second.get();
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

// Advances an address's cursor to fence, never backward; returns whether it moved.
bool KeyManager::apply_leaf_fence(uint32_t change, uint32_t index, uint64_t fence) {
  XmssTree& t = tree_for(change, index);
  if (fence <= t.cursor())
    return false;
  if (fence >= LEAF_CAPACITY) {
    if (t.cursor() < LEAF_CAPACITY - 1)
      t.skip_to(LEAF_CAPACITY - 1);
    Msg burn{};
    (void)t.sign_at(LEAF_CAPACITY - 1, burn, [](const std::vector<uint8_t>&) {});
  } else {
    t.skip_to(fence);
  }
  persist_tree_state(change, index, t.save());
  return true;
}

OwnerRoot KeyManager::branch_address(uint32_t change) {
  return tree_for(change, 0).root();
}

uint64_t KeyManager::leaves_remaining_at(uint32_t change, uint32_t index) {
  const uint64_t cur = tree_for(change, index).cursor();
  return cur >= LEAF_CAPACITY ? 0 : LEAF_CAPACITY - cur;
}

bool KeyManager::active_receive_at_reserve() {
  const auto* tree = load_tree(0, active_, false);
  return tree && tree->cursor() >= LEAF_CAPACITY - LEAF_RESERVE_R;
}

OwnerRoot KeyManager::active_receive_address(const std::function<void()>& require_receipt, bool request_rotation) {
  while (request_rotation || leaves_remaining_at(0, active_) <= LEAF_RESERVE_R) {
    if (!require_receipt)
      throw std::runtime_error("receive address retirement requires an on-chain receipt");
    require_receipt();
    pregenerate_next();
    ++active_;
    try {
      persist();
    } catch (...) {
      --active_;
      throw;
    }
    request_rotation = false;
  }
  if (!has_root(active_))
    generate(active_);
  return active_root();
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
        m[idx] = owner;
      }
    };
    read_roots(km.roots_);
    read_roots(km.change_roots_);
    if (p != end)
      throw std::runtime_error("KeyManager: trailing bytes in keychain");
  } else {
    km.persist();
  }
  return km;
}

static OwnerRoot keygen_owner(const std::array<uint8_t, 48>& s) {
  return XmssTree::owner_root_for_seed(s);
}

OwnerRoot KeyManager::generate(uint32_t address_index) {
  auto s = seed_for(0, address_index);
  ++folds_;
  OwnerRoot owner = keygen_owner(s);
  sodium_munlock(s.data(), s.size());
  roots_[address_index] = owner;
  persist();
  return owner;
}

OwnerRoot KeyManager::change_root_for(uint32_t change_index) {
  if (auto it = change_roots_.find(change_index); it != change_roots_.end())
    return it->second;
  if (auto it = change_root_memo_.find(change_index); it != change_root_memo_.end())
    return it->second;
  auto s = seed_for(1, change_index);
  ++folds_;
  OwnerRoot owner = keygen_owner(s);
  sodium_munlock(s.data(), s.size());
  change_root_memo_[change_index] = owner;
  return owner;
}

OwnerRoot KeyManager::generate_change(uint32_t change_index) {
  const OwnerRoot owner = change_root_for(change_index);
  change_roots_[change_index] = owner;
  change_root_memo_.erase(change_index);
  persist();
  return owner;
}

uint32_t KeyManager::active_change_index() {
  uint32_t idx = change_active_;
  if (leaves_remaining_at(1, idx) <= LEAF_RESERVE_R)
    idx += 1;
  return idx;
}

KeyManager::ChangePeek KeyManager::peek_change() {
  const uint32_t idx = active_change_index();
  return {change_root_for(idx), 1u, idx};
}

OwnerRoot KeyManager::peek_change_address() {
  return peek_change().owner;
}

OwnerRoot KeyManager::commit_change_address() {
  change_active_ = active_change_index();
  OwnerRoot owner = generate_change(change_active_);
  return owner;
}

bool KeyManager::has_root(uint32_t address_index) const {
  return roots_.count(address_index) != 0;
}

OwnerRoot KeyManager::root(uint32_t address_index) const {
  auto it = roots_.find(address_index);
  if (it == roots_.end())
    throw std::runtime_error("KeyManager: no such root");
  return it->second;
}

std::optional<uint32_t> KeyManager::index_of(const OwnerRoot& owner) const {
  for (const auto& [idx, o] : roots_)
    if (o == owner)
      return idx;
  return std::nullopt;
}

std::optional<std::pair<uint32_t, uint32_t>> KeyManager::locate(const OwnerRoot& owner) const {
  for (const auto& [idx, o] : roots_)
    if (o == owner)
      return std::make_pair(0u, idx);
  for (const auto& [idx, o] : change_roots_)
    if (o == owner)
      return std::make_pair(1u, idx);
  return std::nullopt;
}

std::vector<uint8_t> KeyManager::unsafe_sign_leaf0(const OwnerRoot& owner, const Msg& msg) {
  auto loc = locate(owner);
  if (!loc)
    throw std::runtime_error("KeyManager: unsafe_sign_leaf0 on unknown owner root");
  Seed seed = seed_for(loc->first, loc->second);
  auto sig = wots_sign(seed, msg);
  sodium_munlock(seed.data(), seed.size());
  return sig;
}

OwnerRoot KeyManager::active_root() const {
  return root(active_);
}

OwnerRoot KeyManager::pregenerate_next() {
  uint32_t n = active_ + 1;
  if (has_root(n))
    return root(n);
  return generate(n);
}

std::vector<OwnerRoot> KeyManager::all_roots() const {
  std::vector<OwnerRoot> v;
  for (const auto& [idx, o] : roots_)
    v.push_back(o);
  for (const auto& [idx, o] : change_roots_)
    v.push_back(o);
  return v;
}

std::vector<uint32_t> KeyManager::allocated_indices(uint32_t change) const {
  std::vector<uint32_t> out;
  for (const auto& [idx, o] : allocated_roots(change)) {
    (void)o;
    out.push_back(idx);
  }
  return out;
}

RecoveryResult KeyManager::recover_against(const RecoveryChainView& chain,
                                           uint32_t coinbase_maturity,
                                           int gap_limit) const {
  return specie::wallet::recover(seed_, {account_}, chain, coinbase_maturity, gap_limit);
}

// Fences every cursor, then records recovered roots as signable and persists the keychain.
void KeyManager::adopt_recovered(const RecoveryResult& r) {
  for (const auto& [key, fence] : r.leaf_fence) {
    if (key.account != account_)
      continue;
    // Fences must be applied before any recovered root is recorded, so no signable root ever
    // coexists with a stale cursor.
    apply_leaf_fence(key.change, key.index, fence);
  }

  for (const auto& c : r.spendable) {
    if (c.account != account_)
      continue;
    if (c.change == 0) {
      roots_[c.index] = c.owner;
      if (c.index > active_)
        active_ = c.index;
    } else {
      change_roots_[c.index] = c.owner;
      if (c.index + 1 > change_active_)
        change_active_ = c.index + 1;
    }
  }

  persist();
}

// Exports the roots and active index as a manifest covering the whole leaf range.
KeychainManifest KeyManager::export_manifest(Network net) const {
  KeychainManifest m;
  m.version = 1;
  m.net = net;
  m.account = account_;
  m.active_index = active_;
  m.range_lo = 0;
  m.range_hi = (1ull << 16);
  for (const auto& [idx, owner] : roots_) {
    ManifestRoot r;
    r.index = idx;
    r.owner = owner;
    m.roots.push_back(r);
  }
  return m;
}

}
