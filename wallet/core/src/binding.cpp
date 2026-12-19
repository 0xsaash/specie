// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Bind-once signing: the durable freeze that keeps a one-time key from signing two messages.
// BindOnceSigner records, per leaf path, the digest it signed and the replay blob that rebuilds the
// transaction, and persists that binding before any signature is released. A bound path can only be
// re-signed with the same digest, which reproduces the identical signature.
// The store (bindings.dat) is seed-fingerprinted and protected by a seed-keyed MAC; a store that is
// unreadable, tampered or from another seed is refused rather than treated as empty.
// Also defines the ReplayBlob wire encoding and per-address leaf allocation within a device's range.

#include "specie/wallet/binding.h"

#include <algorithm>
#include <cstring>
#include <filesystem>
#include <stdexcept>
#include <system_error>

#include "specie/wallet/address.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/secure_wipe.h"
#include "specie/wallet/sha256.h"
#include "specie/wallet/wallet_mac.h"

namespace specie::wallet {

namespace {

constexpr char MAGIC[8] = {'S', 'P', 'C', 'B', 'I', 'N', 'D', 'F'};

std::array<uint8_t, 32> store_fingerprint(const std::function<Seed(const Path&)>& seed_for) {
  Seed s = seed_for(Path{0, 0, 0});
  ScopeWipe _s(s);
  std::vector<uint8_t> pre = {'S', 'P', 'C', 'B', 'I', 'N', 'D', 'F', 'P'};
  pre.insert(pre.end(), s.begin(), s.end());
  ScopeWipe _pre(pre);
  return sha256(pre);
}

void put_u32(std::vector<uint8_t>& v, uint32_t x) {
  for (int i = 0; i < 4; i++)
    v.push_back(uint8_t(x >> (8 * i)));
}
void put_u64(std::vector<uint8_t>& v, uint64_t x) {
  for (int i = 0; i < 8; i++)
    v.push_back(uint8_t(x >> (8 * i)));
}
uint32_t get_u32(const uint8_t* p) {
  uint32_t x = 0;
  for (int i = 0; i < 4; i++)
    x |= uint32_t(p[i]) << (8 * i);
  return x;
}
uint64_t get_u64(const uint8_t* p) {
  uint64_t x = 0;
  for (int i = 0; i < 8; i++)
    x |= uint64_t(p[i]) << (8 * i);
  return x;
}

}

// Classifies a binding store as absent, unreadable, foreign, or belonging to this seed.
SeedStoreMatch binding_store_seed_matches(const std::string& path, const std::function<Seed(const Path&)>& seed_for) {
  if (path.empty())
    return SeedStoreMatch::Absent;
  std::error_code ec;
  const auto type = std::filesystem::symlink_status(path, ec).type();
  if (type == std::filesystem::file_type::not_found)
    return SeedStoreMatch::Absent;
  std::vector<uint8_t> buf;
  if (type != std::filesystem::file_type::regular || !read_file(path, buf) ||
      buf.size() < sizeof(MAGIC) + 32 + WALLET_MAC_LEN || std::memcmp(buf.data(), MAGIC, sizeof(MAGIC)) != 0)
    return SeedStoreMatch::Unreadable;
  const bool fingerprint_matches = std::memcmp(buf.data() + sizeof(MAGIC), store_fingerprint(seed_for).data(), 32) == 0;
  if (wallet_mac_verify_strip(buf, seed_for))
    return fingerprint_matches ? SeedStoreMatch::Match : SeedStoreMatch::Unreadable;
  return fingerprint_matches ? SeedStoreMatch::Unreadable : SeedStoreMatch::Foreign;
}

// Encodes the replay blob in the frozen wire order shared with the node transaction.
std::vector<uint8_t> ReplayBlob::serialize() const {
  std::vector<uint8_t> v;
  v.push_back(version);
  put_u32(v, network_id);
  put_u32(v, fork_id);
  put_u64(v, fee_max);
  put_u64(v, expiry_height);
  if (version == 2) {
    v.insert(v.end(), chain_id.begin(), chain_id.end());
    put_u64(v, a_lock);
    put_u32(v, mint_selector);
    v.insert(v.end(), dest.begin(), dest.end());
    v.insert(v.end(), nonce.begin(), nonce.end());
  }
  v.push_back(uint8_t(inputs.size()));
  for (const auto& c : inputs)
    v.insert(v.end(), c.begin(), c.end());
  v.push_back(uint8_t(outputs.size()));
  for (size_t j = 0; j < outputs.size(); j++) {
    v.insert(v.end(), outputs[j].owner.begin(), outputs[j].owner.end());
    v.insert(v.end(), outputs[j].salt.begin(), outputs[j].salt.end());
    if (j + 1 != outputs.size())
      put_u64(v, outputs[j].amount);
  }
  return v;
}

// Decodes a replay blob, rejecting out-of-range values and trailing bytes.
std::optional<ReplayBlob> ReplayBlob::deserialize(const std::vector<uint8_t>& b) {
  ReplayBlob r;
  size_t p = 0;
  auto need = [&](size_t n) { return p + n <= b.size(); };
  if (!need(1 + 4 + 4 + 8 + 8 + 1))
    return std::nullopt;
  r.version = b[p];
  if (r.version != 1 && r.version != TX_VERSION_V2)
    return std::nullopt;
  p += 1;
  r.network_id = get_u32(&b[p]);
  p += 4;
  r.fork_id = get_u32(&b[p]);
  p += 4;
  r.fee_max = get_u64(&b[p]);
  p += 8;
  if (r.fee_max > uint64_t(A_MAX))
    return std::nullopt;
  r.expiry_height = get_u64(&b[p]);
  p += 8;
  if (r.expiry_height > uint64_t(A_MAX))
    return std::nullopt;
  if (r.version == 2) {
    if (!need(48 + 8 + 4 + 48 + 48))
      return std::nullopt;
    std::memcpy(r.chain_id.data(), &b[p], 48);
    p += 48;
    r.a_lock = get_u64(&b[p]);
    p += 8;
    if (r.a_lock > uint64_t(A_MAX))
      return std::nullopt;
    r.mint_selector = get_u32(&b[p]);
    p += 4;
    std::memcpy(r.dest.data(), &b[p], 48);
    p += 48;
    std::memcpy(r.nonce.data(), &b[p], 48);
    p += 48;
    if (r.mint_selector >= WORD_FIELD_PRIME || !canonical_word(r.chain_id) || !canonical_word(r.dest) ||
        !canonical_word(r.nonce))
      return std::nullopt;
  }
  if (!need(1))
    return std::nullopt;
  const uint8_t n_in = b[p];
  p += 1;
  for (uint8_t i = 0; i < n_in; i++) {
    if (!need(48))
      return std::nullopt;
    Hash c{};
    std::memcpy(c.data(), &b[p], 48);
    p += 48;
    if (!canonical_word(c))
      return std::nullopt;
    r.inputs.push_back(c);
  }
  if (!need(1))
    return std::nullopt;
  const uint8_t n_out = b[p];
  p += 1;
  for (uint8_t j = 0; j < n_out; j++) {
    if (!need(48 + 48))
      return std::nullopt;
    TxOut o;
    std::memcpy(o.owner.data(), &b[p], 48);
    p += 48;
    std::memcpy(o.salt.data(), &b[p], 48);
    p += 48;
    if (!canonical_word(o.owner) || !canonical_word(o.salt))
      return std::nullopt;
    if (j + 1 != n_out) {
      if (!need(8))
        return std::nullopt;
      o.amount = get_u64(&b[p]);
      p += 8;
      if (o.amount > uint64_t(A_MAX))
        return std::nullopt;
    }
    r.outputs.push_back(o);
  }
  if (p != b.size())
    return std::nullopt;
  return r;
}

bool ReplayBlob::operator==(const ReplayBlob& o) const {
  if (version != o.version || network_id != o.network_id || fork_id != o.fork_id || fee_max != o.fee_max ||
      expiry_height != o.expiry_height)
    return false;
  if (version == 2 && (chain_id != o.chain_id || a_lock != o.a_lock || mint_selector != o.mint_selector ||
                       dest != o.dest || nonce != o.nonce))
    return false;
  if (inputs != o.inputs)
    return false;
  if (outputs.size() != o.outputs.size())
    return false;
  for (size_t j = 0; j < outputs.size(); j++) {
    if (outputs[j].owner != o.outputs[j].owner || outputs[j].salt != o.outputs[j].salt)
      return false;
    if (j + 1 != outputs.size() && outputs[j].amount != o.outputs[j].amount)
      return false;
  }
  return true;
}

BindOnceSigner::BindOnceSigner(std::function<Seed(const Path&)> seed_for, std::string store_path)
    : seed_for_(std::move(seed_for)), store_path_(std::move(store_path)) {
  load();
}

std::optional<Msg> BindOnceSigner::is_bound(const Path& p) const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  auto it = map_.find(p);
  if (it == map_.end())
    return std::nullopt;
  return it->second.dig;
}

std::map<Path, Binding> BindOnceSigner::bindings() const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  return map_;
}

std::optional<ReplayBlob> BindOnceSigner::replay_of(const Path& p) const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  auto it = map_.find(p);
  if (it == map_.end())
    return std::nullopt;
  return it->second.replay;
}

void BindOnceSigner::set_tree_provider(
    std::function<XmssTree&(uint32_t, uint32_t)> tree_for,
    std::function<void(uint32_t, uint32_t, const std::vector<uint8_t>&)> persist_state,
    std::function<OwnerRoot(uint32_t, uint32_t)> owner_for) {
  owner_for_ = std::move(owner_for);
  tree_for_ = std::move(tree_for);
  persist_state_ = std::move(persist_state);
}

OwnerRoot BindOnceSigner::expected_owner(const Path& p) const {
  if (owner_for_)
    return owner_for_(p.change, p.index);
  Seed seed = seed_for_(Path{p.change, p.index, 0});
  ScopeWipe wipe(seed);
  return XmssTree::owner_root_for_seed(seed);
}

void BindOnceSigner::set_device(std::string device_id, std::function<std::vector<RangeRecord>()> ranges_for) {
  device_id_ = std::move(device_id);
  ranges_for_ = std::move(ranges_for);
}

void BindOnceSigner::freeze_conflicts(const std::set<uint32_t>& branches,
                                      const std::set<std::pair<uint32_t, uint32_t>>& owners) {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  frozen_branches_.insert(branches.begin(), branches.end());
  frozen_owners_.insert(owners.begin(), owners.end());
  // Keep the live freeze on I/O failure. A retry must persist it before publishing the merge.
  persist();
}

std::set<uint32_t> BindOnceSigner::frozen_branches() const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  return frozen_branches_;
}

bool BindOnceSigner::owner_conflicted(uint32_t change, uint32_t index) const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  return frozen_owners_.count({change, index}) != 0;
}

void BindOnceSigner::require_unfrozen(uint32_t change, uint32_t index) const {
  if (storage_failed_)
    throw std::runtime_error("signer storage write failed; reopen the wallet before signing");
  if (frozen_branches_.count(change))
    throw NoLeafRange();
  if (frozen_owners_.count({change, index}))
    throw std::runtime_error("VAULT_BINDING_CONFLICT: signing is frozen for this address");
}

// Returns the next unused leaf for an address within this device's enrolled range.
uint64_t BindOnceSigner::next_leaf_for(uint32_t change, uint32_t index) const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  require_unfrozen(change, index);
  if (!tree_for_)
    throw CursorUnavailable();

  std::vector<LeafRange> candidates{LeafRange{0, LEAF_CAPACITY}};
  if (ranges_for_) {
    const std::vector<RangeRecord> claims = ranges_for_();
    candidates = effective_ranges(claims, device_id_, change);
    if (candidates.empty())
      (void)range_for(claims, device_id_, change);
    if (candidates.empty())
      throw LeafRangeExhausted();
  }
  for (const LeafRange& r : candidates) {
    const bool whole_tree = (r.lo == 0 && r.hi == LEAF_CAPACITY);
    const uint64_t handle_cursor =
        std::max<uint64_t>(tree_for_(change, index).cursor(), floor_for_ ? floor_for_(change, index, whole_tree) : 0);
    std::optional<uint64_t> highest_bound;
    for (const auto& [path, b] : map_) {
      (void)b;
      if (path.change != change || path.index != index)
        continue;
      if (path.leaf < r.lo || path.leaf >= r.hi)
        continue;
      if (!highest_bound || path.leaf > *highest_bound)
        highest_bound = path.leaf;
    }
    const uint64_t cand = std::max<uint64_t>({r.lo, highest_bound ? *highest_bound + 1 : 0, handle_cursor});
    if (cand < r.hi)
      return next_leaf(r, highest_bound, handle_cursor);
  }
  throw LeafRangeExhausted();
}

bool BindOnceSigner::is_address_used(uint32_t change, uint32_t index) const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  for (const auto& [path, b] : map_) {
    (void)b;
    if (path.change == change && path.index == index)
      return true;
  }
  return false;
}

static void validate_replay(const ReplayBlob& replay) {
  if (replay.version != 1 && replay.version != 2)
    throw UnbindableVersion();
  // The binding must still be readable after restart, before this leaf is consumed.
  if (replay.inputs.size() > UINT8_MAX || replay.outputs.size() > UINT8_MAX ||
      !ReplayBlob::deserialize(replay.serialize()))
    throw std::invalid_argument("bind_and_sign: invalid replay record");
}

void BindOnceSigner::require_fresh() const {
  if (!fresh_ || !fresh_())
    throw StaleFreshness();
}

static void require_spend_leaf(uint64_t leaf, bool sweeping_out) {
  if (leaf >= DISASTER_LEAF_BEGIN)
    throw DisasterLeafReserved();
  if (leaf >= SWEEP_LEAF_BEGIN && !sweeping_out)
    throw AddressSweepOnly();
}

std::vector<uint8_t> BindOnceSigner::bind_and_sign(const Path& p, const Msg& dig, const ReplayBlob& replay) {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  require_unfrozen(p.change, p.index);
  const auto it = map_.find(p);
  if (it != map_.end()) {
    if (it->second.dig != dig)
      throw AlreadyBoundToOther(it->second.dig);
    return regenerate_(p, dig);
  }
  const auto leaf = next_leaf_for(p.change, p.index);
  if (p.leaf < leaf)
    throw LeafBehindCursor(p.leaf, leaf);
  if (p.leaf != leaf)
    throw std::runtime_error("requested leaf differs from the next assigned leaf");
  require_spend_leaf(leaf, false);
  require_fresh();
  validate_replay(replay);
  return sign_new(p, dig, replay);
}

std::vector<std::vector<uint8_t>> BindOnceSigner::bind_inputs(
    const std::vector<std::pair<uint32_t, uint32_t>>& addresses,
    const Msg& dig,
    const ReplayBlob& replay,
    std::optional<uint32_t> sweep_change_index) {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  validate_replay(replay);
  if (addresses.size() != replay.inputs.size())
    throw std::invalid_argument("signer input count differs from replay");
  std::map<std::pair<uint32_t, uint32_t>, Path> paths;
  if (sweep_change_index) {
    const auto target = expected_owner({1, *sweep_change_index, 0});
    if (replay.version != 1 || replay.outputs.empty() ||
        !std::all_of(replay.outputs.begin(), replay.outputs.end(), [&](const auto& out) {
          return out.owner == target;
        }))
      throw AddressSweepOnly();
  }
  for (const auto& address : addresses) {
    if (paths.count(address))
      continue;
    const auto [change, index] = address;
    const auto leaf = next_leaf_for(change, index);
    require_spend_leaf(leaf, sweep_change_index && !(change == 1 && index == *sweep_change_index));
    paths.emplace(address, Path{change, index, uint32_t(leaf)});
  }
  if (!paths.empty())
    require_fresh();
  std::vector<std::vector<uint8_t>> signatures;
  std::map<Path, size_t> signed_inputs;
  for (const auto& address : addresses) {
    const auto& path = paths.at(address);
    const auto [it, first] = signed_inputs.emplace(path, signatures.size());
    signatures.push_back(first ? sign_new(path, dig, replay) : signatures[it->second]);
  }
  return signatures;
}

std::vector<uint8_t> BindOnceSigner::sign_new(const Path& p, const Msg& dig, const ReplayBlob& replay) {
  const OwnerRoot owner = expected_owner(p);
  if (!map_.emplace(p, Binding{dig, replay}).second)
    throw std::runtime_error("selected signing leaf is already bound");
  bool write_started = false;
  try {
    XmssTree& tree = tree_for_(p.change, p.index);
    auto sig = tree.sign_at(
        p.leaf,
        dig,
        [&](const std::vector<uint8_t>& state) {
          write_started = true;
          storage_failed_ = true;
          persist();
          persist_state_(p.change, p.index, state);
          storage_failed_ = false;
        },
        owner);
    sig_cache_[p] = sig;
    return sig;
  } catch (...) {
    // A failed write may already have renamed the binding file. Preserve the record until reload.
    if (!write_started)
      map_.erase(p);
    throw;
  }
}

std::vector<uint8_t> BindOnceSigner::regenerate_(const Path& p, const Msg& dig) const {
  if (!tree_for_)
    throw CursorUnavailable();
  auto cached = sig_cache_.find(p);
  if (cached != sig_cache_.end()) {
    const auto owner = expected_owner(p);
    try {
      verify_signed_leaf(owner, dig, p.leaf, cached->second, cached->second.size());
    } catch (...) {
      sig_cache_.erase(cached);
      throw;
    }
    return cached->second;
  }
  Seed rseed = seed_for_(Path{p.change, p.index, 0});
  ScopeWipe _r(rseed);
  XmssTree replay_tree(rseed);
  auto sig = replay_tree.sign_at(p.leaf, dig, [](const std::vector<uint8_t>&) {}, expected_owner(p));
  sig_cache_[p] = sig;
  return sig;
}

// Reproduces the byte-identical signature for an already-bound path.
std::vector<uint8_t> BindOnceSigner::resign(const Path& p) const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  require_unfrozen(p.change, p.index);
  auto it = map_.find(p);
  if (it == map_.end())
    throw Unbound();
  return regenerate_(p, it->second.dig);
}

// Merges incoming bindings by set union without overwriting local ones; returns the count added.
size_t BindOnceSigner::adopt_bindings(const std::map<Path, Binding>& incoming) {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  size_t added = 0;
  for (const auto& [path, b] : incoming)
    if (map_.emplace(path, b).second)
      ++added;
  if (added)
    persist();
  return added;
}

void BindOnceSigner::persist() const {
  if (store_path_.empty())
    return;
  std::vector<uint8_t> v(MAGIC, MAGIC + 8);
  const auto fp = store_fingerprint(seed_for_);
  v.insert(v.end(), fp.begin(), fp.end());
  put_u32(v, uint32_t(map_.size()));
  for (const auto& [path, b] : map_) {
    put_u32(v, path.change);
    put_u32(v, path.index);
    put_u32(v, path.leaf);
    v.insert(v.end(), b.dig.begin(), b.dig.end());
    const std::vector<uint8_t> rb = b.replay.serialize();
    put_u32(v, uint32_t(rb.size()));
    v.insert(v.end(), rb.begin(), rb.end());
  }
  // Vault conflict freezes (normally empty): frozen branches, then frozen (branch, index) owners.
  put_u32(v, uint32_t(frozen_branches_.size()));
  for (uint32_t branch : frozen_branches_)
    put_u32(v, branch);
  put_u32(v, uint32_t(frozen_owners_.size()));
  for (const auto& [branch, index] : frozen_owners_) {
    put_u32(v, branch);
    put_u32(v, index);
  }
  wallet_mac_append(v, seed_for_);
  atomic_write(store_path_, v);
}

void BindOnceSigner::load() {
  map_.clear();
  if (store_path_.empty())
    return;
  std::vector<uint8_t> raw;
  const ReadStatus rs = read_file_status(store_path_, raw);
  if (rs == ReadStatus::Absent)
    return;
  // An unreadable store must fail closed: an empty map would unfreeze every already-signed key.
  if (rs == ReadStatus::Unreadable)
    throw std::runtime_error("BindOnceSigner: bindings.dat exists but is UNREADABLE (a symlink, a permission "
                             "denial, or a non-file at the path) — refusing to start with an EMPTY binding map "
                             "over it (that would unfreeze every already-signed one-time key). Restore the real file.");
  if (!wallet_mac_verify_strip(raw, seed_for_))
    throw std::runtime_error("BindOnceSigner: binding store failed its keyed MAC — tampered, corrupt, or "
                             "written by a different seed; refusing to load it as this wallet's one-time-key freeze");
  if (raw.size() < 8 + 32 + 4 || std::memcmp(raw.data(), MAGIC, 8) != 0)
    throw std::runtime_error("BindOnceSigner: corrupt binding store (magic/size)");
  const uint8_t* p = raw.data() + 8;
  const uint8_t* end = raw.data() + raw.size();
  if (std::memcmp(p, store_fingerprint(seed_for_).data(), 32) != 0)
    throw std::runtime_error("BindOnceSigner: binding store seed-fingerprint mismatch — this "
                             "bindings.dat belongs to a different seed (or is corrupt); refusing to load it as this "
                             "wallet's one-time-key freeze");
  p += 32;
  uint32_t n = get_u32(p);
  p += 4;
  for (uint32_t i = 0; i < n; i++) {
    if (size_t(end - p) < 12 + 48 + 4)
      throw std::runtime_error("BindOnceSigner: truncated binding store");
    Path path;
    path.change = get_u32(p);
    p += 4;
    path.index = get_u32(p);
    p += 4;
    path.leaf = get_u32(p);
    p += 4;
    Binding b;
    std::memcpy(b.dig.data(), p, 48);
    p += 48;
    uint32_t rblen = get_u32(p);
    p += 4;
    if (size_t(end - p) < rblen)
      throw std::runtime_error("BindOnceSigner: truncated replay blob");
    auto rb = ReplayBlob::deserialize(std::vector<uint8_t>(p, p + rblen));
    if (!rb)
      throw std::runtime_error("BindOnceSigner: malformed replay blob");
    b.replay = *rb;
    p += rblen;
    if (!map_.emplace(path, std::move(b)).second)
      throw std::runtime_error("BindOnceSigner: duplicate signing path");
  }
  auto read_word = [&]() {
    if (end - p < 4)
      throw std::runtime_error("BindOnceSigner: truncated vault conflict record");
    const auto word = get_u32(p);
    p += 4;
    return word;
  };
  for (uint32_t nbranch = read_word(); nbranch; --nbranch)
    frozen_branches_.insert(read_word());
  for (uint32_t nowner = read_word(); nowner; --nowner) {
    const auto branch = read_word();
    frozen_owners_.emplace(branch, read_word());
  }
  if (p != end)
    throw std::runtime_error("BindOnceSigner: unexpected data in binding store");
}

}
