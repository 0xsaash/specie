// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Local binding storage, seed identification, and the portable unsigned replay encoding.
#include "binding_record.hpp"
#include "specie/wallet/address.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/secure_wipe.h"
#include "specie/wallet/sha256.h"
#include "specie/wallet/wallet_mac.h"

#include <algorithm>
#include <cstring>
#include <filesystem>
#include <stdexcept>

namespace specie::wallet {
namespace {

constexpr char MAGIC[8] = {'S', 'P', 'C', 'B', 'I', 'N', 'D', 'E'};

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
  if (inputs.size() > MAX_INPUTS || outputs.size() > MAX_OUTPUTS)
    throw std::invalid_argument("replay exceeds the wallet transaction input or output limit");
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
  if (n_in > MAX_INPUTS)
    return std::nullopt;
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
  if (n_out > MAX_OUTPUTS)
    return std::nullopt;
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

static constexpr uint8_t HAS_PAYMENT_REQUEST = 0x80;
static constexpr uint8_t HAS_DELEGATED_CHARGE = 0x40;
static_assert(MAX_INPUTS < HAS_DELEGATED_CHARGE);

void validate_input_slots(const Binding& binding) {
  const auto& slots = binding.input_slots;
  if (binding.request && binding.request->charge &&
      (!binding.request->charge->units || !binding.request->charge->reserved_at))
    throw std::invalid_argument("invalid delegated charge in binding");
  if (!slots.empty() && (slots.size() != binding.replay.inputs.size() || slots.size() > MAX_INPUTS))
    throw std::invalid_argument("invalid input placement count in binding");
}

void append_binding_record(std::vector<uint8_t>& out, const Binding& binding) {
  const auto& slots = binding.input_slots;
  validate_input_slots(binding);
  out.insert(out.end(), binding.dig.begin(), binding.dig.end());
  auto encoded = binding.replay.serialize();
  ScopeWipe wipe_encoded(encoded);
  put_u32(out, uint32_t(encoded.size()));
  out.insert(out.end(), encoded.begin(), encoded.end());
  const bool charged = binding.request && binding.request->charge;
  out.push_back(uint8_t(slots.size()) | (binding.request ? HAS_PAYMENT_REQUEST : 0) |
                (charged ? HAS_DELEGATED_CHARGE : 0));
  for (const auto slot : slots)
    put_u32(out, slot);
  if (binding.request) {
    out.insert(out.end(), binding.request->id.begin(), binding.request->id.end());
    out.insert(out.end(), binding.request->terms.begin(), binding.request->terms.end());
    if (charged) {
      put_u64(out, binding.request->charge->units);
      put_u64(out, binding.request->charge->reserved_at);
    }
  }
}

std::optional<Binding> read_binding_record(const uint8_t*& cursor, const uint8_t* end) {
  const auto* p = cursor;
  Binding binding;
  if (size_t(end - p) < binding.dig.size() + 4)
    return std::nullopt;
  std::copy_n(p, binding.dig.size(), binding.dig.begin());
  p += binding.dig.size();
  const auto size = get_u32(p);
  p += 4;
  if (size_t(end - p) <= size)
    return std::nullopt;
  auto replay = ReplayBlob::deserialize(std::vector<uint8_t>(p, p + size));
  if (!replay)
    return std::nullopt;
  p += size;
  const auto tag = *p++;
  const bool charged = tag & HAS_DELEGATED_CHARGE;
  if (charged && !(tag & HAS_PAYMENT_REQUEST))
    return std::nullopt;
  const size_t count = tag & ~(HAS_PAYMENT_REQUEST | HAS_DELEGATED_CHARGE);
  if (count > MAX_INPUTS || (count && count != replay->inputs.size()) || size_t(end - p) < size_t(count) * 4)
    return std::nullopt;
  binding.replay = std::move(*replay);
  for (size_t i = 0; i < count; ++i) {
    binding.input_slots.push_back(get_u32(p));
    p += 4;
  }
  if (tag & HAS_PAYMENT_REQUEST) {
    PaymentRequest request;
    if (size_t(end - p) < request.id.size() + request.terms.size())
      return std::nullopt;
    std::copy_n(p, request.id.size(), request.id.begin());
    p += request.id.size();
    std::copy_n(p, request.terms.size(), request.terms.begin());
    p += request.terms.size();
    if (charged) {
      if (end - p < 16)
        return std::nullopt;
      request.charge = DelegatedCharge{get_u64(p), get_u64(p + 8)};
      if (!request.charge->units || !request.charge->reserved_at)
        return std::nullopt;
      p += 16;
    }
    binding.request = request;
  }
  cursor = p;
  return binding;
}

void append_signing_freezes(std::vector<uint8_t>& out, const SigningFreezes& freezes) {
  if (!freezes.valid())
    throw std::invalid_argument("invalid frozen wallet branch or address");
  put_u32(out, uint32_t(freezes.branches.size()));
  for (auto branch : freezes.branches) {
    put_u32(out, branch);
  }
  put_u32(out, uint32_t(freezes.owners.size()));
  for (const auto& [branch, index] : freezes.owners) {
    put_u32(out, branch);
    put_u32(out, index);
  }
}

std::optional<SigningFreezes> read_signing_freezes(const uint8_t*& cursor, const uint8_t* end) {
  auto p = cursor;
  auto word = [&]() {
    const auto v = get_u32(p);
    p += 4;
    return v;
  };
  SigningFreezes freezes;
  if (end - p < 4)
    return std::nullopt;
  const auto branches = word();
  if (branches > 2 || size_t(end - p) < 4 * (branches + 1))
    return std::nullopt;
  for (uint32_t i = 0; i < branches; ++i) {
    const auto branch = word();
    if (branch > 1 || !freezes.branches.insert(branch).second)
      return std::nullopt;
  }
  const auto owners = word();
  if (owners > size_t(end - p) / 8)
    return std::nullopt;
  for (uint32_t i = 0; i < owners; ++i) {
    const auto branch = word();
    const auto index = word();
    if (branch > 1 || !freezes.owners.emplace(branch, index).second)
      return std::nullopt;
  }
  cursor = p;
  return freezes;
}

static void append_journal(std::vector<uint8_t>& v,
                           const std::map<Path, Binding>& bindings,
                           const SigningFreezes& freezes,
                           const RecoveryLeafMap& leaves) {
  if (bindings.size() > UINT32_MAX)
    throw std::length_error("too many journal bindings");
  put_u32(v, uint32_t(bindings.size()));
  for (const auto& [path, b] : bindings) {
    put_u32(v, path.change);
    put_u32(v, path.index);
    put_u32(v, path.leaf);
    append_binding_record(v, b);
  }
  append_signing_freezes(v, freezes);
  append_recovery_leaves(v, leaves);
}

void SigningJournalSnapshot::append_to(std::vector<uint8_t>& bytes) const {
  append_journal(bytes, bindings, freezes, recovery_leaves);
}

SigningJournalSnapshot decode_signing_journal(std::span<const uint8_t> body) {
  SigningJournalSnapshot journal;
  if (body.size() < 4)
    throw std::runtime_error("BindOnceSigner: cannot open encrypted signing journal");
  auto p = body.data();
  const auto end = p + body.size();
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
    auto binding = read_binding_record(p, end);
    if (!path.valid() || !binding)
      throw std::runtime_error("BindOnceSigner: malformed binding record");
    if (!journal.bindings.emplace(path, std::move(*binding)).second)
      throw std::runtime_error("BindOnceSigner: duplicate signing path");
  }
  auto freezes = read_signing_freezes(p, end);
  if (!freezes)
    throw std::runtime_error("BindOnceSigner: malformed vault conflict record");
  journal.freezes = std::move(*freezes);
  auto leaves = read_recovery_leaves(p, end);
  if (!leaves)
    throw std::runtime_error("BindOnceSigner: invalid recovery leaf records");
  journal.recovery_leaves = std::move(*leaves);
  for (const auto& entry : journal.bindings)
    record_recovery_path(journal.recovery_leaves, entry.first);
  return journal;
}

void BindOnceSigner::persist() const {
  persist_records(map_, recovery_leaves_, std::nullopt);
}

void BindOnceSigner::persist_records(const std::map<Path, Binding>& bindings,
                                     const RecoveryLeafMap& leaves,
                                     std::optional<RecoveryHash> new_coverage,
                                     bool clear_coverage) const {
  if (store_path_.empty())
    return;
  std::vector<uint8_t> header(MAGIC, MAGIC + sizeof(MAGIC));
  const auto fp = store_fingerprint(seed_for_);
  header.insert(header.end(), fp.begin(), fp.end());
  std::vector<uint8_t> v;
  ScopeWipe wipe(v);
  append_journal(v, bindings, freezes_, leaves);
  const auto sealed = wallet_seal(v, seed_for_, header);
  header.insert(header.end(), sealed.begin(), sealed.end());
  wallet_mac_append(header, seed_for_);
  if (recovery_journal_)
    recovery_journal_->commit(store_path_, header, new_coverage, clear_coverage);
  else
    atomic_write(store_path_, header);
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
  const std::vector<uint8_t> header(raw.cbegin(), raw.cbegin() + (p - raw.data()));
  const std::vector<uint8_t> sealed(p, end);
  auto body = wallet_open(sealed, seed_for_, header);
  if (!body)
    throw std::runtime_error("BindOnceSigner: cannot open encrypted signing journal");
  ScopeWipe wipe(*body);
  auto journal = decode_signing_journal(*body);
  map_ = std::move(journal.bindings);
  freezes_ = std::move(journal.freezes);
  recovery_leaves_ = std::move(journal.recovery_leaves);
}
}
