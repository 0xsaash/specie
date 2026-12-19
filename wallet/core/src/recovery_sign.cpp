// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#include "binding_record.hpp"
#include "specie/wallet/address.h"
#include "specie/wallet/abi.h"
#include "specie/wallet/secure_wipe.h"
#include "specie/wallet/sha256.h"
#include "specie/wallet/tx_sign.h"
#include <algorithm>
#include <sodium.h>

namespace specie::wallet {
namespace {
using Bytes = std::vector<uint8_t>;
void append_integer(Bytes& bytes, uint64_t value) {
  for (unsigned shift = 0; shift < 64; shift += 8)
    bytes.push_back(uint8_t(value >> shift));
}

RecoveryHash review_terms(const Tx& tx, const Msg& digest, uint64_t tip) {
  Bytes terms(digest.begin(), digest.end());
  append_integer(terms, tip);
  append_integer(terms, tx.inputs.size());
  for (const auto& input : tx.inputs) {
    if (!input.coin.slot)
      throw std::invalid_argument("RECOVERY_INPUT_INVALID: a placed input is required");
    append_integer(terms, *input.coin.slot);
    append_integer(terms, input.coin.amount);
    terms.insert(terms.end(), input.coin.commitment.begin(), input.coin.commitment.end());
  }
  for (const auto& output : tx.outputs)
    append_integer(terms, output.amount);
  return sha256(terms);
}

}

uint32_t sample_recovery_leaf(const RecoveryLeafSet& used) {
  const size_t count = used.size() - used.count();
  if (!count)
    throw std::runtime_error("RECOVERY_BAND_EXHAUSTED: the source has no available disaster leaves");
  if (sodium_init() < 0)
    throw std::runtime_error("recovery randomness unavailable");
  uint32_t rank = randombytes_uniform(uint32_t(count));
  for (size_t i = 0; i < used.size(); ++i)
    if (!used.test(i) && rank-- == 0)
      return uint32_t(DISASTER_LEAF_BEGIN + i);
  throw std::logic_error("inconsistent recovery bitmap");
}

RecoveryHash recovery_coverage(const RecoveryLeafMap& leaves, const std::map<Path, Binding>& bindings) {
  Bytes bytes{'S', 'P', 'C', 'R', 'C', 'O', 'V', '1'};
  append_integer(bytes, leaves.size());
  append_recovery_leaves(bytes, leaves);
  for (const auto& [p, b] : bindings) {
    if (p.leaf < DISASTER_LEAF_BEGIN)
      continue;
    append_integer(bytes, p.change);
    append_integer(bytes, p.index);
    append_integer(bytes, p.leaf);
    bytes.insert(bytes.end(), b.dig.begin(), b.dig.end());
  }
  return sha256(bytes);
}

RecoveryApproval RecoveryOperator::confirmed(const BindOnceSigner* signer,
                                             RecoveryUse use,
                                             const Tx& tx,
                                             const Hash& digest,
                                             uint64_t tip,
                                             const RecoveryHash& request) {
  if (use == RecoveryUse::Unverified)
    throw std::runtime_error("RECOVERY_JOURNAL_UNVERIFIED: a durable recovery journal is required");
  return RecoveryApproval(signer, use, review_terms(tx, digest, tip), request);
}

RecoveryUse BindOnceSigner::recovery_use() const {
  std::lock_guard lock(mu_);
  if (!recovery_destination_ || !recovery_journal_ || storage_failed_ || freezes_pending_)
    return RecoveryUse::Unverified;
  recovery_journal_->verify(store_path_);
  if (const auto& previous = recovery_journal_->coverage())
    return *previous == recovery_coverage(recovery_leaves_, map_) ? RecoveryUse::Resume : RecoveryUse::BlindRepeat;
  return recovery_leaves_.empty() ? RecoveryUse::First : RecoveryUse::BlindRepeat;
}

std::vector<uint8_t> BindOnceSigner::sign_bound_recovery(const Path& path) const {
  const auto& binding = map_.at(path);
  const auto evidence = recovery_leaves_.find({path.change, path.index});
  if (!recovery_destination_ || !permits_replay(path, binding.replay))
    throw std::runtime_error("RECOVERY_ONLY: replay requires a recorded recovery batch to the fixed destination");
  if (evidence == recovery_leaves_.end() || !evidence->second.test(path.leaf - DISASTER_LEAF_BEGIN))
    throw std::runtime_error("RECOVERY_BINDING_REQUIRED: a durable recovery reservation is required");
  require_unfrozen(path.change, path.index);
  const auto verify_journal = [&] {
    if (recovery_journal_)
      recovery_journal_->verify(store_path_);
  };
  verify_journal();
  const auto owner = expected_owner(path);
  if (owner == *recovery_destination_)
    throw std::runtime_error("RECOVERY_DESTINATION_OWNED: source and destination coincide");
  if (auto cached = checked_cached_signature(path, binding.dig, owner)) {
    verify_journal();
    return *cached;
  }
  auto seed = seed_for_({path.change, path.index, 0});
  ScopeWipe wipe(seed);
  std::vector<uint8_t> signature;
  if (recovery_backend_) {
    signature = recovery_backend_(ReservedRecoveryLeaf(seed, binding.dig, path.leaf));
    verify_signed_leaf(owner, binding.dig, path.leaf, signature, signature.size());
  } else {
    XmssTree tree(seed);
    signature = tree.sign_at(path.leaf, binding.dig, [&](const auto&) { verify_journal(); }, owner);
  }
  verify_journal();
  sig_cache_[path] = signature;
  return signature;
}

SignedTx BindOnceSigner::sign_recovery_leaf(const Tx& tx,
                                            KeyManager& km,
                                            const TxDigester& digest,
                                            uint64_t tip,
                                            RecoveryApproval&& approval) {
  std::lock_guard lock(mu_);
  if (std::exchange(approval.signer_, nullptr) != this)
    throw std::runtime_error("RECOVERY_APPROVAL_REQUIRED: obtain a new operator confirmation for this batch");
  if (!recovery_destination_)
    throw std::runtime_error("RECOVERY_ONLY_REQUIRED: open a recovery-only wallet");
  const auto use = recovery_use();
  if (use == RecoveryUse::Unverified)
    throw std::runtime_error("RECOVERY_JOURNAL_UNVERIFIED: a durable recovery journal is required");
  if (approval.use_ != use && approval.use_ != RecoveryUse::BlindRepeat)
    throw std::runtime_error("RECOVERY_BLIND_REPEAT_REQUIRED: confirm blind repeat on the operator terminal");
  if (km.locate_owner(*recovery_destination_))
    throw std::runtime_error("RECOVERY_DESTINATION_OWNED: choose an independent recovery destination");
  if (tx.version != 1 || tx.inputs.empty() || tx.inputs.size() > MAX_INPUTS || tx.outputs.empty() ||
      tx.outputs.size() > MAX_OUTPUTS || !tx.network_id || tx.expiry_height <= tip || !tx.fee ||
      tx.fee > uint64_t(A_MAX) || tx.a_lock || tx.mint_selector || tx.chain_id != Hash{} || tx.dest != Hash{} ||
      tx.nonce != Hash{})
    throw std::invalid_argument("RECOVERY_BATCH_INVALID: a placed, funded transfer is required");
  Binding binding;
  auto& replay = binding.replay;
  replay.network_id = tx.network_id;
  replay.fork_id = tx.fork_id;
  replay.expiry_height = tx.expiry_height;
  replay.fee_max = tx.fee;
  replay.outputs = tx.outputs;
  for (const auto& out : tx.outputs)
    if (out.owner != *recovery_destination_ || !canonical_word(out.owner) || !canonical_word(out.salt) ||
        out.amount < FLOOR_UNITS || out.amount > uint64_t(A_MAX))
      throw std::invalid_argument("RECOVERY_OUTPUT_INVALID: every output must pay the fixed destination");

  if (tx.outputs.back().amount > uint64_t(A_MAX) - tx.fee)
    throw std::invalid_argument("RECOVERY_OUTPUT_INVALID: the final output plus the fee exceeds the amount limit");

  using Address = std::pair<uint32_t, uint32_t>;
  std::vector<Address> input_addresses;
  std::map<Address, Path> paths;
  std::set<uint32_t> slots;
  const auto settled = tip > RECOVERY_SETTLE_BLOCKS ? tip - RECOVERY_SETTLE_BLOCKS : 0;
  for (const auto& input : tx.inputs) {
    const auto& coin = input.coin;
    const auto addr = km.locate_owner(coin.owner);
    Hash commitment{};
    if (!addr || !coin.slot || !slots.insert(*coin.slot).second || coin.spent ||
        !coin.confirmed(tip, CONFIRM_DEPTH_D) || !coin.amount || coin.amount > uint64_t(A_MAX) ||
        !canonical_word(coin.owner) || !canonical_word(coin.salt) ||
        specie_commit(coin.amount, coin.owner.data(), coin.salt.data(), commitment.data()) != SPECIE_SIG_VALID ||
        commitment != coin.commitment)
      throw std::invalid_argument(
          "RECOVERY_INPUT_INVALID: a distinct confirmed wallet slot and its opening are required");
    require_unfrozen(addr->first, addr->second);
    if (has_input_reservation(commitment, settled))
      throw std::runtime_error("RECOVERY_INPUT_RESERVED: replay the recorded batch");
    replay.inputs.push_back(commitment);
    binding.input_slots.push_back(*coin.slot);
    input_addresses.push_back(*addr);
    const auto [it, first] = paths.try_emplace(*addr, Path{addr->first, addr->second, 0});
    if (first && expected_owner(it->second) != coin.owner)
      throw std::invalid_argument("RECOVERY_INPUT_INVALID: input owner differs from the signing account");
  }
  if (!tx.conserves())
    throw std::invalid_argument("RECOVERY_BATCH_INVALID: the transaction does not conserve value");
  binding.dig = digest(tx);
  if (review_terms(tx, binding.dig, tip) != approval.terms_)
    throw std::runtime_error("RECOVERY_QUOTE_CHANGED: the approved transaction changed");
  binding.request = PaymentRequest{approval.request_, approval.terms_};
  if (find_request(approval.request_))
    throw std::runtime_error("RECOVERY_BATCH_RECORDED: replay the original transaction");
  validate_replay(replay);
  validate_input_slots(binding);
  auto next_bindings = map_;
  auto next_leaves = recovery_leaves_;
  for (auto& [addr, path] : paths) {
    auto& used = next_leaves[addr];
    path.leaf = sample_recovery_leaf(used);
    if (!path.valid() || path.leaf < DISASTER_LEAF_BEGIN || used.test(path.leaf - DISASTER_LEAF_BEGIN) ||
        map_.contains(path))
      throw std::logic_error("recovery leaf is already reserved");
    used.set(path.leaf - DISASTER_LEAF_BEGIN);
    next_bindings.emplace(path, binding);
  }
  // From here an ambiguous failure disables this instance. The installation head selects the complete journal on reopen.
  const bool blind_repeat = approval.use_ == RecoveryUse::BlindRepeat || use == RecoveryUse::BlindRepeat;
  const std::optional<RecoveryHash> coverage =
      blind_repeat ? std::nullopt : std::optional<RecoveryHash>(recovery_coverage(next_leaves, next_bindings));
  storage_failed_ = true;
  persist_records(next_bindings, next_leaves, coverage, blind_repeat);
  map_.swap(next_bindings);
  recovery_leaves_.swap(next_leaves);
  storage_failed_ = false;
  SignedTx result{tx, {}, binding.dig};
  std::map<Address, size_t> signed_addresses;
  for (const auto& addr : input_addresses) {
    const auto [it, first] = signed_addresses.emplace(addr, result.sigs.size());
    if (!first) {
      result.sigs.push_back(result.sigs[it->second]);
      continue;
    }
    result.sigs.push_back(sign_bound_recovery(paths.at(addr)));
  }
  return result;
}
}
