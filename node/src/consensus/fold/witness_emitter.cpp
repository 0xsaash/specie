// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implementation of the witness emitter declared in witness_emitter.hpp.
//
// Walks the apply-order effects buffer to produce one state-stream segment per operation, with
// untouched placeholders for lock and register ops that do not touch the state tree, and pads the
// stream to the block's capacity class. Converts between vendored tree types and 48-byte wire words.
// Also builds the ring slot, a sequential stream-2 witness per bridge op, and the assembled bundle.

#include <consensus/fold/witness_emitter.hpp>

#include <consensus/consensus_constants.h>
#include <crypto/common.h>
#include <ledger/word_codec.h>
#include <consensus/registry_tree.hpp>
#include <consensus/nullifier_tree.hpp>

#include <algorithm>
#include <cstdint>
#include <utility>
#include <vector>

namespace specie::consensus::fold {

namespace {
constexpr size_t kOpBytes = 1 + 48;
constexpr uint8_t kTagInsert = 0;
constexpr uint8_t kTagDelete = 1;

using specie::ledger::Word;
using specie_core::W12;

Word W12ToWord(const W12& w) {
  return specie::ledger::WordToBytes(w);
}
W12 WordToW12(const Word& w) {
  return specie::ledger::WordFromBytes(w.data());
}

std::vector<Word> SiblingsToWords(const std::vector<W12>& p) {
  std::vector<Word> out;
  out.reserve(p.size());
  for (const W12& s : p)
    out.push_back(W12ToWord(s));
  return out;
}

RegPath MakeRegPath(const specie_core::RegistryTree& reg, uint64_t index) {
  const specie_core::RegistryTree::Entry& e = reg.leaves.at(index);
  RegPath p;
  p.index = index;
  p.entry.chain_id = W12ToWord(e.chain_id);
  p.entry.anchor_state = W12ToWord(e.anchor_state);
  p.entry.mono = e.mono;
  p.entry.balance = e.balance;
  p.entry.next_index = e.next_index;
  p.entry.next_value = W12ToWord(e.next_value);
  p.siblings = SiblingsToWords(reg.path(index));
  return p;
}
}

EmitStatus BuildStateWitnesses(const specie::ledger::ICoinState& view,
                               std::span<const uint8_t> effects,
                               uint64_t n_coinbase,
                               uint64_t max_segs,
                               std::vector<StateWitness>& out,
                               std::span<const uint64_t> indices,
                               std::span<const uint32_t> non_s_after_effect) {
  out.clear();

  if (effects.size() < 4)
    return EmitStatus::MalformedEffects;
  const uint32_t count = ReadLE32(effects.data());
  if (effects.size() != size_t{4} + size_t{count} * kOpBytes)
    return EmitStatus::MalformedEffects;
  const bool use_recorded = !indices.empty();
  if (use_recorded && indices.size() != count)
    return EmitStatus::MalformedEffects;

  for (size_t j = 0; j < non_s_after_effect.size(); ++j) {
    if (non_s_after_effect[j] > count)
      return EmitStatus::MalformedEffects;
    if (j > 0 && non_s_after_effect[j] < non_s_after_effect[j - 1])
      return EmitStatus::MalformedEffects;
  }

  const uint64_t n_real_segs = n_coinbase + count + non_s_after_effect.size();
  if (n_real_segs > max_segs)
    return EmitStatus::AllocExhausted;

  size_t n_inserts = 0;
  for (uint32_t i = 0; i < count; ++i) {
    const uint8_t tag = effects[4 + size_t{i} * kOpBytes];
    if (tag == kTagInsert)
      ++n_inserts;
    else if (tag != kTagDelete)
      return EmitStatus::MalformedEffects;
  }
  std::vector<uint64_t> ids;
  if (!view.PeekCreates(n_inserts + 1, ids) || ids.size() != n_inserts + 1)
    return EmitStatus::AllocExhausted;
  const uint64_t i_first = ids.front();
  uint64_t i_last = ids.back();

  if (use_recorded) {
    uint64_t next_unused = 0;
    bool found = false;
    for (uint64_t cand : ids) {
      bool taken = false;
      for (uint32_t i = 0; i < count && !taken; ++i)
        if (effects[4 + size_t{i} * kOpBytes] == kTagInsert && indices[i] == cand)
          taken = true;
      if (!taken) {
        next_unused = cand;
        found = true;
        break;
      }
    }
    if (!found)
      return EmitStatus::AllocExhausted;
    i_last = next_unused;
  }

  out.reserve(max_segs);

  auto empty_slot = [&](uint64_t idx, StateWitness& sw) -> bool {
    specie::ledger::MembershipProof mp;
    (void)view.ProveIndex(idx, mp);
    if (mp.present || mp.siblings.size() != kStateDepth || mp.index != idx)
      return false;
    sw.op_tag = kTagInsert;
    sw.index = idx;
    sw.leaf = mp.leaf;
    sw.siblings = std::move(mp.siblings);
    return true;
  };

  for (uint64_t j = 0; j < n_coinbase; ++j) {
    StateWitness sw;
    if (!empty_slot(i_first, sw))
      return EmitStatus::ProofUnavailable;
    out.push_back(std::move(sw));
  }

  size_t k = 0;
  size_t ns_idx = 0;
  for (uint32_t i = 0; i < count; ++i) {
    while (ns_idx < non_s_after_effect.size() && non_s_after_effect[ns_idx] == i) {
      StateWitness ph;
      if (!empty_slot(i_last, ph))
        return EmitStatus::ProofUnavailable;
      out.push_back(std::move(ph));
      ++ns_idx;
    }
    const size_t off = 4 + size_t{i} * kOpBytes;
    StateWitness sw;
    if (effects[off] == kTagInsert) {
      const uint64_t idx = use_recorded ? indices[i] : ids[k++];
      if (!empty_slot(idx, sw))
        return EmitStatus::ProofUnavailable;
    } else if (use_recorded) {
      specie::ledger::MembershipProof mp;
      if (!view.ProveIndex(indices[i], mp) || !mp.present)
        return EmitStatus::ProofUnavailable;
      if (mp.siblings.size() != kStateDepth || mp.index != indices[i])
        return EmitStatus::ProofUnavailable;
      specie::ledger::Word want{};
      std::copy_n(effects.data() + off + 1, want.size(), want.begin());
      if (mp.leaf != want)
        return EmitStatus::ProofUnavailable;
      sw.op_tag = kTagDelete;
      sw.index = mp.index;
      sw.leaf = mp.leaf;
      sw.siblings = std::move(mp.siblings);
    } else {
      specie::ledger::MembershipProof mp;
      if (!view.Prove(effects.data() + off + 1, mp) || !mp.present)
        return EmitStatus::ProofUnavailable;
      if (mp.siblings.size() != kStateDepth)
        return EmitStatus::ProofUnavailable;
      sw.op_tag = kTagDelete;
      sw.index = mp.index;
      sw.leaf = mp.leaf;
      sw.siblings = std::move(mp.siblings);
    }
    out.push_back(std::move(sw));
  }
  while (ns_idx < non_s_after_effect.size() && non_s_after_effect[ns_idx] == count) {
    StateWitness ph;
    if (!empty_slot(i_last, ph))
      return EmitStatus::ProofUnavailable;
    out.push_back(std::move(ph));
    ++ns_idx;
  }

  for (uint64_t j = n_real_segs; j < max_segs; ++j) {
    StateWitness sw;
    if (!empty_slot(i_last, sw))
      return EmitStatus::ProofUnavailable;
    out.push_back(std::move(sw));
  }

  return out.size() == max_segs ? EmitStatus::Ok : EmitStatus::ProofUnavailable;
}

RingSlot BuildRingSlotWitness(const specie_core::CoinbaseRing& ring, uint64_t height) {
  const size_t slot = ring.slot_of(height);
  RingSlot out;
  out.index = static_cast<uint32_t>(slot);
  out.leaf_old = specie::ledger::WordToBytes(ring.leaf(slot));
  const std::vector<specie_core::W12> sibs = ring.path(slot);
  out.siblings.reserve(sibs.size());
  for (const specie_core::W12& s : sibs)
    out.siblings.push_back(specie::ledger::WordToBytes(s));
  return out;
}

BridgeEmitStatus BuildBridgeWitness(const specie_core::RegistryTree& reg,
                                    const specie_core::NullifierTree& nul,
                                    const BridgeOpInput& in,
                                    BridgeWitness& out) {
  out = BridgeWitness{};
  out.op_tag = in.op;

  switch (in.op) {
  case BridgeOpTag::Lock: {
    const W12 chain_id = WordToW12(in.chain_id);
    const uint64_t idx = reg.index_of(chain_id);
    if (idx == UINT64_MAX)
      return BridgeEmitStatus::NotRegistered;
    out.reg = MakeRegPath(reg, idx);
    return BridgeEmitStatus::Ok;
  }
  case BridgeOpTag::Register: {
    const W12 chain_id = WordToW12(in.chain_id);
    if (reg.contains(chain_id))
      return BridgeEmitStatus::DuplicateChain;

    const uint64_t low_idx = reg.low_leaf(chain_id);
    if (low_idx == UINT64_MAX)
      return BridgeEmitStatus::TreeError;
    const specie_core::RegistryTree::Entry low = reg.leaves.at(low_idx);
    const uint64_t new_idx = reg.H;

    out.reg_splice.low = MakeRegPath(reg, low_idx);
    out.reg_splice.new_index = new_idx;
    specie_core::RegistryTree after = reg;
    specie_core::RegistryTree::Entry low_spliced = low;
    low_spliced.next_index = new_idx;
    low_spliced.next_value = chain_id;
    after.leaves[low_idx] = low_spliced;
    out.reg_splice.new_siblings = SiblingsToWords(after.path(new_idx));
    if (new_idx == 0)
      return BridgeEmitStatus::TreeError;
    const uint64_t reg_prev_idx = new_idx - 1;
    const auto reg_pit = after.leaves.find(reg_prev_idx);
    if (reg_pit == after.leaves.end())
      return BridgeEmitStatus::TreeError;
    const specie_core::RegistryTree::Entry& reg_prev = reg_pit->second;
    out.reg_splice.prev.leaf = W12ToWord(specie_core::RegistryTree::leaf_hash(reg_prev));
    out.reg_splice.prev.siblings = SiblingsToWords(after.path(reg_prev_idx));
    return BridgeEmitStatus::Ok;
  }
  case BridgeOpTag::Release: {
    const W12 chain_id = WordToW12(in.chain_id);
    const uint64_t idx = reg.index_of(chain_id);
    if (idx == UINT64_MAX)
      return BridgeEmitStatus::NotRegistered;
    out.reg = MakeRegPath(reg, idx);

    const W12 v = specie_core::NullifierTree::nf_key(chain_id, WordToW12(in.nf));
    if (nul.contains_key(v))
      return BridgeEmitStatus::DuplicateNf;

    const uint64_t low_idx = nul.low_leaf(v);
    if (low_idx == UINT64_MAX)
      return BridgeEmitStatus::TreeError;
    const specie_core::NullifierTree::Leaf low = nul.leaves.at(low_idx);
    const uint64_t new_idx = nul.H;

    NullPath& np = out.null_splice.low;
    np.low_index = low_idx;
    np.low_key = W12ToWord(low.v);
    np.low_next_value = W12ToWord(low.next_value);
    np.low_next_index = low.next_index;
    np.siblings = SiblingsToWords(nul.path(low_idx));

    out.null_splice.new_index = new_idx;
    specie_core::NullifierTree after = nul;
    specie_core::NullifierTree::Leaf low_spliced{low.v, new_idx, v};
    after.leaves[low_idx] = low_spliced;
    out.null_splice.new_siblings = SiblingsToWords(after.path(new_idx));
    if (new_idx == 0)
      return BridgeEmitStatus::TreeError;
    const uint64_t nul_prev_idx = new_idx - 1;
    const auto nul_pit = after.leaves.find(nul_prev_idx);
    if (nul_pit == after.leaves.end())
      return BridgeEmitStatus::TreeError;
    const specie_core::NullifierTree::Leaf& nul_prev = nul_pit->second;
    out.null_splice.prev.leaf = W12ToWord(specie_core::NullifierTree::leaf_hash(nul_prev));
    out.null_splice.prev.siblings = SiblingsToWords(after.path(nul_prev_idx));
    return BridgeEmitStatus::Ok;
  }
  }
  return BridgeEmitStatus::TreeError;
}

BridgeEmitStatus BuildBridgeWitnessSequence(const specie_core::RegistryTree& reg,
                                            const specie_core::NullifierTree& nul,
                                            std::span<const BridgeOpInput> ops,
                                            std::vector<BridgeWitness>& out) {
  out.clear();
  if (ops.size() > static_cast<size_t>(specie::consensus::MAX_BRIDGE_PROOFS)) {
    return BridgeEmitStatus::TooManyOps;
  }
  if (ops.empty())
    return BridgeEmitStatus::Ok;

  specie_core::RegistryTree wreg = reg;
  specie_core::NullifierTree wnul = nul;
  out.reserve(ops.size());

  for (const BridgeOpInput& op : ops) {
    BridgeWitness wit;
    const BridgeEmitStatus st = BuildBridgeWitness(wreg, wnul, op, wit);
    if (st != BridgeEmitStatus::Ok) {
      out.clear();
      return st;
    }
    out.push_back(std::move(wit));

    const W12 cid = WordToW12(op.chain_id);
    switch (op.op) {
    case BridgeOpTag::Register: {
      if (wreg.register_chain(cid, WordToW12(op.anchor_state)) == UINT64_MAX) {
        out.clear();
        return BridgeEmitStatus::DuplicateChain;
      }
      break;
    }
    case BridgeOpTag::Lock: {
      const auto r = wreg.credit(cid, op.amount);
      if (r != specie_core::RegistryTree::Err::Ok) {
        out.clear();
        return r == specie_core::RegistryTree::Err::NotRegistered ? BridgeEmitStatus::NotRegistered
                                                                  : BridgeEmitStatus::TreeError;
      }
      break;
    }
    case BridgeOpTag::Release: {
      if (wnul.insert(cid, WordToW12(op.nf)) == UINT64_MAX) {
        out.clear();
        return BridgeEmitStatus::DuplicateNf;
      }
      const auto r = wreg.debit(cid, op.amount);
      if (r != specie_core::RegistryTree::Err::Ok) {
        out.clear();
        if (r == specie_core::RegistryTree::Err::Underflow)
          return BridgeEmitStatus::ReserveUnderflow;
        if (r == specie_core::RegistryTree::Err::NotRegistered)
          return BridgeEmitStatus::NotRegistered;
        return BridgeEmitStatus::TreeError;
      }
      break;
    }
    }
  }
  return BridgeEmitStatus::Ok;
}

AssembleStatus AssembleWitnessBundle(const specie::ledger::ICoinState& trailing_view,
                                     const specie::ledger::Word& parent_state_root,
                                     std::span<const uint8_t> effects,
                                     const RingSlot& ring_slot,
                                     const std::vector<CoinbasePreimage>& matured,
                                     uint64_t n_coinbase,
                                     uint64_t load_class,
                                     std::vector<uint8_t>& out_wire,
                                     std::span<const BridgeWitness> bridges,
                                     std::span<const uint64_t> indices,
                                     std::span<const uint32_t> non_s_after_effect) {
  out_wire.clear();

  if (trailing_view.Root() != parent_state_root)
    return AssembleStatus::BundleStale;

  if (load_class == 0)
    return AssembleStatus::EmitError;
  if (bridges.size() > static_cast<size_t>(specie::consensus::MAX_BRIDGE_PROOFS))
    return AssembleStatus::EmitError;
  const uint64_t max_segs = 8 * load_class - 1;

  WitnessBundle b;
  b.ring_depth = static_cast<uint8_t>(ring_slot.siblings.size());
  if (BuildStateWitnesses(trailing_view, effects, n_coinbase, max_segs, b.state, indices, non_s_after_effect) !=
      EmitStatus::Ok)
    return AssembleStatus::EmitError;
  b.ring = ring_slot;
  b.matured = matured;
  b.bridges.assign(bridges.begin(), bridges.end());

  out_wire = EncodeWitnessBundle(b);
  return AssembleStatus::Ok;
}

}
