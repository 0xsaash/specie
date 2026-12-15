// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Encoder and decoder for the witness bundle wire format declared in witness_bundle.hpp.
//
// The byte layout follows the fold producer state-machine spec, section 7d, which equals the
// fold-prover interface spec's bundle section. Encoding is deterministic. Decoding checks the size
// bound, magic, version, state and ring depths, per-count bounds, field canonicity and trailing
// bytes, and returns a typed status rather than reading out of range.
// Stream 2 uses flag 0, 1 or 2 for no, one or several (2..K) bridge ops, with one witness per op.

#include <consensus/fold/witness_bundle.hpp>

#include <crypto/common.h>
#include <ledger/word_codec.h>
#include <consensus/koalabear.hpp>

#include <cassert>
#include <cstring>

namespace specie::consensus::fold {

namespace {

static constexpr uint32_t kFieldModulus = specie_core::KB::P;

bool WordIsCanonical(const specie::ledger::Word& w) {
  const specie::ledger::WordLimbs limbs = specie::ledger::WordFromBytes(w.data());
  for (int j = 0; j < specie::ledger::WORD_LIMBS; ++j) {
    if (limbs[j] >= kFieldModulus)
      return false;
  }
  return true;
}

void Put8(std::vector<uint8_t>& o, uint8_t v) {
  o.push_back(v);
}
void Put32(std::vector<uint8_t>& o, uint32_t v) {
  uint8_t b[4];
  WriteLE32(b, v);
  o.insert(o.end(), b, b + 4);
}
void Put64(std::vector<uint8_t>& o, uint64_t v) {
  uint8_t b[8];
  WriteLE64(b, v);
  o.insert(o.end(), b, b + 8);
}
void PutWord(std::vector<uint8_t>& o, const specie::ledger::Word& w) {
  o.insert(o.end(), w.begin(), w.end());
}

void PutSiblings(std::vector<uint8_t>& o, const std::vector<specie::ledger::Word>& s) {
  for (const specie::ledger::Word& w : s)
    PutWord(o, w);
}
void PutRegEntry(std::vector<uint8_t>& o, const RegEntry& e) {
  PutWord(o, e.chain_id);
  PutWord(o, e.anchor_state);
  Put32(o, e.mono);
  Put64(o, e.balance);
  Put64(o, e.next_index);
  PutWord(o, e.next_value);
}
void PutRegPath(std::vector<uint8_t>& o, const RegPath& p) {
  Put64(o, p.index);
  PutRegEntry(o, p.entry);
  PutSiblings(o, p.siblings);
}
void PutSlotOpening(std::vector<uint8_t>& o, const SlotOpening& s) {
  PutWord(o, s.leaf);
  PutSiblings(o, s.siblings);
}
void PutRegSplice(std::vector<uint8_t>& o, const RegSplice& s) {
  PutRegPath(o, s.low);
  Put64(o, s.new_index);
  PutSiblings(o, s.new_siblings);
  PutSlotOpening(o, s.prev);
}
void PutNullPath(std::vector<uint8_t>& o, const NullPath& p) {
  Put64(o, p.low_index);
  PutWord(o, p.low_key);
  PutWord(o, p.low_next_value);
  Put64(o, p.low_next_index);
  PutSiblings(o, p.siblings);
}
void PutNullSplice(std::vector<uint8_t>& o, const NullSplice& s) {
  PutNullPath(o, s.low);
  Put64(o, s.new_index);
  PutSiblings(o, s.new_siblings);
  PutSlotOpening(o, s.prev);
}
void PutBridgeWitness(std::vector<uint8_t>& o, const BridgeWitness& bw) {
  Put8(o, static_cast<uint8_t>(bw.op_tag));
  switch (bw.op_tag) {
  case BridgeOpTag::Lock:
    assert(bw.reg.siblings.size() == kBridgeTreeSiblings);
    PutRegPath(o, bw.reg);
    break;
  case BridgeOpTag::Register:
    assert(bw.reg_splice.low.siblings.size() == kBridgeTreeSiblings);
    assert(bw.reg_splice.new_siblings.size() == kBridgeTreeSiblings);
    assert(bw.reg_splice.prev.siblings.size() == kBridgeTreeSiblings);
    PutRegSplice(o, bw.reg_splice);
    break;
  case BridgeOpTag::Release:
    assert(bw.reg.siblings.size() == kBridgeTreeSiblings);
    assert(bw.null_splice.low.siblings.size() == kBridgeTreeSiblings);
    assert(bw.null_splice.new_siblings.size() == kBridgeTreeSiblings);
    assert(bw.null_splice.prev.siblings.size() == kBridgeTreeSiblings);
    PutRegPath(o, bw.reg);
    PutNullSplice(o, bw.null_splice);
    break;
  }
}

struct Reader {
  const uint8_t* p;
  size_t n;
  size_t off = 0;
  bool ok = true;

  bool Need(size_t k) {
    if (!ok || off + k > n) {
      ok = false;
      return false;
    }
    return true;
  }
  uint8_t U8() {
    if (!Need(1))
      return 0;
    return p[off++];
  }
  uint32_t U32() {
    if (!Need(4))
      return 0;
    uint32_t v = ReadLE32(p + off);
    off += 4;
    return v;
  }
  uint64_t U64() {
    if (!Need(8))
      return 0;
    uint64_t v = ReadLE64(p + off);
    off += 8;
    return v;
  }
  void Word(specie::ledger::Word& w) {
    if (!Need(kWord12Bytes))
      return;
    std::memcpy(w.data(), p + off, kWord12Bytes);
    off += kWord12Bytes;
  }
};

}

std::vector<uint8_t> EncodeWitnessBundle(const WitnessBundle& b) {
  for (const StateWitness& s : b.state)
    assert(s.siblings.size() == kStateDepth);
  assert(b.ring.siblings.size() == b.ring_depth);

  std::vector<uint8_t> o;
  o.reserve(7 + 4 + b.state.size() * (8 + (1 + kStateDepth) * kWord12Bytes) + 4 + (1 + b.ring_depth) * kWord12Bytes +
            4 + b.matured.size() * (8 + 2 * kWord12Bytes) + 1);

  o.insert(o.end(), std::begin(kWitnessBundleMagic), std::end(kWitnessBundleMagic));
  Put8(o, kWitnessBundleVersion);
  Put8(o, kStateDepth);
  Put8(o, b.ring_depth);

  Put32(o, static_cast<uint32_t>(b.state.size()));
  for (const StateWitness& s : b.state) {
    Put64(o, s.index);
    PutWord(o, s.leaf);
    for (const specie::ledger::Word& sib : s.siblings)
      PutWord(o, sib);
  }

  Put32(o, b.ring.index);
  PutWord(o, b.ring.leaf_old);
  for (const specie::ledger::Word& sib : b.ring.siblings)
    PutWord(o, sib);

  Put32(o, static_cast<uint32_t>(b.matured.size()));
  for (const CoinbasePreimage& m : b.matured) {
    Put64(o, m.amount);
    PutWord(o, m.owner);
    PutWord(o, m.salt);
  }

  assert(b.bridges.size() <= static_cast<size_t>(specie::consensus::MAX_BRIDGE_PROOFS));
  if (b.bridges.empty()) {
    Put8(o, 0);
  } else if (b.bridges.size() == 1) {
    Put8(o, 1);
    PutBridgeWitness(o, b.bridges[0]);
  } else {
    Put8(o, 2);
    Put8(o, static_cast<uint8_t>(b.bridges.size()));
    for (const BridgeWitness& bw : b.bridges)
      PutBridgeWitness(o, bw);
  }

  return o;
}

namespace {
bool ReadCanonWord(Reader& r, specie::ledger::Word& w, BundleDecodeStatus& err) {
  r.Word(w);
  if (!r.ok) {
    err = BundleDecodeStatus::Truncated;
    return false;
  }
  if (!WordIsCanonical(w)) {
    err = BundleDecodeStatus::NonCanonical;
    return false;
  }
  return true;
}

bool ReadSiblings(Reader& r, std::vector<specie::ledger::Word>& s, BundleDecodeStatus& err) {
  s.resize(kBridgeTreeSiblings);
  for (specie::ledger::Word& w : s)
    if (!ReadCanonWord(r, w, err))
      return false;
  return true;
}
bool ReadRegEntry(Reader& r, RegEntry& e, BundleDecodeStatus& err) {
  if (!ReadCanonWord(r, e.chain_id, err))
    return false;
  if (!ReadCanonWord(r, e.anchor_state, err))
    return false;
  e.mono = r.U32();
  e.balance = r.U64();
  e.next_index = r.U64();
  if (!r.ok) {
    err = BundleDecodeStatus::Truncated;
    return false;
  }
  return ReadCanonWord(r, e.next_value, err);
}
bool ReadRegPath(Reader& r, RegPath& p, BundleDecodeStatus& err) {
  p.index = r.U64();
  if (!r.ok) {
    err = BundleDecodeStatus::Truncated;
    return false;
  }
  if (!ReadRegEntry(r, p.entry, err))
    return false;
  return ReadSiblings(r, p.siblings, err);
}
bool ReadNullPath(Reader& r, NullPath& p, BundleDecodeStatus& err) {
  p.low_index = r.U64();
  if (!r.ok) {
    err = BundleDecodeStatus::Truncated;
    return false;
  }
  if (!ReadCanonWord(r, p.low_key, err))
    return false;
  if (!ReadCanonWord(r, p.low_next_value, err))
    return false;
  p.low_next_index = r.U64();
  if (!r.ok) {
    err = BundleDecodeStatus::Truncated;
    return false;
  }
  return ReadSiblings(r, p.siblings, err);
}
bool ReadSlotOpening(Reader& r, SlotOpening& s, BundleDecodeStatus& err) {
  if (!ReadCanonWord(r, s.leaf, err))
    return false;
  return ReadSiblings(r, s.siblings, err);
}
bool ReadBridgeWitness(Reader& r, BridgeWitness& bw, BundleDecodeStatus& err) {
  const uint8_t op = r.U8();
  if (!r.ok) {
    err = BundleDecodeStatus::Truncated;
    return false;
  }
  if (op > static_cast<uint8_t>(BridgeOpTag::Release)) {
    err = BundleDecodeStatus::BadBridgeTag;
    return false;
  }
  bw = BridgeWitness{};
  bw.op_tag = static_cast<BridgeOpTag>(op);
  switch (bw.op_tag) {
  case BridgeOpTag::Lock:
    return ReadRegPath(r, bw.reg, err);
  case BridgeOpTag::Register:
    if (!ReadRegPath(r, bw.reg_splice.low, err))
      return false;
    bw.reg_splice.new_index = r.U64();
    if (!r.ok) {
      err = BundleDecodeStatus::Truncated;
      return false;
    }
    if (!ReadSiblings(r, bw.reg_splice.new_siblings, err))
      return false;
    return ReadSlotOpening(r, bw.reg_splice.prev, err);
  case BridgeOpTag::Release:
    if (!ReadRegPath(r, bw.reg, err))
      return false;
    if (!ReadNullPath(r, bw.null_splice.low, err))
      return false;
    bw.null_splice.new_index = r.U64();
    if (!r.ok) {
      err = BundleDecodeStatus::Truncated;
      return false;
    }
    if (!ReadSiblings(r, bw.null_splice.new_siblings, err))
      return false;
    return ReadSlotOpening(r, bw.null_splice.prev, err);
  }
  err = BundleDecodeStatus::BadBridgeTag;
  return false;
}
}

BundleDecodeStatus DecodeWitnessBundle(std::span<const uint8_t> wire, uint8_t expected_ring_depth, WitnessBundle& out) {
  if (wire.size() > kMaxBundleSize)
    return BundleDecodeStatus::TooLarge;

  Reader r{wire.data(), wire.size()};

  uint8_t magic[4];
  for (uint8_t& m : magic)
    m = r.U8();
  if (!r.ok)
    return BundleDecodeStatus::Truncated;
  if (std::memcmp(magic, kWitnessBundleMagic, 4) != 0)
    return BundleDecodeStatus::BadMagic;
  const uint8_t version = r.U8();
  if (!r.ok)
    return BundleDecodeStatus::Truncated;
  if (version != kWitnessBundleVersion)
    return BundleDecodeStatus::VersionSkew;
  const uint8_t state_depth = r.U8();
  if (!r.ok)
    return BundleDecodeStatus::Truncated;
  if (state_depth != kStateDepth)
    return BundleDecodeStatus::StateDepthSkew;
  const uint8_t ring_depth = r.U8();
  if (!r.ok)
    return BundleDecodeStatus::Truncated;
  if (ring_depth != expected_ring_depth)
    return BundleDecodeStatus::RingDepthSkew;

  BundleDecodeStatus err = BundleDecodeStatus::Malformed;
  WitnessBundle b;
  b.ring_depth = ring_depth;

  const uint32_t n_s = r.U32();
  if (!r.ok)
    return BundleDecodeStatus::Truncated;
  if (n_s > kMaxSegs)
    return BundleDecodeStatus::CountExceedsBound;
  b.state.reserve(n_s);
  for (uint32_t i = 0; i < n_s; ++i) {
    StateWitness s;
    s.index = r.U64();
    if (!r.ok)
      return BundleDecodeStatus::Truncated;
    if (!ReadCanonWord(r, s.leaf, err))
      return err;
    s.siblings.resize(kStateDepth);
    for (uint8_t d = 0; d < kStateDepth; ++d) {
      if (!ReadCanonWord(r, s.siblings[d], err))
        return err;
    }
    b.state.push_back(std::move(s));
  }

  b.ring.index = r.U32();
  if (!r.ok)
    return BundleDecodeStatus::Truncated;
  if (!ReadCanonWord(r, b.ring.leaf_old, err))
    return err;
  b.ring.siblings.resize(ring_depth);
  for (uint8_t d = 0; d < ring_depth; ++d) {
    if (!ReadCanonWord(r, b.ring.siblings[d], err))
      return err;
  }

  const uint32_t n_matured = r.U32();
  if (!r.ok)
    return BundleDecodeStatus::Truncated;
  if (n_matured > kMaxMatured)
    return BundleDecodeStatus::CountExceedsBound;
  b.matured.reserve(n_matured);
  for (uint32_t i = 0; i < n_matured; ++i) {
    CoinbasePreimage m;
    m.amount = r.U64();
    if (!r.ok)
      return BundleDecodeStatus::Truncated;
    if (!ReadCanonWord(r, m.owner, err))
      return err;
    if (!ReadCanonWord(r, m.salt, err))
      return err;
    b.matured.push_back(std::move(m));
  }

  const uint8_t bridge_flag = r.U8();
  if (!r.ok)
    return BundleDecodeStatus::Truncated;
  if (bridge_flag == 1) {
    BridgeWitness bw;
    if (!ReadBridgeWitness(r, bw, err))
      return err;
    b.bridges.push_back(std::move(bw));
  } else if (bridge_flag == 2) {
    const uint8_t count = r.U8();
    if (!r.ok)
      return BundleDecodeStatus::Truncated;
    // Flag 2 carries two or more ops; one op is always flag 1, so each bundle has one encoding.
    if (count < 2 || count > static_cast<uint8_t>(specie::consensus::MAX_BRIDGE_PROOFS))
      return BundleDecodeStatus::CountExceedsBound;
    b.bridges.reserve(count);
    for (uint8_t i = 0; i < count; ++i) {
      BridgeWitness bw;
      if (!ReadBridgeWitness(r, bw, err))
        return err;
      b.bridges.push_back(std::move(bw));
    }
  } else if (bridge_flag != 0) {
    return BundleDecodeStatus::BadFlag;
  }

  if (r.off != r.n)
    return BundleDecodeStatus::TrailingBytes;

  out = std::move(b);
  return BundleDecodeStatus::Ok;
}

}
