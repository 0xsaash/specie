// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Wire format, digest and helpers for Specie transactions.
// Serializes and parses transactions and block bodies, derives the txid (the signed digest),
// verifies input signatures, and provides coinbase salt/commitment and emission helpers.
// Static asserts pin the wire constants to the conformance-generated consensus constants, so a
// re-pin of one side fails to compile instead of forking the codec from the consensus gate.
// The digest binds the network id and the fork id in force at the inclusion height.

#include <tx/transaction.hpp>

#include <consensus/poseidon2_w24.hpp>
#include <consensus/signing_domain.hpp>
#include <ledger/sig_scheme.h>
#include <consensus/consensus_constants.h>

#include <cassert>
#include <cstring>

#include <ledger/word_codec.h>
#include <consensus/registry_tree.hpp>
#include <consensus/ledger.hpp>

namespace specie::tx {

static_assert(MAX_INPUTS == specie::consensus::MAX_INPUTS, "tx::MAX_INPUTS drifted from consensus_constants");
static_assert(MAX_OUTPUTS == specie::consensus::MAX_OUTPUTS, "tx::MAX_OUTPUTS drifted from consensus_constants");
static_assert(A_MAX == specie::consensus::A_MAX, "tx::A_MAX drifted from consensus_constants");
static_assert(REGPARAMS_WIRE_BYTES == specie_core::WIRE_V3_EXTRA,
              "tx::REGPARAMS_WIRE_BYTES drifted from the vendored ledger's WIRE_V3_EXTRA");
static_assert(FIELD_MODULUS == specie_core::KB::P,
              "tx::FIELD_MODULUS drifted from the vendored KoalaBear specie_core::KB::P");
static_assert(static_cast<std::size_t>(specie::consensus::WIRE_SIG_LEN) == specie::ledger::kSigBytes,
              "tx wire signature cap (consensus::WIRE_SIG_LEN) drifted from the verifier's specie::ledger::kSigBytes");
static_assert(TX_VERSION_BRIDGE_REGISTER == specie::consensus::TX_VERSION_BRIDGE_REGISTER,
              "tx::TX_VERSION_BRIDGE_REGISTER drifted from consensus_constants");

namespace {

constexpr uint32_t DOM_DIGEST = 0x53505458u;
constexpr uint32_t DOM_LAST_OUTPUT = 0x4C415354u;
static_assert(DOM_LAST_OUTPUT == specie::consensus::DOM_LAST_OUTPUT,
              "tx floating-output domain tag drifted from the conformance export");
constexpr uint8_t TAG_INSERT = 0x00;
constexpr uint8_t TAG_DELETE = 0x01;
const Word kZeroWord{};

void BytesToLimbs(const uint8_t* p, uint32_t* w) {
  specie::ledger::WordFromBytes(p, w);
}
void LimbsToBytes(const uint32_t* w, uint8_t* p) {
  specie::ledger::WordToBytes(w, p);
}
void H2(const uint8_t* a, const uint8_t* b, uint8_t* out) {
  uint32_t la[12], lb[12], lo[12];
  BytesToLimbs(a, la);
  BytesToLimbs(b, lb);
  specie_core::hash_two_n12(la, lb, lo);
  LimbsToBytes(lo, out);
}

void PutU32LE(uint8_t* p, uint32_t v) {
  for (int i = 0; i < 4; ++i)
    p[i] = static_cast<uint8_t>((v >> (8 * i)) & 0xff);
}
uint32_t GetU32LE(const uint8_t* p) {
  uint32_t v = 0;
  for (int i = 0; i < 4; ++i)
    v |= static_cast<uint32_t>(p[i]) << (8 * i);
  return v;
}
void PutU64LE(uint8_t* p, uint64_t v) {
  for (int i = 0; i < 8; ++i)
    p[i] = static_cast<uint8_t>((v >> (8 * i)) & 0xff);
}
uint64_t GetU64LE(const uint8_t* p) {
  uint64_t v = 0;
  for (int i = 0; i < 8; ++i)
    v |= static_cast<uint64_t>(p[i]) << (8 * i);
  return v;
}

// spec: def:digest
Word StructWord(uint32_t version,
                uint32_t n_in,
                uint32_t n_out,
                uint64_t fee,
                uint64_t expiry,
                const uint32_t domain[4]) {
  Word w{};
  PutU32LE(w.data() + 0, DOM_DIGEST);
  PutU32LE(w.data() + 4, version);
  PutU32LE(w.data() + 8, n_in);
  PutU32LE(w.data() + 12, n_out);
  PutU32LE(w.data() + 16, static_cast<uint32_t>(fee & 0xFFFF));
  PutU32LE(w.data() + 20, static_cast<uint32_t>((fee >> 16) & 0xFFFF));
  PutU32LE(w.data() + 24, static_cast<uint32_t>(expiry & 0xFFFF));
  PutU32LE(w.data() + 28, static_cast<uint32_t>((expiry >> 16) & 0xFFFF));
  PutU32LE(w.data() + 32, domain[0]);
  PutU32LE(w.data() + 36, domain[1]);
  PutU32LE(w.data() + 40, domain[2]);
  PutU32LE(w.data() + 44, domain[3]);
  return w;
}

struct Reader {
  const uint8_t* p;
  size_t n;
  size_t off{0};
  bool take(void* dst, size_t k) {
    if (off + k > n)
      return false;
    std::memcpy(dst, p + off, k);
    off += k;
    return true;
  }
  bool u8(uint8_t& v) { return take(&v, 1); }
  bool u32(uint32_t& v) {
    uint8_t b[4];
    if (!take(b, 4))
      return false;
    v = GetU32LE(b);
    return true;
  }
  bool u64(uint64_t& v) {
    uint8_t b[8];
    if (!take(b, 8))
      return false;
    v = GetU64LE(b);
    return true;
  }
  bool word(Word& w) { return take(w.data(), 48); }
  bool done() const { return off == n; }
};

}

// Builds the lock word [a_lock_lo, a_lock_hi, 0...] folded into the bridge lock digest.
Word LockWord(uint64_t a_lock) {
  Word w{};
  PutU32LE(w.data() + 0, static_cast<uint32_t>(a_lock & 0xFFFF));
  PutU32LE(w.data() + 4, static_cast<uint32_t>((a_lock >> 16) & 0xFFFF));
  return w;
}

// Derives the bridge chain id by folding the four descriptors and the config word.
Word RegParamsChainId(const SpecieTransaction::RegParams& p) {
  Word cfg{};
  PutU32LE(cfg.data() + 0, p.envelope_version);
  PutU32LE(cfg.data() + 4, p.staleness_window);
  const Word words[5] = {p.burn_contract, p.anchor_genesis, p.recovery_rule, p.release_vk_commit, cfg};
  Word acc{};
  PutU32LE(acc.data(), specie_core::RegistryTree::DOM_CHAIN_ID);
  for (const auto& w : words) {
    Word next;
    H2(acc.data(), w.data(), next.data());
    acc = next;
  }
  return acc;
}

bool IsCanonicalWord(const Word& w) {
  for (uint32_t limb : specie::ledger::WordFromBytes(w.data()))
    if (limb >= FIELD_MODULUS)
      return false;
  return true;
}

Word SpecieTransaction::derived_mint_commitment() const {
  uint32_t cid[12], dst[12], non[12], out[12];
  specie::ledger::WordFromBytes(chain_id.data(), cid);
  specie::ledger::WordFromBytes(dest.data(), dst);
  specie::ledger::WordFromBytes(nonce.data(), non);
  specie_core::mint_commitment_12(cid, mint_selector, dst, non, out);
  Word m{};
  specie::ledger::WordToBytes(out, m.data());
  return m;
}

std::vector<uint8_t> Serialize(const SpecieTransaction& tx) {
  std::vector<uint8_t> b;
  b.push_back(tx.version);
  b.push_back(static_cast<uint8_t>(tx.inputs.size()));
  b.push_back(static_cast<uint8_t>(tx.outputs.size()));
  {
    uint8_t fm[8];
    PutU64LE(fm, tx.fee_max);
    b.insert(b.end(), fm, fm + 8);
  }
  {
    uint8_t ex[8];
    PutU64LE(ex, tx.expiry_height);
    b.insert(b.end(), ex, ex + 8);
  }
  if (tx.version == specie::consensus::TX_VERSION_BRIDGE_LOCK) {
    b.insert(b.end(), tx.chain_id.begin(), tx.chain_id.end());
    uint8_t al[8];
    PutU64LE(al, tx.a_lock);
    b.insert(b.end(), al, al + 8);
    uint8_t ti[4];
    PutU32LE(ti, tx.mint_selector);
    b.insert(b.end(), ti, ti + 4);
    b.insert(b.end(), tx.dest.begin(), tx.dest.end());
    b.insert(b.end(), tx.nonce.begin(), tx.nonce.end());
  }
  if (tx.version == TX_VERSION_BRIDGE_REGISTER) {
    const auto& p = tx.reg_params;
    for (const Word* w : {&p.burn_contract, &p.anchor_genesis, &p.recovery_rule, &p.release_vk_commit})
      b.insert(b.end(), w->begin(), w->end());
    uint8_t ev[4];
    PutU32LE(ev, p.envelope_version);
    b.insert(b.end(), ev, ev + 4);
    uint8_t sw[4];
    PutU32LE(sw, p.staleness_window);
    b.insert(b.end(), sw, sw + 4);
  }
  for (const auto& in : tx.inputs) {
    uint8_t a[8];
    PutU64LE(a, in.amount);
    b.insert(b.end(), a, a + 8);
    b.insert(b.end(), in.owner.begin(), in.owner.end());
    b.insert(b.end(), in.salt.begin(), in.salt.end());
    uint8_t ix[4];
    PutU32LE(ix, in.index);
    b.insert(b.end(), ix, ix + 4);
    uint8_t sl[4];
    PutU32LE(sl, static_cast<uint32_t>(in.sig.size()));
    b.insert(b.end(), sl, sl + 4);
    b.insert(b.end(), in.sig.begin(), in.sig.end());
  }
  for (const auto& out : tx.outputs) {
    uint8_t a[8];
    PutU64LE(a, out.amount);
    b.insert(b.end(), a, a + 8);
    b.insert(b.end(), out.owner.begin(), out.owner.end());
    b.insert(b.end(), out.salt.begin(), out.salt.end());
    uint8_t ix[4];
    PutU32LE(ix, out.index);
    b.insert(b.end(), ix, ix + 4);
  }
  return b;
}

// spec: def:relayedextra
static bool ReadTxFrom(Reader& r, SpecieTransaction& out) {
  uint8_t version, n_in, n_out;
  if (!r.u8(version) || !r.u8(n_in) || !r.u8(n_out))
    return false;
  if (!IsKnownTxVersion(version))
    return false;
  if (n_in > MAX_INPUTS || n_out > MAX_OUTPUTS)
    return false;

  SpecieTransaction tx;
  tx.version = version;
  if (!r.u64(tx.fee_max))
    return false;
  if (tx.fee_max > static_cast<uint64_t>(A_MAX))
    return false;
  if (!r.u64(tx.expiry_height))
    return false;
  if (tx.expiry_height > static_cast<uint64_t>(A_MAX))
    return false;
  if (version == specie::consensus::TX_VERSION_BRIDGE_LOCK) {
    if (n_out != 1)
      return false;
    if (!r.word(tx.chain_id) || !IsCanonicalWord(tx.chain_id))
      return false;
    if (!r.u64(tx.a_lock) || tx.a_lock > static_cast<uint64_t>(A_MAX))
      return false;
    if (!r.u32(tx.mint_selector) || tx.mint_selector >= specie_core::KB::P)
      return false;
    if (!r.word(tx.dest) || !IsCanonicalWord(tx.dest))
      return false;
    if (!r.word(tx.nonce) || !IsCanonicalWord(tx.nonce))
      return false;
  }
  if (version == TX_VERSION_BRIDGE_REGISTER) {
    // spec: def:register
    if (n_out != 1)
      return false;
    auto& p = tx.reg_params;
    for (Word* w : {&p.burn_contract, &p.anchor_genesis, &p.recovery_rule, &p.release_vk_commit})
      if (!r.word(*w) || !IsCanonicalWord(*w))
        return false;
    if (!r.u32(p.envelope_version) || !r.u32(p.staleness_window))
      return false;
    if (p.envelope_version >= FIELD_MODULUS || p.staleness_window >= FIELD_MODULUS)
      return false;
  }
  tx.inputs.resize(n_in);
  for (auto& in : tx.inputs) {
    uint32_t sig_len = 0;
    if (!r.u64(in.amount) || !r.word(in.owner) || !r.word(in.salt) || !r.u32(in.index) || !r.u32(sig_len))
      return false;
    if (static_cast<uint64_t>(in.index) >= specie_core::LEDGER_CAPACITY)
      return false;
    if (in.amount > A_MAX)
      return false;
    if (!IsCanonicalWord(in.owner) || !IsCanonicalWord(in.salt))
      return false;
    if (sig_len > static_cast<uint32_t>(specie::consensus::WIRE_SIG_LEN))
      return false;
    in.sig.resize(sig_len);
    if (sig_len && !r.take(in.sig.data(), sig_len))
      return false;
  }
  tx.outputs.resize(n_out);
  for (auto& o : tx.outputs) {
    if (!r.u64(o.amount) || !r.word(o.owner) || !r.word(o.salt) || !r.u32(o.index))
      return false;
    if (static_cast<uint64_t>(o.index) >= specie_core::LEDGER_CAPACITY)
      return false;
    if (o.amount > A_MAX)
      return false;
    if (!IsCanonicalWord(o.owner) || !IsCanonicalWord(o.salt))
      return false;
  }
  out = std::move(tx);
  return true;
}

// Parses one transaction, rejecting trailing bytes.
bool Deserialize(const std::vector<uint8_t>& bytes, SpecieTransaction& out) {
  Reader r{bytes.data(), bytes.size()};
  SpecieTransaction tx;
  if (!ReadTxFrom(r, tx))
    return false;
  if (!r.done())
    return false;
  out = std::move(tx);
  return true;
}

// Parses one transaction at off and advances off past it.
bool ReadTransactionPrefix(std::span<const uint8_t> bytes, size_t& off, SpecieTransaction& out) {
  if (off > bytes.size())
    return false;
  Reader r{bytes.data() + off, bytes.size() - off};
  SpecieTransaction tx;
  if (!ReadTxFrom(r, tx))
    return false;
  off += r.off;
  out = std::move(tx);
  return true;
}

bool Commitment(uint64_t amount, const Word& owner, const Word& salt, Word& out) {
  if (amount > A_MAX)
    return false;
  uint32_t ow[12], sw[12], o[12];
  BytesToLimbs(owner.data(), ow);
  BytesToLimbs(salt.data(), sw);
  specie_core::commitment_12(amount, ow, sw, o);
  LimbsToBytes(o, out.data());
  return true;
}

// Computes the transaction digest (txid) bound to explicit 16-bit domain limbs [N0, N1, D0, D1].
bool TxidWithDomain(const SpecieTransaction& tx, const uint32_t domain[4], Word& out) {
  if (!domain)
    return false;
  for (int i = 0; i < 4; ++i)
    if (domain[i] > 0xFFFFu)
      return false;
  if (tx.inputs.size() > MAX_INPUTS || tx.outputs.size() > MAX_OUTPUTS)
    return false;
  if (tx.fee_max > A_MAX)
    return false;
  if (tx.expiry_height > A_MAX)
    return false;
  if (tx.a_lock > A_MAX)
    return false;

  if (!IsKnownTxVersion(tx.version))
    return false;

  const uint64_t fee = tx.fee_max;
  const uint64_t expiry = tx.expiry_height;

  // spec: def:digest
  const uint32_t n_in = static_cast<uint32_t>(tx.inputs.size());
  const uint32_t n_out = static_cast<uint32_t>(tx.outputs.size());
  std::vector<Word> c_in(n_in), c_out(n_out);
  for (uint32_t i = 0; i < n_in; ++i)
    if (!Commitment(tx.inputs[i].amount, tx.inputs[i].owner, tx.inputs[i].salt, c_in[i]))
      return false;
  for (uint32_t j = 0; j < n_out; ++j)
    if (!Commitment(tx.outputs[j].amount, tx.outputs[j].owner, tx.outputs[j].salt, c_out[j]))
      return false;
  if (n_out > 0) {
    const auto& lo = tx.outputs.back();
    Word tag{};
    PutU32LE(tag.data() + 0, DOM_LAST_OUTPUT);
    Word inner;
    H2(tag.data(), lo.owner.data(), inner.data());
    H2(inner.data(), lo.salt.data(), c_out[n_out - 1].data());
  }

  auto fold_word = [&](Word& acc, const Word& w) {
    Word next;
    H2(acc.data(), w.data(), next.data());
    acc = next;
  };
  if (tx.version == specie::consensus::TX_VERSION_BRIDGE_LOCK) {
    if (tx.mint_selector >= FIELD_MODULUS)
      return false;
    Word acc = StructWord(tx.version, n_in, n_out, fee, expiry, domain);
    for (uint32_t i = 0; i < n_in; ++i)
      fold_word(acc, c_in[i]);
    for (uint32_t j = 0; j < n_out; ++j)
      fold_word(acc, c_out[j]);
    const Word lock_w = LockWord(tx.a_lock);
    fold_word(acc, tx.derived_mint_commitment());
    fold_word(acc, tx.chain_id);
    fold_word(acc, lock_w);
    out = acc;
    return true;
  }
  if (tx.version == TX_VERSION_BRIDGE_REGISTER) {
    Word acc = StructWord(tx.version, n_in, n_out, fee, expiry, domain);
    for (uint32_t i = 0; i < n_in; ++i)
      fold_word(acc, c_in[i]);
    for (uint32_t j = 0; j < n_out; ++j)
      fold_word(acc, c_out[j]);
    fold_word(acc, RegParamsChainId(tx.reg_params));
    out = acc;
    return true;
  }
  Word acc = StructWord(tx.version, n_in, n_out, fee, expiry, domain);
  for (uint32_t i = 0; i < n_in; ++i)
    fold_word(acc, c_in[i]);
  for (uint32_t j = 0; j < n_out; ++j)
    fold_word(acc, c_out[j]);
  out = acc;
  return true;
}

// Computes the transaction digest (txid) bound to the network id and fork id at height.
bool Txid(const SpecieTransaction& tx, uint32_t network_id, uint64_t height, Word& out) {
  if (network_id != specie_core::NET_MAINNET && network_id != specie_core::NET_TESTNET &&
      network_id != specie_core::NET_REGTEST)
    return false;
  uint32_t domain[4];
  specie_core::domain_limbs(network_id, height, domain);
  return TxidWithDomain(tx, domain, out);
}

bool DeriveEffects(const SpecieTransaction& tx, std::vector<uint8_t>& out) {
  const uint32_t op_count = static_cast<uint32_t>(tx.inputs.size() + tx.outputs.size());
  std::vector<uint8_t> b;
  uint8_t cnt[4];
  PutU32LE(cnt, op_count);
  b.insert(b.end(), cnt, cnt + 4);
  Word c{};
  for (const auto& in : tx.inputs) {
    if (!Commitment(in.amount, in.owner, in.salt, c))
      return false;
    b.push_back(TAG_DELETE);
    b.insert(b.end(), c.begin(), c.end());
  }
  for (const auto& o : tx.outputs) {
    if (!Commitment(o.amount, o.owner, o.salt, c))
      return false;
    b.push_back(TAG_INSERT);
    b.insert(b.end(), c.begin(), c.end());
  }
  out = std::move(b);
  return true;
}

bool VerifyTxSignaturesWithDomain(const SpecieTransaction& tx, const uint32_t domain[4]) {
  Word txid;
  if (!TxidWithDomain(tx, domain, txid))
    return false;
  for (const auto& in : tx.inputs) {
    if (!specie::ledger::VerifyTxSig(in.owner.data(), txid.data(), in.sig.data(), in.sig.size()))
      return false;
  }
  return true;
}

bool VerifyTxSignatures(const SpecieTransaction& tx, uint32_t network_id, uint64_t height) {
  if (network_id != specie_core::NET_MAINNET && network_id != specie_core::NET_TESTNET &&
      network_id != specie_core::NET_REGTEST)
    return false;
  uint32_t domain[4];
  specie_core::domain_limbs(network_id, height, domain);
  return VerifyTxSignaturesWithDomain(tx, domain);
}

// Derives the deterministic coinbase output salt from block height and output index.
Word CoinbaseSalt(uint64_t height, uint32_t index) {
  Word a{}, b{}, out{};
  // Reduce mod p to match the consensus gate limb for limb; an unreduced limb diverges at large heights.
  PutU32LE(a.data(), static_cast<uint32_t>(height) % FIELD_MODULUS);
  PutU32LE(b.data(), index % FIELD_MODULUS);
  H2(a.data(), b.data(), out.data());
  return out;
}

bool CoinbaseCommitment(uint64_t height, uint32_t index, uint64_t amount, const Word& owner, Word& out) {
  return Commitment(amount, owner, CoinbaseSalt(height, index), out);
}

static_assert(static_cast<uint64_t>(specie::consensus::EMISSION_INITIAL_UNITS) == specie_core::EMISSION_INITIAL,
              "emission initial drift: tx::Emission (consensus_constants) vs specie_core::emission (ledger.hpp)");
static_assert(static_cast<uint64_t>(specie::consensus::HALVING_INTERVAL_BLOCKS) == specie_core::HALVING_INTERVAL,
              "halving interval drift: tx::Emission (consensus_constants) vs specie_core::emission (ledger.hpp)");
// Returns the block subsidy at a height, halving every interval.
uint64_t Emission(uint64_t height) {
  const uint64_t initial = static_cast<uint64_t>(specie::consensus::EMISSION_INITIAL_UNITS);
  const uint64_t halvings = height / static_cast<uint64_t>(specie::consensus::HALVING_INTERVAL_BLOCKS);
  return halvings >= 64 ? 0 : (initial >> halvings);
}

// Returns inputs minus outputs minus any bridge lock amount, for display only. This is the fee actually
// charged only for a tx in a block (change already set); in the mempool the most a tx can pay is fee_max.
uint64_t TxFee(const SpecieTransaction& tx) {
  unsigned long long sin = 0, sout = 0;
  for (const auto& in : tx.inputs)
    sin += in.amount;
  for (const auto& o : tx.outputs)
    sout += o.amount;
  unsigned long long sink = sout;
  // a_lock is principal moved into the bridge reserve and REGISTRATION_FEE_UNITS is the burned
  // registration fee; neither is a regular tx fee.
  if (tx.version == specie::consensus::TX_VERSION_BRIDGE_LOCK)
    sink += tx.a_lock;
  else if (tx.version == specie::consensus::TX_VERSION_BRIDGE_REGISTER)
    sink += static_cast<uint64_t>(specie::consensus::REGISTRATION_FEE_UNITS);
  return sin < sink ? 0 : static_cast<uint64_t>(sin - sink);
}

std::vector<uint8_t> SerializeBlockBody(const BlockBody& body) {
  assert(
      !body.coinbase.empty() &&
      "SerializeBlockBody: a body must carry a coinbase (n_cb ≥ 1) — 'no body' is absence, not a coinbase-less body");
  std::vector<uint8_t> b;
  b.push_back(static_cast<uint8_t>(body.coinbase.size()));
  for (const auto& o : body.coinbase) {
    uint8_t a[8];
    PutU64LE(a, o.amount);
    b.insert(b.end(), a, a + 8);
    b.insert(b.end(), o.owner.begin(), o.owner.end());
  }
  {
    uint8_t nm[4];
    PutU32LE(nm, static_cast<uint32_t>(body.matured_slots.size()));
    b.insert(b.end(), nm, nm + 4);
    for (uint32_t slot : body.matured_slots) {
      uint8_t s4[4];
      PutU32LE(s4, slot);
      b.insert(b.end(), s4, s4 + 4);
    }
  }
  uint8_t cnt[BODY_TXCOUNT_BYTES];
  PutU32LE(cnt, static_cast<uint32_t>(body.txs.size()));
  b.insert(b.end(), cnt, cnt + BODY_TXCOUNT_BYTES);
  for (const auto& tx : body.txs) {
    const auto s = Serialize(tx);
    uint8_t len[4];
    PutU32LE(len, static_cast<uint32_t>(s.size()));
    b.insert(b.end(), len, len + 4);
    b.insert(b.end(), s.begin(), s.end());
  }
  AppendBridgeInSections(b, body);
  return b;
}

// spec: def:relayedextra
void AppendBridgeInSections(std::vector<uint8_t>& b, const BlockBody& body) {
  if (body.releases.empty())
    return;
  uint8_t n[4];
  PutU32LE(n, static_cast<uint32_t>(body.releases.size()));
  b.insert(b.end(), n, n + 4);
  for (const auto& r : body.releases) {
    b.insert(b.end(), r.chain_id.begin(), r.chain_id.end());
    uint8_t a[8];
    PutU64LE(a, r.gross);
    b.insert(b.end(), a, a + 8);
    b.insert(b.end(), r.dest.begin(), r.dest.end());
    b.insert(b.end(), r.nf.begin(), r.nf.end());
    uint8_t s4[4];
    PutU32LE(s4, r.index);
    b.insert(b.end(), s4, s4 + 4);
  }
  uint64_t covered = 0;
  for (const auto& w : body.witnesses) {
    assert(w.b_cnt >= 1 && w.b_cnt <= static_cast<uint32_t>(specie::consensus::MAX_BRIDGE_PROOFS) &&
           "SerializeBlockBody: each batch witness must have 1 <= b_cnt <= MAX_BRIDGE_PROOFS");
    covered += w.b_cnt;
  }
  assert(!body.witnesses.empty() &&
         body.witnesses.size() <= static_cast<size_t>(specie::consensus::MAX_RELEASE_BATCHES) &&
         covered == body.releases.size() &&
         "SerializeBlockBody: batch witnesses must be 1..=MAX_RELEASE_BATCHES with sum(b_cnt) == releases.size()");
  uint8_t n2[4];
  PutU32LE(n2, static_cast<uint32_t>(body.witnesses.size()));
  b.insert(b.end(), n2, n2 + 4);
  for (const auto& w : body.witnesses) {
    uint8_t bc[4];
    PutU32LE(bc, w.b_cnt);
    b.insert(b.end(), bc, bc + 4);
    uint8_t pl[4];
    PutU32LE(pl, static_cast<uint32_t>(w.proof.size()));
    b.insert(b.end(), pl, pl + 4);
    b.insert(b.end(), w.proof.begin(), w.proof.end());
    uint8_t vl[4];
    PutU32LE(vl, static_cast<uint32_t>(w.vk.size()));
    b.insert(b.end(), vl, vl + 4);
    b.insert(b.end(), w.vk.begin(), w.vk.end());
    for (const auto& p : w.params)
      b.insert(b.end(), p.begin(), p.end());
  }
}

static bool ReadBridgeInSections(Reader& r, BlockBody& bb);  // spec: def:relayedextra

bool DeserializeBlockBody(std::span<const uint8_t> body, BlockBody& out) {
  Reader r{body.data(), body.size()};
  BlockBody bb;
  uint8_t cbn = 0;
  if (!r.u8(cbn))
    return false;
  // spec: def:bodygrammar
  if (cbn < 1 || cbn > specie_core::MAXCB)
    return false;
  for (int i = 0; i < cbn; ++i) {
    CoinbaseOutput o;
    if (!r.u64(o.amount) || !r.word(o.owner))
      return false;
    if (o.amount > A_MAX || !IsCanonicalWord(o.owner))
      return false;
    bb.coinbase.push_back(o);
  }
  {
    uint32_t nm = 0;
    if (!r.u32(nm))
      return false;
    if (nm > specie_core::MAXCB)
      return false;
    for (uint32_t i = 0; i < nm; ++i) {
      uint32_t slot = 0;
      if (!r.u32(slot))
        return false;
      if (static_cast<uint64_t>(slot) >= specie_core::LEDGER_CAPACITY)
        return false;
      bb.matured_slots.push_back(slot);
    }
  }
  uint32_t n = 0;
  if (!r.u32(n))
    return false;
  if (n > 0xFFFF)
    return false;
  for (uint32_t i = 0; i < n; ++i) {
    uint32_t len = 0;
    if (!r.u32(len))
      return false;
    if (r.off + len > r.n)
      return false;
    std::vector<uint8_t> txbytes(body.begin() + r.off, body.begin() + r.off + len);
    r.off += len;
    SpecieTransaction tx;
    if (!Deserialize(txbytes, tx))
      return false;
    bb.txs.push_back(std::move(tx));
  }
  if (!ReadBridgeInSections(r, bb))
    return false;
  if (!r.done())
    return false;
  out = std::move(bb);
  return true;
}

bool ParseBridgeInSections(std::span<const uint8_t> body, std::size_t& off, BlockBody& out) {
  if (off > body.size())
    return false;
  Reader r{body.data() + off, body.size() - off};
  if (!ReadBridgeInSections(r, out))
    return false;
  off += r.off;
  return true;
}

// spec: def:relayedextra
static bool ReadBridgeInSections(Reader& r, BlockBody& bb) {
  if (r.done())
    return true;
  uint32_t nrel = 0;
  if (!r.u32(nrel))
    return false;
  if (nrel == 0)
    return false;
  if (nrel > static_cast<uint32_t>(specie::consensus::MAX_BRIDGE_PROOFS))
    return false;
  for (uint32_t i = 0; i < nrel; ++i) {
    BlockRelease rel;
    if (!r.word(rel.chain_id) || !r.u64(rel.gross) || !r.word(rel.dest) || !r.word(rel.nf))
      return false;
    if (!r.u32(rel.index))
      return false;
    if (static_cast<uint64_t>(rel.index) >= specie_core::LEDGER_CAPACITY)
      return false;
    if (rel.gross > static_cast<uint64_t>(specie::consensus::MAX_RELEASE_AMOUNT_UNITS))
      return false;
    if (!IsCanonicalWord(rel.chain_id) || !IsCanonicalWord(rel.dest) || !IsCanonicalWord(rel.nf))
      return false;
    bb.releases.push_back(rel);
  }
  uint32_t nwit = 0;
  if (!r.u32(nwit))
    return false;
  if (nwit == 0 || nwit > static_cast<uint32_t>(specie::consensus::MAX_RELEASE_BATCHES))
    return false;
  uint64_t covered = 0;
  for (uint32_t i = 0; i < nwit; ++i) {
    ReleaseWitness w;
    if (!r.u32(w.b_cnt))
      return false;
    if (w.b_cnt == 0 || w.b_cnt > static_cast<uint32_t>(specie::consensus::MAX_BRIDGE_PROOFS))
      return false;
    uint32_t plen = 0, vlen = 0;
    if (!r.u32(plen))
      return false;
    if (plen > MAX_RELEASE_PROOF_BYTES)
      return false;
    if (plen > r.n - r.off)
      return false;
    w.proof.resize(plen);
    if (plen && !r.take(w.proof.data(), plen))
      return false;
    if (!r.u32(vlen))
      return false;
    if (vlen > MAX_RELEASE_VK_BYTES)
      return false;
    if (vlen > r.n - r.off)
      return false;
    w.vk.resize(vlen);
    if (vlen && !r.take(w.vk.data(), vlen))
      return false;
    for (auto& p : w.params) {
      if (!r.word(p))
        return false;
      if (!IsCanonicalWord(p))
        return false;
    }
    covered += w.b_cnt;
    bb.witnesses.push_back(std::move(w));
  }
  if (covered != nrel)
    return false;
  return true;
}

bool VerifyBlockBodySignatures(std::span<const uint8_t> body, uint32_t network_id, uint64_t height) {
  BlockBody bb;
  return DeserializeBlockBody(body, bb) && VerifyBlockBodySignatures(bb, network_id, height);
}

bool VerifyBlockBodySignatures(const BlockBody& bb, uint32_t network_id, uint64_t height) {
  for (const auto& tx : bb.txs)
    if (!VerifyTxSignatures(tx, network_id, height))
      return false;
  return true;
}

}
