// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests BRIDGE_LOCK (version-2 transactions) against the vendored reference consensus,
// with no locally authored known-answer vectors.
// Wire, digest and signature: the version-2 vector from the conformance KATs round-trips
// byte-identically and matches its pinned txid; a version-1 vector still verifies against the
// unchanged version-1 digest; re-tagging a transaction's version changes its txid.
// Block value gate (signature-free): a well-formed lock block connects, and the BridgeLock reject
// reasons reachable from C++ fire; the remaining ones are prover-side.

#include <tx/transaction.hpp>
#include <chainstate/wallet_abi.h>
#include <consensus/consensus_constants.h>
#include <ledger/ledger_abi.h>
#include <chainstate/bridge_abi.h>
#include <chainstate/block_commit.hpp>
#include <consensus/registry_tree.hpp>
#include <consensus/ledger.hpp>
#include <ledger/word_codec.h>

#include <univalue.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <cstdio>
#include <fstream>
#include <set>
#include <sstream>
#include <string>
#include <vector>

using namespace specie::tx;

namespace {
void Check(bool c, const char* w) {
  BOOST_CHECK_MESSAGE(c, w);
}

std::vector<uint8_t> HexToBytes(const std::string& s) {
  std::vector<uint8_t> b;
  b.reserve(s.size() / 2);
  for (size_t i = 0; i + 1 < s.size(); i += 2)
    b.push_back((uint8_t)std::strtoul(s.substr(i, 2).c_str(), nullptr, 16));
  return b;
}
std::string ToHex(const std::vector<uint8_t>& b) {
  static const char* k = "0123456789abcdef";
  std::string s;
  for (uint8_t c : b) {
    s.push_back(k[c >> 4]);
    s.push_back(k[c & 0xf]);
  }
  return s;
}
std::string TxidDisplay(const Word& w) {
  char b[97];
  for (int i = 0; i < 12; ++i) {
    const uint32_t v = (uint32_t)w[i * 4] | ((uint32_t)w[i * 4 + 1] << 8) | ((uint32_t)w[i * 4 + 2] << 16) |
                       ((uint32_t)w[i * 4 + 3] << 24);
    std::snprintf(b + i * 8, 9, "%08x", v);
  }
  return std::string(b, 96);
}

Word Pat(uint8_t base) {
  Word w{};
  for (int i = 0; i < 12; ++i)
    w[i * 4] = base + i;
  return w;
}

std::set<Word> g_live;
int32_t LiveFn(const uint8_t* c, void*) {
  Word w{};
  for (int i = 0; i < 48; ++i)
    w[i] = c[i];
  return g_live.count(w) ? 1 : 0;
}

BlockBody BuildBody(uint64_t,
                    uint64_t cb_amount,
                    const Word& cb_owner,
                    uint32_t version,
                    const Word& chain_id,
                    uint64_t a_lock,
                    const Word& mint,
                    const std::vector<TxOutput>& ins,
                    const std::vector<TxOutput>& outs,
                    uint32_t mint_selector = 0) {
  BlockBody bb;
  bb.coinbase.push_back(CoinbaseOutput{cb_amount, cb_owner});
  SpecieTransaction t;
  t.version = static_cast<uint8_t>(version);
  t.fee_max = 4294967295ull;
  t.expiry_height = 4294967295ull;
  t.chain_id = chain_id;
  t.a_lock = a_lock;
  t.mint_selector = mint_selector;
  t.dest = mint;
  Word nonce{};
  nonce[0] = 0x9;
  t.nonce = nonce;
  for (const auto& i : ins) {
    TxInput in;
    in.amount = i.amount;
    in.owner = i.owner;
    in.salt = i.salt;
    in.index = 0;
    t.inputs.push_back(in);
  }
  for (const auto& o : outs) {
    TxOutput out;
    out.amount = o.amount;
    out.owner = o.owner;
    out.salt = o.salt;
    out.index = 0;
    t.outputs.push_back(out);
  }
  bb.txs.push_back(std::move(t));
  return bb;
}

specie_core::RegistryTree g_registry;

void RegisterChain(const Word& chain_id) {
  specie_core::W12 cid{}, anchor{};
  specie::ledger::WordFromBytes(chain_id.data(), cid.data());
  g_registry.register_chain(cid, anchor);
}

int32_t Gate(const BlockBody& bb, uint64_t height, int32_t& sub, bool with_registry = true) {
  sub = -1;
  specie::chainstate::LedgerBlockView lv;
  specie::chainstate::BuildLedgerBlockView(bb, height, lv);
  const SpecieBlockView v = lv.view();
  return specie_ledger_check_block_view(&v,
                                        height,
                                        2,
                                        &LiveFn,
                                        nullptr,
                                        &sub,
                                        with_registry ? &g_registry : nullptr,
                                        0);
}
}

BOOST_AUTO_TEST_SUITE(bridge_lock)

BOOST_AUTO_TEST_CASE(wire_digest_signature) {
  UniValue kats;
  {
    std::ifstream f("conformance/tx_kats.json");
    BOOST_REQUIRE_MESSAGE(bool(f), "open conformance/tx_kats.json");
    std::stringstream ss;
    ss << f.rdbuf();
    BOOST_REQUIRE_MESSAGE(kats.read(ss.str()), "parse tx_kats.json");
  }
  auto find_vec = [&](const std::string& name) -> UniValue {
    const UniValue& vs = kats["vectors"];
    for (size_t i = 0; i < vs.size(); ++i)
      if (vs[i]["name"].get_str() == name)
        return vs[i];
    return UniValue();
  };

  {
    const UniValue v = find_vec("bridge_lock_1in1out");
    Check(v.isObject(), "tx_kats has bridge_lock_1in1out");
    const auto bytes = HexToBytes(v["serialized_hex"].get_str());
    SpecieTransaction tx;
    Check(Deserialize(bytes, tx), "v2 vector deserializes");
    Check(tx.version == 2, "v2 version == 2");
    Check(tx.inputs.size() == 1 && tx.outputs.size() == 1, "v2 shape 1-in/1-out (no burn output)");
    Check(!(tx.chain_id == Word{}), "v2 chain_id non-zero");
    Check(!(tx.dest == Word{}), "v2 mint opening (dest) non-zero");
    Check(Serialize(tx) == bytes, "v2 re-serialize byte-identical (chain_id ‖ a_lock ‖ mint_selector ‖ dest ‖ nonce)");
    Word id{};
    Check(Txid(tx, 1u, 0, id), "v2 txid computed");
    Check(TxidDisplay(id) == v["txid"].get_str(), "v2 txid == pinned KAT (10-Word fold: +mint +chain_id +lock_word)");
    Check(!VerifyTxSignatures(tx, 1u, 0), "v2 signature gate runs the v2 digest + rejects the placeholder sig");
    auto t1 = tx;
    t1.version = 1;
    Word id1{};
    Check(Txid(t1, 1u, 0, id1) && id1 != id, "re-tagging v2->v1 changes txid (no cross-version replay)");
  }

  {
    const UniValue v = find_vec("simple_1in1out");
    Check(v.isObject(), "tx_kats has simple_1in1out (v1)");
    const auto bytes = HexToBytes(v["serialized_hex"].get_str());
    SpecieTransaction tx;
    Check(Deserialize(bytes, tx) && tx.version == 1, "v1 vector deserializes (version 1)");
    Check(Serialize(tx) == bytes, "v1 re-serialize byte-identical");
    Word id{};
    Check(Txid(tx, 1u, 0, id) && TxidDisplay(id) == v["txid"].get_str(), "v1 txid == pinned KAT (unchanged)");
    auto t2 = tx;
    t2.version = 2;
    Word id2{};
    Check(Txid(t2, 1u, 0, id2) && id2 != id, "re-tagging v1->v2 changes txid");
  }

  {
    const UniValue v = find_vec("worked_example_2in2out");
    Check(v.isObject(), "tx_kats has worked_example_2in2out (v1, 2-out)");
    const auto bytes = HexToBytes(v["serialized_hex"].get_str());
    SpecieTransaction tx;
    Check(Deserialize(bytes, tx) && tx.version == 1 && tx.outputs.size() == 2, "2in2out v1 deserializes");
    Check(Serialize(tx) == bytes, "2in2out re-serialize byte-identical");
    Word id{};
    Check(Txid(tx, 1u, 0, id) && TxidDisplay(id) == v["txid"].get_str(),
          "2in2out txid == pinned KAT (committed output[0] + floating last output)");
  }
}

BOOST_AUTO_TEST_CASE(value_gate) {
  const uint64_t H = 5;
  const Word owner = Pat(0xA0), chain = Pat(0x33), mint = Pat(0x5C);
  const uint64_t FLOOR = static_cast<uint64_t>(specie::consensus::FLOOR_UNITS);
  TxOutput in{50000, owner, Pat(0x11)};
  Word in_c{};
  Check(Commitment(in.amount, in.owner, in.salt, in_c), "input commitment");
  g_live.clear();
  g_live.insert(in_c);
  g_registry = specie_core::RegistryTree{};
  RegisterChain(chain);

  {
    const uint64_t a_lock = static_cast<uint64_t>(specie::consensus::MIN_LOCK_AMOUNT_UNITS);
    const uint64_t sec = static_cast<uint64_t>(specie_sec_fee(H, in.amount));
    const uint64_t realized = static_cast<uint64_t>(specie_realized_fee(2, 2, 1, 1));
    TxOutput change{in.amount - a_lock - realized - sec, owner, Pat(0x70)};
    const uint64_t cb = Emission(H) + sec;
    int32_t sub = 0;
    const int32_t r = Gate(BuildBody(H, cb, owner, 2, chain, a_lock, mint, {in}, {change}), H, sub);
    Check(
        r == 0,
        "well-formed BRIDGE_LOCK block CONNECTS (a_lock >= MIN_LOCK, change >= FLOOR, security fee paid to coinbase)");
  }
  {
    TxOutput o1{700, owner, Pat(0x60)}, o2{298, owner, Pat(0x61)};
    int32_t sub = 0;
    const int32_t r = Gate(BuildBody(H, Emission(H), owner, 2, chain, FLOOR, mint, {in}, {o1, o2}), H, sub);
    Check(r != 0 && sub == 17, "v2 n_out=2 -> BridgeLockInvalidOutputs (ord 17)");
  }
  {
    int32_t sub = 0;
    const int32_t r = Gate(BuildBody(H, Emission(H), owner, 2, chain, FLOOR, mint, {in}, {}), H, sub);
    Check(r != 0 && sub == 17,
          "v2 n_out=0 -> BridgeLockInvalidOutputs (ord 17; lock change-output adopted: exactly one output)");
  }
  {
    TxOutput change{28998, owner, Pat(0x70)};
    int32_t sub = 0;
    const int32_t r = Gate(BuildBody(H, Emission(H), owner, 2, chain, 1, mint, {in}, {change}), H, sub);
    Check(r != 0 && sub == 18, "v2 a_lock < FLOOR -> BridgeLockAmountOutOfRange (ord 18)");
  }
  {
    // MIN_LOCK_AMOUNT = 21084.
    TxOutput change{28998, owner, Pat(0x70)};
    int32_t sub = 0;
    const int32_t r = Gate(BuildBody(H, Emission(H), owner, 2, chain, 21083, mint, {in}, {change}), H, sub);
    Check(r != 0 && sub == 18, "v2 a_lock = MIN_LOCK_AMOUNT-1 -> BridgeLockAmountOutOfRange (ord 18)");
  }
  {
    // A_MAX = 2^32 - 1. Without the upper bound this falls through to conservation (BadConservation, ord 10).
    TxOutput change{28998, owner, Pat(0x70)};
    int32_t sub = 0;
    const int32_t r = Gate(BuildBody(H, Emission(H), owner, 2, chain, 4294967296ull, mint, {in}, {change}), H, sub);
    Check(r != 0 && sub == 18, "v2 a_lock = A_MAX+1 -> BridgeLockAmountOutOfRange (ord 18)");
    Check(sub == (int32_t)specie_core::Reject::BridgeLockAmountOutOfRange, "ord 18 is BridgeLockAmountOutOfRange");
  }
  {
    TxOutput change{28998, owner, Pat(0x70)};
    const uint32_t kP = 0x7f000001u;
    int32_t sub = 0;
    const int32_t r = Gate(BuildBody(H, Emission(H), owner, 2, chain, FLOOR, Pat(0x71), {in}, {change}, kP), H, sub);
    Check(r == -1, "v2 mint_selector >= p -> ABI malformed input (-1), never reserved ord 22");
  }
  {
    // mint_selector = P-1 is the largest canonical selector; the otherwise well-formed lock connects.
    const uint32_t kPMinus1 = 0x7f000000u;
    const uint64_t a_lock = static_cast<uint64_t>(specie::consensus::MIN_LOCK_AMOUNT_UNITS);
    const uint64_t sec = static_cast<uint64_t>(specie_sec_fee(H, in.amount));
    const uint64_t realized = static_cast<uint64_t>(specie_realized_fee(2, 2, 1, 1));
    TxOutput change{in.amount - a_lock - realized - sec, owner, Pat(0x70)};
    int32_t sub = 0;
    const int32_t r =
        Gate(BuildBody(H, Emission(H) + sec, owner, 2, chain, a_lock, mint, {in}, {change}, kPMinus1), H, sub);
    Check(r == 0, "v2 mint_selector = p-1 is accepted");
  }
}

BOOST_AUTO_TEST_CASE(writer_reader_roundtrip_v2) {
  const uint64_t H = 5;
  const Word owner = Pat(0xA0), chain = Pat(0x33), mint = Pat(0x5C);
  const uint64_t FLOOR = static_cast<uint64_t>(specie::consensus::FLOOR_UNITS);

  TxInput in;
  in.amount = 50000;
  in.owner = owner;
  in.salt = Pat(0x11);
  Word in_c{};
  Check(Commitment(in.amount, in.owner, in.salt, in_c), "input commitment");
  g_live.clear();
  g_live.insert(in_c);
  g_registry = specie_core::RegistryTree{};
  RegisterChain(chain);

  const uint64_t a_lock = static_cast<uint64_t>(specie::consensus::MIN_LOCK_AMOUNT_UNITS);
  const uint64_t sec = static_cast<uint64_t>(specie_sec_fee(H, 50000));
  const uint64_t realized = static_cast<uint64_t>(specie_realized_fee(2, 2, 1, 1));
  const uint64_t change_amt = 50000 - a_lock - realized - sec;

  BlockBody bb;
  bb.coinbase.push_back({Emission(H) + sec, owner});
  SpecieTransaction t;
  t.version = 2;
  t.fee_max = 4294967295ull;
  t.expiry_height = 4294967295ull;
  Word nz{};
  nz[0] = 0x9;
  t.chain_id = chain;
  t.a_lock = a_lock;
  t.mint_selector = 0;
  t.dest = mint;
  t.nonce = nz;
  t.inputs.push_back(in);
  t.outputs.push_back({change_amt, owner, Pat(0x70)});
  bb.txs.push_back(t);

  int32_t sub = -1;
  const int32_t r = Gate(bb, H, sub);
  Check(r == 0, "BuildLedgerBlockView -> specie_ledger_check_block_view validates a nonzero v2 lock block");

  BlockBody bb2 = bb;
  bb2.txs[0].a_lock = FLOOR + 1;
  int32_t sub2 = -1;
  const int32_t r2 = Gate(bb2, H, sub2);
  Check(r2 != 0, "perturbing a_lock breaks conservation at the gate (field is live through the view)");

  BlockBody bb3 = bb;
  bb3.txs[0].expiry_height = H - 1;
  int32_t sub3 = -1;
  const int32_t r3 = Gate(bb3, H, sub3);
  Check(r3 != 0 && sub3 == (int)specie_core::Reject::ExpiredTx,
        "an expired v2 tx is rejected ExpiredTx through the view mapping (#2: expiry_height is carried)");
}

BOOST_AUTO_TEST_CASE(unregistered_chain_lock) {
  const uint64_t H = 5;
  const Word owner = Pat(0xA0), chain = Pat(0x33), other = Pat(0x44), mint = Pat(0x5C);
  const uint64_t FLOOR = static_cast<uint64_t>(specie::consensus::FLOOR_UNITS);
  TxOutput in{50000, owner, Pat(0x11)};
  Word in_c{};
  Check(Commitment(in.amount, in.owner, in.salt, in_c), "input commitment");
  g_live.clear();
  g_live.insert(in_c);
  const uint64_t a_lock = static_cast<uint64_t>(specie::consensus::MIN_LOCK_AMOUNT_UNITS);
  const uint64_t sec = static_cast<uint64_t>(specie_sec_fee(H, in.amount));
  const uint64_t realized = static_cast<uint64_t>(specie_realized_fee(2, 2, 1, 1));
  const uint64_t cb = Emission(H) + sec;
  TxOutput change{in.amount - a_lock - realized - sec, owner, Pat(0x70)};

  g_registry = specie_core::RegistryTree{};
  RegisterChain(chain);
  {
    int32_t sub = 0;
    Check(Gate(BuildBody(H, cb, owner, 2, chain, a_lock, mint, {in}, {change}), H, sub) == 0,
          "a lock into a REGISTERED chain still validates (control)");
  }
  {
    g_registry = specie_core::RegistryTree{};
    RegisterChain(other);
    int32_t sub = 0;
    const int32_t r = Gate(BuildBody(H, cb, owner, 2, chain, a_lock, mint, {in}, {change}), H, sub);
    Check(r != 0 && sub == (int32_t)specie_core::Reject::BridgeLockUnregisteredChain,
          "a lock into an UNREGISTERED chain -> BridgeLockUnregisteredChain (ord 26)");
  }
  {
    g_registry = specie_core::RegistryTree{};
    RegisterChain(chain);
    int32_t sub = 0;
    const int32_t r = Gate(BuildBody(H, cb, owner, 2, chain, a_lock, mint, {in}, {change}), H, sub, false);
    Check(r != 0 && sub == (int32_t)specie_core::Reject::BridgeLockUnregisteredChain,
          "a NULL registry is treated as EMPTY -> the lock is rejected (fail-closed), even though the "
          "chain IS registered in the registry the caller failed to pass");
  }
  {
    g_registry = specie_core::RegistryTree{};
    int32_t sub = 0;
    const uint64_t v1_realized = static_cast<uint64_t>(specie_realized_fee(2, 1, 1, 1));
    const uint64_t v1_sec = static_cast<uint64_t>(specie_sec_fee(H, in.amount));
    TxOutput v1_change{in.amount - v1_realized - v1_sec, owner, Pat(0x70)};
    const int32_t r =
        Gate(BuildBody(H, Emission(H) + v1_sec, owner, 1, Word{}, 0, Word{}, {in}, {v1_change}), H, sub, false);
    Check(r == 0, "a v1 block validates with NO registry — the unregistered-chain check is v2-only");
  }
}

BOOST_AUTO_TEST_CASE(mint_commitment_abi) {
  {
    UniValue ek;
    std::ifstream f("conformance/execution_kats.json");
    BOOST_REQUIRE_MESSAGE(bool(f), "open conformance/execution_kats.json");
    std::stringstream ss;
    ss << f.rdbuf();
    BOOST_REQUIRE_MESSAGE(ek.read(ss.str()), "parse execution_kats.json");
    const UniValue& s = ek["bridge_lock_sample"];
    Check(s.isObject(), "execution_kats has bridge_lock_sample");
    auto display_to_le_bytes = [](const std::string& disp, uint8_t* out48) {
      for (int i = 0; i < 12; ++i) {
        const uint32_t v = (uint32_t)std::strtoul(disp.substr(i * 8, 8).c_str(), nullptr, 16);
        out48[i * 4] = v & 0xff;
        out48[i * 4 + 1] = (v >> 8) & 0xff;
        out48[i * 4 + 2] = (v >> 16) & 0xff;
        out48[i * 4 + 3] = (v >> 24) & 0xff;
      }
    };
    uint8_t chain_id[48], dest[48], nonce[48], out[48];
    display_to_le_bytes(s["chain_id"].get_str(), chain_id);
    display_to_le_bytes(s["dest_word"].get_str(), dest);
    display_to_le_bytes(s["nonce_word"].get_str(), nonce);
    const int32_t rc = specie_mint_commitment(chain_id, (uint32_t)s["mint_selector"].getInt<int>(), dest, nonce, out);
    Check(rc == 1, "specie_mint_commitment returns ok");
    Word w{};
    for (int i = 0; i < 48; ++i)
      w[i] = out[i];
    Check(TxidDisplay(w) == s["mint_commitment"].get_str(),
          "specie_mint_commitment(chain,token,dest,nonce) == KAT mint_commitment");
    uint8_t junk[48];
    Check(specie_mint_commitment(chain_id, 7, nullptr, nonce, junk) < 0, "null dest -> error");
    Check(specie_mint_commitment(chain_id, 0x7f000001u, dest, nonce, junk) == -1,
          "mint_selector >= p -> -1 (no abort)");
    uint8_t noncanon_p[48]{}, noncanon_max[48]{};
    noncanon_p[0] = 0x01;
    noncanon_p[3] = 0x7f;
    noncanon_max[0] = noncanon_max[1] = noncanon_max[2] = noncanon_max[3] = 0xff;
    Check(specie_mint_commitment(noncanon_p, 7, dest, nonce, junk) == -1, "non-canonical chain_id -> -1");
    Check(specie_mint_commitment(chain_id, 7, noncanon_max, nonce, junk) == -1, "non-canonical dest -> -1");
    Check(specie_mint_commitment(chain_id, 7, dest, noncanon_p, junk) == -1, "non-canonical nonce -> -1");
  }
}

BOOST_AUTO_TEST_SUITE_END()
