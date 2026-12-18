// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the SpecieTransaction wire format. Covers the canonical serialize/deserialize
// round-trip, rejection of non-canonical encodings (non-canonical Word, amount above A_MAX, count
// over MAX, bad version, trailing or truncated bytes), and txid determinism: it depends on
// openings and fee and excludes signatures. Also covers the leaf-effects batch (delete inputs,
// insert outputs via the C++ Commitment and poseidon2), the per-tx signature gate, and the block
// body (tx list) with its block gate. All commitment and digest math is the vendored C++ poseidon2.

#include <algorithm>
#include <tx/transaction.hpp>
#include <chainstate/block_transition.hpp>
#include <consensus/consensus_constants.h>
#include <ledger/ledger_abi.h>
#include <ledger/word_codec.h>
#include <consensus/signing_domain.hpp>

#include <univalue.h>
#include <boost/test/unit_test.hpp>

#include <array>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

extern "C" int32_t specie_tx_digest(const uint8_t* tx_bytes,
                                    size_t len,
                                    uint32_t network_id,
                                    uint64_t height,
                                    uint8_t out_dig[48]);

using namespace specie::tx;

namespace {
constexpr size_t SIG_BYTES = 6404;
Word Wd(uint8_t base) {
  Word w{};
  for (int i = 0; i < 12; ++i)
    w[i * 4] = base + i;
  return w;
}
uint32_t GetU32LE(const uint8_t* p) {
  uint32_t v = 0;
  for (int i = 0; i < 4; ++i)
    v |= uint32_t(p[i]) << (8 * i);
  return v;
}
SpecieTransaction MakeTx() {
  SpecieTransaction tx;
  tx.inputs.push_back({500, Wd(0x10), Wd(0x20), std::vector<uint8_t>(SIG_BYTES, 0x07)});
  tx.inputs.push_back({300, Wd(0x30), Wd(0x40), std::vector<uint8_t>(SIG_BYTES, 0x08)});
  tx.outputs.push_back({600, Wd(0x50), Wd(0x60)});
  tx.outputs.push_back({198, Wd(0x70), Wd(0x80)});
  return tx;
}
}

BOOST_AUTO_TEST_SUITE(transaction)

BOOST_AUTO_TEST_CASE(wire_format_txid_effects_block_gate) {
  {
    const auto tx = MakeTx();
    const auto bytes = Serialize(tx);
    SpecieTransaction back;
    BOOST_CHECK_MESSAGE(Deserialize(bytes, back), "deserialize ok");
    BOOST_CHECK_MESSAGE(back.inputs.size() == 2 && back.outputs.size() == 2, "counts preserved");
    BOOST_CHECK_MESSAGE(back.inputs[0].amount == 500 && back.inputs[0].owner == Wd(0x10) &&
                            back.inputs[0].salt == Wd(0x20) && back.inputs[0].sig.size() == SIG_BYTES,
                        "input 0 preserved");
    BOOST_CHECK_MESSAGE(back.outputs[1].amount == 198 && back.outputs[1].owner == Wd(0x70), "output 1 preserved");
    BOOST_CHECK_MESSAGE(Serialize(back) == bytes, "re-serialize is byte-identical");
  }

  {
    const auto tx = MakeTx();
    SpecieTransaction o;
    auto t1 = tx;
    t1.inputs[0].owner = Word{0x01, 0x00, 0x00, 0x7f};
    BOOST_CHECK_MESSAGE(!Deserialize(Serialize(t1), o), "non-canonical Word (limb == p) rejected");
    auto t2 = tx;
    t2.outputs[0].amount = A_MAX + 1;
    BOOST_CHECK_MESSAGE(!Deserialize(Serialize(t2), o), "amount > A_MAX rejected");
    auto bad = Serialize(tx);
    bad[1] = MAX_INPUTS + 1;
    BOOST_CHECK_MESSAGE(!Deserialize(bad, o), "n_in > MAX_INPUTS rejected");
    // The patched count above also runs out of bytes; these fully backed counts are otherwise
    // well formed, so only the count caps reject them.
    {
      auto in_max = tx;
      while (in_max.inputs.size() < static_cast<size_t>(MAX_INPUTS))
        in_max.inputs.push_back({1, Wd(0x10), Wd(0x20), {}});
      BOOST_CHECK_MESSAGE(Deserialize(Serialize(in_max), o), "n_in == MAX_INPUTS parses");
      in_max.inputs.push_back({1, Wd(0x10), Wd(0x20), {}});
      BOOST_CHECK_MESSAGE(!Deserialize(Serialize(in_max), o), "fully backed n_in == MAX_INPUTS+1 rejected");
      auto out_max = tx;
      while (out_max.outputs.size() < static_cast<size_t>(MAX_OUTPUTS))
        out_max.outputs.push_back({1, Wd(0x50), Wd(0x60)});
      BOOST_CHECK_MESSAGE(Deserialize(Serialize(out_max), o), "n_out == MAX_OUTPUTS parses");
      out_max.outputs.push_back({1, Wd(0x50), Wd(0x60)});
      BOOST_CHECK_MESSAGE(!Deserialize(Serialize(out_max), o), "fully backed n_out == MAX_OUTPUTS+1 rejected");
    }
    {
      const Word nc{0x01, 0x00, 0x00, 0x7f};
      auto ts = tx;
      ts.inputs[1].salt = nc;
      BOOST_CHECK_MESSAGE(!Deserialize(Serialize(ts), o), "non-canonical input salt rejected");
      auto to = tx;
      to.outputs[1].owner = nc;
      BOOST_CHECK_MESSAGE(!Deserialize(Serialize(to), o), "non-canonical output owner rejected");
      auto tos = tx;
      tos.outputs[0].salt = nc;
      BOOST_CHECK_MESSAGE(!Deserialize(Serialize(tos), o), "non-canonical output salt rejected");
      auto ta = tx;
      ta.inputs[1].amount = A_MAX + 1;
      BOOST_CHECK_MESSAGE(!Deserialize(Serialize(ta), o), "input amount > A_MAX rejected");
      auto tam = tx;
      tam.inputs[1].amount = A_MAX;
      tam.outputs[0].amount = A_MAX;
      BOOST_CHECK_MESSAGE(Deserialize(Serialize(tam), o), "amounts == A_MAX parse (control)");
    }
    auto badver = Serialize(tx);
    badver[0] = 9;
    BOOST_CHECK_MESSAGE(!Deserialize(badver, o), "bad version rejected");
    auto trail = Serialize(tx);
    trail.push_back(0xAB);
    BOOST_CHECK_MESSAGE(!Deserialize(trail, o), "trailing bytes rejected");
    auto trunc = Serialize(tx);
    trunc.pop_back();
    BOOST_CHECK_MESSAGE(!Deserialize(trunc, o), "truncated buffer rejected");
  }

  {
    const auto tx = MakeTx();
    Word id1, id2;
    BOOST_CHECK_MESSAGE(Txid(tx, 1u, 0, id1), "txid computed");
    BOOST_CHECK_MESSAGE(Txid(tx, 1u, 0, id2) && id1 == id2, "txid deterministic");
    auto t_amt = tx;
    t_amt.inputs[0].amount = 501;
    t_amt.outputs[0].amount = 601;
    Word id3;
    BOOST_CHECK_MESSAGE(Txid(t_amt, 1u, 0, id3) && id3 != id1, "txid depends on the openings (commitments)");
    auto t_fee = tx;
    t_fee.fee_max = 100;
    Word id4;
    BOOST_CHECK_MESSAGE(Txid(t_fee, 1u, 0, id4) && id4 != id1, "txid depends on fee_max (the signed ceiling)");
    auto t_chg = tx;
    t_chg.outputs[1].amount = 100;
    Word id_chg;
    BOOST_CHECK_MESSAGE(Txid(t_chg, 1u, 0, id_chg) && id_chg == id1, "txid EXCLUDES the floating-change amount");
    auto t_exp = tx;
    t_exp.expiry_height = 1;
    Word id_exp;
    BOOST_CHECK_MESSAGE(Txid(t_exp, 1u, 0, id_exp) && id_exp != id1, "txid depends on expiry_height");
    auto t_exp_hi = tx;
    t_exp_hi.expiry_height = uint64_t{1} << 16;
    Word id_exp_hi;
    BOOST_CHECK_MESSAGE(Txid(t_exp_hi, 1u, 0, id_exp_hi) && id_exp_hi != id1 && id_exp_hi != id_exp,
                        "txid depends on the high half of expiry_height");
    auto t_fee_hi = tx;
    t_fee_hi.fee_max = uint64_t{1} << 16;
    Word id_fee_hi;
    BOOST_CHECK_MESSAGE(Txid(t_fee_hi, 1u, 0, id_fee_hi) && id_fee_hi != id1,
                        "txid depends on the high half of fee_max");
    auto t_out0 = tx;
    t_out0.outputs[0].owner = Wd(0x51);
    Word id_out0;
    BOOST_CHECK_MESSAGE(Txid(t_out0, 1u, 0, id_out0) && id_out0 != id1, "txid depends on a fixed output's owner");
    auto t_chg_owner = tx;
    t_chg_owner.outputs[1].owner = Wd(0x71);
    Word id_chg_owner;
    BOOST_CHECK_MESSAGE(Txid(t_chg_owner, 1u, 0, id_chg_owner) && id_chg_owner != id1,
                        "txid depends on the floating change owner");
    auto t_sig = tx;
    t_sig.inputs[0].sig.assign(SIG_BYTES, 0xFF);
    Word id5;
    BOOST_CHECK_MESSAGE(Txid(t_sig, 1u, 0, id5) && id5 == id1, "txid excludes the signature");
  }

  {
    const auto tx = MakeTx();
    std::vector<uint8_t> eff;
    BOOST_CHECK_MESSAGE(DeriveEffects(tx, eff), "effects derived");
    BOOST_CHECK_MESSAGE(GetU32LE(eff.data()) == 4u, "op_count == n_in + n_out (2+2)");
    Word c0;
    BOOST_CHECK_MESSAGE(Commitment(tx.inputs[0].amount, tx.inputs[0].owner, tx.inputs[0].salt, c0), "commit input0");
    BOOST_CHECK_MESSAGE(eff[4] == 0x01 && std::memcmp(eff.data() + 5, c0.data(), 48) == 0,
                        "op0 = DELETE(input0 commitment)");
    Word o0;
    BOOST_CHECK_MESSAGE(Commitment(tx.outputs[0].amount, tx.outputs[0].owner, tx.outputs[0].salt, o0),
                        "commit output0");
    BOOST_CHECK_MESSAGE(eff[102] == 0x00 && std::memcmp(eff.data() + 103, o0.data(), 48) == 0,
                        "op2 = INSERT(output0 commitment)");
    BOOST_CHECK_MESSAGE(eff.size() == 4u + 4u * (1u + 48u), "effects buffer length == 4 + op_count*49");
  }

  {
    auto tx = MakeTx();
    BOOST_CHECK_MESSAGE(!VerifyTxSignatures(tx, 1u, 0), "garbage input signatures -> verify fails");
  }

  {
    BlockBody cb_only;
    cb_only.coinbase.push_back({5000, Wd(0x10)});
    const auto bare = SerializeBlockBody(cb_only);
    BOOST_CHECK_MESSAGE(bare.size() == 65 && bare[0] == 1,
                        "bare-coinbase body == {n_cb=1, cb, n_matured=0, tx_count=0}");
    BlockBody parsed;
    BOOST_CHECK_MESSAGE(DeserializeBlockBody(bare, parsed) && parsed.coinbase.size() == 1 && parsed.txs.empty(),
                        "bare body parses to 1 coinbase, 0 txs");
    BOOST_CHECK_MESSAGE(VerifyBlockBodySignatures(bare, 1u, 0), "coinbase-only body -> gate vacuously valid");

    auto ncb0 = bare;
    ncb0[0] = 0x00;
    BOOST_CHECK_MESSAGE(!DeserializeBlockBody(ncb0, parsed), "n_cb == 0 (coinbase-less) must be refused");

    BlockBody with_tx;
    with_tx.coinbase.push_back({5000, Wd(0x10)});
    with_tx.txs.push_back(MakeTx());
    const auto body1 = SerializeBlockBody(with_tx);
    BOOST_CHECK_MESSAGE(DeserializeBlockBody(body1, parsed) && parsed.txs.size() == 1, "coinbase + 1-tx body parses");
    BOOST_CHECK_MESSAGE(!VerifyBlockBodySignatures(body1, 1u, 0), "tx with garbage sig in body -> gate rejects");
    auto trunc = body1;
    trunc.pop_back();
    BOOST_CHECK_MESSAGE(!DeserializeBlockBody(trunc, parsed) && !VerifyBlockBodySignatures(trunc, 1u, 0),
                        "malformed block body rejected");
    auto trail = bare;
    trail.push_back(0x01);
    BOOST_CHECK_MESSAGE(!VerifyBlockBodySignatures(trail, 1u, 0), "block body with trailing bytes rejected");
  }
}

BOOST_AUTO_TEST_CASE(v2_bridge_lock_wire_and_txid) {
  auto MakeV2 = [] {
    SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    t.chain_id = Wd(0x33);
    t.a_lock = 21000;
    t.mint_selector = 9;
    t.dest = Wd(0x90);
    t.nonce = Wd(0x91);
    t.inputs.push_back({500, Wd(0x10), Wd(0x20), std::vector<uint8_t>(SIG_BYTES, 0x07)});
    t.outputs.push_back({498, Wd(0x50), Wd(0x60)});
    return t;
  };

  {
    const auto tx = MakeV2();
    const auto bytes = Serialize(tx);
    SpecieTransaction back;
    BOOST_CHECK_MESSAGE(Deserialize(bytes, back), "v2 deserialize ok");
    BOOST_CHECK_MESSAGE(back.version == specie::consensus::TX_VERSION_BRIDGE_LOCK, "v2 version preserved");
    BOOST_CHECK_MESSAGE(back.mint_selector == 9 && back.dest == Wd(0x90) && back.nonce == Wd(0x91),
                        "mint opening preserved");
    BOOST_CHECK_MESSAGE(back.inputs.size() == 1 && back.outputs.size() == 1, "counts preserved");
    BOOST_CHECK_MESSAGE(Serialize(back) == bytes, "v2 re-serialize is byte-identical");
  }

  {
    const auto tx = MakeV2();
    Word id1, id2;
    BOOST_CHECK_MESSAGE(Txid(tx, 1u, 0, id1) && Txid(tx, 1u, 0, id2) && id1 == id2, "v2 txid deterministic");

    auto tx_mint = tx;
    tx_mint.dest = Wd(0x92);
    Word id_mint;
    BOOST_CHECK_MESSAGE(Txid(tx_mint, 1u, 0, id_mint) && id_mint != id1, "v2 txid depends on the mint opening");

    auto tx_v1 = tx;
    tx_v1.version = TX_VERSION;
    Word id_v1;
    BOOST_CHECK_MESSAGE(Txid(tx_v1, 1u, 0, id_v1) && id_v1 != id1, "v2 txid != v1 txid (version-dispatched digest)");
  }

  {
    auto no_out = MakeV2();
    no_out.outputs.clear();
    SpecieTransaction o;
    BOOST_CHECK_MESSAGE(!Deserialize(Serialize(no_out), o), "v2 with n_out == 0 rejected at the codec");

    auto two_out = MakeV2();
    two_out.outputs.push_back({0, Wd(0x51), Wd(0x61)});
    SpecieTransaction o_two;
    BOOST_CHECK_MESSAGE(!Deserialize(Serialize(two_out), o_two), "v2 with n_out > 1 rejected");

    // v2 header: version, n_in, n_out, fee_max, expiry (19 bytes), then chain_id at 19, a_lock at 67,
    // mint_selector at 75, dest at 79, nonce at 127.
    auto bytes = Serialize(MakeV2());
    bytes[75] = bytes[76] = bytes[77] = bytes[78] = 0xFF;
    SpecieTransaction o2;
    BOOST_CHECK_MESSAGE(!Deserialize(bytes, o2), "v2 with mint_selector >= p rejected");
    for (size_t off : {size_t{19}, size_t{79}, size_t{127}}) {
      for (size_t limb : {size_t{0}, size_t{11}}) {
        auto b = Serialize(MakeV2());
        b[off + 4 * limb] = b[off + 4 * limb + 1] = b[off + 4 * limb + 2] = b[off + 4 * limb + 3] = 0xFF;
        SpecieTransaction o3;
        BOOST_CHECK_MESSAGE(!Deserialize(b, o3),
                            "v2 mint-opening word at offset " << off << " limb " << limb << " non-canonical: rejected");
        b[off + 4 * limb] = 0x01;
        b[off + 4 * limb + 1] = b[off + 4 * limb + 2] = b[off + 4 * limb + 3] = 0x00;
        BOOST_CHECK_MESSAGE(Deserialize(b, o3), "the same limb with a canonical value parses (control)");
      }
    }
  }

  {
    const auto tx = MakeV2();
    Word id0;
    BOOST_REQUIRE(Txid(tx, 1u, 0, id0));
    auto differs = [&](const SpecieTransaction& t, const char* what) {
      Word id;
      BOOST_CHECK_MESSAGE(Txid(t, 1u, 0, id) && id != id0, "v2 txid depends on " << what);
    };
    auto t = tx;
    t.a_lock += 1;
    differs(t, "a_lock");
    t = tx;
    t.chain_id = Wd(0x34);
    differs(t, "chain_id");
    t = tx;
    t.mint_selector += 1;
    differs(t, "mint_selector");
    t = tx;
    t.nonce = Wd(0x93);
    differs(t, "nonce");
    t = tx;
    t.expiry_height += 1;
    differs(t, "expiry_height");
  }

  // spec: def:register
  {
    auto MakeV3 = [] {
      SpecieTransaction t;
      t.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
      auto& p = t.reg_params;
      p.burn_contract = Wd(0x83);
      p.anchor_genesis = Wd(0x84);
      p.recovery_rule = Wd(0x85);
      p.release_vk_commit = Wd(0x86);
      p.envelope_version = 1;
      p.staleness_window = 0;
      t.inputs.push_back({500, Wd(0x10), Wd(0x20), std::vector<uint8_t>(SIG_BYTES, 0x07)});
      t.outputs.push_back({498, Wd(0x50), Wd(0x60)});
      return t;
    };
    SpecieTransaction o1;
    BOOST_CHECK_MESSAGE(Deserialize(Serialize(MakeV3()), o1) && o1.outputs.size() == 1,
                        "v3 with n_out == 1 is valid and round-trips");

    auto no_out = MakeV3();
    no_out.outputs.clear();
    SpecieTransaction o0;
    BOOST_CHECK_MESSAGE(!Deserialize(Serialize(no_out), o0),
                        "v3 BRIDGE_REGISTER with n_out == 0 rejected at the codec");

    auto two_out = MakeV3();
    two_out.outputs.push_back({0, Wd(0x51), Wd(0x61)});
    SpecieTransaction o2;
    BOOST_CHECK_MESSAGE(!Deserialize(Serialize(two_out), o2),
                        "v3 BRIDGE_REGISTER with n_out > 1 rejected at the codec (miner-wedge guard)");
  }
}

BOOST_AUTO_TEST_CASE(oversized_signature_rejected_at_the_codec) {
  const size_t W = static_cast<size_t>(specie::consensus::WIRE_SIG_LEN);

  auto ok = MakeTx();
  ok.inputs[0].sig.assign(W, 0x07);
  ok.inputs[1].sig.assign(W, 0x08);
  SpecieTransaction o;
  BOOST_CHECK_MESSAGE(Deserialize(Serialize(ok), o), "a WIRE_SIG_LEN (7192) sig round-trips");

  auto big = MakeTx();
  big.inputs[0].sig.assign(W + 1, 0x07);
  SpecieTransaction o2;
  BOOST_CHECK_MESSAGE(!Deserialize(Serialize(big), o2),
                      "an oversized sig (> WIRE_SIG_LEN) is rejected at the codec — no 32 MB junk deserialize");
}

BOOST_AUTO_TEST_CASE(block_body_count_and_txlen_are_bounded_before_allocating) {
  auto Put32 = [](std::vector<uint8_t>& b, size_t off, uint32_t v) {
    for (int i = 0; i < 4; ++i)
      b[off + i] = static_cast<uint8_t>((v >> (8 * i)) & 0xff);
  };
  BlockBody src;
  src.coinbase.push_back({5000, Wd(0x10)});
  src.txs.push_back(MakeTx());
  const auto body1 = SerializeBlockBody(src);
  const size_t TXCOUNT_OFF = 1 + (8 + 48) + 4;
  const size_t TXLEN_OFF = TXCOUNT_OFF + 4;
  {
    BlockBody ok;
    BOOST_REQUIRE_MESSAGE(DeserializeBlockBody(body1, ok) && ok.txs.size() == 1, "canonical 1-tx body parses");
  }

  // This patched count also runs out of records; body_parse_boundary checks the cap with every
  // record present.
  auto over_cap = body1;
  Put32(over_cap, TXCOUNT_OFF, 0x10000u);
  BlockBody o;
  BOOST_CHECK_MESSAGE(!DeserializeBlockBody(over_cap, o), "tx_count > 0xFFFF rejected (sanity cap)");

  auto huge_count = body1;
  Put32(huge_count, TXCOUNT_OFF, 0xFFFFFFFFu);
  BOOST_CHECK_MESSAGE(!DeserializeBlockBody(huge_count, o), "an enormous tx_count is refused, not reserved");

  auto past_eof = body1;
  Put32(past_eof, TXLEN_OFF, 0xFFFFFFFFu);
  BOOST_CHECK_MESSAGE(!DeserializeBlockBody(past_eof, o), "a tx_len past EOF is refused before allocating the record");
}

BOOST_AUTO_TEST_CASE(deserialize_rejects_over_bound_scalars) {
  SpecieTransaction o;

  auto fee = MakeTx();
  fee.fee_max = static_cast<uint64_t>(A_MAX) + 1;
  BOOST_CHECK_MESSAGE(!Deserialize(Serialize(fee), o), "fee_max > A_MAX rejected at deserialize");

  auto exp = MakeTx();
  exp.expiry_height = static_cast<uint64_t>(A_MAX) + 1;
  BOOST_CHECK_MESSAGE(!Deserialize(Serialize(exp), o), "expiry_height > A_MAX rejected at deserialize");

  auto MakeV2 = [] {
    SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    t.chain_id = Wd(0x33);
    t.a_lock = 21000;
    t.mint_selector = 9;
    t.dest = Wd(0x90);
    t.nonce = Wd(0x91);
    t.inputs.push_back({500, Wd(0x10), Wd(0x20), std::vector<uint8_t>(SIG_BYTES, 0x07)});
    t.outputs.push_back({498, Wd(0x50), Wd(0x60)});
    return t;
  };
  auto lock = MakeV2();
  lock.a_lock = static_cast<uint64_t>(A_MAX) + 1;
  BOOST_CHECK_MESSAGE(!Deserialize(Serialize(lock), o), "a_lock > A_MAX rejected at deserialize");

  auto tok = MakeV2();
  tok.mint_selector = static_cast<uint32_t>(FIELD_MODULUS);
  BOOST_CHECK_MESSAGE(!Deserialize(Serialize(tok), o),
                      "mint_selector >= p rejected at deserialize (non-canonical opening)");
}

BOOST_AUTO_TEST_CASE(v2_inline_indices_and_matured_section_exact_bytes_and_round_trip) {
  SpecieTransaction tx;
  tx.version = 1;
  tx.inputs.push_back({500, Wd(0x10), Wd(0x20), std::vector<uint8_t>{0xAA, 0xBB}});
  tx.inputs.back().index = 0x11223344u;
  tx.outputs.push_back({498, Wd(0x50), Wd(0x60)});
  tx.outputs.back().index = 0x3F4E5D6Cu;

  const auto txb = Serialize(tx);
  BOOST_REQUIRE_EQUAL(txb.size(), 241u);
  BOOST_CHECK_EQUAL(GetU32LE(txb.data() + 123), 0x11223344u);
  BOOST_CHECK_EQUAL(GetU32LE(txb.data() + 237), 0x3F4E5D6Cu);

  BlockBody bb;
  bb.coinbase.push_back({5000, Wd(0x90)});
  bb.matured_slots = {30u, 10u};
  bb.txs.push_back(tx);
  const auto body = SerializeBlockBody(bb);
  const size_t CB = 1 + 8 + 48;
  BOOST_CHECK_EQUAL(body[0], 1u);
  BOOST_CHECK_EQUAL(GetU32LE(body.data() + CB), 2u);
  BOOST_CHECK_EQUAL(GetU32LE(body.data() + CB + 4), 30u);
  BOOST_CHECK_EQUAL(GetU32LE(body.data() + CB + 8), 10u);
  BOOST_CHECK_EQUAL(GetU32LE(body.data() + CB + 12), 1u);
  BOOST_CHECK_EQUAL(GetU32LE(body.data() + CB + 16), static_cast<uint32_t>(txb.size()));
  BOOST_CHECK_EQUAL(GetU32LE(body.data() + CB + 20 + 123), 0x11223344u);
  BOOST_CHECK_EQUAL(GetU32LE(body.data() + CB + 20 + 237), 0x3F4E5D6Cu);

  BlockBody rt;
  BOOST_REQUIRE(DeserializeBlockBody(body, rt));
  BOOST_REQUIRE_EQUAL(rt.matured_slots.size(), 2u);
  BOOST_CHECK(rt.matured_slots[0] == 30u && rt.matured_slots[1] == 10u);
  BOOST_REQUIRE(rt.txs.size() == 1 && rt.txs[0].inputs.size() == 1 && rt.txs[0].outputs.size() == 1);
  BOOST_CHECK_EQUAL(rt.txs[0].inputs[0].index, 0x11223344u);
  BOOST_CHECK_EQUAL(rt.txs[0].outputs[0].index, 0x3F4E5D6Cu);
  BOOST_CHECK_MESSAGE(SerializeBlockBody(rt) == body, "canonical re-encode is byte-identical");
}

BOOST_AUTO_TEST_CASE(v2_parser_rejects_over_maxcb_matured_and_over_capacity_indices) {
  constexpr uint32_t CAP = uint32_t{1} << 30;
  constexpr uint32_t MAXCB = 2;

  auto base_tx = []() {
    SpecieTransaction t;
    t.version = 1;
    t.inputs.push_back({500, Wd(0x10), Wd(0x20), std::vector<uint8_t>{0xAA}});
    t.outputs.push_back({498, Wd(0x50), Wd(0x60)});
    return t;
  };
  BlockBody ok;
  const CoinbaseOutput cb{5000, Wd(0x90)};

  {
    BlockBody bb;
    bb.coinbase.push_back(cb);
    bb.matured_slots = std::vector<uint32_t>(MAXCB + 1, 0u);
    bb.txs.push_back(base_tx());
    BOOST_CHECK_MESSAGE(!DeserializeBlockBody(SerializeBlockBody(bb), ok), "n_matured > MAXCB rejected at parse");
  }
  {
    BlockBody bb;
    bb.coinbase.push_back(cb);
    bb.matured_slots = {CAP};
    bb.txs.push_back(base_tx());
    BOOST_CHECK_MESSAGE(!DeserializeBlockBody(SerializeBlockBody(bb), ok), "matured idx == CAPACITY rejected at parse");
  }
  {
    BlockBody bb;
    bb.coinbase.push_back(cb);
    auto t = base_tx();
    t.inputs[0].index = CAP;
    bb.txs.push_back(t);
    BOOST_CHECK_MESSAGE(!DeserializeBlockBody(SerializeBlockBody(bb), ok), "input idx == CAPACITY rejected at parse");
  }
  {
    BlockBody bb;
    bb.coinbase.push_back(cb);
    auto t = base_tx();
    t.outputs[0].index = CAP;
    bb.txs.push_back(t);
    BOOST_CHECK_MESSAGE(!DeserializeBlockBody(SerializeBlockBody(bb), ok), "output idx == CAPACITY rejected at parse");
  }
  {
    BlockBody bb;
    bb.coinbase.push_back(cb);
    bb.matured_slots = {CAP - 1, CAP - 1};
    auto t = base_tx();
    t.inputs[0].index = CAP - 1;
    t.outputs[0].index = CAP - 1;
    bb.txs.push_back(t);
    BOOST_CHECK_MESSAGE(DeserializeBlockBody(SerializeBlockBody(bb), ok),
                        "CAPACITY-1 indices and MAXCB slots are valid");
  }
}

BOOST_AUTO_TEST_CASE(tx_emission_matches_ledger_abi_at_halving_edges) {
  for (uint64_t h : {uint64_t{0}, uint64_t{210000 - 1}, uint64_t{210000}, uint64_t{64} * 210000}) {
    BOOST_CHECK_MESSAGE(Emission(h) == specie_emission(h),
                        "tx::Emission and specie_emission (the ledger C-ABI) must agree at height " +
                            std::to_string(h));
  }
}

BOOST_AUTO_TEST_CASE(tx_digest_abi_matches_txid_and_kat) {
  std::ifstream f("conformance/tx_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/tx_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE(j.read(ss.str()));
  const UniValue& vs = j["vectors"];
  const UniValue* v = nullptr;
  for (size_t i = 0; i < vs.size(); ++i)
    if (vs[i]["name"].get_str() == "simple_1in1out") {
      v = &vs[i];
      break;
    }
  BOOST_REQUIRE_MESSAGE(v, "tx_kats has no simple_1in1out vector");

  const std::string hex = (*v)["serialized_hex"].get_str();
  BOOST_REQUIRE(hex.size() % 2 == 0);
  std::vector<uint8_t> bytes(hex.size() / 2);
  for (size_t i = 0; i < bytes.size(); ++i)
    bytes[i] = static_cast<uint8_t>(std::strtoul(hex.substr(i * 2, 2).c_str(), nullptr, 16));

  SpecieTransaction tx;
  BOOST_REQUIRE_MESSAGE(Deserialize(bytes, tx), "the v1 vector must deserialize");
  Word id{};
  BOOST_REQUIRE_MESSAGE(Txid(tx, 1u, 0, id), "Txid computed");

  std::array<uint8_t, 48> abi{};
  BOOST_REQUIRE_MESSAGE(specie_tx_digest(bytes.data(), bytes.size(), 1u, 0, abi.data()) == 1,
                        "specie_tx_digest ok (success sentinel is 1)");
  BOOST_CHECK_MESSAGE(std::memcmp(abi.data(), id.data(), 48) == 0,
                      "specie_tx_digest(bytes) must byte-equal Txid(Deserialize(bytes))");

  uint32_t limbs[12];
  specie::ledger::WordFromBytes(id.data(), limbs);
  char buf[9];
  std::string txid_hex;
  for (uint32_t l : limbs) {
    std::snprintf(buf, sizeof buf, "%08x", l);
    txid_hex += buf;
  }
  BOOST_CHECK_MESSAGE(txid_hex == (*v)["txid"].get_str(),
                      "the computed txid must reproduce the conformance simple_1in1out txid");
}

BOOST_AUTO_TEST_CASE(tx_kats_roundtrip_txid_wire_and_effects_all_vectors) {
  std::ifstream f("conformance/tx_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/tx_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE(j.read(ss.str()));
  const UniValue& vs = j["vectors"];
  BOOST_REQUIRE_MESSAGE(vs.size() >= 7, "tx_kats has the full vector set");

  auto FromHex = [](const std::string& h) {
    std::vector<uint8_t> b(h.size() / 2);
    for (size_t i = 0; i < b.size(); ++i)
      b[i] = static_cast<uint8_t>(std::strtoul(h.substr(2 * i, 2).c_str(), nullptr, 16));
    return b;
  };
  auto ToHex = [](const uint8_t* p, size_t n) {
    static const char* k = "0123456789abcdef";
    std::string s;
    for (size_t i = 0; i < n; ++i) {
      s.push_back(k[p[i] >> 4]);
      s.push_back(k[p[i] & 0xf]);
    }
    return s;
  };

  int seen_multi = 0, seen_max = 0, seen_floating = 0;
  for (size_t i = 0; i < vs.size(); ++i) {
    const UniValue& v = vs[i];
    const std::string name = v["name"].get_str();
    const auto bytes = FromHex(v["serialized_hex"].get_str());

    SpecieTransaction tx;
    BOOST_REQUIRE_MESSAGE(Deserialize(bytes, tx), name + ": deserializes");
    BOOST_CHECK_MESSAGE(Serialize(tx) == bytes, name + ": Serialize(Deserialize(bytes)) round-trips byte-identically");

    if (tx.inputs.size() > 1 || tx.outputs.size() > 1)
      ++seen_multi;
    if (tx.inputs.size() == static_cast<size_t>(specie::consensus::MAX_INPUTS) &&
        tx.outputs.size() == static_cast<size_t>(specie::consensus::MAX_OUTPUTS))
      ++seen_max;
    if (name.find("floating") != std::string::npos)
      ++seen_floating;

    Word id{};
    BOOST_REQUIRE_MESSAGE(Txid(tx, 1u, 0, id), name + ": Txid computes");
    BOOST_CHECK_MESSAGE(ToHex(id.data(), 48) == v["txid_wire_hex"].get_str(),
                        name + ": txid_wire_hex == the raw (per-limb LE) txid Word bytes");

    BlockBody bb;
    bb.txs.push_back(tx);
    std::vector<specie::chainstate::TransitionOp> ops;
    BOOST_REQUIRE_MESSAGE(specie::chainstate::BuildBlockOps({}, bb, 1, ops),
                          name + ": BuildBlockOps over a single-tx block");
    std::vector<uint8_t> eff;
    specie::chainstate::SerializeEffects(ops, eff);
    BOOST_CHECK_MESSAGE(ToHex(eff.data(), eff.size()) == v["effects_hex"].get_str(),
                        name + ": effects_hex == SerializeEffects(BuildBlockOps({tx})) (the tx's S-op stream)");
  }
  BOOST_CHECK_MESSAGE(seen_multi >= 2, "the multi-input/output vectors (5in3out, 32x32) are exercised");
  BOOST_CHECK_MESSAGE(seen_max >= 1, "the 32x32 max-bound vector is exercised");
  BOOST_CHECK_MESSAGE(seen_floating >= 1, "the floating_sweep vector is exercised");
}

BOOST_AUTO_TEST_CASE(txfee_excludes_bridge_lock_principal) {
  SpecieTransaction lock;
  lock.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
  lock.a_lock = 21000;
  lock.inputs.push_back({50000, Wd(0x10), Wd(0x20), std::vector<uint8_t>(SIG_BYTES, 0x07)});
  lock.outputs.push_back({28998, Wd(0x50), Wd(0x60)});
  BOOST_CHECK_MESSAGE(TxFee(lock) == 2,
                      "BRIDGE_LOCK fee must be Σin − Σout − a_lock (a_lock is reserve principal, not a miner fee); got "
                          << TxFee(lock));

  SpecieTransaction plain = lock;
  plain.version = 1;
  BOOST_CHECK_MESSAGE(TxFee(plain) == 21002,
                      "an ordinary tx's fee is Σin − Σout regardless of the (meaningless) a_lock field; got "
                          << TxFee(plain));

  SpecieTransaction lock0;
  lock0.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
  lock0.a_lock = 21000;
  lock0.inputs.push_back({21005, Wd(0x11), Wd(0x21), std::vector<uint8_t>(SIG_BYTES, 0x09)});
  BOOST_CHECK_EQUAL(TxFee(lock0), 5u);

  SpecieTransaction reg;
  reg.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
  const uint64_t reg_fee = static_cast<uint64_t>(specie::consensus::REGISTRATION_FEE_UNITS);
  reg.inputs.push_back({reg_fee + 25000, Wd(0x12), Wd(0x22), std::vector<uint8_t>(SIG_BYTES, 0x0a)});
  reg.outputs.push_back({24993, Wd(0x52), Wd(0x62)});
  BOOST_CHECK_MESSAGE(TxFee(reg) == 7u, "BRIDGE_REGISTER fee must exclude REGISTRATION_FEE_UNITS; got " << TxFee(reg));
}

BOOST_AUTO_TEST_CASE(txid_rejects_unsupported_versions) {
  SpecieTransaction tx = MakeTx();
  Word id1{};
  BOOST_REQUIRE_MESSAGE(Txid(tx, 1u, 0, id1), "the valid v1 tx hashes");

  for (int v : {0, 4, 5, 42, 255}) {
    SpecieTransaction bad = tx;
    bad.version = static_cast<uint8_t>(v);
    Word idbad{};
    BOOST_CHECK_MESSAGE(!Txid(bad, 1u, 0, idbad),
                        "Txid must REJECT unsupported version " << v << " (not alias the v1 digest)");
  }
  Word id1b{};
  BOOST_REQUIRE(Txid(tx, 1u, 0, id1b));
  BOOST_CHECK(id1 == id1b);
}

BOOST_AUTO_TEST_CASE(txid_v2_rejects_out_of_range_mint_selector_without_aborting) {
  SpecieTransaction v2;
  v2.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
  v2.a_lock = 1000;
  v2.mint_selector = 7;
  v2.chain_id = Wd(0x11);
  v2.dest = Wd(0x22);
  v2.nonce = Wd(0x33);
  v2.inputs.push_back({50000, Wd(0x10), Wd(0x20), std::vector<uint8_t>(SIG_BYTES, 0x07)});
  v2.outputs.push_back({48998, Wd(0x30), Wd(0x40)});
  Word id{};
  BOOST_REQUIRE_MESSAGE(Txid(v2, 1u, 0, id), "a valid v2 (mint_selector < FIELD_MODULUS) hashes");

  {
    SpecieTransaction bad = v2;
    bad.mint_selector = FIELD_MODULUS;
    Word idbad{};
    BOOST_CHECK_MESSAGE(!Txid(bad, 1u, 0, idbad), "Txid must reject mint_selector == FIELD_MODULUS (no abort)");
  }
  {
    SpecieTransaction bad = v2;
    bad.mint_selector = 0xFFFFFFFFu;
    Word idbad{};
    BOOST_CHECK_MESSAGE(!Txid(bad, 1u, 0, idbad), "Txid must reject mint_selector 0xFFFFFFFF (no abort)");
  }
}

BOOST_AUTO_TEST_CASE(txid_binds_the_height_sensitive_signing_domain) {
  const auto tx = MakeTx();

  Word id_main, id_test, id_reg;
  BOOST_REQUIRE(Txid(tx, specie_core::NET_MAINNET, 0, id_main));
  BOOST_REQUIRE(Txid(tx, specie_core::NET_TESTNET, 0, id_test));
  BOOST_REQUIRE(Txid(tx, specie_core::NET_REGTEST, 0, id_reg));
  BOOST_CHECK_MESSAGE(id_main != id_test && id_main != id_reg && id_test != id_reg,
                      "txid binds network_id — the three networks must not collide");

  Word id_h0, id_h999, id_h5m;
  BOOST_REQUIRE(Txid(tx, specie_core::NET_MAINNET, 0, id_h0));
  BOOST_REQUIRE(Txid(tx, specie_core::NET_MAINNET, 999, id_h999));
  BOOST_REQUIRE(Txid(tx, specie_core::NET_MAINNET, 5'000'000, id_h5m));
  BOOST_CHECK_MESSAGE(id_h0 == id_h999 && id_h0 == id_h5m,
                      "launch (flat schedule): txid is height-invariant — the bug is masked until a fork activates");

  const size_t n = sizeof(specie_core::FORK_SCHEDULE_TEST_ACTIVATION) / sizeof(specie_core::ForkEntry);
  BOOST_CHECK_MESSAGE(
      specie_core::fork_id_at_in(specie_core::FORK_SCHEDULE_TEST_ACTIVATION, n, 999) == 0u &&
          specie_core::fork_id_at_in(specie_core::FORK_SCHEDULE_TEST_ACTIVATION, n, 1000) == 7u,
      "fork_id_at_in steps fork_id 0 -> 7 at the activation height 1000 (the schedule lookup is height-sensitive)");

  // Schedule well-formedness rejects non-zero start, non-monotone heights, out-of-domain heights,
  // and repeated fork_ids.
  constexpr specie_core::ForkEntry bad_start[] = {{1, 0}};
  constexpr specie_core::ForkEntry bad_eq[] = {{0, 0}, {0, 1}};
  constexpr specie_core::ForkEntry bad_dec[] = {{0, 0}, {5, 1}, {3, 2}};
  constexpr specie_core::ForkEntry bad_dom[] = {{0, 0}, {specie_core::SCHEDULE_HEIGHT_MAX, 1}};
  constexpr specie_core::ForkEntry bad_dup[] = {{0, 0}, {100, 7}, {200, 0}};
  static_assert(!specie_core::fork_schedule_is_well_formed(nullptr, 0));
  static_assert(!specie_core::fork_schedule_is_well_formed(bad_start, 1));
  static_assert(!specie_core::fork_schedule_is_well_formed(bad_eq, 2));
  static_assert(!specie_core::fork_schedule_is_well_formed(bad_dec, 3));
  static_assert(!specie_core::fork_schedule_is_well_formed(bad_dom, 2));
  static_assert(!specie_core::fork_schedule_is_well_formed(bad_dup, 3));

  // Non-zero fork_id and high limb (D1) sensitivity via TxidWithDomain across activation boundary.
  uint32_t dom_f0[4], dom_f7[4], dom_hi[4], dom_lo[4], dom_bad[4] = {1, 0, 0x10000u, 0};
  specie_core::domain_limbs_for(specie_core::NET_MAINNET,
                                specie_core::fork_id_at_in(specie_core::FORK_SCHEDULE_TEST_ACTIVATION, n, 999),
                                dom_f0);
  specie_core::domain_limbs_for(specie_core::NET_MAINNET,
                                specie_core::fork_id_at_in(specie_core::FORK_SCHEDULE_TEST_ACTIVATION, n, 1000),
                                dom_f7);
  specie_core::domain_limbs_for(specie_core::NET_MAINNET, 0x0003BEEFu, dom_hi);
  specie_core::domain_limbs_for(specie_core::NET_MAINNET, 0x0000BEEFu, dom_lo);

  Word id_f0, id_f7, id_hi, id_lo, id_bad;
  BOOST_REQUIRE(TxidWithDomain(tx, dom_f0, id_f0));
  BOOST_REQUIRE(TxidWithDomain(tx, dom_f7, id_f7));
  BOOST_REQUIRE(TxidWithDomain(tx, dom_hi, id_hi));
  BOOST_REQUIRE(TxidWithDomain(tx, dom_lo, id_lo));
  BOOST_CHECK_EQUAL(id_f0 == id_main, true);
  BOOST_CHECK_MESSAGE(id_f0 != id_f7, "TxidWithDomain must change across fork activation 0 -> 7");
  BOOST_CHECK_MESSAGE(id_f7 != id_hi, "TxidWithDomain must change for 0x0003BEEF");
  BOOST_CHECK_MESSAGE(id_hi != id_lo, "TxidWithDomain must bind the high fork limb D1");
  BOOST_CHECK_MESSAGE(!TxidWithDomain(tx, dom_bad, id_bad), "out-of-range 16-bit domain limb must be rejected");

  // Cross-implementation KAT check: reproduce the exact Rust prover digests at fork_id = 7 and
  // high-limb fork_id = 0x0003BEEF on the v1, v2 and v3 conformance vectors.
  std::ifstream kf("conformance/tx_kats.json");
  BOOST_REQUIRE_MESSAGE(kf.good(), "cannot open conformance/tx_kats.json");
  std::stringstream kss;
  kss << kf.rdbuf();
  UniValue kj;
  BOOST_REQUIRE(kj.read(kss.str()));
  const UniValue& kvs = kj["vectors"];
  auto hex_to_bytes = [](const std::string& h) {
    std::vector<uint8_t> b(h.size() / 2);
    for (size_t i = 0; i < b.size(); ++i)
      b[i] = static_cast<uint8_t>(std::strtoul(h.substr(2 * i, 2).c_str(), nullptr, 16));
    return b;
  };
  auto word_to_limb_hex = [](const Word& w) {
    uint32_t limbs[12];
    specie::ledger::WordFromBytes(w.data(), limbs);
    char buf[9];
    std::string s;
    for (uint32_t l : limbs) {
      std::snprintf(buf, sizeof buf, "%08x", l);
      s += buf;
    }
    return s;
  };
  struct CrossCase {
    const char* name;
    const char* mainnet_f7;
    const char* mainnet_hi;
    const char* testnet_hi;
  };
  const CrossCase cases[] = {
      {"worked_example_2in2out",
       "6abaa32b21254b0f2298f77a19125eca539b95b93ee79a8763225db1192ee6332a46e4907a267ff03078f27342005de5",
       "0e9dc87b574281ac4eb76edf162a86f53ad6bb1b201a209d5e3651d654f53f664aea51c84b87fc5e2ca6320f308ea26c",
       "6fb448e13a4095f16f27617d79879a2855960e8e0670fced13addbd757a33e2e424a551474ddd93f25859c0e3f174258"},
      {"bridge_lock_1in1out",
       "240ea2f947e7dc513daa3721206cbd16195bc08469231695659fffb05527685b4ba857fc53b9482b22d10a42277543e5",
       "303e3e502970fee6028a2d6a47475cec2e990cd6204b81fc510c896e077f9070385185bb141a89d3399a57b83d998bd3",
       "7c7570273e7c1cce6b5dd05f15cbbfae31c980db27ad2598582bb32527716c772a4fd6cc5187dbe73cdfdee66dcd7d3d"},
      {"bridge_register_1in1out",
       "501b70d07ce59e8454bfa2a0088f1d5343b9b9bf68b13464377ce36d0cc1196d0b678ee819d60ac27a24c1e142a2b42c",
       "48519a6c59d060874220e928671ded2e318aea214b13f66607f64f3827d702e361628e4062d766214e71ecde79e34882",
       "3316aee148cc72676b41ef4f75c0a544713bad5b11fa50384a1ca66e68e4a0c13c92f9d814db7006523cc3a32fc2feb8"},
  };
  uint32_t dom_test_hi[4];
  specie_core::domain_limbs_for(specie_core::NET_TESTNET, 0x0003BEEFu, dom_test_hi);
  for (const auto& cc : cases) {
    bool found = false;
    for (size_t i = 0; i < kvs.size(); ++i) {
      if (kvs[i]["name"].get_str() != cc.name)
        continue;
      found = true;
      SpecieTransaction ktx;
      BOOST_REQUIRE(Deserialize(hex_to_bytes(kvs[i]["serialized_hex"].get_str()), ktx));
      Word w7, whi, wthi;
      BOOST_REQUIRE(TxidWithDomain(ktx, dom_f7, w7));
      BOOST_REQUIRE(TxidWithDomain(ktx, dom_hi, whi));
      BOOST_REQUIRE(TxidWithDomain(ktx, dom_test_hi, wthi));
      BOOST_CHECK_EQUAL(word_to_limb_hex(w7), cc.mainnet_f7);
      BOOST_CHECK_EQUAL(word_to_limb_hex(whi), cc.mainnet_hi);
      BOOST_CHECK_EQUAL(word_to_limb_hex(wthi), cc.testnet_hi);
    }
    BOOST_CHECK_MESSAGE(found, "missing tx_kats vector: " << cc.name);
  }
}

BOOST_AUTO_TEST_CASE(the_known_tx_version_set_is_exactly_the_three_named_versions) {
  std::vector<unsigned> known;
  for (unsigned v = 0; v <= 0xff; ++v)
    if (specie::tx::IsKnownTxVersion(static_cast<uint8_t>(v)))
      known.push_back(v);
  const std::vector<unsigned> expect{specie::tx::TX_VERSION,
                                     specie::consensus::TX_VERSION_BRIDGE_LOCK,
                                     specie::tx::TX_VERSION_BRIDGE_REGISTER};
  std::vector<unsigned> want = expect;
  std::sort(want.begin(), want.end());
  BOOST_CHECK_MESSAGE(
      known == want,
      "the known-version set changed; Deserialize and the peer layer BOTH gate on this predicate, so "
      "decide what the peer layer must do with the new version's MALFORMED bodies (a strike, as for any "
      "known version) before updating this expectation");
  BOOST_CHECK_MESSAGE(known.size() == 3, "expected exactly three known versions, got " << known.size());

  const auto good = Serialize(MakeTx());
  BOOST_REQUIRE(!good.empty());
  SpecieTransaction back;
  BOOST_REQUIRE_MESSAGE(Deserialize(good, back), "the sample transaction must deserialize as itself");
  for (unsigned v = 0; v <= 0xff; ++v) {
    if (specie::tx::IsKnownTxVersion(static_cast<uint8_t>(v)))
      continue;
    auto bad = good;
    bad[0] = static_cast<uint8_t>(v);
    SpecieTransaction out;
    BOOST_CHECK_MESSAGE(!Deserialize(bad, out),
                        "version " << v << " is not in the known set, so these bytes must not deserialize");
  }
}

BOOST_AUTO_TEST_SUITE_END()
