// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Same-block registration visibility for BRIDGE_LOCK. Rule:transition(3) applies bridge
// operations sequentially in canonical block order, each reading the registry exiting the
// preceding operation, so a lock may target a chain registered EARLIER IN THE SAME BLOCK
// (and must not see one registered LATER). This pins the native half of that invariant
// through the ledger ABI: [register, lock] connects on a fresh registry; [lock, register]
// fails with BridgeLockUnregisteredChain, not a later reject. The circuit half is threaded
// R_i -> R_{i+1} per op (air/bridge_block24.rs); no fixture pins the same-block case yet.

#include <tx/transaction.hpp>
#include <chainstate/wallet_abi.h>
#include <consensus/consensus_constants.h>
#include <ledger/ledger_abi.h>
#include <chainstate/bridge_abi.h>
#include <chainstate/block_commit.hpp>
#include <chainstate/ledger_block_view.hpp>
#include <consensus/registry_tree.hpp>
#include <consensus/ledger.hpp>
#include <ledger/word_codec.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <set>
#include <vector>

using namespace specie::tx;

namespace {
void Check(bool c, const char* w) {
  BOOST_CHECK_MESSAGE(c, w);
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

specie_core::RegistryTree g_registry;

SpecieTransaction::RegParams MakeRegParams() {
  SpecieTransaction::RegParams p{};
  p.burn_contract = Pat(0x41);
  p.anchor_genesis = Pat(0x51);
  p.recovery_rule = Pat(0x61);
  p.release_vk_commit = Pat(0x71);
  p.envelope_version = 1;
  p.staleness_window = 100;
  return p;
}

// A version-3 registration burning REGISTRATION_FEE, fee-exact at base fee 2, height H.
SpecieTransaction RegisterTx(uint64_t H,
                             const SpecieTransaction::RegParams& reg_params,
                             uint64_t in_amount,
                             const Word& owner,
                             uint32_t in_idx,
                             uint32_t out_idx) {
  const uint64_t reg_fee = static_cast<uint64_t>(specie::consensus::REGISTRATION_FEE_UNITS);
  const uint64_t sec = static_cast<uint64_t>(specie_sec_fee(H, in_amount));
  const uint64_t realized = static_cast<uint64_t>(specie_realized_fee(2, 3, 1, 1));
  SpecieTransaction t;
  t.version = 3;
  t.fee_max = 4294967295ull;
  t.expiry_height = 4294967295ull;
  t.reg_params = reg_params;
  t.chain_id = RegParamsChainId(reg_params);
  TxInput in;
  in.amount = in_amount;
  in.owner = owner;
  in.salt = Pat(0x21);
  in.index = in_idx;
  t.inputs.push_back(in);
  TxOutput out;
  out.amount = in_amount - reg_fee - realized - sec;
  out.owner = owner;
  out.salt = Pat(0x22);
  out.index = out_idx;
  t.outputs.push_back(out);
  return t;
}

// A version-2 lock of a_lock into chain_id, fee-exact at base fee 2, height H.
SpecieTransaction LockTx(uint64_t H,
                         const Word& chain_id,
                         uint64_t a_lock,
                         uint64_t in_amount,
                         const Word& owner,
                         const Word& mint,
                         uint32_t in_idx,
                         uint32_t out_idx) {
  const uint64_t sec = static_cast<uint64_t>(specie_sec_fee(H, in_amount));
  const uint64_t realized = static_cast<uint64_t>(specie_realized_fee(2, 2, 1, 1));
  SpecieTransaction t;
  t.version = 2;
  t.fee_max = 4294967295ull;
  t.expiry_height = 4294967295ull;
  t.chain_id = chain_id;
  t.a_lock = a_lock;
  t.dest = mint;
  TxInput in;
  in.amount = in_amount;
  in.owner = owner;
  in.salt = Pat(0x31);
  in.index = in_idx;
  t.inputs.push_back(in);
  TxOutput out;
  out.amount = in_amount - a_lock - realized - sec;
  out.owner = owner;
  out.salt = Pat(0x32);
  out.index = out_idx;
  t.outputs.push_back(out);
  return t;
}

BlockBody TwoTxBody(uint64_t cb_amount, const Word& cb_owner, SpecieTransaction a, SpecieTransaction b) {
  BlockBody bb;
  bb.coinbase.push_back(CoinbaseOutput{cb_amount, cb_owner});
  bb.txs.push_back(std::move(a));
  bb.txs.push_back(std::move(b));
  return bb;
}

void SeedLive(const SpecieTransaction& t) {
  for (const auto& i : t.inputs) {
    Word c{};
    Check(Commitment(i.amount, i.owner, i.salt, c), "input commitment");
    g_live.insert(c);
  }
}

int32_t Gate(const BlockBody& bb, uint64_t height, int32_t& sub) {
  sub = -1;
  specie::chainstate::LedgerBlockView lv;
  specie::chainstate::BuildLedgerBlockView(bb, height, lv);
  const SpecieBlockView v = lv.view();
  return specie_ledger_check_block_view(&v, height, 2, &LiveFn, nullptr, &sub, &g_registry, 0);
}
}  // namespace

BOOST_AUTO_TEST_SUITE(same_block_register_lock)

// [register(cid), lock(cid)] connects on a FRESH registry: the lock reads the registry
// exiting the preceding (same-block) registration, per rule:transition(3).
BOOST_AUTO_TEST_CASE(register_then_lock_connects) {
  const uint64_t H = 5;
  const Word owner = Pat(0xA0), mint = Pat(0x5C);
  const auto reg_params = MakeRegParams();
  const Word chain = RegParamsChainId(reg_params);
  g_live.clear();
  g_registry = specie_core::RegistryTree{};

  SpecieTransaction reg = RegisterTx(H, reg_params, 600000, owner, 0, 1);
  SpecieTransaction lock = LockTx(H, chain, specie::consensus::MIN_LOCK_AMOUNT_UNITS, 50000, owner, mint, 2, 3);
  SeedLive(reg);
  SeedLive(lock);

  const uint64_t sec =
      static_cast<uint64_t>(specie_sec_fee(H, 600000)) + static_cast<uint64_t>(specie_sec_fee(H, 50000));
  const uint64_t cb = Emission(H) + sec;
  int32_t sub = 0;
  const int32_t r = Gate(TwoTxBody(cb, owner, std::move(reg), std::move(lock)), H, sub);
  Check(r == 0, "a lock may target a chain registered earlier in the SAME block (rule:transition(3))");
}

// [lock(cid), register(cid)] must fail with BridgeLockUnregisteredChain: the lock reads the
// registry exiting the preceding operation, which has no registration yet. The control proves
// the same lock connects when the registration lands first, so the reject is order-specific.
BOOST_AUTO_TEST_CASE(lock_before_register_rejected) {
  const uint64_t H = 5;
  const Word owner = Pat(0xA0), mint = Pat(0x5C);
  const auto reg_params = MakeRegParams();
  const Word chain = RegParamsChainId(reg_params);
  const int32_t want = static_cast<int32_t>(specie_core::Reject::BridgeLockUnregisteredChain);

  auto eval = [&](SpecieTransaction first, SpecieTransaction second, int32_t& sub) -> int32_t {
    g_live.clear();
    g_registry = specie_core::RegistryTree{};
    SeedLive(first);
    SeedLive(second);
    const uint64_t sec =
        static_cast<uint64_t>(specie_sec_fee(H, 600000)) + static_cast<uint64_t>(specie_sec_fee(H, 50000));
    const uint64_t cb = Emission(H) + sec;
    sub = 0;
    return Gate(TwoTxBody(cb, owner, std::move(first), std::move(second)), H, sub);
  };

  {
    SpecieTransaction reg = RegisterTx(H, reg_params, 600000, owner, 0, 1);
    SpecieTransaction lock = LockTx(H, chain, specie::consensus::MIN_LOCK_AMOUNT_UNITS, 50000, owner, mint, 2, 3);
    int32_t sub = 0;
    const int32_t r = eval(std::move(lock), std::move(reg), sub);
    Check(r == want || (r != 0 && sub == want),
          "a lock must NOT see a registration that appears LATER in the block (BridgeLockUnregisteredChain)");
  }

  {
    SpecieTransaction reg2 = RegisterTx(H, reg_params, 600000, owner, 0, 1);
    SpecieTransaction lock2 = LockTx(H, chain, specie::consensus::MIN_LOCK_AMOUNT_UNITS, 50000, owner, mint, 2, 3);
    int32_t sub = 0;
    const int32_t r = eval(std::move(reg2), std::move(lock2), sub);
    Check(r == 0, "control: the same pair connects in register-first order");
  }
}

BOOST_AUTO_TEST_SUITE_END()
