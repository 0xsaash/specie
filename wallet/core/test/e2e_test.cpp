// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// End-to-end wallet lifecycle test on mock backends.
// It runs keygen, receive (a matured coinbase), build, sign, a broadcast stub that applies the
// transaction to the mock chain, then re-syncs and checks the spend and the change coin.
// It is the primary behavioral evidence for the wallet: when the mock ABI, chain and serializer
// are swapped for the real backends, this same flow must still pass.

#include <unistd.h>

#include <array>
#include <filesystem>
#include <string>
#include <vector>

#include "test_util.h"
#include "specie/wallet/fee_model.h"
#include "mock_chain_client.h"
#include "mock_tx_digest.h"
#include "specie/wallet/abi.h"
#include "specie/wallet/coin_tracker.h"
#include "specie/wallet/key_manager.h"
#include "specie/wallet/tx_builder.h"
#include "specie/wallet/tx_sign.h"
#include "specie/wallet/testutil/tx_sign_rawleaf.h"

namespace fs = std::filesystem;
using namespace specie::wallet;

class CounterSalt : public SaltSource {
public:
  Salt next() override {
    Salt s{};
    uint32_t v = ++ctr_;
    for (int b = 0; b < 4; b++)
      s[b] = uint8_t(v >> (8 * b));
    return s;
  }
  uint32_t ctr_ = 0;
};

static OwnerRoot mkowner(uint8_t b) {
  OwnerRoot o{};
  o[0] = b;
  return o;
}
static Salt mksalt(uint8_t b) {
  Salt s{};
  s[0] = b;
  return s;
}
static Hash mktxid(uint8_t b) {
  Hash h{};
  h[0] = b;
  return h;
}

static uint64_t broadcast(mock::MockChainClient& chain, const SignedTx& st, uint8_t hash_id) {
  WTx wtx;
  wtx.txid = st.txid;
  wtx.coinbase = false;
  for (const auto& in : st.tx.inputs)
    wtx.inputs.push_back(WInput{in.coin.commitment});
  for (const auto& o : st.tx.outputs)
    wtx.outputs.push_back(WOutput{o.amount, o.owner, o.salt});
  uint64_t h = chain.get_block_count();
  WBlock b;
  b.height = h;
  b.hash = mktxid(hash_id);
  b.txs = {wtx};
  chain.add_block(b);
  return h;
}

int main() {
  fs::path dir = fs::temp_directory_path() / ("ucw_e2e_" + std::to_string(::getpid()));
  fs::create_directories(dir);

  Bip39Seed seed{};
  seed[0] = 0x42;
  KeyManager km = KeyManager::open(dir.string(), seed, 0);
  OwnerRoot mine = km.generate(0);

  mock::MockChainClient chain;
  {
    WTx cb;
    cb.txid = mktxid(0xC0);
    cb.coinbase = true;
    cb.outputs = {{50000000, mine, mksalt(0x01)}};
    WBlock b0;
    b0.height = 0;
    b0.hash = mktxid(0x00);
    b0.txs = {cb};
    chain.add_block(b0);
  }
  chain.add_empty_blocks(128);

  CoinTracker tracker;
  tracker.watch_owner(mine);
  uint64_t tip = tracker.sync(chain);
  CHECK(tip == 128);
  CHECK(tracker.balance(tip).confirmed == 50000000);
  CHECK(tracker.balance(tip).immature == 0);
  auto spendable = tracker.spendable(tip);
  CHECK(spendable.size() == 1);

  CounterSalt salts;
  TxBuilder builder(salts);
  const OwnerRoot recipient = mkowner(0x99);
  Tx tx = builder.build(spendable, BuildRequest{recipient, 1000000, mine, std::nullopt, 0});
  CHECK(tx.inputs.size() == 1);
  CHECK(tx.outputs.size() == 2);
  const uint64_t change_amt = tx.outputs[1].amount;
  CHECK(change_amt == 50000000 - 1000000 - uint64_t(F_FEE_UNITS) - specie::wallet::sec_fee_at_height(50000000, 0));

  SignedTx st = sign_tx_rawleaf(tx, km, mock::digest_tx);
  CHECK(st.sigs.size() == 1);
  CHECK(st.sigs[0].size() == SPECIE_SIG_BYTES);
  CHECK(specie_wots_verify(mine.data(), st.txid.data(), st.sigs[0].data(), st.sigs[0].size()) == SPECIE_SIG_VALID);

  broadcast(chain, st, 0xBB);
  uint64_t tip2 = tracker.sync(chain);
  CHECK(tip2 == 129);

  auto bal = tracker.balance(tip2);
  CHECK(bal.confirmed == change_amt);
  CHECK(bal.immature == 0);
  CHECK(tracker.spendable(tip2).empty());
  chain.add_empty_blocks(CONFIRM_DEPTH_D);
  uint64_t tip3 = tracker.sync(chain);
  auto sp2 = tracker.spendable(tip3);
  CHECK(sp2.size() == 1);
  CHECK(sp2[0].amount == change_amt);

  Hash cb_c{};
  specie_commit(50000000, mine.data(), mksalt(0x01).data(), cb_c.data());
  CHECK(chain.get_coin(cb_c).live == false);
  Hash recip_c{};
  specie_commit(1000000, recipient.data(), tx.outputs[0].salt.data(), recip_c.data());
  CHECK(chain.get_coin(recip_c).live == true);

  fs::remove_all(dir);
  TU_DONE();
}
