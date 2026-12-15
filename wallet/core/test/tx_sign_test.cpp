// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests transaction signing.
// Checks that the tx digest is computed over the mock serializer, that each input gets one
// XMSS-root signature from the key manager (raw fixed-leaf path, deterministic), that the txid
// is deterministic, and that inputs with an unknown owner are rejected.

#include <unistd.h>

#include <array>
#include <filesystem>
#include <string>
#include <vector>

#include "test_util.h"
#include "mock_tx_digest.h"
#include "specie/wallet/abi.h"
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
static Coin mkcoin(uint64_t amount, uint8_t id, const OwnerRoot& owner) {
  Coin c;
  c.amount = amount;
  c.commitment[0] = id;
  c.owner = owner;
  return c;
}

int main() {
  fs::path dir = fs::temp_directory_path() / ("ucw_txsign_" + std::to_string(::getpid()));
  fs::create_directories(dir);
  Bip39Seed seed{};
  seed[0] = 0x42;
  KeyManager km = KeyManager::open(dir.string(), seed, 0);
  OwnerRoot owner0 = km.generate(0);

  CounterSalt salts;
  TxBuilder builder(salts);
  const OwnerRoot R = mkowner(0x50), CHG = mkowner(0xC0);

  std::vector<Coin> coins = {mkcoin(600000, 1, owner0), mkcoin(600000, 2, owner0)};
  Tx tx = builder.build(coins, BuildRequest{R, 1000000, CHG, std::nullopt, 0});
  CHECK(tx.inputs.size() == 2);

  SignedTx st = sign_tx_rawleaf(tx, km, mock::digest_tx);
  CHECK(st.sigs.size() == 2);
  CHECK(st.sigs[0].size() == SPECIE_SIG_BYTES);
  CHECK(st.sigs[1].size() == SPECIE_SIG_BYTES);
  CHECK(st.sigs[0] == st.sigs[1]);

  bool txid_nonzero = false;
  for (auto x : st.txid)
    if (x)
      txid_nonzero = true;
  CHECK(txid_nonzero);

  for (const auto& sig : st.sigs)
    CHECK(specie_wots_verify(owner0.data(), st.txid.data(), sig.data(), sig.size()) == SPECIE_SIG_VALID);

  CounterSalt saltsA;
  TxBuilder builderA(saltsA);
  CounterSalt saltsB;
  TxBuilder builderB(saltsB);
  Tx txa = builderA.build({mkcoin(2021002, 4, owner0)}, BuildRequest{R, 1000000, CHG, Salt{}, 0});
  Tx txb = builderB.build({mkcoin(2021002, 4, owner0)}, BuildRequest{R, 1000000, CHG, Salt{}, 0});
  CHECK(txa.outputs.size() == 2 && txb.outputs.size() == 2);
  SignedTx sa = sign_tx_rawleaf(txa, km, mock::digest_tx);
  SignedTx sb = sign_tx_rawleaf(txb, km, mock::digest_tx);
  CHECK(sa.txid == sb.txid);

  OwnerRoot stranger = mkowner(0x99);
  Tx bad = builder.build({mkcoin(2000000, 3, stranger)}, BuildRequest{R, 1000000, CHG, std::nullopt, 0});
  bool threw = false;
  try {
    sign_tx_rawleaf(bad, km, mock::digest_tx);
  } catch (const std::exception&) {
    threw = true;
  }
  CHECK_MSG(threw, "signing with an owner not in the keychain must throw");

  fs::remove_all(dir);
  TU_DONE();
}
