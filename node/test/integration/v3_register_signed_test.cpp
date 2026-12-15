// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Mints a BRIDGE_REGISTER transaction from scratch and splices it into the bridge registry.
// The test builds a version-3 registration with fresh parameters, signs it with a new key
// through the stateless signer ABI at leaf 0, and checks that the consensus verifier accepts it, that
// it survives a serialize/deserialize round trip, and that altering a registered parameter breaks the
// signature (the parameters are authorized, not merely carried).
// It then registers the derived chain id in a BridgeState and checks that the bridge root moves.
// It also checks that a different key, a flipped signature bit, another network id or a changed
// version or fee does not verify.
// Cost: two XMSS key derivations and signatures (about 6 s), so it is a standalone slow-labelled
// target rather than a case in the unit suite.

#include <chainstate/bridge_state.hpp>
#include <chainstate/wallet_abi.h>
#include <consensus/consensus_constants.h>
#include <tx/transaction.hpp>

#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <string>
#include <vector>

using specie::tx::SpecieTransaction;
using specie::tx::Word;

namespace {

int g_fail = 0;
void Check(bool c, const std::string& what) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", what.c_str());
  if (!c)
    ++g_fail;
}

// Builds a canonical Word whose 4-byte limbs each hold a small byte, below the field modulus.
Word Wd(uint8_t b) {
  Word w{};
  for (int i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(b + i);
  return w;
}

}

int main() {
  std::printf("v3_register_signed: mint + sign a BRIDGE_REGISTER, then splice it\n");

  // The signer ABI reads exactly 48 seed bytes; a shorter buffer would be over-read.
  std::array<uint8_t, 48> seed{};
  for (size_t i = 0; i < seed.size(); ++i)
    seed[i] = static_cast<uint8_t>(0x5A + i);

  Word owner{};
  Check(specie_sig_keygen(seed.data(), owner.data()) == 1, "keygen: a fresh XMSS-root owner");

  constexpr uint64_t kIn = 50'000'000, kFee = 100, kExpiry = 1'000'000;
  SpecieTransaction tx;
  tx.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
  tx.fee_max = kFee;
  tx.expiry_height = kExpiry;
  tx.inputs.push_back({kIn, owner, Wd(0x11), {}});
  tx.outputs.push_back({kIn - kFee, Wd(0x40), Wd(0x41)});
  tx.reg_params.anchor_genesis = Wd(0x70);
  tx.reg_params.release_vk_commit = Wd(0x80);
  tx.reg_params.envelope_version = 1;
  tx.reg_params.staleness_window = 1000;

  // The chain id is derived from the params and folded into the digest, so it is signed without
  // being transmitted.
  const Word chain_id = specie::tx::RegParamsChainId(tx.reg_params);

  Word dig{};
  Check(specie::tx::Txid(tx, 3u, 0u, dig), "txid: the v3 digest is computable over our own params");

  size_t siglen = 0;
  specie_sig_sign(seed.data(), dig.data(), nullptr, &siglen);
  std::vector<uint8_t> sig(siglen);
  Check(specie_sig_sign(seed.data(), dig.data(), sig.data(), &siglen) == 1, "sign: live XMSS at leaf 0");
  sig.resize(siglen);
  tx.inputs[0].sig = sig;

  Check(specie::tx::VerifyTxSignatures(tx, 3u, 0u),
        "a FRESHLY SIGNED v3 verifies under the consensus verifier — registrations are now mintable, not "
        "just replayable");

  const std::vector<uint8_t> wire = specie::tx::Serialize(tx);
  Check(!wire.empty(), "serialize");
  SpecieTransaction back;
  Check(specie::tx::Deserialize(wire, back), "deserialize: canonical parse accepts it");
  Word dig2{};
  Check(specie::tx::Txid(back, 3u, 0u, dig2) && dig2 == dig, "round-trip preserves the digest");
  Check(specie::tx::VerifyTxSignatures(back, 3u, 0u), "and the signature still verifies after the round trip");

  static const char* const kParamNames[6] =
      {"staleness_window", "release_vk_commit", "anchor_genesis", "envelope_version", "burn_contract", "recovery_rule"};
  for (int which = 0; which < 6; ++which) {
    SpecieTransaction t = back;
    if (which == 0)
      t.reg_params.staleness_window += 1;
    if (which == 1)
      t.reg_params.release_vk_commit = Wd(0x81);
    if (which == 2)
      t.reg_params.anchor_genesis = Wd(0x71);
    if (which == 3)
      t.reg_params.envelope_version += 1;
    if (which == 4)
      t.reg_params.burn_contract = Wd(0x90);
    if (which == 5)
      t.reg_params.recovery_rule = Wd(0xA0);
    Check(!(specie::tx::RegParamsChainId(t.reg_params) == chain_id) && !specie::tx::VerifyTxSignatures(t, 3u, 0u),
          std::string("perturbing ") + kParamNames[which] +
              " changes the chain id and invalidates the signature — the params are authorized");
  }

  {
    SpecieTransaction t = back;
    t.inputs[0].sig[t.inputs[0].sig.size() / 2] ^= 0x01;
    Check(!specie::tx::VerifyTxSignatures(t, 3u, 0u), "one flipped signature bit does not verify");
  }
  {
    std::array<uint8_t, 48> other_seed = seed;
    other_seed[0] ^= 0xFF;
    Word other_owner{};
    std::vector<uint8_t> other_sig(siglen);
    size_t n = siglen;
    Check(specie_sig_keygen(other_seed.data(), other_owner.data()) == 1 && !(other_owner == owner) &&
              specie_sig_sign(other_seed.data(), dig.data(), other_sig.data(), &n) == 1,
          "a second key signs the same digest");
    SpecieTransaction t = back;
    t.inputs[0].sig = other_sig;
    Check(!specie::tx::VerifyTxSignatures(t, 3u, 0u),
          "a signature by a key other than the input owner does not verify");
  }
  Check(!specie::tx::VerifyTxSignatures(back, 1u, 0u) && !specie::tx::VerifyTxSignatures(back, 2u, 0u),
        "the regtest signature does not verify under the mainnet or testnet network id");
  {
    SpecieTransaction t = back;
    t.version = 1;
    Check(!specie::tx::VerifyTxSignatures(t, 3u, 0u), "relabelling the register as a version-1 tx does not verify");
    t = back;
    t.fee_max += 1;
    Check(!specie::tx::VerifyTxSignatures(t, 3u, 0u), "raising fee_max after signing does not verify");
  }

  specie::chainstate::BridgeState bridge;
  const Word empty_root = bridge.BridgeStateRoot();
  Check(!bridge.IsRegistered(chain_id), "the chain is unknown before the splice");
  Check(bridge.RegisterChain(chain_id, back.reg_params.anchor_genesis), "register_chain splices it");
  Check(bridge.IsRegistered(chain_id), "the chain is registered under its DERIVED id");
  Check(bridge.AnchorFor(chain_id) && *bridge.AnchorFor(chain_id) == Wd(0x70) && bridge.Balance(chain_id) == 0,
        "with the signed anchor and an empty reserve");
  Check(!bridge.IsRegistered(specie::tx::RegParamsChainId(SpecieTransaction::RegParams{})),
        "and no other chain id is registered");
  Check(!(bridge.BridgeStateRoot() == empty_root),
        "bridgeRoot MOVED off the empty-registry value — a registration is consensus state, and this is "
        "the first time that transition has been driven by a transaction we minted ourselves");

  std::printf("%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
