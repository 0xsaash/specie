// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// The signer's vault-freshness gate refuses a new binding when the node tip cannot be read.
// An exact replay of an already-bound transaction still works without the node: resign and
// bind_and_sign of the same digest consume no further leaf and write no further binding.

#include "wallet_rpc.hpp"

#include "specie/wallet/at_rest.h"
#include "specie/wallet/binding.h"
#include "specie/wallet/chain_client.h"

#include <unistd.h>

#include <array>
#include <cstdio>
#include <filesystem>
#include <stdexcept>
#include <string>
#include <vector>

namespace fs = std::filesystem;
using namespace specie::wallet;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

struct FakeChain : public ChainClient {
  uint64_t count = 2000;
  bool tip_unavailable = false;
  uint64_t get_base_fee() override { return 0; }
  bool node_network_synced() override { return true; }
  uint64_t node_prune_height() override { return 0; }
  uint64_t get_block_count() override {
    if (tip_unavailable)
      throw std::runtime_error("node unreachable");
    return count;
  }
  Hash get_best_block_hash() override { return Hash{}; }
  WBlock get_block(uint64_t h) override {
    WBlock b;
    b.height = h;
    return b;
  }
  CoinStatus get_coin(const Hash&) override { return CoinStatus{}; }
};

static ReplayBlob mkreplay() {
  ReplayBlob r;
  r.version = 1;
  r.network_id = 3;
  r.fee_max = 1000;
  r.expiry_height = 5000;
  Hash c{};
  c[0] = 0xC1;
  r.inputs.push_back(c);
  TxOut o;
  o.amount = 900;
  o.owner[0] = 0xA1;
  o.salt[0] = 0xB1;
  r.outputs.push_back(o);
  return r;
}

int main() {
  const fs::path dir = fs::temp_directory_path() / ("specie_wd_unavail_" + std::to_string(::getpid()));
  fs::remove_all(dir);
  fs::create_directories(dir / "keys");
  std::array<uint8_t, 64> seed{};
  seed.fill(0x5A);
  const std::string PASS = "correct horse";
  {
    std::vector<uint8_t> payload{'S'};
    payload.insert(payload.end(), seed.begin(), seed.end());
    at_rest_write((dir / "seed.enc").string(), PASS, payload);
  }

  FakeChain chain;
  specie::walletd::WalletContext ctx;
  ctx.net = Network::Regtest;
  ctx.seed_path = (dir / "seed.enc").string();
  ctx.keys_dir = (dir / "keys").string();
  ctx.origin_fresh_path = (dir / "keys" / "origin.fresh").string();
  ctx.binding_path = (dir / "bindings.dat").string();
  ctx.vault_path = (dir / "vault.bin").string();
  ctx.vault_location_path = (dir / "vault.location").string();
  ctx.vault_synced_path = (dir / "vault.synced").string();
  ctx.vault_fresh_path = (dir / "vault.fresh").string();
  ctx.account = 0;
  ctx.chain = &chain;

  std::string err;
  {
    std::string ce;
    Check(specie::walletd::declare_wallet_creation(ctx, seed, ce),
          "declare the wallet's creation before its first unlock");
  }
  Check(specie::walletd::wallet_unlock(ctx, PASS, err) && ctx.km && ctx.signer, "unlock");
  if (!ctx.signer) {
    std::printf("FATAL: %s\n", err.c_str());
    fs::remove_all(dir);
    return 1;
  }

  const Path bound{0, 0, 0};
  const Path next{0, 0, 1};
  Msg dig{};
  dig.fill(0x71);
  Msg other{};
  other.fill(0x72);
  const ReplayBlob rb = mkreplay();

  const std::vector<uint8_t> sig = ctx.signer->bind_and_sign(bound, dig, rb);
  Check(!sig.empty() && ctx.signer->size() == 1, "online bind writes one binding");
  const uint64_t cursor = ctx.km->tree_for(0, 0).cursor();
  Check(cursor == 1 && ctx.signer->next_leaf_for(0, 0) == 1, "the bound leaf advanced the cursor");

  chain.tip_unavailable = true;
  bool gated = false;
  try {
    (void)ctx.signer->bind_and_sign(next, other, rb);
  } catch (const StaleFreshness&) {
    gated = true;
  }
  Check(gated, "an unread tip refuses a NEW binding (StaleFreshness)");
  Check(ctx.signer->size() == 1 && !ctx.signer->is_bound(next).has_value(), "the refusal writes no binding");
  Check(ctx.km->tree_for(0, 0).cursor() == cursor && ctx.signer->next_leaf_for(0, 0) == 1,
        "the refusal consumes no leaf");
  Check(ctx.signer->resign(bound) == sig, "resign of the bound transaction works offline");
  Check(ctx.signer->bind_and_sign(bound, dig, rb) == sig, "exact replay of the bound digest works offline");
  Check(ctx.signer->size() == 1 && ctx.km->tree_for(0, 0).cursor() == cursor,
        "offline replay writes no extra binding and consumes no extra leaf");

  specie::walletd::wallet_lock(ctx);
  fs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
