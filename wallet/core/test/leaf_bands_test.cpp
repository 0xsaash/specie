// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Exercise fresh signing at both band boundaries, including an explicit leaf and a mixed-input sweep.
#include <filesystem>
#include <unistd.h>
#include "mock_tx_digest.h"
#include "specie/wallet/key_manager.h"
#include "specie/wallet/testutil/binding_trees.h"
#include "specie/wallet/tx_sign.h"
#include "test_util.h"

using namespace specie::wallet;

enum class Spend { Explicit, Payment, Sweep };

static bool try_spend(const std::filesystem::path& dir, Spend spend, uint32_t leaf) {
  std::array<uint8_t, 64> seed{};
  seed[0] = uint8_t(spend);
  seed[1] = uint8_t(leaf);
  seed[2] = uint8_t(leaf >> 8);
  seed[3] = uint8_t(leaf >> 16);
  auto km = KeyManager::open(dir.string(), seed, 0);
  test::SignerWithTrees signer([&](const Path& p) { return km.derive_path_seed(p.change, p.index); }, "");
  signer.set_floor_provider([=](uint32_t, uint32_t index, bool) { return index == 1 ? leaf : 0u; });
  Tx tx;
  for (uint32_t index = spend == Spend::Explicit ? 1 : 0; index <= 1; ++index) {
    Coin coin;
    coin.owner = km.generate(index);
    coin.amount = 1000;
    coin.commitment.front() = uint8_t(index + 1);
    tx.inputs.push_back({coin});
  }
  tx.outputs.push_back({1000, km.commit_change_address(), {}});
  tx.network_id = 3;
  tx.expiry_height = 200;
  const auto digest = mock::digest_tx(tx);
  try {
    if (spend == Spend::Explicit) {
      ReplayBlob replay;
      replay.network_id = tx.network_id;
      replay.expiry_height = tx.expiry_height;
      replay.inputs = {tx.inputs.front().coin.commitment};
      replay.outputs = tx.outputs;
      signer.bind_and_sign({0, 1, leaf}, digest, replay);
    } else {
      sign_tx(tx, km, mock::digest_tx, &signer, spend == Spend::Sweep);
    }
  } catch (const std::runtime_error& e) {
    const std::string message = e.what();
    const char* reason = leaf >= 65536   ? "leaf range exhausted"
                         : leaf >= 49152 ? "RECOVERY_LEAF_RESERVED"
                                         : "SWEEP-ONLY";
    CHECK_MSG(message.find(reason) != std::string::npos, message.c_str());
    CHECK_MSG(signer.size() == 0 && signer.next_leaf_for(0, 0) == 0, "refusal leaves the first input unreserved");
    return false;
  }
  CHECK_MSG(signer.is_bound({0, 1, leaf}) == digest && signer.size() == (spend == Spend::Explicit ? 1u : 2u),
            "a successful spend records the requested leaf");
  return true;
}

int main() {
  const auto base = std::filesystem::temp_directory_path() / ("specie-leaf-bands-" + std::to_string(::getpid()));
  for (const uint32_t leaf : {48127u, 48128u, 49151u, 49152u, 65535u, 65536u}) {
    for (Spend spend : {Spend::Explicit, Spend::Payment, Spend::Sweep}) {
      const char* method = spend == Spend::Sweep ? "sweep" : spend == Spend::Payment ? "payment" : "explicit";
      const auto dir = base / std::to_string(leaf) / method;
      std::filesystem::create_directories(dir);
      const bool allowed = leaf < (spend == Spend::Sweep ? 49152u : 48128u);
      CHECK_MSG(try_spend(dir, spend, leaf) == allowed, dir.c_str());
    }
  }
  std::filesystem::remove_all(base);
  TU_DONE();
}
