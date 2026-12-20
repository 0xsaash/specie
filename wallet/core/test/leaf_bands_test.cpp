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
    coin.slot = index;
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

static void check_recovery_only(const std::filesystem::path& dir) {
  std::filesystem::create_directories(dir);
  Bip39Seed seed{};
  auto km = KeyManager::open(dir.string(), seed, 1);
  OwnerRoot destination{};
  destination[0] = 8;
  BindOnceSigner signer([&](const Path& p) { return km.derive_path_seed(p.change, p.index); }, "", destination);
  Coin coin;
  coin.slot = 0;
  coin.owner = km.generate(0);
  coin.amount = 1000;
  Tx tx;
  tx.inputs.push_back({coin});
  tx.outputs.push_back({1000, destination, {}});
  tx.network_id = 3;
  tx.expiry_height = 200;
  auto refused = [&](auto action) {
    try {
      action();
      return false;
    } catch (const std::exception& e) {
      return std::string_view(e.what()).starts_with("RECOVERY_ONLY:");
    }
  };
  ReplayBlob replay;
  replay.network_id = tx.network_id;
  replay.expiry_height = tx.expiry_height;
  replay.inputs = {coin.commitment};
  replay.outputs = tx.outputs;
  const auto dig = mock::digest_tx(tx);
  CHECK_MSG(refused([&] { signer.bind_and_sign({0, 0, 0}, dig, replay); }), "explicit fresh reservation refused");
  for (const bool eol : {false, true}) {
    if (eol)
      tx.outputs.front().owner = km.commit_change_address();
    CHECK_MSG(refused([&] { sign_tx(tx, km, mock::digest_tx, &signer, eol); }), "ordinary and EOL transaction refused");
  }
  CHECK_MSG(signer.size() == 0 && signer.recovery_leaves().empty(), "ordinary refusals preserve the recovery journal");
  const Path disaster{0, 0, DISASTER_LEAF_BEGIN};
  CHECK_MSG(signer.permits_replay(disaster, replay) && !signer.permits_replay({0, 0, DISASTER_LEAF_BEGIN - 1}, replay),
            "only disaster reservations can replay in recovery mode");
  replay.outputs.push_back({10, coin.owner, {}});
  signer.adopt_bindings({{disaster, Binding{dig, replay}}});
  CHECK_MSG(refused([&] { signer.resign(disaster); }) && refused([&] { signer.bind_and_sign(disaster, dig, replay); }),
            "both exact replay entry points refuse change outside the fixed destination");
}

int main() {
  const auto base = std::filesystem::temp_directory_path() / ("specie-leaf-bands-" + std::to_string(::getpid()));
  check_recovery_only(base / "disaster");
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
