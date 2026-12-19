// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Check the rolling interval and reserve a delegated debit concurrently through the real journal.
#include "../src/binding_record.hpp"
#include "mock_tx_digest.h"
#include "specie/wallet/testutil/binding_trees.h"
#include "specie/wallet/tx_sign.h"
#include "test_util.h"
#include <filesystem>
#include <future>
#include <unistd.h>

namespace fs = std::filesystem;
using namespace specie::wallet;

namespace {
bool refuses(const auto& run, std::string_view code) {
  try {
    run();
  } catch (const std::exception& e) {
    return std::string_view(e.what()).starts_with(code);
  }
  return false;
}
void check_window() {
  Binding old;
  old.request = PaymentRequest{};
  old.request->charge = DelegatedCharge{60, 1000};
  const std::map<Path, Binding> rows{{{0, 0, 1}, old}, {{1, 0, 7}, old}};
  const DelegatedLimits limits{90, 100, 30};
  CHECK(check_delegated_budget(rows, limits, 40, 1029).units == 40);
  CHECK(refuses([&] { check_delegated_budget(rows, limits, 41, 1029); }, "DELEGATED_WINDOW_LIMIT"));
  CHECK(check_delegated_budget(rows, limits, 90, 1030).reserved_at == 1030);
  CHECK(refuses([&] { check_delegated_budget(rows, limits, 91, 1030); }, "DELEGATED_PAYMENT_LIMIT"));
  CHECK(refuses([&] { check_delegated_budget(rows, limits, 1, 999); }, "DELEGATED_CLOCK_REGRESSED"));
  const DelegatedLimits large{UINT64_MAX, UINT64_MAX, 30};
  CHECK(refuses([&] { check_delegated_budget(rows, large, UINT64_MAX, 1029); }, "DELEGATED_WINDOW_LIMIT"));
}

void check_reservation(const fs::path& dir) {
  fs::create_directories(dir);
  const auto store = (dir / "bindings.dat").string();
  auto km = KeyManager::open(dir.string(), Bip39Seed{}, 0);
  const auto seed = [&](const Path& p) { return km.derive_path_seed(p.change, p.index); };
  const auto root = km.generate(0);
  const auto change = km.commit_change_address();
  auto pay = [&](BindOnceSigner& signer, uint8_t id, const DelegatedLimits& cap, bool interrupt = false) {
    Tx tx;
    Coin coin;
    coin.slot = id;
    coin.owner = root;
    coin.amount = 3'000'000;
    coin.commitment[0] = id;
    tx.inputs = {{coin}};
    tx.fee = 100'000;
    tx.outputs = {{1'900'000, {}, {}}, {1'000'000, change, {}}};
    tx.network_id = 3;
    tx.expiry_height = 230;
    SigningReservation r;
    r.request = PaymentRequest{};
    r.request->id[0] = id;
    r.delegation = cap;
    r.on_reserved = [interrupt] {
      if (interrupt)
        throw std::runtime_error("interrupted after reservation");
    };
    return sign_tx(tx, km, mock::digest_tx, &signer, false, r);
  };
  const DelegatedLimits exact{2'000'000, 2'000'000, 3600};
  {
    test::SignerWithTrees signer(seed, store);
    CHECK(refuses([&] { pay(signer, 1, {1'999'999, 2'000'000, 3600}); }, "DELEGATED_PAYMENT_LIMIT"));
    CHECK(signer.size() == 0);
    auto race = [&](uint8_t id) { return refuses([&] { pay(signer, id, exact); }, "DELEGATED_WINDOW_LIMIT"); };
    auto a = std::async(std::launch::async, race, 2);
    auto b = std::async(std::launch::async, race, 3);
    CHECK(a.get() != b.get());
    CHECK(signer.size() == 1 && signer.bindings().begin()->second.request->charge->units == 2'000'000);
  }
  {
    test::SignerWithTrees signer(seed, store);
    CHECK(refuses([&] { pay(signer, 4, exact); }, "DELEGATED_WINDOW_LIMIT"));
    CHECK(refuses([&] { pay(signer, 5, {2'000'000, 4'000'000, 3600}, true); }, "interrupted after reservation"));
    CHECK(signer.size() == 2);
  }
  test::SignerWithTrees reopened(seed, store);
  CHECK(refuses([&] { pay(reopened, 6, {2'000'000, 4'000'000, 3600}); }, "DELEGATED_WINDOW_LIMIT"));
  CHECK(reopened.size() == 2);
}
}
int main() {
  const auto dir = fs::temp_directory_path() / ("specie-delegated-budget-" + std::to_string(getpid()));
  try {
    check_window();
    check_reservation(dir);
  } catch (const std::exception& e) {
    CHECK_MSG(false, e.what());
  }
  fs::remove_all(dir);
  TU_DONE();
}
