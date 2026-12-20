// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Recovery reservations, crash boundaries and exact replay through the public wallet-core API.
#include "mock_tx_digest.h"
#include "specie/wallet/abi.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/tx_sign.h"
#include "test_util.h"
#include <filesystem>
#include <sodium.h>
#include <unistd.h>

using namespace specie::wallet;
namespace fs = std::filesystem;
namespace {
// Force the two extreme ranks in this mock-only executable; nonce bytes still use the system RNG.
bool highest_rank = true;
uint32_t endpoint_rank(uint32_t count) {
  return highest_rank && count ? count - 1 : 0;
}

struct TestOperator : private RecoveryOperator {
  static RecoveryApproval approve(BindOnceSigner& signer, RecoveryUse use, const Tx& tx, uint8_t id) {
    RecoveryHash request{};
    request[0] = id;
    return confirmed(&signer, use, tx, mock::digest_tx(tx), 200, request);
  }
};

bool refuses(const auto& action, std::string_view code) {
  try {
    action();
  } catch (const std::exception& e) {
    return std::string_view(e.what()).starts_with(code);
  }
  return false;
}

void check_sampler() {
  RecoveryLeafSet used;
  used.set();
  CHECK(refuses([&] { sample_recovery_leaf(used); }, "RECOVERY_BAND_EXHAUSTED"));
  used.reset(used.size() - 1);
  CHECK(sample_recovery_leaf(used) == 65535);
  used.reset(0);
  used.set(used.size() - 1);
  CHECK(sample_recovery_leaf(used) == 49152);
}

void check_journal(const fs::path& dir) {
  fs::create_directories(dir);
  const auto store = (dir / "bindings.dat").string();
  const auto head = dir / "installation.head";
  auto km = KeyManager::open(dir.string(), Bip39Seed{}, 0);
  const auto owner = km.generate(0);
  const auto seed_for = [&](const Path& p) { return km.derive_path_seed(p.change, p.index); };
  OwnerRoot dest{};
  dest[0] = 43;
  auto batch = [&](uint32_t slot, uint64_t amount = 2'000'000) {
    Coin coin;
    coin.slot = slot;
    coin.owner = owner;
    coin.salt[0] = uint8_t(slot);
    coin.amount = amount;
    CHECK(specie_commit(coin.amount, owner.data(), coin.salt.data(), coin.commitment.data()) == SPECIE_SIG_VALID);
    Tx tx;
    tx.inputs.push_back({coin});
    coin.slot = slot + 1;
    tx.inputs.push_back({coin});  // Two placed twins share one address signature.
    tx.fee = 100'000;
    tx.outputs.push_back({2 * coin.amount - tx.fee, dest, {}});
    tx.network_id = 3;
    tx.expiry_height = 230;
    return tx;
  };
  auto open = [&] {
    auto signer = std::make_unique<BindOnceSigner>(seed_for, store, dest, head);
    signer->set_tree_provider([&](uint32_t b, uint32_t i) -> XmssTree& { return km.tree_for(b, i); },
                              [](auto, auto, const auto&) {});
    return signer;
  };
  const auto relative = fs::path("recovery-head-" + std::to_string(getpid()));
  RecoveryJournal::initialize(relative, dest, seed_for);
  RecoveryJournal::initialize(relative, dest, seed_for);
  RecoveryJournal(relative, dest, seed_for).reconcile((dir / "empty").string());
  fs::remove(relative);
  fs::remove(relative.string() + ".lock");
  RecoveryJournal::initialize(head, dest, seed_for);
  auto signer = open();
  CHECK(signer->recovery_use() == RecoveryUse::First);
  const auto ordinary_cursor = km.tree_for(0, 0).cursor();
  auto sign = [&](const Tx& tx, RecoveryApproval&& approval) {
    return signer->sign_recovery_leaf(tx, km, mock::digest_tx, 200, std::move(approval));
  };
  const auto first = batch(7);
  auto changed = first;
  changed.inputs[0].coin.slot = 55;
  auto approval = TestOperator::approve(*signer, RecoveryUse::First, first, 1);
  CHECK(refuses([&] { sign(changed, std::move(approval)); }, "RECOVERY_QUOTE_CHANGED"));
  CHECK(refuses([&] { sign(first, std::move(approval)); }, "RECOVERY_APPROVAL_REQUIRED"));
  changed = first;
  changed.outputs.front().owner = owner;
  CHECK(refuses([&] { sign(changed, TestOperator::approve(*signer, RecoveryUse::First, changed, 2)); },
                "RECOVERY_OUTPUT_INVALID"));
  CHECK(signer->size() == 0 && !fs::exists(store));
  const auto overflow = batch(35, uint64_t(A_MAX) / 2 + 1);
  CHECK(refuses([&] { sign(overflow, TestOperator::approve(*signer, RecoveryUse::First, overflow, 8)); },
                "RECOVERY_OUTPUT_INVALID"));
  auto stale = open();
  auto signed_tx = sign(first, TestOperator::approve(*signer, RecoveryUse::First, first, 3));
  auto journal = signer->journal_snapshot();
  const auto path = journal.bindings.begin()->first;
  CHECK(path.leaf == 65535 && journal.bindings.size() == 1);
  CHECK(journal.recovery_leaves.at({0, 0}).test(path.leaf - 49152));
  CHECK(signed_tx.sigs.size() == 2 && signed_tx.sigs.front() == signed_tx.sigs.back());
  CHECK(km.tree_for(0, 0).cursor() == ordinary_cursor);
  CHECK(refuses([&] { stale->checkpoint_journal(); }, "RECOVERY_JOURNAL_UNVERIFIED"));
  CHECK(refuses([&] { sign(first, TestOperator::approve(*signer, RecoveryUse::Resume, first, 4)); },
                "RECOVERY_INPUT_RESERVED"));
  const auto after_first = dir / "passive-copy";
  fs::copy_file(store, after_first);
  signer = open();
  CHECK(signer->recovery_use() == RecoveryUse::Resume && signer->resign(path) == signed_tx.sigs.front());

  highest_rank = false;
  const auto second = batch(12);
  set_crash_hook([](const char* point) {
    if (std::string_view(point) == "pre_rename")
      throw std::runtime_error("reservation write failed");
  });
  CHECK(refuses([&] { sign(second, TestOperator::approve(*signer, RecoveryUse::Resume, second, 5)); },
                "reservation write failed"));
  clear_crash_hook();
  const Path lower{0, 0, 49152};
  CHECK(signer->needs_reopen() && signer->size() == 1 && !signer->is_bound(lower));
  RecoveryLeafMap observation;
  observation[{0, 0}].set(1);
  CHECK(refuses([&] { signer->adopt_bindings({}, observation); }, "signer storage write failed"));
  CHECK(refuses([&] { signer->checkpoint_journal(); }, "signer storage write failed"));
  CHECK(refuses([&] { signer->resign(path); }, "signer storage write failed"));
  signer = open();
  CHECK(signer->recovery_use() == RecoveryUse::Resume && signer->recovery_records_for(0, 0).leaves.count() == 1);
  const auto lower_tx = sign(second, TestOperator::approve(*signer, RecoveryUse::Resume, second, 5));
  CHECK(signer->is_bound(lower) == mock::digest_tx(second));
  verify_signed_leaf(owner, lower_tx.txid, lower.leaf, lower_tx.sigs.front(), lower_tx.sigs.front().size());

  // Fail after the next head's rename but before the candidate journal is promoted.
  const auto interrupted = batch(17);
  int renames = 0;
  set_crash_hook([&](const char* point) {
    if (std::string_view(point) == "post_rename" && ++renames == 2)
      throw std::runtime_error("interrupted");
  });
  CHECK(refuses([&] { sign(interrupted, TestOperator::approve(*signer, RecoveryUse::Resume, interrupted, 7)); },
                "interrupted"));
  clear_crash_hook();
  CHECK(refuses([&] { signer->resign(path); }, "signer storage write failed"));
  signer = open();
  CHECK(signer->size() == 3 && signer->recovery_use() == RecoveryUse::Resume);
  CHECK(signer->resign(lower) == lower_tx.sigs.front());
  CHECK(signer->recovery_records_for(0, 0).leaves.count() == 3 && km.tree_for(0, 0).cursor() == ordinary_cursor);

  const auto current = dir / "intact";
  fs::copy_file(store, current);
  // A portable replay uses only its recorded binding. A stale store invalidates even a verified cache hit.
  BindOnceSigner portable(seed_for, store, dest, head);
  CHECK(portable.resign(lower) == lower_tx.sigs.front());
  fs::copy_file(after_first, store, fs::copy_options::overwrite_existing);
  CHECK(refuses([&] { signer->resign(lower); }, "RECOVERY_JOURNAL_UNVERIFIED"));
  CHECK(refuses([&] { portable.resign(path); }, "RECOVERY_JOURNAL_UNVERIFIED"));
  CHECK(refuses([&] { open(); }, "RECOVERY_JOURNAL_UNVERIFIED"));
  fs::remove(store);
  CHECK(refuses([&] { open(); }, "RECOVERY_JOURNAL_UNVERIFIED"));
  fs::copy_file(current, store);
  signer = open();
  set_crash_hook([](const char* point) {
    if (std::string_view(point) == "pre_rename")
      throw std::runtime_error("freeze write failed");
  });
  CHECK(refuses([&] { signer->freeze_conflicts({1}, {}); }, "freeze write failed"));
  clear_crash_hook();
  CHECK(refuses([&] { signer->resign(path); }, "signer freeze write is pending"));
  signer->freeze_conflicts({1}, {});
  CHECK(signer->resign(path) == signed_tx.sigs.front());
  RecoveryLeafMap passive;
  const auto unknown = sample_recovery_leaf(signer->recovery_records_for(0, 0).leaves);
  passive[{0, 0}].set(unknown - DISASTER_LEAF_BEGIN);
  signer->adopt_bindings({}, passive);
  signer = open();
  CHECK(signer->recovery_use() == RecoveryUse::BlindRepeat && signer->resign(path) == signed_tx.sigs.front());
  for (auto use : {RecoveryUse::First, RecoveryUse::Resume}) {
    const auto third = batch(20);
    CHECK(
        refuses([&] { sign(third, TestOperator::approve(*signer, use, third, 6)); }, "RECOVERY_BLIND_REPEAT_REQUIRED"));
  }
  CHECK(signer->size() == 3 && signer->recovery_records_for(0, 0).leaves.count() == 4);
  const auto third = batch(20);
  const auto repeated = sign(third, TestOperator::approve(*signer, RecoveryUse::BlindRepeat, third, 6));
  CHECK(repeated.sigs.size() == 2 && signer->size() == 4 && signer->recovery_records_for(0, 0).leaves.count() == 5);
  CHECK(signer->recovery_use() == RecoveryUse::BlindRepeat);
  signer = open();
  CHECK(signer->recovery_use() == RecoveryUse::BlindRepeat);
  for (auto use : {RecoveryUse::First, RecoveryUse::Resume}) {
    const auto fourth = batch(25);
    CHECK(refuses([&] { sign(fourth, TestOperator::approve(*signer, use, fourth, 7)); },
                  "RECOVERY_BLIND_REPEAT_REQUIRED"));
  }
}
}

int main() {
  static auto random = randombytes_sysrandom_implementation;
  random.uniform = endpoint_rank;
  CHECK(randombytes_set_implementation(&random) == 0);
  const auto dir = fs::temp_directory_path() / ("specie-recovery-journal-" + std::to_string(getpid()));
  try {
    check_sampler();
    check_journal(dir);
  } catch (const std::exception& e) {
    CHECK_MSG(false, e.what());
  }
  fs::remove_all(dir);
  TU_DONE();
}
