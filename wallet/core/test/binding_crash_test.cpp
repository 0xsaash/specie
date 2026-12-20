// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Reopen on either side of the leaf binding and tree cursor writes.
#include "binding_replay_fixture.h"
#include "test_util.h"
#include "specie/wallet/vault.h"
#include "specie/wallet/atomic_file.h"
#include <filesystem>
#include <map>
#include <memory>
#include <unistd.h>

namespace fs = std::filesystem;
using namespace specie::wallet;
using specie::wallet::test::mkreplay;
using specie::wallet::test::seed_for;
using specie::wallet::test::mkdig;
namespace {
struct TreeFiles {
  fs::path directory;
  fs::path path(uint32_t branch, uint32_t index) const {
    return directory / ("tree_" + std::to_string(branch) + "_" + std::to_string(index) + ".dat");
  }
  XmssTree& load(std::map<std::pair<uint32_t, uint32_t>, std::unique_ptr<XmssTree>>& trees,
                 uint32_t branch,
                 uint32_t index) {
    auto& tree = trees[{branch, index}];
    if (!tree) {
      std::vector<uint8_t> bytes;
      if (read_file(path(branch, index).string(), bytes)) {
        auto loaded = XmssTree::from_state(bytes);
        CHECK_MSG(loaded.has_value(), "the persisted tree state reloads");
        tree = std::make_unique<XmssTree>(std::move(loaded.value()));
      } else {
        tree = std::make_unique<XmssTree>(seed_for({branch, index, 0}));
      }
    }
    return *tree;
  }
  void save(uint32_t branch, uint32_t index, const std::vector<uint8_t>& bytes) const {
    atomic_write(path(branch, index).string(), bytes);
  }
};
}
int main() {
  const auto dig1 = mkdig(0x01);
  const auto rb = mkreplay(500);
  {
    BindOnceSigner signer(seed_for, "");
    Binding candidate{dig1, rb};
    const Path path{0, 7, 0};
    for (bool bad_slots : {false, true}) {
      auto record = candidate;
      RecoveryLeafMap evidence;
      if (bad_slots)
        record.input_slots.resize(rb.inputs.size() + 1);
      else {
        evidence[{0, 1}].set(1);
        evidence[{2, 1}].set(2);
      }
      bool refused = false;
      try {
        signer.adopt_bindings({{path, record}}, evidence);
      } catch (const std::invalid_argument&) {
        refused = true;
      }
      CHECK(refused && signer.journal_snapshot().bindings.empty() && signer.recovery_leaves().empty());
    }
    const Path second{0, 8, DISASTER_LEAF_BEGIN};
    Binding malformed = candidate;
    malformed.replay.fee_max = UINT64_MAX;
    VaultContent batch;
    batch.bindings = {{path, candidate}, {second, malformed}};
    bool refused_replay = false;
    try {
      signer.adopt_bindings(batch.bindings);
    } catch (const std::invalid_argument&) {
      refused_replay = true;
    }
    CHECK(refused_replay && signer.size() == 0 && signer.recovery_leaves().empty());
    const auto rejects_batch = [](const VaultContent& batch) {
      VaultContent local;
      try {
        Vault::merge(local, batch);
      } catch (const std::invalid_argument&) {
        return local.bindings.empty() && local.recovery_leaves.empty() && local.ranges.empty() &&
               local.freezes.branches.empty() && local.freezes.owners.empty();
      }
      return false;
    };
    CHECK(rejects_batch(batch));
    batch.bindings[second] = candidate;
    for (const RangeRecord& claim : std::vector<RangeRecord>{{"", 0, {0, 1}}, {"id", 2, {0, 1}}, {"id", 0, {1, 1}}}) {
      batch.ranges = {claim};
      CHECK(rejects_batch(batch));
    }
    batch.ranges.clear();
    batch.freezes.branches.insert(2);
    CHECK(rejects_batch(batch));
    batch.freezes.branches.clear();
    batch.freezes.owners.emplace(2, 0);
    CHECK(rejects_batch(batch));
    VaultContent local;
    local.bindings.emplace(path, candidate);
    local.ranges.push_back({"A", 0, {0, 10}});
    batch.freezes = {};
    batch.ranges = {{"B", 0, {0, 10}}};
    bool refused_overlap = false;
    try {
      Vault::merge(local, batch);
    } catch (const UnhandledRangeConflict&) {
      refused_overlap = true;
    }
    CHECK(refused_overlap && !local.bindings.contains(second) && local.ranges.size() == 1);
    ++batch.bindings.at(path).replay.fee_max;
    bool reported_both = false;
    try {
      Vault::merge(local, batch);
    } catch (const VaultReplayConflict& error) {
      reported_both = error.freezes.branches.contains(0);
    }
    CHECK(reported_both && !local.bindings.contains(second) && local.ranges.size() == 1);
    CHECK(signer.adopt_bindings({{path, candidate}}) == 1);
    auto different = candidate;
    ++different.dig[0];
    CHECK(signer.adopt_bindings({{path, different}}) == 0);
    CHECK(signer.owner_conflicted(0, 7) && signer.bindings().at(path).dig == candidate.dig);

    VaultContent snapshot, incoming;
    incoming.bindings.emplace(Path{0, 7, DISASTER_LEAF_BEGIN + 9}, candidate);
    incoming.pending_allocs.push_back({1, 1, 0});
    Vault::merge(snapshot, incoming);
    CHECK((snapshot.recovery_leaves.at({0, 7}).test(9) && !snapshot.recovery_leaves.contains({1, 1})));
    incoming.pending_allocs.push_back({1, 2, 1});
    bool refused = false;
    try {
      Vault::merge(snapshot, incoming);
    } catch (const std::invalid_argument&) {
      refused = true;
    }
    CHECK(refused && snapshot.pending_allocs.size() == 1);
  }
  {
    const fs::path d = fs::temp_directory_path() / ("specie_bind_crashorder_" + std::to_string(::getpid()));
    fs::remove_all(d);
    fs::create_directories(d);
    const std::string bstore = (d / "bindings.dat").string();
    TreeFiles files(d);
    {
      std::map<std::pair<uint32_t, uint32_t>, std::unique_ptr<XmssTree>> trees;
      auto tree_for = [&](uint32_t branch, uint32_t index) -> XmssTree& { return files.load(trees, branch, index); };
      BindOnceSigner s(seed_for, bstore);
      s.set_freshness([] { return true; });
      s.set_tree_provider(tree_for, [&](uint32_t branch, uint32_t index, const std::vector<uint8_t>& state) {
        files.save(branch, index, state);
      });

      const uint64_t leaf0 = s.next_leaf_for(0, 0);
      CHECK_MSG(leaf0 == 0, "fresh address -> next leaf 0");
      (void)s.bind_and_sign(Path{0, 0, uint32_t(leaf0)}, mkdig(0x71), mkreplay(10));
      CHECK_MSG(s.next_leaf_for(0, 0) == 1, "after signing leaf 0 the cursor is 1");

      const uint64_t leaf1 = s.next_leaf_for(0, 0);
      int writes = 0;
      set_crash_hook([&writes](const char* pt) {
        if (std::string(pt) == "pre_rename" && ++writes == 2)
          throw std::runtime_error("crash after bindings persisted, before tree cursor");
      });
      bool threw = false;
      try {
        (void)s.bind_and_sign(Path{0, 0, uint32_t(leaf1)}, mkdig(0x72), mkreplay(20));
      } catch (...) {
        threw = true;
      }
      clear_crash_hook();
      CHECK_MSG(threw, "the injected tree-persist crash propagates out of bind_and_sign");
      CHECK(s.is_bound({0, 0, uint32_t(leaf1)}) == mkdig(0x72));
      s.adopt_bindings({{Path{1, 0, 0}, Binding{dig1, rb}}});
      bool still_blocked = false;
      try {
        (void)s.next_leaf_for(0, 0);
      } catch (const std::runtime_error& e) {
        still_blocked = std::string(e.what()).find("storage write failed") != std::string::npos;
      }
      CHECK_MSG(still_blocked, "a successful reservation import cannot re-enable signing after a failed cursor write");
    }

    {
      std::map<std::pair<uint32_t, uint32_t>, std::unique_ptr<XmssTree>> trees;
      auto tree_for = [&](uint32_t branch, uint32_t index) -> XmssTree& { return files.load(trees, branch, index); };
      BindOnceSigner s2(seed_for, bstore);
      s2.set_freshness([] { return true; });
      s2.set_tree_provider(tree_for, [&](uint32_t branch, uint32_t index, const std::vector<uint8_t>& state) {
        files.save(branch, index, state);
      });

      CHECK_MSG(tree_for(0, 0).cursor() == 1, "the tree cursor on disk is STALE at 1 (the crash lost the advance)");
      CHECK_MSG(s2.is_bound(Path{0, 0, 1}).has_value(), "the leaf-1 binding is DURABLE across the crash");
      CHECK_MSG(s2.next_leaf_for(0, 0) == 2,
                "next_leaf = max(stale cursor, highest-bound+1) = 2 — the durable binding blocks leaf-1 REUSE");
      bool refused = false;
      try {
        (void)s2.bind_and_sign(Path{0, 0, 1}, mkdig(0x99), mkreplay(30));
      } catch (const AlreadyBoundToOther&) {
        refused = true;
      }
      CHECK_MSG(refused, "a second, different dig at the crash-bound leaf 1 -> AlreadyBoundToOther (no disclosure)");
    }
    fs::remove_all(d);
  }

  {
    const fs::path d2 = fs::temp_directory_path() / ("specie_bind_issue25_" + std::to_string(::getpid()));
    fs::remove_all(d2);
    fs::create_directories(d2);
    const std::string bstore2 = (d2 / "bindings.dat").string();
    TreeFiles files(d2);
    {
      std::map<std::pair<uint32_t, uint32_t>, std::unique_ptr<XmssTree>> trees;
      auto tree_for = [&](uint32_t branch, uint32_t index) -> XmssTree& { return files.load(trees, branch, index); };
      BindOnceSigner s(seed_for, bstore2);
      s.set_freshness([] { return true; });
      s.set_tree_provider(tree_for, [&](uint32_t branch, uint32_t index, const std::vector<uint8_t>& state) {
        files.save(branch, index, state);
      });
      (void)s.bind_and_sign(Path{0, 0, 0}, mkdig(0x71), mkreplay(10));
      CHECK_MSG(s.next_leaf_for(0, 0) == 1, "cursor 1 after a clean leaf-0 sign");

      int writes = 0;
      set_crash_hook([&writes](const char* pt) {
        if (std::string(pt) == "pre_rename" && ++writes == 1)
          throw std::runtime_error("crash before the binding journal rename");
      });
      bool threw = false;
      try {
        (void)s.bind_and_sign(Path{0, 0, 1}, mkdig(0x72), mkreplay(20));
      } catch (...) {
        threw = true;
      }
      clear_crash_hook();
      CHECK_MSG(threw, "the pre-persist crash propagates (no signature was ever returned)");
    }

    {
      std::map<std::pair<uint32_t, uint32_t>, std::unique_ptr<XmssTree>> trees;
      auto tree_for = [&](uint32_t branch, uint32_t index) -> XmssTree& { return files.load(trees, branch, index); };
      BindOnceSigner s2(seed_for, bstore2);
      s2.set_freshness([] { return true; });
      s2.set_tree_provider(tree_for, [&](uint32_t branch, uint32_t index, const std::vector<uint8_t>& state) {
        files.save(branch, index, state);
      });
      CHECK_MSG(!s2.is_bound(Path{0, 0, 1}).has_value(), "NO binding for leaf 1 (the crash persisted nothing)");
      CHECK_MSG(tree_for(0, 0).cursor() == 1, "tree cursor still 1 (the RAM advance died with the process)");
      CHECK_MSG(s2.next_leaf_for(0, 0) == 1, "leaf 1 is PRISTINE and re-offered (max(cursor 1, no bound) = 1)");
      std::vector<uint8_t> sig;
      bool ok = true;
      try {
        sig = s2.bind_and_sign(Path{0, 0, 1}, mkdig(0x73), mkreplay(30));
      } catch (...) {
        ok = false;
      }
      CHECK_MSG(ok && !sig.empty(),
                "the retry signs leaf 1 as a clean FIRST use under a new digest (no reuse, no freeze)");
      CHECK_MSG(s2.next_leaf_for(0, 0) == 2, "after the clean retry the cursor advances to 2");
    }
    fs::remove_all(d2);
  }

  TU_DONE();
}
