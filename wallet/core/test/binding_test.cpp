// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the bind-once signer, which binds a signing path to one digest. Safety-critical: a bug here means one-time-key reuse, which discloses the key.
// Scenarios:
//   - crash between bind and emit: the binding is durable; a fresh signer re-signs byte-identically.
//   - bound, same digest: re-sign is byte-identical, no refusal.
//   - bound, different digest: AlreadyBoundToOther, no override.
//   - re-sign of an unbound path: Unbound.

#include <unistd.h>

#include <array>
#include <filesystem>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "binding_replay_fixture.h"
#include "test_util.h"
#include "specie/wallet/abi.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/binding.h"
#include "specie/wallet/testutil/binding_trees.h"
#include "specie/wallet/xmss_tree.h"

using specie::wallet::test::mkreplay;
using specie::wallet::test::seed_for;
using specie::wallet::test::mkdig;
namespace fs = std::filesystem;
using namespace specie::wallet;

using specie::wallet::test::seed_for_other;

int main() {
  const fs::path dir = fs::temp_directory_path() / ("specie_bind_" + std::to_string(::getpid()));
  fs::remove_all(dir);
  fs::create_directories(dir);
  const std::string store = (dir / "bindings.dat").string();

  const Path pA{0, 0}, pB{0, 1}, pC{1, 0}, pD{1, 5};
  const Msg dig1 = mkdig(0x01), dig2 = mkdig(0x02);
  const ReplayBlob rb = mkreplay(500);

  {
    const Path path{0, 0, 3};
    const auto file = (dir / "signature-check.dat").string();
    XmssTree other_tree(seed_for_other(path));
    const auto owner = XmssTree::owner_root_for_seed(seed_for(path));
    auto expected = owner;
    other_tree.skip_to(path.leaf);
    auto configure = [&](BindOnceSigner& signer) {
      signer.set_freshness([] { return true; });
      signer.set_tree_provider([&](uint32_t, uint32_t) -> XmssTree& { return other_tree; },
                               [](uint32_t, uint32_t, const std::vector<uint8_t>&) {},
                               [&](uint32_t, uint32_t) { return expected; });
    };
    auto verification_refused = [](auto sign) {
      try {
        sign();
      } catch (const std::runtime_error& e) {
        return std::string(e.what()).find("SIGNATURE_VERIFICATION_FAILED") != std::string::npos;
      }
      return false;
    };
    {
      BindOnceSigner signer(seed_for, file);
      configure(signer);
      CHECK(verification_refused([&] { signer.bind_and_sign(path, dig1, rb); }));
      CHECK(signer.is_bound(path) == dig1);
      CHECK(other_tree.cursor() == path.leaf + 1);
      bool conflicting_digest_refused = false;
      try {
        signer.bind_and_sign(path, dig2, rb);
      } catch (const AlreadyBoundToOther&) {
        conflicting_digest_refused = true;
      }
      CHECK(conflicting_digest_refused);
      // A retry must regenerate under the correct seed, even in the same process.
      const auto sig = signer.resign(path);
      CHECK(specie_sig_verify(owner.data(), dig1.data(), sig.data(), sig.size()) == SPECIE_SIG_VALID);
    }
    {
      BindOnceSigner reopened(seed_for, file);
      configure(reopened);
      expected = other_tree.root();
      CHECK(verification_refused([&] { reopened.resign(path); }));
      expected = owner;
      const auto sig = reopened.resign(path);
      CHECK(specie_sig_verify(owner.data(), dig1.data(), sig.data(), sig.size()) == SPECIE_SIG_VALID);
      expected = other_tree.root();
      CHECK(verification_refused([&] { reopened.resign(path); }));
      CHECK(verification_refused([&] { verify_signed_leaf(owner, dig2, path.leaf, sig, sig.size()); }));
      CHECK(verification_refused([&] { verify_signed_leaf(owner, dig1, path.leaf + 1, sig, sig.size()); }));
      CHECK(verification_refused([&] { verify_signed_leaf(owner, dig1, path.leaf, sig, sig.size() - 1); }));
    }
  }

  {
    BindOnceSigner unconfigured(seed_for, "");
    bool refused = false;
    try {
      unconfigured.bind_and_sign(pA, dig1, rb);
    } catch (const CursorUnavailable&) {
      refused = true;
    }
    CHECK(refused && unconfigured.size() == 0);
    unconfigured.adopt_bindings({{pA, Binding{dig1, rb}}});
    refused = false;
    try {
      unconfigured.resign(pA);
    } catch (const CursorUnavailable&) {
      refused = true;
    }
    CHECK(refused);

    test::SignerWithTrees signer(seed_for, "");
    signer.set_device("local", [] { return std::vector<RangeRecord>{{"local", 0, {8, 12}}}; });
    for (uint32_t leaf : {0u, 9u, 12u}) {
      bool rejected = false;
      try {
        signer.bind_and_sign({0, 0, leaf}, dig1, rb);
      } catch (const std::runtime_error&) {
        rejected = true;
      }
      CHECK(rejected && signer.size() == 0 && signer.next_leaf_for(0, 0) == 8);
    }
    signer.set_freshness({});
    refused = false;
    try {
      signer.bind_and_sign({0, 0, 8}, dig1, rb);
    } catch (const StaleFreshness&) {
      refused = true;
    }
    CHECK(refused && signer.size() == 0);
    signer.set_freshness([] { return true; });
    CHECK(!signer.bind_and_sign({0, 0, 8}, dig1, rb).empty());
    const uint32_t reserve = SWEEP_LEAF_BEGIN;
    signer.set_device("local", [reserve] { return std::vector<RangeRecord>{{"local", 0, {reserve, LEAF_CAPACITY}}}; });
    refused = false;
    try {
      signer.bind_and_sign({0, 0, reserve}, dig2, rb);
    } catch (const AddressSweepOnly&) {
      refused = true;
    }
    CHECK(refused && signer.size() == 1);
  }

  std::vector<uint8_t> sigA;
  {
    test::SignerWithTrees s(seed_for, store);
    CHECK(!s.is_bound(pA).has_value());

    ReplayBlob malformed = rb;
    malformed.outputs.front().salt.fill(0xff);
    bool malformed_refused = false;
    try {
      s.bind_and_sign(pA, dig1, malformed);
    } catch (const std::invalid_argument&) {
      malformed_refused = true;
    }
    CHECK(malformed_refused && !s.is_bound(pA).has_value());

    sigA = s.bind_and_sign(pA, dig1, rb);
    CHECK(!sigA.empty());
    CHECK(s.is_bound(pA).has_value() && *s.is_bound(pA) == dig1);
    CHECK(s.replay_of(pA).has_value() && *s.replay_of(pA) == rb);

    auto sigA2 = s.bind_and_sign(pA, dig1, rb);
    CHECK_MSG(sigA2 == sigA, "bound same dig -> byte-identical resign");

    bool refused = false;
    try {
      s.bind_and_sign(pA, dig2, rb);
    } catch (const AlreadyBoundToOther& e) {
      refused = true;
      CHECK(e.other == dig1);
    }
    CHECK_MSG(refused, "bound different dig -> AlreadyBoundToOther");

    bool unbound = false;
    try {
      s.resign(pB);
    } catch (const Unbound&) {
      unbound = true;
    }
    CHECK_MSG(unbound, "resign(unbound) -> Unbound");

    ReplayBlob v2 = mkreplay(1);
    v2.version = 2;
    auto sigB2 = s.bind_and_sign(pB, dig1, v2);
    CHECK_MSG(!sigB2.empty() && s.is_bound(pB).has_value(), "v2 BINDS (does not escape the leaf discipline)");
    bool v2reuse = false;
    try {
      s.bind_and_sign(pB, dig2, v2);
    } catch (const AlreadyBoundToOther&) {
      v2reuse = true;
    }
    CHECK_MSG(v2reuse, "a different dig under a bound v2 path -> AlreadyBoundToOther (no key disclosure)");
    ReplayBlob vX = mkreplay(1);
    vX.version = 99;
    bool badver = false;
    try {
      s.bind_and_sign(pD, dig1, vX);
    } catch (const UnbindableVersion&) {
      badver = true;
    }
    CHECK_MSG(badver, "an UNKNOWN version -> UnbindableVersion (nothing bound)");
    CHECK(!s.is_bound(pD).has_value());

    auto sigC = s.bind_and_sign(pC, dig2, rb);
    CHECK(!sigC.empty() && sigC != sigA);
    CHECK(s.size() == 3);
  }

  {
    test::SignerWithTrees s(seed_for, store);
    CHECK_MSG(s.is_bound(pA).has_value() && *s.is_bound(pA) == dig1, "binding survived reopen");
    CHECK_MSG(s.replay_of(pA).has_value() && *s.replay_of(pA) == rb, "replay_blob survived reopen");
    CHECK_MSG(s.resign(pA) == sigA, "resign after reload == original sigma");
    bool refused = false;
    try {
      s.bind_and_sign(pA, dig2, rb);
    } catch (const AlreadyBoundToOther&) {
      refused = true;
    }
    CHECK_MSG(refused, "reload still refuses a different dig");
  }

  {
    test::SignerWithTrees s(seed_for, store);
    bool stale = true;
    s.set_freshness([&] { return !stale; });

    bool gated = false;
    try {
      s.bind_and_sign(pD, dig1, rb);
    } catch (const StaleFreshness&) {
      gated = true;
    }
    CHECK_MSG(gated, "stale vault refuses a NEW binding");
    CHECK(!s.is_bound(pD).has_value());

    CHECK_MSG(s.resign(pA) == sigA, "resign is freshness-exempt (offline replay stays legal)");
    CHECK(s.bind_and_sign(pA, dig1, rb) == sigA);

    stale = false;
    CHECK(!s.bind_and_sign(pB, dig1, rb).empty());
    CHECK(s.is_bound(pB).has_value());
  }

  {
    BindOnceSigner s(seed_for, "");
    std::map<Path, Binding> incoming;
    incoming[Path{0, 3, 5}] = Binding{mkdig(0x77), mkreplay(10)};
    CHECK(s.adopt_bindings(incoming) == 1);
    CHECK_MSG(!s.is_bound(Path{0, 3, 0}).has_value(), "leaf 0 of the address is NOT bound (the trap)");
    CHECK_MSG(s.is_address_used(0, 3), "is_address_used: a bound leaf 5 marks address (0,3) used");
    CHECK_MSG(!s.is_address_used(0, 2), "a different address index on the branch is NOT used");
    CHECK_MSG(!s.is_address_used(0, 4), "another different address index is NOT used");
    CHECK_MSG(!s.is_address_used(1, 3), "the same index on a DIFFERENT branch is NOT used");
  }

  {
    const std::string jstore = (dir / "bindings_h8.dat").string();
    test::SignerWithTrees s(seed_for, jstore);
    const Path pJ{0, 0, 0};
    set_crash_hook([](const char* point) {
      if (std::string(point) == "pre_rename")
        throw std::runtime_error("injected persist failure");
    });
    bool threw = false;
    try {
      (void)s.bind_and_sign(pJ, dig1, rb);
    } catch (const std::exception&) {
      threw = true;
    }
    clear_crash_hook();
    CHECK_MSG(threw, "the injected persist failure propagates to the caller");
    bool blocked = false;
    try {
      s.resign(pJ);
    } catch (const std::runtime_error&) {
      blocked = true;
    }
    CHECK_MSG(blocked, "a failed store write blocks signature release until reopen");
    test::SignerWithTrees retry(seed_for, jstore);
    CHECK(!retry.is_bound(pJ));
    CHECK(!retry.bind_and_sign(pJ, dig2, rb).empty());
    bool refused3 = false;
    try {
      (void)retry.bind_and_sign(pJ, mkdig(0x33), rb);
    } catch (const AlreadyBoundToOther&) {
      refused3 = true;
    }
    CHECK_MSG(refused3, "once durably bound, a different dig is still refused");
  }

  fs::remove_all(dir);
  TU_DONE();
}
