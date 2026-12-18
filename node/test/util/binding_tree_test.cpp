// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Integration test of the wallet binding layer against real XMSS signing trees.
// Wallet policy and address selection are tested in wallet/core; this test checks the signatures
// those paths release. It verifies that each spend consumes a distinct one-time leaf, that a leaf
// is bound to one digest and refused for any other, that replaying a bound digest reproduces the
// identical signature without moving the cursor, that stale leaves behind the cursor are refused,
// and that re-signing works after a restart. A standalone program: exit status 0 means success.

#include <cstdio>
#include <unistd.h>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include "specie/wallet/binding.h"
#include "specie/wallet/kdf_derive.h"
#include "specie/wallet/specie_wallet.h"
#include "specie/wallet/xmss_tree.h"

using namespace specie::wallet;

namespace {
int failures = 0;
void check(bool ok, const char* what) {
  std::printf("  [%s] %s\n", ok ? "PASS" : "FAIL", what);
  if (!ok)
    failures++;
}
Msg dig_of(uint8_t t) {
  Msg m{};
  m[0] = t;
  return m;
}
ReplayBlob rb_v1() {
  ReplayBlob r;
  r.version = 1;
  return r;
}
}

int main() {
  Seed tree_seed{};
  for (size_t i = 0; i < tree_seed.size(); ++i)
    tree_seed[i] = uint8_t(i + 9);
  auto tree = std::make_unique<XmssTree>(tree_seed);
  const OwnerRoot addr = tree->root();
  const auto initial_state = tree->save();
  const auto fresh_tree = [&]() {
    auto loaded = XmssTree::from_state(initial_state);
    if (!loaded)
      throw std::runtime_error("initial XMSS state failed to load");
    return std::make_unique<XmssTree>(std::move(*loaded));
  };

  int state_writes = 0;

  BindOnceSigner signer([&](const Path&) { return tree_seed; }, "");
  signer.set_freshness([] { return true; });
  signer.set_tree_provider([&](uint32_t, uint32_t) -> XmssTree& { return *tree; },
                           [&](uint32_t, uint32_t, const std::vector<uint8_t>&) { state_writes++; });

  const std::vector<uint8_t> s0 = signer.bind_and_sign(Path{0, 0, 0}, dig_of(0xA0), rb_v1());
  const std::vector<uint8_t> s1 = signer.bind_and_sign(Path{0, 0, 1}, dig_of(0xA1), rb_v1());
  const std::vector<uint8_t> s2 = signer.bind_and_sign(Path{0, 0, 2}, dig_of(0xA2), rb_v1());
  check(s0.size() == specie_xmss_sig_bytes() && s1.size() == s0.size() && s2.size() == s0.size(),
        "three spends produced full 7192-byte wires");
  check(s0 != s1 && s1 != s2, "each spend consumed a DISTINCT leaf");
  check(specie_sig_verify(addr.data(), dig_of(0xA0).data(), s0.data(), s0.size()) == 1 &&
            specie_sig_verify(addr.data(), dig_of(0xA2).data(), s2.data(), s2.size()) == 1,
        "every signature verifies against the SAME address (one root, many spends)");
  check(state_writes == 3, "the tree cursor was persisted once per released signature");
  check(tree->cursor() == 3, "cursor advanced to 3");

  {
    bool refused = false;
    try {
      signer.bind_and_sign(Path{0, 0, 1}, dig_of(0xFF), rb_v1());
    } catch (const AlreadyBoundToOther&) {
      refused = true;
    }
    check(refused, "a different dig under an already-bound leaf is REFUSED");
    check(state_writes == 3, "the refused attempt persisted nothing");
  }

  {
    const std::vector<uint8_t> again = signer.bind_and_sign(Path{0, 0, 1}, dig_of(0xA1), rb_v1());
    check(again == s1, "resign reproduces the BYTE-IDENTICAL signature at a consumed leaf");
    check(signer.resign(Path{0, 0, 1}) == s1, "resign() path agrees");
    check(state_writes == 3, "a replay consumes no leaf and persists no state");
    check(tree->cursor() == 3, "the live cursor did NOT move for a replay");
  }

  {
    bool threw = false;
    try {
      signer.bind_and_sign(Path{0, 0, 2}, dig_of(0xB2), rb_v1());
    } catch (const AlreadyBoundToOther&) {
      threw = true;
    }
    check(threw, "bound-and-behind is refused by the binding map");

    auto t2 = fresh_tree();
    BindOnceSigner s2b([&](const Path&) { return tree_seed; }, "");
    int w2 = 0;
    s2b.set_freshness([] { return true; });
    s2b.set_tree_provider([&](uint32_t, uint32_t) -> XmssTree& { return *t2; },
                          [&](uint32_t, uint32_t, const std::vector<uint8_t>&) { w2++; });
    t2->skip_to(10);
    s2b.bind_and_sign(Path{0, 0, 10}, dig_of(0xC0), rb_v1());
    bool behind = false;
    try {
      s2b.bind_and_sign(Path{0, 0, 4}, dig_of(0xC1), rb_v1());
    } catch (const LeafBehindCursor&) {
      behind = true;
    }
    check(behind, "an UNBOUND leaf behind the cursor is refused by the tree (map alone can't see this)");
    check(w2 == 1, "the refused bind left no durable trace");
    check(!s2b.is_bound(Path{0, 0, 4}).has_value(), "the failed binding was rolled back, not left behind");
  }

  {
    auto tv = fresh_tree();
    BindOnceSigner sv([&](const Path&) { return tree_seed; }, "");
    sv.set_freshness([] { return true; });
    sv.set_tree_provider([&](uint32_t, uint32_t) -> XmssTree& { return *tv; },
                         [](uint32_t, uint32_t, const std::vector<uint8_t>&) {});
    const OwnerRoot addr = tv->root();
    ReplayBlob v2;
    v2.version = 2;

    std::vector<uint64_t> leaves;
    std::vector<std::vector<uint8_t>> sigs;
    for (int i = 0; i < 3; i++) {
      Msg d{};
      d[0] = uint8_t(0xB0 + i);
      const uint64_t leaf = sv.next_leaf_for(0, 0);
      const auto sig = sv.bind_and_sign(Path{0, 0, uint32_t(leaf)}, d, v2);
      leaves.push_back(leaf);
      sigs.push_back(sig);
      check(specie_sig_verify(addr.data(), d.data(), sig.data(), sig.size()) == 1,
            "each v2 signature verifies against the address");
    }
    check(leaves[0] != leaves[1] && leaves[1] != leaves[2],
          "successive v2 (BRIDGE_LOCK) spends consume DISTINCT leaves (no key disclosure)");
    check(!(derive_bridge_nonce(tree_seed, uint32_t(leaves[0])) == derive_bridge_nonce(tree_seed, uint32_t(leaves[1]))),
          "successive v2 bridge NONCES differ (no stranded mint)");
    Msg d2{};
    d2[0] = 0xEE;
    bool refused = false;
    try {
      sv.bind_and_sign(Path{0, 0, uint32_t(leaves[0])}, d2, v2);
    } catch (const AlreadyBoundToOther&) {
      refused = true;
    }
    check(refused, "a different dig at a consumed v2 leaf is REFUSED (the disclosure the fix prevents)");
  }

  {
    const std::string store = std::string("/tmp/specie-regen-") + std::to_string(::getpid()) + ".dat";
    std::remove(store.c_str());
    auto tr = fresh_tree();
    const OwnerRoot addr = tr->root();

    std::vector<uint8_t> persisted_state;
    std::vector<uint8_t> original_sig;
    {
      BindOnceSigner a([&](const Path&) { return tree_seed; }, store);
      a.set_freshness([] { return true; });
      a.set_tree_provider([&](uint32_t, uint32_t) -> XmssTree& { return *tr; },
                          [&](uint32_t, uint32_t, const std::vector<uint8_t>& st) { persisted_state = st; });
      a.bind_and_sign(Path{0, 0, 0}, dig_of(0x50), rb_v1());
      original_sig = a.bind_and_sign(Path{0, 0, 1}, dig_of(0x51), rb_v1());
    }
    auto tr2 = XmssTree::from_state(persisted_state);
    check(tr2.has_value(), "reload the tree state");
    auto tr2p = std::make_unique<XmssTree>(std::move(*tr2));
    BindOnceSigner b([&](const Path&) { return tree_seed; }, store);
    b.set_freshness([] { return true; });
    b.set_tree_provider([&](uint32_t, uint32_t) -> XmssTree& { return *tr2p; },
                        [](uint32_t, uint32_t, const std::vector<uint8_t>&) {});
    const auto resigned = b.resign(Path{0, 0, 1});
    check(resigned == original_sig &&
              specie_sig_verify(addr.data(), dig_of(0x51).data(), resigned.data(), resigned.size()) == 1,
          "resign at leaf 1 across restart reproduces the valid signature");
    const auto resigned0 = b.resign(Path{0, 0, 0});
    check(specie_sig_verify(addr.data(), dig_of(0x50).data(), resigned0.data(), resigned0.size()) == 1,
          "resign at leaf 0 across restart still verifies");
    std::remove(store.c_str());
  }

  std::printf(failures ? "\nBINDING TREE: %d FAIL\n" : "\nBINDING TREE OK (0 failures)\n", failures);
  return failures ? 1 : 0;
}
