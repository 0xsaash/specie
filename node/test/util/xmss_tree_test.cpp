// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the wallet-facing XMSS leaf discipline (spec wr:cursor) over the real signer.
// It deliberately avoids the mock ABI, since a mock cursor would prove nothing about the property
// that matters. The assertions mostly cover refusals and ordering: the post-sign state must reach
// durable storage before the signature is released, because a crash between those two steps is
// where a leaf would be signed twice.
// Only one tree is built (about 5 s); every other case reloads from saved state, which is also
// the path recovery must use.

#include <cstdio>
#include <string>
#include <vector>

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
Msg msg_of(uint8_t tag) {
  Msg m{};
  m[0] = tag;
  return m;
}
}

int main() {
  Seed seed{};
  for (size_t i = 0; i < seed.size(); ++i)
    seed[i] = uint8_t(i * 5 + 2);

  XmssTree tree(seed);
  const OwnerRoot root = tree.root();
  check(tree.cursor() == 0, "fresh tree starts at leaf 0");
  bool root_nonzero = false;
  for (auto b : root)
    if (b) {
      root_nonzero = true;
      break;
    }
  check(root_nonzero, "root() returns the tree's address");

  std::vector<uint8_t> persisted;
  int persist_calls = 0;
  bool sig_in_hand_when_persisted = false;
  bool have_sig = false;
  auto persist = [&](const std::vector<uint8_t>& st) {
    persist_calls++;
    persisted = st;
    if (have_sig)
      sig_in_hand_when_persisted = true;
  };

  const std::vector<uint8_t> s0 = tree.sign_at(0, msg_of(0x11), persist);
  have_sig = true;
  check(s0.size() == specie_xmss_sig_bytes(), "sign_at(0) returns a full 7192-byte wire");
  check(persist_calls == 1, "persist called exactly once");
  check(!sig_in_hand_when_persisted, "state persisted BEFORE the signature was released (wr:cursor)");
  check(specie_sig_verify(root.data(), msg_of(0x11).data(), s0.data(), s0.size()) == 1,
        "signature verifies against the tree root");

  {
    auto reloaded = XmssTree::from_state(persisted);
    check(reloaded.has_value(), "post-sign state reloads");
    check(reloaded && reloaded->cursor() == 1, "reload resumes at leaf 1 — the consumed leaf is gone");
    check(reloaded && reloaded->root() == root, "reloaded tree is the SAME address");
  }

  have_sig = false;
  {
    bool refused = false;
    try {
      tree.sign_at(0, msg_of(0x22), persist);
    } catch (const LeafBehindCursor&) {
      refused = true;
    }
    check(refused, "re-signing leaf 0 with a DIFFERENT message is REFUSED (no override)");
    check(persist_calls == 1, "a refused sign persists nothing");
  }

  const std::vector<uint8_t> s5 = tree.sign_at(5, msg_of(0x33), persist);
  check(s5.size() == specie_xmss_sig_bytes() && tree.cursor() == 6, "sign_at(5) fences forward, cursor -> 6");
  check(specie_sig_verify(root.data(), msg_of(0x33).data(), s5.data(), s5.size()) == 1,
        "post-fence signature verifies");
  {
    bool refused = false;
    try {
      tree.sign_at(3, msg_of(0x44), persist);
    } catch (const LeafBehindCursor&) {
      refused = true;
    }
    check(refused, "a leaf behind the cursor is refused even if it was skipped, never signed");
  }

  {
    const uint64_t before = tree.cursor();
    bool threw = false;
    try {
      tree.sign_at(before, msg_of(0x55), [](const std::vector<uint8_t>&) {
        throw std::runtime_error("simulated fsync failure");
      });
    } catch (const std::exception&) {
      threw = true;
    }
    check(threw, "a failing persist propagates — the signature is NOT returned");
    auto reloaded = XmssTree::from_state(persisted);
    check(reloaded && reloaded->cursor() > 0, "last good state still resumes forward, never at 0");
  }

  {
    std::vector<uint8_t> bad = persisted;
    bad[10] ^= 0xff;
    check(!XmssTree::from_state(bad).has_value(), "corrupt state refused (no signer at an unchosen cursor)");
    check(!XmssTree::from_state({}).has_value(), "empty state refused");
    check(!XmssTree::from_state({1, 2, 3}).has_value(), "truncated state refused");
  }

  {
    auto t = XmssTree::from_state(persisted);
    check(t.has_value(), "fence: reload for the fence case");
    const uint64_t at = t->cursor();
    t->skip_to(at + 50);
    check(t->cursor() == at + 50, "fence advances the cursor forward");
    bool refused = false;
    try {
      t->skip_to(at);
    } catch (const LeafBehindCursor&) {
      refused = true;
    }
    check(refused, "a BACKWARD fence is refused (a stale backup cannot rewind the cursor)");
    check(t->cursor() == at + 50, "cursor unchanged by the refused backward fence");
    t->skip_to(t->cursor());
    check(t->cursor() == at + 50, "fencing to the current cursor is a no-op, not an error");
  }

  std::printf(failures ? "\nXMSS TREE: %d FAIL\n" : "\nXMSS TREE OK (0 failures)\n", failures);
  return failures ? 1 : 0;
}
