// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Safety gate for the stateful XMSS signer (wallet spec wr:cursor).
// Under XMSS one address is reused across 2^H leaves, and a leaf must be consumed at most once:
// signing two messages under one leaf discloses its key, and since the auth path is public a
// forger can then spend every coin at the address. The test checks that the ABI cannot express
// reuse: the cursor starts at 0 and advances per signature; signatures verify against the owner
// root and carry their leaf index; save/load keeps the cursor; skip_to is forward-only and
// refuses backward, same-as-cursor and beyond-capacity targets; there is no sign-at-leaf entry
// point; and state saved before a signature is released never re-offers the used leaf.

#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>

#include "specie/wallet/specie_wallet.h"

namespace {
int failures = 0;
void check(bool ok, const char* what) {
  std::printf("  [%s] %s\n", ok ? "PASS" : "FAIL", what);
  if (!ok)
    failures++;
}
uint32_t wire_leaf_index(const std::vector<uint8_t>& sig) {
  const size_t off = 6404 + 16 * 48;
  if (sig.size() < off + 4)
    return 0xffffffffu;
  return (uint32_t)sig[off] | ((uint32_t)sig[off + 1] << 8) | ((uint32_t)sig[off + 2] << 16) |
         ((uint32_t)sig[off + 3] << 24);
}
std::vector<uint8_t> sign_with(void* h, const uint8_t msg[48], int32_t& rc) {
  size_t n = 0;
  specie_xmss_sign(nullptr, msg, nullptr, &n);
  std::vector<uint8_t> sig(n);
  size_t n2 = n;
  rc = specie_xmss_sign(h, msg, sig.data(), &n2);
  sig.resize(rc == 1 ? n2 : 0);
  return sig;
}
}

int main() {
  std::printf("XMSS cursor / leaf-reuse safety gate (H=%u, sig=%u B)\n", specie_xmss_height(), specie_xmss_sig_bytes());
  check(specie_xmss_sig_bytes() == 7192, "sig_bytes() == 7192");
  check(specie_xmss_height() == 16, "height() == 16");

  uint8_t seed[48];
  for (int i = 0; i < 48; ++i)
    seed[i] = uint8_t(i * 3 + 5);
  uint8_t owner[48]{};
  void* h = nullptr;
  check(specie_xmss_keygen(seed, owner, &h) == 1 && h != nullptr, "keygen -> owner root + handle");
  check(specie_xmss_cursor(h) == 0, "fresh handle starts at leaf 0");

  uint8_t m0[48]{};
  m0[0] = 0x11;
  uint8_t m1[48]{};
  m1[0] = 0x22;
  int32_t rc = 0;
  const std::vector<uint8_t> s0 = sign_with(h, m0, rc);
  check(rc == 1 && s0.size() == 7192, "sign #1 -> 7192-byte wire");
  check(wire_leaf_index(s0) == 0, "sign #1 carries leaf_index 0");
  check(specie_xmss_cursor(h) == 1, "cursor advanced to 1");
  check(specie_sig_verify(owner, m0, s0.data(), s0.size()) == 1, "sign #1 verifies against the ROOT");

  const std::vector<uint8_t> s1 = sign_with(h, m1, rc);
  check(rc == 1 && wire_leaf_index(s1) == 1, "sign #2 uses leaf 1 (leaf NEVER re-offered)");
  check(specie_xmss_cursor(h) == 2, "cursor advanced to 2");
  check(specie_sig_verify(owner, m1, s1.data(), s1.size()) == 1, "sign #2 verifies against the ROOT");
  check(s0 != s1, "distinct leaves produce distinct signatures");

  size_t sn = 0;
  check(specie_xmss_state_save(h, nullptr, &sn) == 1 && sn > 0, "state_save sizes");
  std::vector<uint8_t> st(sn);
  size_t sn2 = sn;
  check(specie_xmss_state_save(h, st.data(), &sn2) == 1, "state_save writes");
  void* h2 = nullptr;
  check(specie_xmss_state_load(st.data(), sn2, &h2) == 1 && h2 != nullptr, "state_load restores a handle");
  check(specie_xmss_cursor(h2) == 2, "RELOADED signer resumes at leaf 2, NOT 0");

  uint8_t m2[48]{};
  m2[0] = 0x33;
  const std::vector<uint8_t> s2 = sign_with(h2, m2, rc);
  check(rc == 1 && wire_leaf_index(s2) == 2, "reloaded signer signs leaf 2 (no reuse across restart)");

  check(specie_xmss_skip_to(h2, 1) == 0, "skip_to BACKWARD refused with INVALID (0), not an error code");
  check(specie_xmss_cursor(h2) == 3, "cursor unchanged by the refused backward skip");
  check(specie_xmss_skip_to(h2, 3) == 0, "skip_to SAME-AS-CURSOR refused with INVALID (0) — not an OK no-op");
  check(specie_xmss_cursor(h2) == 3, "cursor unchanged by the refused same-as-cursor skip");
  check(specie_xmss_skip_to(h2, 100) == 1 && specie_xmss_cursor(h2) == 100, "skip_to forward accepted");
  check(specie_xmss_skip_to(h2, ((uint64_t)1 << 16)) == 0, "skip_to beyond capacity refused with INVALID (0)");
  check(specie_xmss_cursor(h2) == 100, "cursor unchanged by the refused beyond-capacity skip");
  check(specie_xmss_skip_to(nullptr, 101) < 0,
        "skip_to on a null handle is an ERROR (<0), distinct from a refused target");
  {
    size_t need = 0;
    check(specie_xmss_state_save(h2, nullptr, &need) == 1 && need > 1,
          "state_save sizing call (short-buffer contract)");
    uint8_t one[1];
    size_t got = 1;
    check(specie_xmss_state_save(h2, one, &got) == -1 && got == need,
          "state_save short buffer -> -1, *len = required size");
    size_t sgot = 1;
    check(specie_xmss_sign(h2, m2, one, &sgot) == -1 && sgot == 7192, "sign short buffer -> -1, *len = 7192");
  }
  const std::vector<uint8_t> s100 = sign_with(h2, m2, rc);
  check(rc == 1 && wire_leaf_index(s100) == 100, "signing after skip_to uses the fenced leaf");
  check(specie_sig_verify(owner, m2, s100.data(), s100.size()) == 1, "post-skip signature still verifies");

  size_t cn = 0;
  specie_xmss_state_save(h2, nullptr, &cn);
  std::vector<uint8_t> cst(cn);
  size_t cn2 = cn;
  specie_xmss_state_save(h2, cst.data(), &cn2);
  void* h3 = nullptr;
  check(specie_xmss_state_load(cst.data(), cn2, &h3) == 1, "reload from post-sign state");
  check(specie_xmss_cursor(h3) == 101, "post-sign state resumes PAST the consumed leaf (no double-sign)");

  void* hbad = nullptr;
  std::vector<uint8_t> bad = st;
  bad[0] ^= 0xff;
  check(specie_xmss_state_load(bad.data(), bad.size(), &hbad) < 0, "corrupt state refused");
  check(specie_xmss_state_load(st.data(), 3, &hbad) < 0, "truncated state refused");

  specie_xmss_free(h);
  specie_xmss_free(h2);
  specie_xmss_free(h3);
  std::printf(failures ? "\nXMSS CURSOR: %d FAIL\n" : "\nXMSS CURSOR OK (0 failures)\n", failures);
  return failures ? 1 : 0;
}
