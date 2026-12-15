// Differential check of the coinbase ring in C++ against the Rust ring root KATs.
// Checks the empty-ring root (Q_genesis) and the root after pushing a fixed leaf, byte for byte.
// Also checks coinbase maturity over apply_block: a coinbase pushed at height h becomes spendable
// at h+129 on the full-depth ring, and at h+8 on the depth-3 regtest ring.
#include <cstdio>
#include <cstdint>
#include <string>
#include "ring.hpp"
#include "ledger.hpp"
using namespace specie_core;

static std::string hex(const W12& w) {
  std::string s;
  char b[9];
  for (int i = 0; i < 12; i++) {
    snprintf(b, 9, "%08x", w[i]);
    s += b;
  }
  return s;
}
static W12 w(uint32_t t) {
  W12 x;
  for (int i = 0; i < 12; i++)
    x[i] = (uint32_t)(((uint64_t)t * 2654435761u + i) % KB::P);
  return x;
}
static Output cb(uint64_t height) {
  Output o{emission(height), w(999), {}};
  coinbase_salt_12(height, 0, o.salt.data());
  return o;
}

int main() {
  int pass = 0, fail = 0;
  auto chk = [&](const char* n, bool ok) {
    if (ok) {
      pass++;
      printf("  OK   %s\n", n);
    } else {
      fail++;
      printf("  FAIL %s\n", n);
    }
  };

  chk("Q_genesis == Rust KAT",
      hex(q_genesis()) ==
          "7d4c31d106a60a1731fa077e5db28ce02f25ab6d628bcf68354847186281a3160b83cc2f2df9fd613a4b80a54be0d65c");
  {
    CoinbaseRing ring;
    W12 leaf;
    for (uint32_t i = 0; i < 12; i++)
      leaf[i] = i + 1;
    ring.push(5, {leaf});
    chk("push(slot5, fixed leaf) root == Rust KAT",
        hex(ring.root()) ==
            "792c94dc5206a91f6a3f6bfb12cafffb2d30e0ec5c4020516fca6b3c0eda66e0101619734b6568cd6b209deb3e76f118");
    ring.pop(5);
    chk("after pop -> Q_genesis", ring.root() == q_genesis());
  }

  {
    StateTree st(32);
    CoinbaseRing ring;
    W12 cm1 = cb(1).commit();
    bool before_ok = true;
    for (uint64_t h = 1; h <= 128; h++) {
      apply_block(st, ring, h, {cb(h)}, {});
      if (st.contains(cm1))
        before_ok = false;
    }
    chk("coinbase(h=1) NOT in S before maturity (blocks 1..128)", before_ok);
    apply_block(st, ring, 129, {cb(129)}, {});
    chk("coinbase(h=1) matures into S at block 129", st.contains(cm1));
  }

  {
    StateTree st(32);
    CoinbaseRing ring(3);
    W12 cm1 = cb(1).commit();
    chk("depth-3 ring has 8 slots, maturity 8", ring.slots() == 8 && ring.slot_of(9) == 1);
    bool before_ok = true;
    for (uint64_t h = 1; h <= 8; h++) {
      apply_block(st, ring, h, {cb(h)}, {});
      if (st.contains(cm1))
        before_ok = false;
    }
    chk("depth-3: coinbase(h=1) NOT in S before maturity (blocks 1..8)", before_ok);
    apply_block(st, ring, 9, {cb(9)}, {});
    chk("depth-3: coinbase(h=1) matures into S at block 9", st.contains(cm1));
  }

  printf("==== C++ coinbase ring: %d passed, %d failed ====\n", pass, fail);
  return fail == 0 ? 0 : 1;
}
