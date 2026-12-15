// Pins the genesis roots of the nullifier set and the bridge root (spec def:nullifierset).
// The nullifier set is an indexed Merkle tree whose index 0 is seeded with the sentinel leaf
// (0,0,0), so its genesis root differs from the empty-tree root R_genesis (z_30). This program
// recomputes the sentinel leaf, the seeded nullifier root, the registry root, and the three-input
// bridgeRoot_genesis, and compares each with a pinned constant that mirrors the Rust tests.
// Leaf encoding: leaf = h2(v, h2(next_value, [next_index, 0^11])).
//
//   c++ -std=c++17 -O2 check_nullifier_genesis.cpp -o /tmp/check_v3_nullifier_genesis
#include <cstdio>
#include <cstdlib>
#include <string>
#include "state_tree.hpp"
#include "registry_tree.hpp"
using specie_core::W12;
using specie_core::W12ZERO;
using specie_core::h2;
using specie_core::RegistryTree;

static std::string hexw(const W12& w) {
  char buf[9];
  std::string s;
  for (uint32_t limb : w) {
    std::snprintf(buf, sizeof buf, "%08x", limb);
    s += buf;
  }
  return s;
}
static void req(bool ok, const char* what) {
  if (!ok) {
    std::fprintf(stderr, "FAIL: %s\n", what);
    std::exit(1);
  }
}

int main() {
  const W12 zero = W12ZERO;

  W12 ptr = h2(zero, zero);
  W12 sentinel = h2(zero, ptr);
  req(hexw(sentinel) ==
          "391386b0473e8bcd0873e002052bc5d008aa3cfb082453997ba48a4c611e50ac6cfc401d083d759106ba31df0d317a58",
      "nullifier sentinel leaf");

  W12 zk = zero;
  W12 n = sentinel;
  W12 rgen = zero;
  for (int k = 0; k < 30; k++) {
    n = h2(n, zk);
    zk = h2(zk, zk);
    rgen = zk;
    if (k + 1 == 15)
      req(hexw(n) == "750a724200f9c73a620018b1518e7c426baae77f3b6dae52720683431cf4f8a205e243bb5d77270132f93ce6530b3d9a",
          "fold intermediate n_15");
  }
  req(hexw(rgen) == "0b0d385d50091c12003c74d130a81da81614843263228c4e42d42ae64908ac2f5fc32e7b371ab14f0c2abd9e34b2270d",
      "R_genesis (z_30)");
  req(hexw(n) != hexw(rgen), "seeded nullifier root must NOT equal R_genesis");
  req(hexw(n) == "606ef4ca1578f7112398c67e41da155963485e3e54da4d4051c7194c266f0262674692135298f3d73d7252870931ef1d",
      "nullifierRoot_genesis");

  W12 registry_genesis = RegistryTree().root();
  req(hexw(registry_genesis) ==
          "7a975ed46dcd43d43676e0f57791b95a5801d12976e10b3a11398bfb35236c2d46e083be1fac7c610a7ffe583a7ba0ef",
      "registryRoot_genesis");
  req(hexw(registry_genesis) != hexw(rgen), "seeded registry root must NOT equal R_genesis");
  W12 bridge = specie_core::bridge_root(registry_genesis, n, W12ZERO);
  req(hexw(bridge) ==
          "57a581620dea46ef77b57718447c51bb6e0b1772377842b60ec3ef292cb66ef008ff5c7f574a11a86b2d04e076b51f0b",
      "bridgeRoot_genesis");

  std::printf(
      "check_nullifier_genesis: OK (sentinel leaf, nullifierRoot_genesis != R_genesis, registryRoot_genesis, 3-input bridgeRoot_genesis)\n");
  return 0;
}
