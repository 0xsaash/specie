// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Boost.Test suite for the reference C++ state tree (state_tree.hpp).
//
// The core property: the incremental compact tree root() must equal the naive O(n) rebuild
// root_full() after every insert and remove. The two are independent algorithms, so agreement over
// random op sequences at shallow and full depth, large-n build and drain, crafted shared-prefix
// keys, and insertion-order permutations is the main correctness check for the tree. It
// complements the C++/Rust differential gate and the conformance corpus.
#define BOOST_TEST_MODULE specie_state_tree
#include <boost/test/included/unit_test.hpp>

#include "koalabear.hpp"
#include "state_tree.hpp"

#include <random>
#include <vector>

using namespace specie_core;

namespace {
W12 rnd(std::mt19937_64& g) {
  W12 c;
  for (int i = 0; i < 12; ++i)
    c[i] = (uint32_t)(g() % KB::P);
  return c;
}
}

BOOST_AUTO_TEST_CASE(incremental_root_matches_full_rebuild) {
  std::mt19937_64 g(7);
  for (auto [depth, ops] : {std::pair{8, 8000}, std::pair{64, 6000}, std::pair{248, 1500}}) {
    StateTree st(depth);
    std::vector<W12> live;
    for (int i = 0; i < ops; ++i) {
      bool ins = (live.empty() || (g() & 3) != 0) && live.size() <= 30;
      if (ins) {
        W12 c = rnd(g);
        st.insert(c);
        live.push_back(c);
      } else {
        size_t idx = g() % live.size();
        st.remove(live[idx]);
        live[idx] = live.back();
        live.pop_back();
      }
      BOOST_REQUIRE_MESSAGE(st.root() == st.root_full(), "depth " << depth << " op " << i);
    }
  }
}

BOOST_AUTO_TEST_CASE(empty_root_is_zero_subtree) {
  for (int depth : {8, 64, 248}) {
    StateTree st(depth);
    BOOST_CHECK(st.root() == st.root_full());
  }
}

BOOST_AUTO_TEST_CASE(large_n_build_and_drain) {
  std::mt19937_64 g(11);
  StateTree st(248);
  std::vector<W12> live;
  for (int i = 0; i < 10000; ++i) {
    W12 c = rnd(g);
    st.insert(c);
    live.push_back(c);
  }
  BOOST_REQUIRE(st.root() == st.root_full());
  for (auto& c : live)
    BOOST_REQUIRE(st.contains(c));
  for (int i = 0; i < 4000; ++i) {
    size_t idx = g() % live.size();
    st.remove(live[idx]);
    live[idx] = live.back();
    live.pop_back();
  }
  BOOST_CHECK(st.root() == st.root_full());
}

BOOST_AUTO_TEST_CASE(crafted_shared_prefix_keys) {
  StateTree st(248);
  std::vector<W12> keys;
  for (uint32_t i = 0; i < 64; ++i) {
    keys.push_back(W12{i, 7, 7, 7, 7, 7, 7, 7});
    st.insert(keys.back());
    BOOST_REQUIRE(st.root() == st.root_full());
  }
  for (auto& k : keys)
    BOOST_REQUIRE(st.contains(k));
  for (size_t i = 1; i < keys.size(); i += 2) {
    st.remove(keys[i]);
    BOOST_REQUIRE(st.root() == st.root_full());
  }
  st.insert(W12{0, 0, 0, 0, 0, 0, 0, 0x12345});
  BOOST_CHECK(st.root() == st.root_full());
}

BOOST_AUTO_TEST_CASE(root_is_order_independent) {
  std::mt19937_64 g(99);
  std::vector<W12> set;
  for (int i = 0; i < 500; ++i)
    set.push_back(rnd(g));
  StateTree a(248);
  for (auto& c : set)
    a.insert(c);
  StateTree b(248);
  for (auto it = set.rbegin(); it != set.rend(); ++it)
    b.insert(*it);
  BOOST_CHECK(a.root() == b.root());
}
