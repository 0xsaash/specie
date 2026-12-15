// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Boost.Test harness for the state-persistence engine (state_engine.hpp).
// Implements the storage-agnostic gates against the authoritative StateTree (state_tree.hpp) as
// oracle. No leveldb: it validates the gate logic and node encoding independent of a durable backend.
//   B6  node serialization is length-discriminated (leaf 99B / internal 199B) and round-trips
//   A1  byte-identical root: the NodeId-keyed store-backed tree equals StateTree on every op,
//       through both backends (std::map = MapStore, std::unordered_map = MemStore)
//   A2  per-op structural delta: emitted puts/deletes reconcile the committed keyset exactly
//   B1  reachable == stored: after commit, nodes reachable from the root equal the stored set
//   A3  inverse-op / checkpoint roundtrip: build, commit, unwind, commit returns to the prior root
#define BOOST_TEST_MODULE specie_state_engine
#include <boost/test/included/unit_test.hpp>

#include "state_engine.hpp"
#include "state_tree.hpp"

#include <algorithm>
#include <csignal>
#include <map>
#include <random>
#include <set>
#include <sys/wait.h>
#include <unistd.h>
#include <unordered_map>
#include <vector>

using namespace specie_core;

namespace {
W12 rnd(std::mt19937_64& g) {
  W12 c;
  for (int i = 0; i < 12; ++i)
    c[i] = (uint32_t)(g() % KB::P);
  return c;
}
std::vector<NodeId> sorted(std::vector<NodeId> v) {
  std::sort(v.begin(), v.end());
  return v;
}
}

BOOST_AUTO_TEST_CASE(b6_serialization_lengths_and_roundtrip) {
  std::mt19937_64 g(42);
  W12 key = rnd(g), hash = rnd(g);
  NodeRec leaf{true, 0, prefix_of(key, 0), hash, std::nullopt, std::nullopt};
  auto sl = serialize(leaf);
  BOOST_CHECK_EQUAL(sl.size(), LEAF_BYTES);
  BOOST_CHECK(deserialize(sl) == leaf);

  NodeId lo = node_id(0, rnd(g)), hi = node_id(0, rnd(g));
  NodeRec internal{false, 17, prefix_of(key, 17), hash, lo, hi};
  auto si = serialize(internal);
  BOOST_CHECK_EQUAL(si.size(), INTERNAL_BYTES);
  BOOST_CHECK(deserialize(si) == internal);

  BOOST_CHECK_EQUAL(INTERNAL_BYTES - LEAF_BYTES, (size_t)100);
}

static bool deserialize_rejects(const std::vector<uint8_t>& b) {
  try {
    (void)deserialize(b);
    return false;
  } catch (const LdbCorruptError&) {
    return true;
  }
}

BOOST_AUTO_TEST_CASE(b6_neg_deserialize_rejects_truncated_records) {
  BOOST_CHECK(deserialize_rejects({}));
  BOOST_CHECK(deserialize_rejects(std::vector<uint8_t>(1, 0)));
  BOOST_CHECK(deserialize_rejects(std::vector<uint8_t>(50, 0)));
  BOOST_CHECK(deserialize_rejects(std::vector<uint8_t>(LEAF_BYTES - 1, 1)));
  BOOST_CHECK(deserialize_rejects(std::vector<uint8_t>(INTERNAL_BYTES, 1)));
}

static void set_u16(std::vector<uint8_t>& b, size_t at, uint16_t v) {
  b[at] = (uint8_t)(v & 0xff);
  b[at + 1] = (uint8_t)(v >> 8);
}

BOOST_AUTO_TEST_CASE(b6_neg_deserialize_rejects_bad_heights) {
  std::mt19937_64 g(7);
  W12 key = rnd(g), hash = rnd(g);
  const std::vector<uint8_t> leaf = serialize(NodeRec{true, 0, prefix_of(key, 0), hash, std::nullopt, std::nullopt});
  const std::vector<uint8_t> internal =
      serialize(NodeRec{false, 17, prefix_of(key, 17), hash, node_id(0, rnd(g)), node_id(16, rnd(g))});
  BOOST_REQUIRE(!deserialize_rejects(leaf));
  BOOST_REQUIRE(!deserialize_rejects(internal));
  const size_t lo_h = LEAF_BYTES, hi_h = LEAF_BYTES + NODE_ID_BYTES;

  auto b = internal;
  set_u16(b, 1, (uint16_t)(MAX_DEPTH + 1));
  BOOST_CHECK_MESSAGE(deserialize_rejects(b), "internal record with height MAX_DEPTH+1 accepted");
  b = internal;
  set_u16(b, 1, (uint16_t)MAX_DEPTH);
  BOOST_CHECK_MESSAGE(!deserialize_rejects(b), "internal record with height MAX_DEPTH rejected");

  b = leaf;
  set_u16(b, 1, 1);
  BOOST_CHECK_MESSAGE(deserialize_rejects(b), "leaf record with height 1 accepted");

  b = internal;
  set_u16(b, 1, 0);
  set_u16(b, lo_h, 0);
  set_u16(b, hi_h, 0);
  BOOST_CHECK_MESSAGE(deserialize_rejects(b), "internal record at height 0 accepted");

  b = internal;
  set_u16(b, lo_h, 17);
  BOOST_CHECK_MESSAGE(deserialize_rejects(b), "lo child height equal to parent accepted");
  b = internal;
  set_u16(b, hi_h, 18);
  BOOST_CHECK_MESSAGE(deserialize_rejects(b), "hi child height above parent accepted");
}

BOOST_AUTO_TEST_CASE(io_contract_in_memory_never_throws_and_self_id_still_aborts) {
  PersistTree<MapBackend> t(8);
  W12 a = W12ZERO;
  a[0] = 5;
  W12 b = W12ZERO;
  b[0] = 9;
  BOOST_CHECK_NO_THROW(t.insert(a));
  BOOST_CHECK_NO_THROW(t.insert(b));
  BOOST_CHECK_NO_THROW(t.commit());
  BOOST_CHECK_NO_THROW(t.remove(a));
  BOOST_CHECK_NO_THROW((void)t.root());
  BOOST_CHECK_NO_THROW((void)t.contains(b));
  BOOST_CHECK(t.reopen());
  static_assert(!MapBackend::DURABLE, "in-memory backends are not durable");
  pid_t pid = fork();
  BOOST_REQUIRE(pid >= 0);
  if (pid == 0) {
    std::signal(SIGABRT, SIG_DFL);
    std::signal(SIGSEGV, SIG_DFL);
    std::signal(SIGBUS, SIG_DFL);
    auto keys = t.store.committed_keys();
    if (keys.size() < 2)
      _exit(3);
    NodeRec rec = *t.store.backend.bget(keys[0]);
    t.store.backend.nodes[keys[1]] = rec;
    (void)t.g(keys[1]);
    _exit(0);
  }
  int status = 0;
  BOOST_REQUIRE(waitpid(pid, &status, 0) == pid);
  BOOST_CHECK_EQUAL(WIFSIGNALED(status) ? WTERMSIG(status) : 0, SIGABRT);
  pid = fork();
  BOOST_REQUIRE(pid >= 0);
  if (pid == 0) {
    std::signal(SIGABRT, SIG_DFL);
    std::signal(SIGSEGV, SIG_DFL);
    std::signal(SIGBUS, SIG_DFL);
    auto keys = t.store.committed_keys();
    t.store.backend.nodes[keys[0]].height = 65535;
    (void)t.g(keys[0]);
    _exit(0);
  }
  status = 0;
  BOOST_REQUIRE(waitpid(pid, &status, 0) == pid);
  BOOST_CHECK_EQUAL(WIFSIGNALED(status) ? WTERMSIG(status) : 0, SIGABRT);
}

template <class Backend> void run_differential(int depth, int ops, uint64_t seed, size_t cache_cap = SIZE_MAX) {
  std::mt19937_64 g(seed);
  StateTree oracle(depth);
  PersistTree<Backend> sut(depth);
  sut.set_cache_cap(cache_cap);
  std::vector<W12> live;

  for (int i = 0; i < ops; ++i) {
    bool ins = (live.empty() || (g() & 3) != 0) && live.size() <= 40;
    if (ins) {
      W12 c = rnd(g);
      oracle.insert(c);
      sut.insert(c);
      live.push_back(c);
    } else {
      size_t idx = g() % live.size();
      oracle.remove(live[idx]);
      sut.remove(live[idx]);
      live[idx] = live.back();
      live.pop_back();
    }
    BOOST_REQUIRE_MESSAGE(sut.root() == oracle.root(), "root mismatch at op " << i << " depth " << depth);

    if ((g() & 7) == 0) {
      std::set<NodeId> before;
      for (auto& id : sut.store.committed_keys())
        before.insert(id);
      std::set<NodeId> staged_puts, staged_tombs;
      for (auto& [id, v] : sut.store.stage)
        (v ? staged_puts : staged_tombs).insert(id);

      sut.commit();

      std::set<NodeId> after;
      for (auto& id : sut.store.committed_keys())
        after.insert(id);
      std::set<NodeId> expect = before;
      for (auto& id : staged_puts)
        expect.insert(id);
      for (auto& id : staged_tombs)
        expect.erase(id);
      BOOST_REQUIRE_MESSAGE(after == expect, "delta does not reconcile keyset at op " << i);

      BOOST_REQUIRE_EQUAL(sut.store.staging_len(), (size_t)0);
      std::vector<NodeId> reach = sorted(sut.reachable());
      std::vector<NodeId> stored = sorted(sut.store.committed_keys());
      BOOST_REQUIRE_MESSAGE(reach == stored, "reachable!=stored at op " << i);

      BOOST_REQUIRE(sut.root() == oracle.root());
    }
  }
}

BOOST_AUTO_TEST_CASE(a1_a2_b1_mapstore_ordered) {
  for (auto [depth, ops] : {std::pair{8, 8000}, std::pair{64, 5000}, std::pair{248, 1500}})
    run_differential<MapBackend>(depth, ops, 7);
}
BOOST_AUTO_TEST_CASE(a1_b1_memstore_unordered) {
  for (auto [depth, ops] : {std::pair{8, 8000}, std::pair{64, 5000}, std::pair{248, 1500}})
    run_differential<MemBackend>(depth, ops, 7);
}

BOOST_AUTO_TEST_CASE(a1_coherence_small_lru) {
  run_differential<MapBackend>(64, 6000, 7, 64);
  run_differential<MapBackend>(248, 1500, 11, 128);
  run_differential<MemBackend>(248, 1500, 13, 96);
}

BOOST_AUTO_TEST_CASE(a1_coherence_named_case) {
  StateTree oracle(248);
  PersistTree<MapBackend> sut(248);
  sut.set_cache_cap(16);
  std::mt19937_64 g(5);
  std::vector<W12> live;
  for (int i = 0; i < 40; ++i) {
    W12 c = rnd(g);
    sut.insert(c);
    oracle.insert(c);
    live.push_back(c);
  }
  sut.commit();
  BOOST_REQUIRE(sut.root() == oracle.root());
  W12 c = rnd(g);
  sut.insert(c);
  oracle.insert(c);
  sut.commit();
  BOOST_CHECK(sut.root() == oracle.root());
  for (int k = 0; k < 300; ++k) {
    if ((g() & 1) && !live.empty()) {
      size_t idx = g() % live.size();
      sut.remove(live[idx]);
      oracle.remove(live[idx]);
      live[idx] = live.back();
      live.pop_back();
    } else {
      W12 w = rnd(g);
      sut.insert(w);
      oracle.insert(w);
      live.push_back(w);
    }
    sut.commit();
    BOOST_REQUIRE(sut.root() == oracle.root());
  }
}

BOOST_AUTO_TEST_CASE(a1_crafted_shared_prefix) {
  StateTree oracle(248);
  PersistTree<MapBackend> sut(248);
  std::vector<W12> keys;
  for (uint32_t i = 0; i < 64; ++i) {
    W12 w{};
    for (int j = 0; j < 8; ++j)
      w[j] = (j == 0) ? i : 7u;
    keys.push_back(w);
    oracle.insert(w);
    sut.insert(w);
    BOOST_REQUIRE(sut.root() == oracle.root());
  }
  for (size_t i = 1; i < keys.size(); i += 2) {
    oracle.remove(keys[i]);
    sut.remove(keys[i]);
    BOOST_REQUIRE(sut.root() == oracle.root());
  }
  sut.commit();
  BOOST_CHECK(sut.root() == oracle.root());
  BOOST_CHECK(sorted(sut.reachable()) == sorted(sut.store.committed_keys()));
}

BOOST_AUTO_TEST_CASE(a1_deep_branch_above_256) {
  StateTree oracle(372);
  PersistTree<MapBackend> sut(372);
  std::vector<W12> keys;
  for (uint32_t i = 0; i < 64; ++i) {
    W12 w{};
    for (int j = 0; j < 9; ++j)
      w[j] = 9u;
    w[9] = i;
    w[10] = i * 7u + 1u;
    w[11] = i + 500000u;
    keys.push_back(w);
    oracle.insert(w);
    sut.insert(w);
    BOOST_REQUIRE(sut.root() == oracle.root());
  }
  for (size_t i = 1; i < keys.size(); i += 2) {
    oracle.remove(keys[i]);
    sut.remove(keys[i]);
    BOOST_REQUIRE(sut.root() == oracle.root());
  }
  sut.commit();
  BOOST_CHECK(sut.root() == oracle.root());
  BOOST_CHECK(sorted(sut.reachable()) == sorted(sut.store.committed_keys()));
}

BOOST_AUTO_TEST_CASE(a1_persist_same_key_update_only) {
  const int depth = 64;
  StateTree oracle(depth);
  PersistTree<MapBackend> sut(depth);

  auto craft = [&](uint32_t high) {
    W12 w{};
    w[0] = 0x0BADF00D & (KB::P - 1);
    w[1] = 0x1234567 % KB::P;
    w[7] = high % KB::P;
    return w;
  };
  W12 first = craft(1);
  oracle.insert(first);
  sut.insert(first);
  sut.commit();
  BOOST_REQUIRE(sut.get_persisted_root() == oracle.root());

  for (uint32_t v = 2; v <= 12; ++v) {
    W12 w = craft(v);
    OpDelta d = sut.insert(w);
    oracle.insert(w);
    BOOST_REQUIRE_MESSAGE(!d.set_root, "Case-B update must NOT emit set_root (v=" << v << ")");
    BOOST_REQUIRE(sut.root() == oracle.root());
  }
  sut.commit();

  BOOST_REQUIRE(sut.reopen());
  BOOST_CHECK(sut.get_persisted_root() == oracle.root());
  BOOST_CHECK(sut.root() == oracle.root());
}

BOOST_AUTO_TEST_CASE(b2_deep_integrity_audit) {
  std::mt19937_64 g(31);
  PersistTree<MapBackend> sut(248);
  std::vector<W12> live;
  for (int i = 0; i < 400; ++i) {
    W12 c = rnd(g);
    sut.insert(c);
    live.push_back(c);
  }
  sut.commit();
  BOOST_REQUIRE(sut.deep_audit());

  bool corrupted = false;
  for (auto& [id, n] : sut.store.backend.nodes) {
    if (!n.leaf) {
      n.hash[0] ^= 1u;
      corrupted = true;
      break;
    }
  }
  BOOST_REQUIRE(corrupted);
  sut.set_cache_cap(0);
  sut.set_cache_cap((size_t)1 << 20);
  BOOST_CHECK(!sut.deep_audit());
}

BOOST_AUTO_TEST_CASE(b5_staging_metric_under_burst) {
  PersistTree<MapBackend> sut(248);
  std::mt19937_64 g(17);
  for (int i = 0; i < 5000; ++i)
    sut.insert(rnd(g));
  sut.commit();
  BOOST_REQUIRE_EQUAL(sut.store.staging_len(), (size_t)0);

  const size_t B = 1024;
  for (size_t i = 0; i < B; ++i)
    sut.insert(rnd(g));
  size_t staged = sut.store.staging_len();
  BOOST_CHECK(staged >= B);
  BOOST_CHECK(staged <= B * (size_t)(248 + 2));
  BOOST_CHECK(sut.store.max_staging >= staged);
  sut.commit();
  BOOST_CHECK_EQUAL(sut.store.staging_len(), (size_t)0);
}

BOOST_AUTO_TEST_CASE(a3_inverse_roundtrip_across_commits) {
  std::mt19937_64 g(99);
  PersistTree<MapBackend> sut(248);

  std::vector<W12> base;
  for (int i = 0; i < 200; ++i) {
    W12 c = rnd(g);
    sut.insert(c);
    base.push_back(c);
  }
  sut.commit();
  W12 r1 = sut.root();
  auto committed_root_1 = sut.store.committed_root;

  std::vector<W12> extra;
  for (int i = 0; i < 150; ++i) {
    W12 c = rnd(g);
    sut.insert(c);
    extra.push_back(c);
  }
  sut.commit();
  BOOST_CHECK(sut.root() != r1);

  for (auto& c : extra)
    sut.remove(c);
  sut.commit();
  BOOST_CHECK(sut.root() == r1);
  BOOST_CHECK(sut.store.committed_root == committed_root_1);

  BOOST_CHECK(sorted(sut.reachable()) == sorted(sut.store.committed_keys()));

  for (auto& c : base)
    sut.remove(c);
  sut.commit();
  BOOST_CHECK(sut.root() == StateTree(248).root());
  BOOST_CHECK_EQUAL(sut.store.committed_count(), (size_t)0);
}
