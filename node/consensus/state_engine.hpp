// Copyright (c) 2026 The Specie developers
// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
//
// State-persistence engine: a node-store-backed reimplementation of the compact state tree
// (state_tree.hpp), keyed by NodeId (exact position: height and prefix).
// MapBackend and MemBackend are in-memory; LdbBackend is a durable leveldb backend (built with
// SPECIE_HAVE_LEVELDB). All plug into one Backend seam.
// The authoritative tree is differentially checked against StateTree::root() at the API boundary.
// state_engine_test.cpp exercises the storage-agnostic correctness gates against that oracle.
// The engine is not yet the consensus-deployed tree.
#pragma once

#include "state_tree.hpp"

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <list>
#include <map>
#include <memory>
#include <optional>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

#ifdef SPECIE_HAVE_LEVELDB
#include <leveldb/db.h>
#include <leveldb/write_batch.h>
#endif

namespace specie_core {

// Base of every storage fault; what() is "<site>: <detail>".
struct StorageError : std::runtime_error {
  using std::runtime_error::runtime_error;
};
// Device failure (leveldb IOError); transient, the node halts and retries on restart.
struct LdbIoError : StorageError {
  using StorageError::StorageError;
};
// Device returned unacceptable bytes; durable, the node refuses the root and reindexes from blocks.
struct LdbCorruptError : StorageError {
  using StorageError::StorageError;
};
// Thrown by every entry point of a poisoned or never-opened engine; cause names the original class.
struct EnginePoisoned : StorageError {
  enum class Cause { Io, Corrupt, NotOpened };
  Cause cause;
  EnginePoisoned(Cause c, const std::string& msg) : StorageError(msg), cause(c) {}
};

struct NodeId {
  uint16_t height;
  W12 prefix;
  bool operator==(const NodeId& o) const { return height == o.height && prefix == o.prefix; }
  bool operator<(const NodeId& o) const {
    if (height != o.height)
      return height < o.height;
    return prefix < o.prefix;
  }
};

static inline W12 prefix_of(const W12& key, int height) {
  W12 k = key;
  for (int l = 0; l < height; l++)
    k[l / LIMB_BITS] &= ~(1u << (l % LIMB_BITS));
  return k;
}
static_assert(MAX_DEPTH <= 65535,
              "on-disk NodeId/NodeRec height is uint16_t; a MAX_DEPTH beyond 65535 needs a wider field");
static inline NodeId node_id(int height, const W12& key) {
  return NodeId{(uint16_t)height, prefix_of(key, height)};
}

struct NodeIdHash {
  size_t operator()(const NodeId& id) const {
    size_t h = id.height;
    for (uint32_t x : id.prefix)
      h = h * 1000003u ^ (size_t)x;
    return h;
  }
};

struct NodeRec {
  bool leaf;
  uint16_t height;
  W12 key;
  W12 hash;
  std::optional<NodeId> lo;
  std::optional<NodeId> hi;
  bool operator==(const NodeRec& o) const {
    return leaf == o.leaf && height == o.height && key == o.key && hash == o.hash && lo == o.lo && hi == o.hi;
  }
};

static constexpr size_t NODE_ID_BYTES = 2 + W12_BYTES;
static constexpr size_t NODE_KEY_BYTES = 1 + NODE_ID_BYTES;

static const size_t LEAF_BYTES = 3 + 2 * W12_BYTES;
static const size_t INTERNAL_BYTES = LEAF_BYTES + 2 * NODE_ID_BYTES;

static inline void put_w8(std::vector<uint8_t>& o, const W12& w) {
  for (uint32_t x : w) {
    o.push_back(x & 0xff);
    o.push_back((x >> 8) & 0xff);
    o.push_back((x >> 16) & 0xff);
    o.push_back((x >> 24) & 0xff);
  }
}
static inline void put_node_id(std::vector<uint8_t>& o, const NodeId& id) {
  o.push_back((uint8_t)(id.height & 0xff));
  o.push_back((uint8_t)((id.height >> 8) & 0xff));
  put_w8(o, id.prefix);
}
static inline uint32_t rd_u32(const uint8_t* b) {
  return (uint32_t)b[0] | ((uint32_t)b[1] << 8) | ((uint32_t)b[2] << 16) | ((uint32_t)b[3] << 24);
}
static inline W12 rd_w8(const uint8_t* b) {
  W12 w;
  for (size_t i = 0; i < W12_LIMBS; i++)
    w[i] = rd_u32(b + i * 4);
  return w;
}
static inline NodeId rd_node_id(const uint8_t* b) {
  return NodeId{(uint16_t)((uint16_t)b[0] | ((uint16_t)b[1] << 8)), rd_w8(b + 2)};
}

static inline std::vector<uint8_t> serialize(const NodeRec& n) {
  std::vector<uint8_t> o;
  o.reserve(n.leaf ? LEAF_BYTES : INTERNAL_BYTES);
  o.push_back(n.leaf ? 1 : 0);
  o.push_back((uint8_t)(n.height & 0xff));
  o.push_back((uint8_t)((n.height >> 8) & 0xff));
  put_w8(o, n.key);
  put_w8(o, n.hash);
  if (!n.leaf) {
    put_node_id(o, *n.lo);
    put_node_id(o, *n.hi);
  }
  return o;
}
static inline NodeRec deserialize(const std::vector<uint8_t>& b) {
  if (b.empty())
    throw LdbCorruptError("deserialize: empty record (corrupt store)");
  NodeRec n{};
  n.leaf = (b[0] & 1) != 0;
  if (b.size() != (n.leaf ? LEAF_BYTES : INTERNAL_BYTES))
    throw LdbCorruptError("deserialize: node record has wrong length (corrupt store)");
  n.height = (uint16_t)((uint16_t)b[1] | ((uint16_t)b[2] << 8));
  if (n.height > MAX_DEPTH)
    throw LdbCorruptError("deserialize: node height exceeds MAX_DEPTH (corrupt store)");
  if (n.leaf && n.height != 0)
    throw LdbCorruptError("deserialize: leaf record with non-zero height (corrupt store)");
  if (!n.leaf && n.height == 0)
    throw LdbCorruptError("deserialize: internal record at height 0 (corrupt store)");
  n.key = rd_w8(&b[3]);
  n.hash = rd_w8(&b[3 + W12_BYTES]);
  if (!is_canonical(n.hash))
    throw LdbCorruptError("deserialize: node hash is not canonical (corrupt store)");
  if (!n.leaf) {
    n.lo = rd_node_id(&b[LEAF_BYTES]);
    n.hi = rd_node_id(&b[LEAF_BYTES + NODE_ID_BYTES]);
    if (n.lo->height >= n.height || n.hi->height >= n.height)
      throw LdbCorruptError("deserialize: child NodeId height not below the parent's (corrupt store)");
  }
  return n;
}

using Staging = std::map<NodeId, std::optional<NodeRec>>;

template <typename Map> struct MapBackendT {
  static constexpr bool DURABLE = false;
  void begin_reopen() {}
  Map nodes;
  std::optional<NodeId> root;
  W12 root_hash = W12ZERO;
  bool has_meta = false;
  std::vector<uint8_t> aux;
  void set_aux(std::vector<uint8_t> a) { aux = std::move(a); }
  const std::vector<uint8_t>& get_aux() const { return aux; }

  std::optional<NodeRec> bget(const NodeId& id) const {
    auto it = nodes.find(id);
    if (it == nodes.end())
      return std::nullopt;
    return it->second;
  }
  void bcommit(const Staging& stage, std::optional<NodeId> r, const W12& rh) {
    for (auto& [id, v] : stage) {
      if (v)
        nodes[id] = *v;
      else
        nodes.erase(id);
    }
    root = r;
    root_hash = rh;
    has_meta = true;
  }
  std::optional<NodeId> bopen(W12& rh, bool& has) {
    rh = root_hash;
    has = has_meta;
    return root;
  }
  std::vector<NodeId> bkeys() const {
    std::vector<NodeId> k;
    for (auto& kv : nodes)
      k.push_back(kv.first);
    return k;
  }
  size_t bcount() const { return nodes.size(); }
};
using MapBackend = MapBackendT<std::map<NodeId, NodeRec>>;
using MemBackend = MapBackendT<std::unordered_map<NodeId, NodeRec, NodeIdHash>>;

static inline std::string node_id_str(const NodeId& id) {
  std::vector<uint8_t> v;
  put_node_id(v, id);
  return std::string(v.begin(), v.end());
}

#ifdef SPECIE_HAVE_LEVELDB
struct LdbBackend {
  static constexpr bool DURABLE = true;
  leveldb::DB* db = nullptr;
  std::string dir;
  size_t last_batch_bytes = 0;

  mutable bool poisoned = true;
  mutable EnginePoisoned::Cause poison_kind = EnginePoisoned::Cause::NotOpened;
  mutable std::string poison_cause = "engine not opened: open() not called";
  mutable bool write_fault = false;
  void check_poison() const {
    if (poisoned)
      throw EnginePoisoned(poison_kind, poison_cause);
  }
  void poison(EnginePoisoned::Cause kind, const std::string& original_what) const {
    poisoned = true;
    poison_kind = kind;
    poison_cause = kind == EnginePoisoned::Cause::NotOpened
                       ? original_what
                       : std::string("engine poisoned by an earlier ") +
                             (kind == EnginePoisoned::Cause::Io ? "LdbIoError" : "LdbCorruptError") + ": " +
                             original_what + "; reopen() or restart";
  }
  [[noreturn]] void fault(const leveldb::Status& st, const char* site) const {
    std::string msg = std::string(site) + ": " + st.ToString();
    if (st.IsCorruption()) {
      poison(EnginePoisoned::Cause::Corrupt, msg);
      throw LdbCorruptError(msg);
    }
    poison(EnginePoisoned::Cause::Io, msg);
    throw LdbIoError(msg);
  }
  [[noreturn]] void corrupt(const std::string& msg) const {
    poison(EnginePoisoned::Cause::Corrupt, msg);
    throw LdbCorruptError(msg);
  }
  void begin_reopen() {
    if (!db)
      throw EnginePoisoned(EnginePoisoned::Cause::NotOpened, poison_cause);
    if (write_fault)
      throw EnginePoisoned(
          poison_kind,
          poison_cause +
              " [write fault: this handle cannot recover — destroy the engine / restart, then reconcile the recovered checkpoint]");
    poisoned = false;
  }

  std::vector<uint8_t> pending_aux;
  bool has_pending_aux = false;
  std::vector<uint8_t> aux_loaded;
  void set_aux(std::vector<uint8_t> a) {
    pending_aux = std::move(a);
    has_pending_aux = true;
    aux_loaded = pending_aux;
  }
  const std::vector<uint8_t>& get_aux() const { return aux_loaded; }

  std::vector<std::pair<std::string, std::optional<std::string>>> kv_ops;
  std::map<std::string, std::optional<std::string>> kv_overlay;
  void kv_put(std::string k, std::string v) {
    kv_overlay[k] = v;
    kv_ops.emplace_back(std::move(k), std::move(v));
  }
  void kv_del(std::string k) {
    kv_overlay[k] = std::nullopt;
    kv_ops.emplace_back(std::move(k), std::nullopt);
  }
  std::optional<std::string> kv_get(const std::string& k) const {
    check_poison();
    auto it = kv_overlay.find(k);
    if (it != kv_overlay.end())
      return it->second;
    std::string v;
    leveldb::ReadOptions ro;
    ro.verify_checksums = true;
    leveldb::Status s = db->Get(ro, k, &v);
    if (s.IsNotFound())
      return std::nullopt;
    if (!s.ok())
      fault(s, "leveldb kv_get");
    return v;
  }
  void iter_check(const leveldb::Iterator& it, const char* site) const {
    if (!it.status().ok())
      fault(it.status(), site);
  }
  template <class Fn> void kv_each_free(Fn&& cb) const {
    check_poison();
    leveldb::ReadOptions ro;
    ro.verify_checksums = true;
    std::unique_ptr<leveldb::Iterator> it(db->NewIterator(ro));
    for (it->Seek("F"); it->Valid(); it->Next()) {
      leveldb::Slice k = it->key();
      if (k.empty() || k[0] != 'F')
        break;
      if (k.size() != 9)
        corrupt("kv_each_free: malformed 'F' key (corrupt free-set entry)");
      uint64_t i = 0;
      for (int b = 0; b < 8; b++)
        i = (i << 8) | (uint8_t)k.data()[1 + b];
      cb(i);
    }
    iter_check(*it, "leveldb kv_each_free");
  }
  template <class Fn> void kv_each_hole(Fn&& cb) const {
    check_poison();
    leveldb::ReadOptions ro;
    ro.verify_checksums = true;
    std::unique_ptr<leveldb::Iterator> it(db->NewIterator(ro));
    for (it->Seek("O"); it->Valid(); it->Next()) {
      leveldb::Slice k = it->key();
      if (k.empty() || k[0] != 'O')
        break;
      if (k.size() != 9)
        corrupt("kv_each_hole: malformed 'O' key (corrupt hole entry)");
      if (it->value().size() != 8)
        corrupt("kv_each_hole: malformed 'O' value (corrupt hole range end)");
      uint64_t s = 0;
      for (int b = 0; b < 8; b++)
        s = (s << 8) | (uint8_t)k.data()[1 + b];
      uint64_t e = 0;
      for (int b = 0; b < 8; b++)
        e |= (uint64_t)(uint8_t)it->value().data()[b] << (8 * b);
      cb(s, e);
    }
    iter_check(*it, "leveldb kv_each_hole");
  }
  size_t kv_count(char prefix) const {
    check_poison();
    leveldb::ReadOptions ro;
    ro.verify_checksums = true;
    std::unique_ptr<leveldb::Iterator> it(db->NewIterator(ro));
    size_t n = 0;
    std::string p(1, prefix);
    for (it->Seek(p); it->Valid(); it->Next()) {
      leveldb::Slice k = it->key();
      if (k.size() == 0 || k[0] != prefix)
        break;
      n++;
    }
    iter_check(*it, "leveldb kv_count");
    return n;
  }
  size_t kv_value_bytes(char prefix) const {
    check_poison();
    leveldb::ReadOptions ro;
    ro.verify_checksums = true;
    std::unique_ptr<leveldb::Iterator> it(db->NewIterator(ro));
    size_t n = 0;
    std::string p(1, prefix);
    for (it->Seek(p); it->Valid(); it->Next()) {
      leveldb::Slice k = it->key();
      if (k.size() == 0 || k[0] != prefix)
        break;
      n += it->value().size();
    }
    iter_check(*it, "leveldb kv_value_bytes");
    return n;
  }

  LdbBackend() = default;
  LdbBackend(const LdbBackend&) = delete;
  LdbBackend& operator=(const LdbBackend&) = delete;
  ~LdbBackend() { delete db; }

  // Opens the database; env is a fault-injection seam, and a failed open leaves the engine NotOpened.
  void open(const std::string& d, leveldb::Env* env = nullptr) {
    if (db) {
      if (poisoned)
        throw EnginePoisoned(poison_kind, poison_cause);
      SPECIE_ENSURE(
          false,
          "leveldb open: the engine already holds a database -- open() is the way out of NotOpened only (API misuse)");
    }
    dir = d;
    leveldb::Options o;
    o.create_if_missing = true;
    o.paranoid_checks = true;
    o.compression = leveldb::kNoCompression;
    if (env)
      o.env = env;
    leveldb::Status s = leveldb::DB::Open(o, dir, &db);
    if (!s.ok()) {
      db = nullptr;
      std::string msg = "leveldb open: " + s.ToString();
      poison(EnginePoisoned::Cause::NotOpened, "engine not opened: " + msg);
      if (s.IsCorruption())
        throw LdbCorruptError(msg);
      throw LdbIoError(msg);
    }
    poisoned = false;
    write_fault = false;
  }

  static std::string nkey(const NodeId& id) { return "n" + node_id_str(id); }

  std::optional<NodeRec> bget(const NodeId& id) const {
    check_poison();
    std::string v;
    leveldb::ReadOptions ro;
    ro.verify_checksums = true;
    leveldb::Status s = db->Get(ro, nkey(id), &v);
    if (s.IsNotFound())
      return std::nullopt;
    if (!s.ok())
      fault(s, "leveldb bget");
    try {
      return deserialize(std::vector<uint8_t>(v.begin(), v.end()));
    } catch (const LdbCorruptError& e) {
      poison(EnginePoisoned::Cause::Corrupt, e.what());
      throw;
    }
  }

  void bcommit(const Staging& stage, std::optional<NodeId> root, const W12& rh) {
    check_poison();
    leveldb::WriteBatch b;
    for (auto& [id, v] : stage) {
      std::string k = nkey(id);
      if (v) {
        auto bytes = serialize(*v);
        b.Put(k, leveldb::Slice((const char*)bytes.data(), bytes.size()));
      } else {
        b.Delete(k);
      }
    }
    std::vector<uint8_t> meta;
    meta.push_back(root ? 1 : 0);
    if (root)
      put_node_id(meta, *root);
    else
      meta.insert(meta.end(), NODE_ID_BYTES, 0);
    put_w8(meta, rh);
    b.Put("m/meta", leveldb::Slice((const char*)meta.data(), meta.size()));

    if (has_pending_aux) {
      b.Put("a/aux", leveldb::Slice((const char*)pending_aux.data(), pending_aux.size()));
    }

    for (auto& [k, v] : kv_ops) {
      if (v)
        b.Put(k, *v);
      else
        b.Delete(k);
    }

    last_batch_bytes = b.ApproximateSize();
    leveldb::WriteOptions w;
    w.sync = true;
    leveldb::Status s = db->Write(w, &b);
    if (!s.ok()) {
      write_fault = true;
      fault(s, "leveldb commit (db->Write) -- durability of this batch is INDETERMINATE (old-XOR-new after restart)");
    }
    kv_ops.clear();
    kv_overlay.clear();
  }

  std::optional<NodeId> bopen(W12& rh, bool& has) {
    kv_ops.clear();
    kv_overlay.clear();
    pending_aux.clear();
    has_pending_aux = false;
    std::string v;
    leveldb::ReadOptions ro;
    ro.verify_checksums = true;
    leveldb::Status s = db->Get(ro, "m/meta", &v);
    if (s.IsNotFound()) {
      has = false;
      rh = W12ZERO;
      return std::nullopt;
    }
    if (!s.ok())
      fault(s, "leveldb m/meta read");
    if (v.size() != 1 + NODE_ID_BYTES + W12_BYTES)
      corrupt("leveldb m/meta malformed (corrupt store)");
    has = true;
    std::string av;
    leveldb::Status sa = db->Get(ro, "a/aux", &av);
    if (!sa.ok() && !sa.IsNotFound())
      fault(sa, "leveldb a/aux read");
    aux_loaded.assign(av.begin(), av.end());
    const uint8_t* p = (const uint8_t*)v.data();
    bool present = p[0] != 0;
    NodeId r = rd_node_id(p + 1);
    rh = rd_w8(p + 1 + NODE_ID_BYTES);
    if (present)
      return r;
    return std::nullopt;
  }

  std::vector<NodeId> bkeys() const {
    check_poison();
    std::vector<NodeId> out;
    leveldb::ReadOptions ro;
    ro.verify_checksums = true;
    std::unique_ptr<leveldb::Iterator> it(db->NewIterator(ro));
    for (it->Seek("n"); it->Valid(); it->Next()) {
      leveldb::Slice k = it->key();
      if (k.empty() || k[0] != 'n')
        break;
      if (k.size() != NODE_KEY_BYTES)
        corrupt("bkeys: malformed 'n' key (corrupt node entry)");
      out.push_back(rd_node_id((const uint8_t*)k.data() + 1));
    }
    iter_check(*it, "leveldb bkeys");
    return out;
  }
  size_t bcount() const { return bkeys().size(); }
};
#endif

struct Lru {
  size_t cap;
  std::list<std::pair<NodeId, NodeRec>> ord;
  std::unordered_map<NodeId, std::list<std::pair<NodeId, NodeRec>>::iterator, NodeIdHash> idx;
  explicit Lru(size_t c = (size_t)1 << 30) : cap(c) {}

  std::optional<NodeRec> get(const NodeId& id) {
    auto it = idx.find(id);
    if (it == idx.end())
      return std::nullopt;
    ord.splice(ord.begin(), ord, it->second);
    return it->second->second;
  }
  void put(const NodeId& id, const NodeRec& n) {
    auto it = idx.find(id);
    if (it != idx.end()) {
      it->second->second = n;
      ord.splice(ord.begin(), ord, it->second);
    } else {
      ord.emplace_front(id, n);
      idx[id] = ord.begin();
      evict();
    }
  }
  void erase(const NodeId& id) {
    auto it = idx.find(id);
    if (it != idx.end()) {
      ord.erase(it->second);
      idx.erase(it);
    }
  }
  void evict() {
    while (idx.size() > cap) {
      idx.erase(ord.back().first);
      ord.pop_back();
    }
  }
  void clear() {
    ord.clear();
    idx.clear();
  }
  size_t size() const { return idx.size(); }
};

template <class Backend> struct Store {
  Backend backend;
  Staging stage;
  mutable Lru cache;
  std::optional<NodeId> committed_root;
  std::optional<NodeId> staged_root;
  W12 committed_root_hash = W12ZERO;
  size_t max_staging = 0;
  mutable size_t backend_reads = 0;

  void set_cache_cap(size_t c) {
    cache.cap = c;
    cache.evict();
  }

  void guard() const {
    if constexpr (Backend::DURABLE)
      backend.check_poison();
  }

  std::optional<NodeRec> get(const NodeId& id) const {
    guard();
    auto s = stage.find(id);
    if (s != stage.end())
      return s->second;
    if (auto c = cache.get(id))
      return c;
    auto b = backend.bget(id);
    backend_reads++;
    if (b)
      cache.put(id, *b);
    return b;
  }
  void put(const NodeId& id, const NodeRec& n) {
    guard();
    stage[id] = n;
    if (stage.size() > max_staging)
      max_staging = stage.size();
  }
  void del(const NodeId& id) {
    guard();
    stage[id] = std::nullopt;
    if (stage.size() > max_staging)
      max_staging = stage.size();
  }
  std::optional<NodeId> root() const { return staged_root; }
  void set_root(std::optional<NodeId> r) { staged_root = r; }

  void commit(const W12& root_hash) {
    guard();
    backend.bcommit(stage, staged_root, root_hash);
    for (auto& [id, v] : stage) {
      if (v)
        cache.put(id, *v);
      else
        cache.erase(id);
    }
    stage.clear();
    committed_root = staged_root;
    committed_root_hash = root_hash;
  }
  W12 reopen(bool& has_meta) {
    backend.begin_reopen();
    stage.clear();
    cache.clear();
    W12 rh = W12ZERO;
    auto r = backend.bopen(rh, has_meta);
    staged_root = committed_root = r;
    committed_root_hash = rh;
    return rh;
  }
  size_t staging_len() const { return stage.size(); }
  size_t committed_count() const {
    guard();
    return backend.bcount();
  }
  std::vector<NodeId> committed_keys() const {
    guard();
    return backend.bkeys();
  }
};

struct OpDelta {
  std::vector<NodeId> puts;
  std::vector<NodeId> deletes;
  bool set_root = false;
  std::optional<NodeId> new_root;
};

template <class Backend = MapBackend> struct PersistTree {
  int depth;
  std::vector<W12> zero;
  Store<Backend> store;

  explicit PersistTree(int d) : depth(d) {
    SPECIE_ENSURE(d >= 0 && d <= MAX_DEPTH, "PersistTree: depth out of range [0, MAX_DEPTH]");
    zero.assign(depth + 1, W12ZERO);
    for (int k = 1; k <= depth; k++)
      zero[k] = h2(zero[k - 1], zero[k - 1]);
  }

  NodeRec g(const NodeId& id) const {
    auto n = store.get(id);
    if constexpr (Backend::DURABLE) {
      if (n && n->height > depth)
        store.backend.corrupt("state-tree node corruption (height above the tree depth)");
      if (!(n && node_id(n->height, n->key) == id))
        store.backend.corrupt("state-tree node corruption (dangling ref or self-id != fetch id)");
    } else {
      SPECIE_ENSURE(!n || n->height <= depth, "state-tree node corruption (height above the tree depth)");
      SPECIE_ENSURE(n && node_id(n->height, n->key) == id,
                    "state-tree node corruption (dangling ref or self-id != fetch id)");
    }
    return *n;
  }

  W12 extend(const NodeRec& n, int to_level) const {
    W12 h = n.hash;
    for (int L = n.height + 1; L <= to_level; L++) {
      int bit = L - 1;
      h = get_bit(n.key, bit) ? h2(zero[L - 1], h) : h2(h, zero[L - 1]);
    }
    return h;
  }
  void rehash(NodeRec& n) const {
    if (n.leaf)
      return;
    NodeRec lo = g(*n.lo), hi = g(*n.hi);
    int H = n.height;
    n.hash = h2(extend(lo, H - 1), extend(hi, H - 1));
  }
  int first_diff_bit(const W12& a, const W12& b) const {
    for (int l = depth - 1; l >= 0; l--)
      if (get_bit(a, l) != get_bit(b, l))
        return l;
    return -1;
  }

  NodeRec leaf_rec(const W12& k, const W12& val) const {
    return NodeRec{true, 0, prefix_of(k, 0), val, std::nullopt, std::nullopt};
  }

  NodeId put(const NodeRec& n, OpDelta& d) {
    NodeId id = node_id(n.height, n.key);
    store.put(id, n);
    d.puts.push_back(id);
    return id;
  }

  OpDelta insert(const W12& c) {
    store.guard();
    SPECIE_ENSURE(is_canonical(c), "insert: non-canonical commitment limb (>= p) -- consensus input violation");
    W12 k = pkey(c, depth);
    OpDelta d;
    tree_insert(k, c, d);
    return d;
  }
  OpDelta remove(const W12& c) {
    store.guard();
    W12 k = pkey(c, depth);
    OpDelta d;
    tree_remove(k, d);
    return d;
  }

  void tree_insert(const W12& k, const W12& val, OpDelta& d) {
    if (!store.root()) {
      NodeId id = put(leaf_rec(k, val), d);
      store.set_root(id);
      d.set_root = true;
      d.new_root = id;
      return;
    }
    std::vector<NodeId> path;
    std::optional<NodeId> parent;
    bool pside = false;
    NodeId cur = *store.root();
    while (true) {
      NodeRec cn = g(cur);
      int dd = first_diff_bit(k, cn.key);
      int H = cn.height;
      if (cn.leaf && dd < 0) {
        cn.hash = val;
        store.put(cur, cn);
        d.puts.push_back(cur);
        break;
      }
      if (!cn.leaf && dd < H) {
        path.push_back(cur);
        parent = cur;
        pside = get_bit(k, H - 1);
        cur = pside ? *cn.hi : *cn.lo;
        continue;
      }
      NodeId nl = put(leaf_rec(k, val), d);
      bool kside = get_bit(k, dd);
      NodeRec br{false, (uint16_t)(dd + 1), prefix_of(k, dd + 1), W12ZERO, std::nullopt, std::nullopt};
      if (kside) {
        br.hi = nl;
        br.lo = cur;
      } else {
        br.lo = nl;
        br.hi = cur;
      }
      rehash(br);
      NodeId bid = put(br, d);
      if (!parent) {
        store.set_root(bid);
        d.set_root = true;
        d.new_root = bid;
      } else {
        NodeRec pn = g(*parent);
        if (pside)
          pn.hi = bid;
        else
          pn.lo = bid;
        store.put(*parent, pn);
        d.puts.push_back(*parent);
      }
      break;
    }
    for (int i = (int)path.size() - 1; i >= 0; i--) {
      NodeRec n = g(path[i]);
      rehash(n);
      store.put(path[i], n);
      d.puts.push_back(path[i]);
    }
  }

  bool key_present(const W12& k) const {
    store.guard();
    if (!store.root())
      return false;
    NodeId cur = *store.root();
    while (true) {
      NodeRec cn = g(cur);
      if (cn.leaf)
        break;
      cur = get_bit(k, cn.height - 1) ? *cn.hi : *cn.lo;
    }
    return g(cur).key == prefix_of(k, 0);
  }

  void tree_remove(const W12& k, OpDelta& d) {
    if (!store.root())
      return;
    std::vector<NodeId> path;
    std::optional<NodeId> parent;
    bool pside = false;
    NodeId cur = *store.root();
    while (true) {
      NodeRec cn = g(cur);
      if (cn.leaf)
        break;
      path.push_back(cur);
      parent = cur;
      pside = get_bit(k, cn.height - 1);
      cur = pside ? *cn.hi : *cn.lo;
    }
    NodeRec curn = g(cur);
    if (curn.key != prefix_of(k, 0))
      return;
    store.del(cur);
    d.deletes.push_back(cur);
    if (!parent) {
      store.set_root(std::nullopt);
      d.set_root = true;
      d.new_root = std::nullopt;
      return;
    }
    NodeRec pn = g(*parent);
    NodeId sib = pside ? *pn.lo : *pn.hi;
    path.pop_back();
    std::optional<NodeId> gp = path.empty() ? std::nullopt : std::optional<NodeId>(path.back());
    if (!gp) {
      store.set_root(sib);
      d.set_root = true;
      d.new_root = sib;
    } else {
      NodeRec gn = g(*gp);
      if (get_bit(k, gn.height - 1))
        gn.hi = sib;
      else
        gn.lo = sib;
      store.put(*gp, gn);
      d.puts.push_back(*gp);
    }
    store.del(*parent);
    d.deletes.push_back(*parent);
    for (int i = (int)path.size() - 1; i >= 0; i--) {
      NodeRec n = g(path[i]);
      rehash(n);
      store.put(path[i], n);
      d.puts.push_back(path[i]);
    }
  }

  W12 root() const {
    store.guard();
    if (!store.root())
      return zero[depth];
    NodeRec n = g(*store.root());
    return extend(n, depth);
  }

  bool contains(const W12& c) const {
    store.guard();
    if (!store.root())
      return false;
    W12 k = pkey(c, depth);
    NodeId cur = *store.root();
    while (true) {
      NodeRec n = g(cur);
      if (n.leaf)
        return n.key == prefix_of(k, 0) && n.hash == c;
      cur = get_bit(k, n.height - 1) ? *n.hi : *n.lo;
    }
  }

  void set_cache_cap(size_t c) { store.set_cache_cap(c); }
  size_t backend_reads() const { return store.backend_reads; }

  bool audit_node(const NodeId& id) const {
    NodeRec n = g(id);
    if (n.leaf)
      return true;
    if (!audit_node(*n.lo) || !audit_node(*n.hi))
      return false;
    NodeRec lo = g(*n.lo), hi = g(*n.hi);
    W12 expect = h2(extend(lo, n.height - 1), extend(hi, n.height - 1));
    return expect == n.hash;
  }
  bool deep_audit() const {
    store.guard();
    if (store.root() && !audit_node(*store.root()))
      return false;
    return root() == get_persisted_root();
  }
  void commit() { store.commit(root()); }

  W12 get_persisted_root() const {
    store.guard();
    return store.committed_root_hash;
  }

  bool reopen() {
    bool has_meta = false;
    W12 pinned = store.reopen(has_meta);
    if (!has_meta)
      return false;
    if (!(root() == pinned))
      return false;
    return true;
  }

  std::vector<NodeId> reachable() const {
    store.guard();
    std::vector<NodeId> out;
    std::vector<NodeId> stack;
    if (store.root())
      stack.push_back(*store.root());
    while (!stack.empty()) {
      NodeId id = stack.back();
      stack.pop_back();
      out.push_back(id);
      NodeRec n = g(id);
      if (!n.leaf) {
        stack.push_back(*n.lo);
        stack.push_back(*n.hi);
      }
    }
    return out;
  }
};

}
