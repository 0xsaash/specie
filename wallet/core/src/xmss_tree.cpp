// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Wrapper around one XMSS signing tree handle: keygen, state save/load, cursor and signing.
// The cursor is the next unused one-time leaf. A leaf behind the cursor is never signed again, and
// each signature is released only after the advanced state has been persisted.
// An optional test-only keygen cache (SPECIE_TEST_TREE_CACHE) avoids refolding fixed test seeds.

#include "specie/wallet/xmss_tree.h"

#include <stdexcept>
#include <string>

#include "specie/wallet/abi.h"
#include "specie/wallet/specie_wallet.h"
#include <cstdlib>
#include <filesystem>
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/sha256.h"

namespace specie::wallet {
namespace {
std::string tree_cache_suffix(const Seed& seed) {
  const auto h = sha256(seed.data(), seed.size());
  static const char* hexd = "0123456789abcdef";
  std::string s = "-";
  for (auto b : h) {
    s += hexd[b >> 4];
    s += hexd[b & 15];
  }
  return s + ".bds";
}
std::string tree_cache_path(const char* dir, const Seed& seed, const std::vector<uint8_t>& state) {
  std::string name;
  for (size_t i = 0; i < 4 && i < state.size(); ++i) {
    const uint8_t b = state[i];
    name += (b >= 0x20 && b < 0x7f && b != '/' && b != '.') ? char(b) : 'x';
  }
  if (name.empty())
    name = "none";
  return (std::filesystem::path(dir) / (name + tree_cache_suffix(seed))).string();
}
}

LeafBehindCursor::LeafBehindCursor(uint64_t want, uint64_t cur)
    : std::runtime_error("refusing to sign leaf " + std::to_string(want) + ": cursor is already at " +
                         std::to_string(cur) +
                         " — that leaf is consumed, and re-signing it would "
                         "disclose its key and forfeit every coin at the address"),
      requested(want), cursor(cur) {}

struct XmssTree::Handle {
  void* p = nullptr;
  ~Handle() {
    if (p)
      specie_xmss_free(p);
  }
};

XmssTree::XmssTree(const Seed& tree_seed) : h_(std::make_unique<Handle>()) {
  if (const char* dir = std::getenv("SPECIE_TEST_TREE_CACHE"); dir && *dir) {
    const std::string suffix = tree_cache_suffix(tree_seed);
    std::error_code ec;
    for (const auto& e : std::filesystem::directory_iterator(dir, ec)) {
      const std::string fn = e.path().filename().string();
      if (fn.size() <= suffix.size() || fn.compare(fn.size() - suffix.size(), suffix.size(), suffix) != 0)
        continue;
      std::vector<uint8_t> st;
      if (!read_file(e.path().string(), st) || st.empty())
        continue;
      void* p = nullptr;
      if (specie_xmss_state_load(st.data(), st.size(), &p) == SPECIE_SIG_VALID && p) {
        if (specie_xmss_cursor(p) == 0) {
          h_->p = p;
          return;
        }
        specie_xmss_free(p);
      }
    }
  }
  OwnerRoot root{};
  if (specie_xmss_keygen(tree_seed.data(), root.data(), &h_->p) != SPECIE_SIG_VALID || !h_->p)
    throw std::runtime_error("XmssTree: keygen failed");
  if (const char* dir = std::getenv("SPECIE_TEST_TREE_CACHE"); dir && *dir) {
    try {
      const std::vector<uint8_t> st = save();
      std::error_code ec;
      std::filesystem::create_directories(dir, ec);
      atomic_write(tree_cache_path(dir, tree_seed, st), st);
    } catch (...) {
    }
  }
}

OwnerRoot XmssTree::owner_root_for_seed(const Seed& tree_seed) {
  if (const char* dir = std::getenv("SPECIE_TEST_TREE_CACHE"); dir && *dir) {
    XmssTree t(tree_seed);
    return t.root();
  }
  OwnerRoot owner{};
  if (specie_sig_keygen(tree_seed.data(), owner.data()) != SPECIE_SIG_VALID)
    throw std::runtime_error("XmssTree: keygen failed");
  return owner;
}
std::optional<XmssTree> XmssTree::from_state(const std::vector<uint8_t>& state) {
  XmssTree t;
  t.h_ = std::make_unique<Handle>();
  if (state.empty() || specie_xmss_state_load(state.data(), state.size(), &t.h_->p) != SPECIE_SIG_VALID || !t.h_->p)
    return std::nullopt;
  return t;
}

XmssTree::XmssTree(XmssTree&& o) noexcept : h_(std::move(o.h_)) {}
XmssTree& XmssTree::operator=(XmssTree&& o) noexcept {
  h_ = std::move(o.h_);
  return *this;
}
XmssTree::~XmssTree() = default;

void XmssTree::require_live() const {
  if (!h_)
    throw std::runtime_error("XmssTree: use after move (handle is null)");
}

OwnerRoot XmssTree::root() const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  require_live();
  OwnerRoot r{};
  if (specie_xmss_root(h_->p, r.data()) != SPECIE_SIG_VALID)
    throw std::runtime_error("XmssTree: root unavailable");
  return r;
}

uint64_t XmssTree::cursor() const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  require_live();
  const int64_t c = specie_xmss_cursor(h_->p);
  if (c < 0)
    throw std::runtime_error("XmssTree: cursor unavailable");
  return (uint64_t)c;
}

std::vector<uint8_t> XmssTree::save() const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  require_live();
  size_t n = 0;
  if (specie_xmss_state_save(h_->p, nullptr, &n) != SPECIE_SIG_VALID)
    throw std::runtime_error("XmssTree: save sizing failed");
  std::vector<uint8_t> b(n);
  size_t n2 = n;
  if (specie_xmss_state_save(h_->p, b.data(), &n2) != SPECIE_SIG_VALID)
    throw std::runtime_error("XmssTree: save failed");
  b.resize(n2);
  return b;
}

void XmssTree::skip_to(uint64_t leaf) {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  require_live();
  if (leaf < cursor())
    throw LeafBehindCursor(leaf, cursor());
  if (leaf == cursor())
    return;
  if (specie_xmss_skip_to(h_->p, leaf) != SPECIE_SIG_VALID)
    throw TreeExhausted();
}

void XmssTree::exhaust() {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  require_live();
  if (specie_xmss_exhaust(h_->p) != SPECIE_SIG_VALID)
    throw std::runtime_error("XmssTree: cannot mark tree exhausted");
}

std::vector<uint8_t> XmssTree::sign_at(uint64_t leaf,
                                       const Msg& msg,
                                       const std::function<void(const std::vector<uint8_t>&)>& persist,
                                       std::optional<OwnerRoot> expected_owner) {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  require_live();
  const uint64_t cur = cursor();
  if (leaf < cur)
    throw LeafBehindCursor(leaf, cur);
  if (leaf > cur) {
    if (specie_xmss_skip_to(h_->p, leaf) != SPECIE_SIG_VALID)
      throw TreeExhausted();
  }
  const OwnerRoot owner = expected_owner ? *expected_owner : root();
  std::vector<uint8_t> sig(SPECIE_SIG_BYTES);
  size_t n = sig.size();
  if (specie_xmss_sign(h_->p, msg.data(), sig.data(), &n) != SPECIE_SIG_VALID)
    throw TreeExhausted();

  // The advanced state is persisted before the signature escapes: a failure burns a leaf
  // instead of allowing the same leaf to sign twice.
  persist(save());
  verify_signed_leaf(owner, msg, leaf, sig, n);
  return sig;
}

}
