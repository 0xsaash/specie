// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Secret-memory hygiene helpers for the wallet.
// secure_wipe zeroizes seeds, derived keys and decrypted plaintext with sodium_memzero, which the
// optimizer may not elide (unlike memset or std::fill on a buffer that is never read again).
// ScopeWipe wipes on every scope exit, including exceptions; Zeroizing wipes on every destruction.
#ifndef SPECIE_WALLET_SECURE_WIPE_H
#define SPECIE_WALLET_SECURE_WIPE_H

#include <sodium.h>

#include <cstddef>

namespace specie::wallet {

// Zeroizes a contiguous buffer (data()/size()), counting bytes as size() * element size.
template <class Buf> inline void secure_wipe(Buf& b) {
  if (b.size())
    sodium_memzero(b.data(), b.size() * sizeof(*b.data()));
}

// RAII guard that wipes the referenced secret when the scope exits by any path; non-copyable.
template <class Buf> struct ScopeWipe {
  Buf& ref;
  explicit ScopeWipe(Buf& r) : ref(r) {}
  ~ScopeWipe() { secure_wipe(ref); }
  ScopeWipe(const ScopeWipe&) = delete;
  ScopeWipe& operator=(const ScopeWipe&) = delete;
};

// Fixed array that wipes itself on every destruction and converts to const Arr&.
template <class Arr> class Zeroizing {
public:
  Zeroizing() = default;
  Zeroizing(const Arr& a) : a_(a) {}
  Zeroizing(const Zeroizing& o) : a_(o.a_) {}
  Zeroizing(Zeroizing&& o) noexcept : a_(o.a_) {}
  Zeroizing& operator=(const Zeroizing& o) {
    a_ = o.a_;
    return *this;
  }
  Zeroizing& operator=(Zeroizing&& o) noexcept {
    a_ = o.a_;
    return *this;
  }
  ~Zeroizing() { secure_wipe(a_); }

  auto data() { return a_.data(); }
  auto data() const { return a_.data(); }
  auto size() const { return a_.size(); }
  auto begin() { return a_.begin(); }
  auto begin() const { return a_.begin(); }
  auto end() { return a_.end(); }
  auto end() const { return a_.end(); }
  auto& operator[](std::size_t i) { return a_[i]; }
  const auto& operator[](std::size_t i) const { return a_[i]; }
  operator const Arr&() const { return a_; }
  const Arr& array() const { return a_; }

private:
  Arr a_{};
};

}

#endif
