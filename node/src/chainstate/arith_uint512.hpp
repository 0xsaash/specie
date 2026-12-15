// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// arith_uint512: a base_uint<512>, the one arithmetic width the vendored Bitcoin set (up to 256 bits)
// lacks. ASERT difficulty (pow.cpp) needs the 512-bit intermediate to avoid overflow.
// Width conversions use the public API (GetLow64 and shifts), matching a little-endian word copy.
// The out-of-line base_uint<512> methods are instantiated in bitcoin_shell/arith_uint256.cpp
// behind a `// SPECIE:` marker. Removing that marker drops the instantiations and breaks linking.

#ifndef SPECIE_CHAINSTATE_ARITH_UINT512_HPP
#define SPECIE_CHAINSTATE_ARITH_UINT512_HPP

#include <arith_uint256.h>

class arith_uint512 : public base_uint<512> {
public:
  arith_uint512() {}
  arith_uint512(const base_uint<512>& b) : base_uint<512>(b) {}
  arith_uint512(uint64_t b) : base_uint<512>(b) {}
};

// Zero-extends a 256-bit value to 512 bits.
inline arith_uint512 WidenTo512(const arith_uint256& x) {
  arith_uint512 r{};
  arith_uint256 t = x;
  for (int i = 0; i < 4; ++i) {
    r |= (arith_uint512(t.GetLow64()) << (64 * i));
    t >>= 64;
  }
  return r;
}

// Returns the low 256 bits of `x`; callers clamp to at most 2^256 first.
inline arith_uint256 NarrowTo256(const arith_uint512& x) {
  arith_uint256 r{};
  arith_uint512 t = x;
  for (int i = 0; i < 4; ++i) {
    r |= (arith_uint256(t.GetLow64()) << (64 * i));
    t >>= 64;
  }
  return r;
}

#endif
