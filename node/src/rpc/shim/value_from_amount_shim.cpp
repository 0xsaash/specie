// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Shim defining ValueFromAmount for the vendored net RPCs.
//
// The net RPCs format their fee fields (relayfee, incrementalfee, minfeefilter) with
// ValueFromAmount, which Bitcoin Core defines in core_io.cpp alongside script and coins code
// Specie does not carry. This file defines only that symbol instead of vendoring the whole file.
//
// The body is byte-identical to the pinned Bitcoin Core source, but no check enforces this since
// the shim directory is outside the vendor pin manifest. The %08d format is correct only while
// COIN == 1e8; changing COIN would misformat every fee field without failing the build.

#include <core_io.h>
#include <consensus/amount.h>
#include <tinyformat.h>
#include <univalue.h>

UniValue ValueFromAmount(const CAmount amount) {
  static_assert(COIN > 1);
  int64_t quotient = amount / COIN;
  int64_t remainder = amount % COIN;
  if (amount < 0) {
    quotient = -quotient;
    remainder = -remainder;
  }
  return UniValue(UniValue::VNUM, strprintf("%s%d.%08d", amount < 0 ? "-" : "", quotient, remainder));
}
