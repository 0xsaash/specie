#!/usr/bin/env bash
# Tripwire against truncating a width-24 Word (48 bytes, 12 uint32 limbs) to 8 limbs.
# Greps first-party node/src (excluding the vendored shell and word_codec.h) for 8-limb uint32
# buffers, hand-rolled times-four limb strides over a single-letter index, and '< 8' loops over
# limb arrays. Conversions belong in specie::ledger::WordFromBytes / WordToBytes.
# It is a text grep, so a comment that spells out such a stride also trips it.
# Exits non-zero if any pattern matches.
set -uo pipefail
cd "$(dirname "$0")/.."

# Out of scope: the vendored shell (e.g. SHA-256 state[8]) and word_codec.h,
# the one place allowed to loop over limbs.
SCOPE=('node/src' ':!node/src/bitcoin_shell' ':!node/src/ledger/word_codec.h')
fail=0

if git grep -nP 'uint32_t\s+\w+\s*\[8\]|std::array\s*<\s*uint32_t\s*,\s*8\s*>' -- "${SCOPE[@]}"; then
  echo "^ TRIPWIRE FAIL: 8-limb uint32 buffer in first-party src — a width-24 Word is 12 limbs."
  echo "  Use specie::ledger::WordFromBytes / WordToBytes (node/src/ledger/word_codec.h)."
  fail=1
fi

if git grep -nP '(?<![0-9A-Za-z_])(4\s*\*\s*[A-Za-z](?![A-Za-z0-9_])|(?<![A-Za-z0-9_])[A-Za-z]\s*\*\s*4(?![0-9]))' -- "${SCOPE[@]}"; then
  echo "^ TRIPWIRE FAIL: hand-rolled Word limb-stride (times-four over a single-letter index) outside"
  echo "  node/src/ledger/word_codec.h."
  echo "  Route the conversion through specie::ledger::WordFromBytes / WordToBytes."
  fail=1
fi

if git grep -nP 'for\s*\([^;]*;\s*\w+\s*<\s*8\s*;.*(commitment|owner|salt|limb|\bw\[|\bo\[)' -- "${SCOPE[@]}"; then
  echo "^ TRIPWIRE FAIL: a truncating < 8 loop over a Word limb array — width-24 Words are 12 limbs."
  fail=1
fi

if [ "$fail" = 0 ]; then
  echo "word-width tripwire: OK — no 8-limb buffers, no times-four stride over a single-letter index,"
echo "  no <8 limb loop. A stride over a longer name (idx, limb) is still not matched: see the note"
echo "  on the pattern for why widening further would flag ordinary arithmetic."
fi
exit $fail
