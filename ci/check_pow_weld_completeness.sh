#!/usr/bin/env bash
# Checks that every PoW preimage field committing to proven block data or the chain link is welded
# to the block proof.
# For each field in MUST_WELD it requires a PW_OFF_<field> constant in prover/validity/src/header.rs
# and at least one pow_words[... PW_OFF_<field>] reference in the fold's canonicity.rs.
# A field with a waiver (waiver_reason) is reported but not checked.
# usage: check_pow_weld_completeness.sh [repo-root]
set -euo pipefail
ROOT="${1:-$(cd "$(dirname "$0")/.." && pwd)}"
HDR="$ROOT/prover/validity/src/header.rs"
CANON="$ROOT/prover/fold/specie-fold/src/canonicity.rs"
[ -f "$HDR" ] && [ -f "$CANON" ] || { echo "  MISSING source ($HDR / $CANON)"; exit 1; }

MUST_WELD="STATEROOT RINGROOT EXECROOT BRIDGEROOT BASEFEE NBITS HASHPREV PAYLOADROOT"


waiver_reason() {
  case "$1" in
    PAYLOADROOT) echo "light-client payload acceptance; repro: pipeline.rs [7u8;32]" ;;
    *) echo "" ;;
  esac
}

echo "== POW-WELD COMPLETENESS — every proven-data pow_words field welded in canonicity.rs =="
fail=0
for f in $MUST_WELD; do
  w=$(waiver_reason "$f")
  if [ -n "$w" ]; then
    printf "  WAIVED  PW_OFF_%-11s %s\n" "$f" "$w"
    continue
  fi
  has_const=$(grep -cE "pub const PW_OFF_${f}\b" "$HDR" || true)
  n_ref=$(grep -cE "pow_words\[[^]]*PW_OFF_${f}\b" "$CANON" || true)
  if [ "$has_const" -eq 0 ]; then
    echo "  FAIL    PW_OFF_$f — no constant in header.rs: a PoW-committed field with no offset ⇒ it cannot be, and is not, welded (unwelded-field hole)"; fail=1; continue
  fi
  if [ "$n_ref" -eq 0 ]; then
    echo "  FAIL    PW_OFF_$f — never referenced in canonicity.rs: the fold does not weld it (light-client hole)"; fail=1; continue
  fi
  printf "  OK      PW_OFF_%-11s welded (%s ref%s in canonicity.rs)\n" "$f" "$n_ref" "$([ "$n_ref" -eq 1 ] && echo '' || echo s)"
done

if [ $fail -eq 0 ]; then
  echo "==== pow-weld completeness: COMPLETE ===="
else
  echo "==== POW-WELD INCOMPLETE — weld the field in canonicity.rs, or classify it (DELIBERATELY_NATIVE / WAIVER) ===="
  exit 1
fi
