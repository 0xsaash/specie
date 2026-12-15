#!/usr/bin/env bash
# Check the two-block fixture in the Lean kernel: linkage, state and ring roots,
# difficulty, and exported identifiers.
# The fixture digest, the axiom report, and a parent-link mutation are checked here. The
# relation between a header and its PoW hash stays a separate hypothesis; this lane does not
# establish `ValidBlock`. With --print-manifest it prints the covered-source digest.
set -uo pipefail
cd "$(dirname "$0")/../.."
ROOT=$(pwd)

DATA="formal/instances/RefChainChainFixture.lean"
CHECK="formal/instances/RefChainChainCheck.lean"
COVERED=("$DATA" "$CHECK" ci/lean/kat_theorems.py \
         ci/lean/validate_refchain_chain.sh ci/lean/source_manifest.sh ci/lean/corpus_stamp.sh)

if [ "${1:-}" = "--print-manifest" ]; then
  _pmraw=$(bash "$(dirname "$0")/source_manifest.sh" --stamp-only "${COVERED[@]}") \
    || { echo "validate_refchain_chain.sh: the covered-source manifest failed" >&2; exit 2; }
  _pm=$(printf '%s\n' "$_pmraw" | sed -n 1p)
  case "$_pm" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_chain.sh: the manifest is not a sha256 digest: '$_pm'" >&2; exit 2 ;;
  esac
  [ "${#_pm}" = 64 ] || { echo "validate_refchain_chain.sh: the manifest is ${#_pm} chars, not 64" >&2; exit 2; }
  printf '%s\n' "$_pm"
  exit 0
fi
RUN_ID="$(date -u +%Y%m%dT%H%M%SZ)-$$"
OUT_PARENT="${SPECIE_REFCHAIN_OUT:-/tmp}"
OUT="$OUT_PARENT/refchainchain-$RUN_ID"
LOG="$OUT/lane.log"
ALLOWED_SET='propext Classical.choice Quot.sound'
EXPECTED_FILES=(formal/instances/RefChainChainCheck.lean)
EXPECTED=()
for _f in "${EXPECTED_FILES[@]}"; do
  _t=$(python3 -I ci/lean/kat_theorems.py "$_f" 2>/dev/null)
  [ -n "$_t" ] || { echo "$(basename "$0"): kat_theorems.py found no theorems in $_f -- the axiom audit would be vacuous there" >&2; exit 2; }
  while IFS= read -r _n; do [ -n "$_n" ] && EXPECTED+=("$_n"); done <<< "$_t"
done

fail=0
note() { printf '%s\n' "$*" | tee -a "$LOG"; }
bad()  { printf '  FAIL  %s\n' "$*" | tee -a "$LOG"; fail=$((fail + 1)); }

for f in "${COVERED[@]}"; do
  [ -f "$f" ] || { echo "validate_refchain_chain.sh: no such file: $f" >&2; exit 2; }
done
command -v lake >/dev/null 2>&1 || { echo "validate_refchain_chain.sh: lake not on PATH" >&2; exit 2; }

mkdir -p "$OUT_PARENT" || exit 2
mkdir "$OUT" || { echo "validate_refchain_chain.sh: $OUT exists — refusing to reuse a run directory" >&2; exit 2; }
: > "$LOG"
note "RUN_ID=$RUN_ID"
note "OUT=$OUT"

SRC=$(bash "$(dirname "$0")/corpus_stamp.sh") \
  || { echo "validate_refchain_chain.sh: the corpus stamp failed" >&2; exit 2; }
note "  src      formal/Specie corpus stamp: ${SRC:0:16}"

_sfout=$(bash "$(dirname "$0")/source_manifest.sh" --selftest 2>&1) \
  || { echo "validate_refchain_chain.sh: the source-manifest selftest failed: $_sfout" >&2; exit 2; }
note "  ok    control manifest: $_sfout"
_man=$(bash "$(dirname "$0")/source_manifest.sh" "${COVERED[@]}") \
  || { echo "validate_refchain_chain.sh: the covered-source manifest failed" >&2; exit 2; }
EXP=$(printf '%s\n' "$_man" | sed -n 1p)
EXPDIRTY=$(printf '%s\n' "$_man" | sed -n 2p)
note "  exp      covered source manifest: ${EXP:0:16}  (the files whose theorems this lane AUDITS)"
if [ -n "$EXPDIRTY" ]; then
  note "  WARN     NOT this clone's HEAD, so this verdict covers UNCOMMITTED sources: $EXPDIRTY"
fi
if [ -n "${SPECIE_REFCHAIN_EXP_SHA+set}" ]; then
  case "${SPECIE_REFCHAIN_EXP_SHA}" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_chain.sh: SPECIE_REFCHAIN_EXP_SHA is set but is not a sha256 digest" >&2; exit 2 ;;
  esac
  [ "${#SPECIE_REFCHAIN_EXP_SHA}" = 64 ] \
    || { echo "validate_refchain_chain.sh: SPECIE_REFCHAIN_EXP_SHA is ${#SPECIE_REFCHAIN_EXP_SHA} chars, not 64" >&2; exit 2; }
  if [ "$EXP" != "$SPECIE_REFCHAIN_EXP_SHA" ]; then
    echo "validate_refchain_chain.sh: the covered sources are NOT the ones this run was asked to verify" >&2
    echo "  manifest ${EXP:0:16}, expected ${SPECIE_REFCHAIN_EXP_SHA:0:16}" >&2
    exit 2
  fi
  note "  ok    the covered sources ARE the ones this run was asked to verify (${EXP:0:16})"
fi


have=$(sha256sum "$DATA" | cut -d' ' -f1)
want="${SPECIE_REFCHAIN_DATA_SHA:-}"
if [ -z "$want" ] && git -C "$ROOT" rev-parse --git-dir >/dev/null 2>&1; then
  want=$(git -C "$ROOT" show "HEAD:$DATA" 2>/dev/null | sha256sum | cut -d' ' -f1)
fi
if [ -z "$want" ]; then
  bad "cannot establish the expected digest for $DATA: not a git checkout and SPECIE_REFCHAIN_DATA_SHA unset"
elif [ "$have" != "$want" ]; then
  bad "$DATA is not the committed exporter output (have ${have:0:16}, want ${want:0:16})"
else
  note "  ok    fixture digest matches the committed exporter output (${have:0:16})"
fi

cat "$DATA" "$CHECK" > "$OUT/chain.lean"
( cd "$ROOT/formal" && lake env lean "$OUT/chain.lean" ) > "$OUT/check.out" 2>&1
rc=$?
note "  check exit=$rc"
[ "$rc" = 0 ] || { bad "the kernel check did not compile"; sed -n '1,20p' "$OUT/check.out" | tee -a "$LOG"; }

{ cat "$DATA" "$CHECK"
  for n in "${EXPECTED[@]}"; do echo "#print axioms $n"; done
} > "$OUT/axioms.lean"
( cd "$ROOT/formal" && lake env lean "$OUT/axioms.lean" ) > "$OUT/axioms.out" 2>&1
arc=$?
[ "$arc" = 0 ] || bad "the axiom report process exited $arc"
if [ ! -s "$OUT/axioms.out" ]; then
  bad "the axiom report is empty"
else
  cat "$OUT/axioms.out" >> "$LOG"
  while IFS= read -r line; do
    case "$line" in
      *"depends on axioms:"*)
        got="${line#*depends on axioms: }"; got="${got#[}"; got="${got%]}"
        IFS=',' read -r -a axs <<< "$got"
        for ax in "${axs[@]}"; do
          ax="$(printf '%s' "$ax" | tr -d '[:space:]')"
          [ -z "$ax" ] && continue
          case " $ALLOWED_SET " in *" $ax "*) ;; *) bad "axiom outside the allowed three ($ax): $line" ;; esac
        done ;;
      *sorryAx*) bad "sorryAx in the axiom report: $line" ;;
    esac
  done < "$OUT/axioms.out"
  for n in "${EXPECTED[@]}"; do
    grep -q "'$n'" "$OUT/axioms.out" || bad "the axiom report never mentions $n"
  done
fi

python3 - "$DATA" "$CHECK" "$OUT/mutant.lean" <<'PY'
import re, sys
data, check, out = open(sys.argv[1]).read(), open(sys.argv[2]).read(), sys.argv[3]
m = re.search(r'(def b1Header : List Nat := \[)(\d+), (\d+), (\d+), (\d+), (\d+),', data)
# byte index 4 is the first limb of the parent window; +1 mod 256 breaks the linkage and nothing else
b4 = (int(m.group(6)) + 1) % 256
data = data[:m.start(6)] + str(b4) + data[m.end(6):]
open(out, 'w').write(data + check)
PY
( cd "$ROOT/formal" && lake env lean "$OUT/mutant.lean" ) > "$OUT/mutant.out" 2>&1
mrc=$?
if [ "$mrc" = 0 ]; then
  bad "the mutation control COMPILED — a flipped parent byte must break the linkage theorem"
elif ! grep -qi 'decide' "$OUT/mutant.out"; then
  bad "the mutation control failed for the WRONG reason (no decide in its log)"
  sed -n '1,15p' "$OUT/mutant.out" >> "$LOG"
else
  note "  ok    mutation control: a flipped parent byte breaks the linkage"
fi

python3 - "$DATA" "$CHECK" "$OUT/mutant_pow.lean" <<'PY'
import re, sys
data, check, out = open(sys.argv[1]).read(), open(sys.argv[2]).read(), sys.argv[3]
m = re.search(r'def b1Id : List Nat := \[([^\]]*)\]', data)
vals = [v.strip() for v in m.group(1).replace('\n', ' ').split(',')]
assert len(vals) == 32, f"b1Id must be 32 bytes, got {len(vals)}"
vals[31] = '7'  # the most significant byte under the little-endian reading: no longer below 2^232
open(out, 'w').write(data[:m.start(1)] + ', '.join(vals) + data[m.end(1):] + check)
PY
( cd "$ROOT/formal" && lake env lean "$OUT/mutant_pow.lean" ) > "$OUT/mutant_pow.out" 2>&1
prc=$?
if [ "$prc" = 0 ]; then
  bad "the POW mutation control COMPILED — a nonzero top byte must break the below-target theorem"
elif ! grep -qi 'decide' "$OUT/mutant_pow.out"; then
  bad "the POW mutation control failed for the WRONG reason (no decide in its log)"
  sed -n '1,15p' "$OUT/mutant_pow.out" >> "$LOG"
else
  note "  ok    mutation control: a nonzero top identifier byte breaks the below-target theorem"
fi

note "----"
if [ $fail -eq 0 ]; then
  note "VERDICT: GREEN — the fixture's lengths, linkage, prescribed difficulty, state root, ring roots"
  note "                and both mined identifiers' below-target weight are kernel-checked from its own"
  note "                bytes. Identifier-to-hash and every ValidBlock obligation are NOT."
  note "evidence retained at $OUT"
  exit 0
fi
note "VERDICT: RED — $fail check(s) failed; evidence retained at $OUT"
exit 1
