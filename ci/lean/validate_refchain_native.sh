#!/usr/bin/env bash
# Check the fixture's native header mapping against the Lean corpus.
# Requires the fixture digest, the kernel and axiom checks, and mutations of layout, parent
# linkage, target, and height. Header identifiers matching their PoW hashes remain explicit
# hypotheses; no other `ValidBlock` field is discharged here.
# With --print-manifest it prints the covered-source digest.
set -uo pipefail
cd "$(dirname "$0")/../.."
ROOT=$(pwd)

PRE="formal/instances/RefChainNativePre.lean"
DATA="formal/instances/RefChainChainFixture.lean"
NAT="formal/instances/RefChainNative.lean"
COVERED=("$PRE" "$DATA" "$NAT" ci/lean/kat_theorems.py \
         ci/lean/validate_refchain_native.sh ci/lean/source_manifest.sh ci/lean/corpus_stamp.sh)

if [ "${1:-}" = "--print-manifest" ]; then
  _pmraw=$(bash "$(dirname "$0")/source_manifest.sh" --stamp-only "${COVERED[@]}") \
    || { echo "validate_refchain_native.sh: the covered-source manifest failed" >&2; exit 2; }
  _pm=$(printf '%s\n' "$_pmraw" | sed -n 1p)
  case "$_pm" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_native.sh: the manifest is not a sha256 digest: '$_pm'" >&2; exit 2 ;;
  esac
  [ "${#_pm}" = 64 ] || { echo "validate_refchain_native.sh: the manifest is ${#_pm} chars, not 64" >&2; exit 2; }
  printf '%s\n' "$_pm"
  exit 0
fi
RUN_ID="$(date -u +%Y%m%dT%H%M%SZ)-$$"
OUT_PARENT="${SPECIE_RefChainN_OUT:-/tmp}"
OUT="$OUT_PARENT/refchainnative-$RUN_ID"
LOG="$OUT/lane.log"
ALLOWED_SET='propext Classical.choice Quot.sound'
EXPECTED_FILES=(formal/instances/RefChainNative.lean)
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
  [ -f "$f" ] || { echo "validate_refchain_native.sh: no such file: $f" >&2; exit 2; }
done
command -v lake >/dev/null 2>&1 || { echo "validate_refchain_native.sh: lake not on PATH" >&2; exit 2; }
[ -d "$ROOT/formal/.lake/build/lib/lean/Specie" ] || {
  echo "validate_refchain_native.sh: this clone has no built corpus — run 'lake build' in formal/ first" >&2; exit 2; }

mkdir -p "$OUT_PARENT" || exit 2
mkdir "$OUT" || { echo "validate_refchain_native.sh: $OUT exists — refusing to reuse a run directory" >&2; exit 2; }
: > "$LOG"
note "RUN_ID=$RUN_ID"
note "OUT=$OUT"

_sfout=$(bash "$(dirname "$0")/source_manifest.sh" --selftest 2>&1) \
  || { echo "validate_refchain_native.sh: the source-manifest selftest failed: $_sfout" >&2; exit 2; }
note "  ok    control manifest: $_sfout"
_man=$(bash "$(dirname "$0")/source_manifest.sh" "${COVERED[@]}") \
  || { echo "validate_refchain_native.sh: the covered-source manifest failed" >&2; exit 2; }
EXP=$(printf '%s\n' "$_man" | sed -n 1p)
EXPDIRTY=$(printf '%s\n' "$_man" | sed -n 2p)
note "  exp      covered source manifest: ${EXP:0:16}  (the files whose theorems this lane AUDITS)"
if [ -n "$EXPDIRTY" ]; then
  note "  WARN     NOT this clone's HEAD, so this verdict covers UNCOMMITTED sources: $EXPDIRTY"
fi
if [ -n "${SPECIE_REFCHAIN_EXP_SHA+set}" ]; then
  case "${SPECIE_REFCHAIN_EXP_SHA}" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_native.sh: SPECIE_REFCHAIN_EXP_SHA is set but is not a sha256 digest" >&2; exit 2 ;;
  esac
  [ "${#SPECIE_REFCHAIN_EXP_SHA}" = 64 ] \
    || { echo "validate_refchain_native.sh: SPECIE_REFCHAIN_EXP_SHA is ${#SPECIE_REFCHAIN_EXP_SHA} chars, not 64" >&2; exit 2; }
  if [ "$EXP" != "$SPECIE_REFCHAIN_EXP_SHA" ]; then
    echo "validate_refchain_native.sh: the covered sources are NOT the ones this run was asked to verify" >&2
    echo "  manifest ${EXP:0:16}, expected ${SPECIE_REFCHAIN_EXP_SHA:0:16}" >&2
    exit 2
  fi
  note "  ok    the covered sources ARE the ones this run was asked to verify (${EXP:0:16})"
fi


if command -v sha256sum >/dev/null 2>&1; then _H=sha256sum; else _H="shasum -a 256"; fi
SRC=$(bash "$(dirname "$0")/corpus_stamp.sh") \
  || { echo "validate_refchain_native.sh: the corpus stamp failed" >&2; exit 2; }
note "  src      formal/ source stamp: ${SRC:0:16}  (this verdict covers THIS tree and no other)"

have=$($_H "$DATA" | cut -d' ' -f1)
want="${SPECIE_REFCHAIN_DATA_SHA:-}"
if [ -z "$want" ] && git -C "$ROOT" rev-parse --git-dir >/dev/null 2>&1; then
  want=$(git -C "$ROOT" show "HEAD:$DATA" 2>/dev/null | $_H | cut -d' ' -f1)
fi
if [ -z "$want" ]; then
  bad "cannot establish the expected digest for $DATA: not a git checkout and SPECIE_REFCHAIN_DATA_SHA unset"
elif [ "$have" != "$want" ]; then
  bad "$DATA is not the committed exporter output (have ${have:0:16}, want ${want:0:16})"
else
  note "  ok    fixture digest matches the committed exporter output (${have:0:16})"
fi

mk() { cat "$PRE" "$1" "$2" > "$3"; }
runlean() { ( cd "$ROOT/formal" && lake env lean "$1" ) > "$2" 2>&1; return $?; }

mk "$DATA" "$NAT" "$OUT/native.lean"
runlean "$OUT/native.lean" "$OUT/native.out"
rc=$?
note "  check exit=$rc"
[ "$rc" = 0 ] || { bad "the kernel check did not compile"; sed -n '1,20p' "$OUT/native.out" | tee -a "$LOG"; }

{ cat "$PRE" "$DATA" "$NAT"
  for n in "${EXPECTED[@]}"; do echo "#print axioms $n"; done
} > "$OUT/axioms.lean"
runlean "$OUT/axioms.lean" "$OUT/axioms.out"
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

control() {
  local name="$1" file="$2" claim="$3"
  runlean "$file" "$OUT/$name.out"
  local mrc=$?
  if [ "$mrc" = 0 ]; then
    bad "control $name COMPILED — $claim"
  elif ! grep -qiE 'decide|rewrite|unsolved|type mismatch|rfl' "$OUT/$name.out"; then
    bad "control $name failed for the WRONG reason (no proof failure in its log)"
    sed -n '1,15p' "$OUT/$name.out" >> "$LOG"
  else
    note "  ok    control $name: $claim"
  fi
}

python3 - "$DATA" "$OUT/mut_parent_data.lean" <<'PYX'
import re, sys
data = open(sys.argv[1]).read()
m = re.search(r'(def b1Header : List Nat := \[)([^\]]*)\]', data)
vals = [v.strip() for v in m.group(2).replace('\n', ' ').split(',')]
assert len(vals) == 292, f"b1Header must be 292 bytes, got {len(vals)}"
vals[4] = str((int(vals[4]) + 1) % 256)   # hashPrevBlock@4 — the parent link
open(sys.argv[2], 'w').write(data[:m.start(2)] + ', '.join(vals) + data[m.end(2):])
PYX
mk "$OUT/mut_parent_data.lean" "$NAT" "$OUT/mut_parent.lean"
control mut_parent "$OUT/mut_parent.lean" "a flipped parent-window byte breaks the chain-link theorem"

sed 's|ringRoot     := (h.drop 140).take 48|ringRoot     := (h.drop 141).take 48|' "$NAT" > "$OUT/mut_off_nat.lean"
if ! grep -q 'h.drop 141' "$OUT/mut_off_nat.lean"; then
  bad "control mut_off was not applied — the ringRoot offset line did not match"
else
  mk "$DATA" "$OUT/mut_off_nat.lean" "$OUT/mut_off.lean"
  control mut_off "$OUT/mut_off.lean" "a perturbed field offset breaks serializePrefix round-trip"
fi

python3 - "$DATA" "$OUT/mut_id_data.lean" <<'PYX'
import re, sys
data = open(sys.argv[1]).read()
m = re.search(r'(def b1Id : List Nat := \[)([^\]]*)\]', data)
vals = [v.strip() for v in m.group(2).replace('\n', ' ').split(',')]
assert len(vals) == 32, f"b1Id must be 32 bytes, got {len(vals)}"
vals[31] = '7'   # the most significant byte under the little-endian reading
open(sys.argv[2], 'w').write(data[:m.start(2)] + ', '.join(vals) + data[m.end(2):])
PYX
mk "$OUT/mut_id_data.lean" "$NAT" "$OUT/mut_id.lean"
control mut_id "$OUT/mut_id.lean" "a raised identifier byte breaks the meetsTarget comparison"

sed 's|def b1Hdr : Header := modelOfRaw b1Raw 1|def b1Hdr : Header := modelOfRaw b1Raw 2|' "$NAT" > "$OUT/mut_h_nat.lean"
if ! grep -q 'modelOfRaw b1Raw 2' "$OUT/mut_h_nat.lean"; then
  bad "control mut_height was not applied — the b1Hdr definition did not match"
else
  mk "$DATA" "$OUT/mut_h_nat.lean" "$OUT/mut_height.lean"
  control mut_height "$OUT/mut_height.lean" "a wrong model height breaks the height step"
fi

note "----"
if [ $fail -eq 0 ]; then
  note "VERDICT: GREEN — the fixture's three headers are RawHeaders that re-serialize to their exported"
  note "                bytes, are well-formed, and map to formal Headers at heights 0/1/2; the nBits"
  note "                decode and the deployed target comparison are kernel-checked, with genesis as the"
  note "                negative control. Identifier-to-hash is an explicit hypothesis, not assumed."
  note "evidence retained at $OUT"
  exit 0
fi
note "VERDICT: RED — $fail check(s) failed; evidence retained at $OUT"
exit 1
