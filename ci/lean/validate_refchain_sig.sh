#!/usr/bin/env bash
# Validation lane for the authorization (signature) model against production vectors.
# Lean proves evaluator-to-model agreement; the fixture tests one signed authorization and
# six deviations that must be rejected. This lane does not re-export vectors;
# `formal/kat/run_sig.sh` runs the production export.
# Usage: validate_refchain_sig.sh [--print-manifest]  (prints the covered-source sha256).
set -uo pipefail
cd "$(dirname "$0")/../.."
ROOT=$(pwd)

KAT="formal/kat"
SIGKAT="$KAT/SigKat.lean"
VECT="$KAT/sig_vectors.json"
GEN="$KAT/gen_sigkat.py"

COVERED=("$SIGKAT" "$VECT" "$GEN" \
         "$KAT/PermEval.lean" "$KAT/DigEval.lean" "$KAT/SigEval.lean" \
         ci/lean/validate_refchain_sig.sh ci/lean/source_manifest.sh ci/lean/corpus_stamp.sh)
RUN_ID="$(date -u +%Y%m%dT%H%M%SZ)-$$"

if [ "${1:-}" = "--print-manifest" ]; then
  _pmraw=$(bash "$(dirname "$0")/source_manifest.sh" --stamp-only "${COVERED[@]}") \
    || { echo "validate_refchain_sig.sh: the covered-source manifest failed" >&2; exit 2; }
  _pm=$(printf '%s\n' "$_pmraw" | sed -n 1p)
  case "$_pm" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_sig.sh: the manifest is not a sha256 digest: '$_pm'" >&2; exit 2 ;;
  esac
  [ "${#_pm}" = 64 ] \
    || { echo "validate_refchain_sig.sh: the manifest is ${#_pm} chars, not 64" >&2; exit 2; }
  printf '%s\n' "$_pm"
  exit 0
fi

OUT="${SPECIE_RefChainS_OUT:-/tmp}/refchainsig-$RUN_ID"
LOG="$OUT/lane.log"
ALLOWED_SET='propext Classical.choice Quot.sound'
AUDIT=(Specie.SigEval.wordsA_eq Specie.SigEval.digitsA_get Specie.SigEval.endsA_holds
       Specie.SigEval.leafA_holds Specie.SigEval.xnodeA_holds
       Specie.SigEval.nativeVerify_of_eval Specie.SigEval.nativeAtMsg_of_eval
       Specie.DigEval.signedWordsA_holds)
TIMEOUT="${SPECIE_SIG_TIMEOUT:-3600}"

fail=0
note() { printf '%s\n' "$*" | tee -a "$LOG"; }
bad()  { printf '  FAIL  %s\n' "$*" | tee -a "$LOG"; fail=$((fail + 1)); }

for f in "${COVERED[@]}"; do
  [ -f "$f" ] || { echo "validate_refchain_sig.sh: no such file: $f" >&2; exit 2; }
done
command -v lake >/dev/null 2>&1 || { echo "validate_refchain_sig.sh: lake not on PATH" >&2; exit 2; }
[ -d "$ROOT/formal/.lake/build/lib/lean/Specie" ] || {
  echo "validate_refchain_sig.sh: this clone has no built corpus — run 'lake build' in formal/ first" >&2; exit 2; }

mkdir -p "$(dirname "$OUT")" || exit 2
mkdir "$OUT" || { echo "validate_refchain_sig.sh: $OUT exists — refusing to reuse a run directory" >&2; exit 2; }
: > "$LOG"
note "RUN_ID=$RUN_ID"
note "OUT=$OUT"

if command -v sha256sum >/dev/null 2>&1; then _H=sha256sum; else _H="shasum -a 256"; fi
SRC=$(bash "$(dirname "$0")/corpus_stamp.sh") \
  || { echo "validate_refchain_sig.sh: the corpus stamp failed" >&2; exit 2; }
note "  src      formal/ source stamp: ${SRC:0:16}  (this verdict covers THIS tree and no other)"

_sfout=$(bash "$(dirname "$0")/source_manifest.sh" --selftest 2>&1) \
  || { echo "validate_refchain_sig.sh: the source-manifest selftest failed: $_sfout" >&2; exit 2; }
note "  ok    control manifest: $_sfout"
_man=$(bash "$(dirname "$0")/source_manifest.sh" "${COVERED[@]}") \
  || { echo "validate_refchain_sig.sh: the covered-source manifest failed" >&2; exit 2; }
EXP=$(printf '%s\n' "$_man" | sed -n 1p)
EXPDIRTY=$(printf '%s\n' "$_man" | sed -n 2p)
note "  exp      covered source manifest: ${EXP:0:16}"
if [ -n "$EXPDIRTY" ]; then
  note "  WARN     NOT this clone's HEAD, so this verdict covers UNCOMMITTED sources: $EXPDIRTY"
fi
if [ -n "${SPECIE_REFCHAIN_EXP_SHA+set}" ]; then
  case "${SPECIE_REFCHAIN_EXP_SHA}" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_sig.sh: SPECIE_REFCHAIN_EXP_SHA is set but is not a sha256 digest" >&2; exit 2 ;;
  esac
  [ "${#SPECIE_REFCHAIN_EXP_SHA}" = 64 ] \
    || { echo "validate_refchain_sig.sh: SPECIE_REFCHAIN_EXP_SHA is ${#SPECIE_REFCHAIN_EXP_SHA} chars, not 64" >&2; exit 2; }
  if [ "$EXP" != "$SPECIE_REFCHAIN_EXP_SHA" ]; then
    echo "validate_refchain_sig.sh: the covered sources are NOT the ones this run was asked to verify" >&2
    echo "  manifest ${EXP:0:16}, expected ${SPECIE_REFCHAIN_EXP_SHA:0:16}" >&2
    exit 2
  fi
  note "  ok    the covered sources ARE the ones this run was asked to verify (${EXP:0:16})"
fi

regen="$OUT/regen"
mkdir -p "$regen"
cp "$GEN" "$VECT" "$KAT/PermEval.lean" "$KAT/DigEval.lean" "$KAT/SigEval.lean" "$regen/" || exit 2
if ( cd "$regen" && python3 gen_sigkat.py >"$OUT/gen.out" 2>&1 ); then
  if cmp -s "$regen/SigKat.lean" "$ROOT/$SIGKAT"; then
    note "  ok    SigKat.lean IS what gen_sigkat.py produces from the committed vectors and evaluators"
  else
    bad "SigKat.lean is NOT what the generator produces — it was hand-edited, or an input changed without regenerating"
  fi
else
  bad "gen_sigkat.py failed; see $OUT/gen.out"
  sed -n '1,15p' "$OUT/gen.out" | tee -a "$LOG"
fi

run="$OUT/SigKatAudited.lean"
cp "$ROOT/$SIGKAT" "$run"
for n in "${AUDIT[@]}"; do printf '#print axioms %s\n' "$n" >> "$run"; done
( cd "$ROOT/formal" && timeout "$TIMEOUT" lake env lean --tstack=8388608 --run "$run" ) \
  > "$OUT/sig.out" 2>&1
rc=$?
cat "$OUT/sig.out" >> "$LOG"
if [ "$rc" != 0 ]; then
  bad "the harness run did not complete (exit $rc)"
  sed -n '1,20p' "$OUT/sig.out" | tee -a "$LOG"
else
  grep -qiE '^.*error' "$OUT/sig.out" && bad "the harness run reported an error"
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
      *sorryAx*) bad "sorryAx in the harness axiom report: $line" ;;
    esac
  done < "$OUT/sig.out"
  for n in "${AUDIT[@]}"; do
    grep -q "'$n'" "$OUT/sig.out" || bad "the axiom report never mentions $n"
  done

  grep -q "11/11 VALUES AGREE, 7/7 DISCRIMINATE" "$OUT/sig.out" \
    || bad "the agreement marker is absent — the run did not complete or a check mismatched"
  nok=$(grep -c '^  ok    ' "$OUT/sig.out")
  [ "$nok" = 18 ] || bad "$nok checks reported, expected 18 (11 value + 7 discrimination)"
  while IFS= read -r want; do
    grep -qF "$want" "$OUT/sig.out" || bad "the leg '$want' is absent from the run"
  done <<'LEGS'
the four domain tags
expand_seed_to_message
digits_from_message
compress_pk
the coin's OWNER
DECODED wire signature
LEGS
  [ $fail -eq 0 ] && note "  ok    $nok checks, ${#AUDIT[@]} statements kernel-checked, allowed axioms only"
fi

mut="$OUT/mut"
mkdir -p "$mut"
cp "$GEN" "$KAT/PermEval.lean" "$KAT/DigEval.lean" "$KAT/SigEval.lean" "$mut/" || exit 2
python3 -I - "$VECT" "$mut/sig_vectors.json" <<'PYV'
import json, sys
d = json.load(open(sys.argv[1]))
root = d['valid']['root']
assert isinstance(root, str) and len(root) > 8, f"the valid root is not a hex string: {root!r}"
# flip one hex digit of the exported XMSS root — the value the evaluator must reproduce
flip = {'0':'1'}.get(root[0], '0')
d['valid']['root'] = flip + root[1:]
assert d['valid']['root'] != root
json.dump(d, open(sys.argv[2], 'w'))
PYV
if [ $? != 0 ]; then
  bad "control vector_mut was not applied — the valid root could not be perturbed"
else
  if ( cd "$mut" && python3 gen_sigkat.py >"$OUT/mutgen.out" 2>&1 ); then
    ( cd "$ROOT/formal" && timeout "$TIMEOUT" lake env lean --tstack=8388608 --run "$mut/SigKat.lean" ) \
      > "$OUT/mut.out" 2>&1
    mrc=$?
    if [ "$mrc" = 0 ] && grep -q "11/11 VALUES AGREE, 7/7 DISCRIMINATE" "$OUT/mut.out"; then
      bad "control vector_mut: the harness AGREED with a perturbed XMSS root — its comparisons are vacuous"
    else
      note "  ok    control vector_mut: a one-digit change to the exported XMSS root breaks the agreement"
    fi
  else
    note "  ok    control vector_mut: gen_sigkat.py REFUSED the perturbed vectors (a stronger detection)"
  fi
fi

note "----"
if [ $fail -eq 0 ]; then
  note "VERDICT: GREEN — the wire signature is GATED. The array evaluator is PROVED to be the model"
  note "                (words, digits, endpoints, leaf, tree fold) and the adapter yields NativeVerify and"
  note "                NativeVerifyAtMsg — the predicate BlockEvidence.valid's signature leg instantiates."
  note "                AGAINST PRODUCTION, at these inputs: the four domain tags, and the expansion, 133"
  note "                digits, WOTS leaf and XMSS root of one really-signed authorization, that root being"
  note "                the coin's OWNER. Six single-field deviations each reproduce the root PRODUCTION"
  note "                recomputes and each DIFFERS from the owner, so a rejection is attributable."
  note "                NOT re-exported here: the vectors are committed, as the two-block fixture is;"
  note "                formal/kat/run_sig.sh is the cargo path that regenerates them."
  note "                NOT claimed: agreement for ALL signatures production accepts; that the AIR's trace"
  note "                cells are this witness; that the node's own verifier agrees."
  [ -n "$EXPDIRTY" ] && note "                PROVENANCE: the covered sources were NOT this clone's HEAD: $EXPDIRTY"
  note "evidence retained at $OUT"
  exit 0
fi
note "VERDICT: RED — $fail check(s) failed; evidence retained at $OUT"
exit 1
