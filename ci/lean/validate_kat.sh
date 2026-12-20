#!/usr/bin/env bash
# Check one formal known-answer-test (KAT) harness and its generated inputs.
# Usage: validate_kat.sh <dig|accept|bridge|env|exec|payload|pow> [--print-manifest]
# `dig` checks agreement inside Lean; the other six compare values exported from production.
# Re-export is done by formal/kat/run_<name>.sh. The evaluator sources and vectors are read
# from each generator, and the expected success marker and counts are asserted below.
set -uo pipefail
cd "$(dirname "$0")/../.."
ROOT=$(pwd)
KD="formal/kat"

NAME="${1:-}"
case "$NAME" in
  dig)     KAT=DigKat;     GEN="$KD/gen_digkat.py";     OKN=11; MARK='AGREEMENT ON 9 CASES' ;;
  accept)  KAT=AcceptKat;  GEN="$KD/gen_acceptkat.py";  OKN=14; MARK='1/1 VALUES AGREE, 8/8 VERDICTS RECORDED' ;;
  bridge)  KAT=BridgeKat;  GEN="$KD/gen_bridgekat.py";  OKN=96; MARK='73/73 VALUES AGREE, 12/12 DISCRIMINATE, 10/10 RELATIONS KERNEL-CHECKED' ;;
  env)     KAT=EnvKat;     GEN="$KD/gen_envkat.py";     OKN=7;  MARK='6/6 CASES AGREE WITH PRODUCTION' ;;
  exec)    KAT=ExecKat;    GEN="$KD/gen_execkat.py";    OKN=47; MARK='42/42 VALUES AGREE, 5/5 DISCRIMINATE' ;;
  payload) KAT=PayloadKat; GEN="$KD/gen_payloadkat.py"; OKN=30; MARK='30/30 AGREE' ;;
  pow)     KAT=PowKat;     GEN="ci/lean/pow_kat_gen.py"; OKN=9; MARK='PoW fold: executed comparison + discrimination checks clean' ;;
  *) echo "usage: validate_kat.sh <dig|accept|bridge|env|exec|payload|pow> [--print-manifest]" >&2; exit 2 ;;
esac
KATF="$KD/$KAT.lean"
[ -f "$GEN" ]  || { echo "validate_kat.sh: no generator: $GEN" >&2; exit 2; }
[ -f "$KATF" ] || { echo "validate_kat.sh: no harness: $KATF" >&2; exit 2; }

SPL=$(grep -oE '_strip\("[A-Za-z0-9_]+\.lean"\)' "$GEN" | sed 's/_strip("//;s/")//' | sort -u)
VEC=$(grep -oE "['\"][a-z0-9_]+\.json['\"]" "$GEN" | tr -d "'\"" | sort -u)
COVERED=("$KATF" "$GEN" ci/lean/validate_kat.sh ci/lean/kat_theorems.py ci/lean/source_manifest.sh ci/lean/corpus_stamp.sh)
for f in $SPL $VEC; do
  if   [ -f "$KD/$f" ];          then COVERED+=("$KD/$f")
  elif [ -f "conformance/$f" ];  then COVERED+=("conformance/$f")
  fi
done

if [ "${2:-}" = "--print-manifest" ] || [ "${1:-}" = "--print-manifest" ]; then
  _pmraw=$(bash "$(dirname "$0")/source_manifest.sh" --stamp-only "${COVERED[@]}") \
    || { echo "validate_kat.sh($NAME): the covered-source manifest failed" >&2; exit 2; }
  _pm=$(printf '%s\n' "$_pmraw" | sed -n 1p)
  case "$_pm" in
    *[^0-9a-f]* | "") echo "validate_kat.sh($NAME): the manifest is not a sha256: '$_pm'" >&2; exit 2 ;;
  esac
  [ "${#_pm}" = 64 ] || { echo "validate_kat.sh($NAME): the manifest is ${#_pm} chars, not 64" >&2; exit 2; }
  printf '%s\n' "$_pm"
  exit 0
fi

RUN_ID="$(date -u +%Y%m%dT%H%M%SZ)-$$"
OUT="${SPECIE_KAT_OUT:-/tmp}/kat-$NAME-$RUN_ID"
LOG="$OUT/lane.log"
ALLOWED_SET='propext Classical.choice Quot.sound'
TIMEOUT="${SPECIE_KAT_TIMEOUT:-2400}"

fail=0
note() { printf '%s\n' "$*" | tee -a "$LOG"; }
bad()  { printf '  FAIL  %s\n' "$*" | tee -a "$LOG"; fail=$((fail + 1)); }

for f in "${COVERED[@]}"; do
  [ -f "$f" ] || { echo "validate_kat.sh($NAME): no such file: $f" >&2; exit 2; }
done
command -v lake >/dev/null 2>&1 || { echo "validate_kat.sh($NAME): lake not on PATH" >&2; exit 2; }
[ -d "$ROOT/formal/.lake/build/lib/lean/Specie" ] || {
  echo "validate_kat.sh($NAME): this clone has no built corpus — run 'lake build' in formal/ first" >&2; exit 2; }

mkdir -p "$(dirname "$OUT")" || exit 2
mkdir "$OUT" || { echo "validate_kat.sh($NAME): $OUT exists — refusing to reuse a run directory" >&2; exit 2; }
: > "$LOG"
note "RUN_ID=$RUN_ID"
note "HARNESS=$NAME ($KAT)"
note "OUT=$OUT"
note "  cov      derived: $(printf '%s ' "${COVERED[@]}" | sed "s|$KD/||g")"

_sfout=$(bash "$(dirname "$0")/source_manifest.sh" --selftest 2>&1) \
  || { echo "validate_kat.sh($NAME): the source-manifest selftest failed: $_sfout" >&2; exit 2; }
note "  ok    control manifest: $_sfout"
_man=$(bash "$(dirname "$0")/source_manifest.sh" "${COVERED[@]}") \
  || { echo "validate_kat.sh($NAME): the covered-source manifest failed" >&2; exit 2; }
EXP=$(printf '%s\n' "$_man" | sed -n 1p)
EXPDIRTY=$(printf '%s\n' "$_man" | sed -n 2p)
note "  exp      covered source manifest: ${EXP:0:16}"
[ -n "$EXPDIRTY" ] && note "  WARN     NOT this clone's HEAD, so this verdict covers UNCOMMITTED sources: $EXPDIRTY"
if [ -n "${SPECIE_KAT_EXP_SHA+set}" ]; then
  case "${SPECIE_KAT_EXP_SHA}" in
    *[^0-9a-f]* | "") echo "validate_kat.sh($NAME): SPECIE_KAT_EXP_SHA is set but is not a sha256" >&2; exit 2 ;;
  esac
  [ "${#SPECIE_KAT_EXP_SHA}" = 64 ] \
    || { echo "validate_kat.sh($NAME): SPECIE_KAT_EXP_SHA is ${#SPECIE_KAT_EXP_SHA} chars, not 64" >&2; exit 2; }
  [ "$EXP" = "$SPECIE_KAT_EXP_SHA" ] || {
    echo "validate_kat.sh($NAME): the covered sources are NOT the ones this run was asked to verify" >&2
    echo "  manifest ${EXP:0:16}, expected ${SPECIE_KAT_EXP_SHA:0:16}" >&2; exit 2; }
  note "  ok    the covered sources ARE the ones this run was asked to verify (${EXP:0:16})"
fi

if [ "$NAME" = pow ]; then
  if python3 -I ci/lean/pow_kat_gen.py --check >"$OUT/gen.out" 2>&1; then
    note "  ok    $KAT.lean is CURRENT for its vectors (pow_kat_gen.py --check)"
  else
    bad "$KAT.lean is STALE for its vectors — regenerate: python3 ci/lean/pow_kat_gen.py"
    sed -n '1,8p' "$OUT/gen.out" | tee -a "$LOG"
  fi
else
  regen="$OUT/regen"
  mkdir -p "$regen/formal/kat" "$regen/conformance" || exit 2
  cp "$GEN" "$regen/formal/kat/" || exit 2
  nconf=0
  for f in $SPL $VEC; do
    if [ -f "$KD/$f" ]; then cp "$KD/$f" "$regen/formal/kat/"
    elif [ -f "conformance/$f" ]; then cp "conformance/$f" "$regen/conformance/"; nconf=$((nconf+1))
    else bad "a generator input is in neither $KD nor conformance/: $f"; fi
  done
  gname=$(basename "$GEN")
  if ( cd "$regen/formal/kat" && python3 "$gname" >"$OUT/gen.out" 2>&1 ); then
    if [ -f "$regen/formal/kat/$KAT.lean" ] && cmp -s "$regen/formal/kat/$KAT.lean" "$ROOT/$KATF"; then
      note "  ok    $KAT.lean IS what $gname produces from the committed inputs ($nconf from conformance/)"
    else
      bad "$KAT.lean is NOT what $gname produces — hand-edited, or an input changed without regenerating"
    fi
  else
    bad "$gname failed in the reconstructed tree; see $OUT/gen.out"
    sed -n '1,12p' "$OUT/gen.out" | tee -a "$LOG"
  fi
fi

AUD="$OUT/audit.txt"
python3 -I ci/lean/kat_theorems.py "$KATF" > "$AUD" 2>"$OUT/audit.err"; arc=$?
nex=$(grep -c 'unnamed `example`' "$OUT/audit.err" 2>/dev/null || true); nex=${nex:-0}
case "$arc" in
  0) nthm=$(grep -c . "$AUD")
     note "  ok    audit list DERIVED: $nthm theorems${nex:+, $nex unnamed example(s) NOT auditable}" ;;
  4) nthm=0
     note "  ok    $KAT declares no theorems — a definitions-only harness, so there is nothing to audit" ;;
  *) bad "the audit list could not be derived (exit $arc): $(head -1 "$OUT/audit.err")"; nthm=0 ;;
esac

run="$OUT/${KAT}Audited.lean"
cp "$ROOT/$KATF" "$run"
if [ "$nthm" -gt 0 ]; then
  while IFS= read -r n; do [ -n "$n" ] && printf '#print axioms %s\n' "$n" >> "$run"; done < "$AUD"
fi
( cd "$ROOT/formal" && timeout "$TIMEOUT" lake env lean --tstack=8388608 --run "$run" ) > "$OUT/run.out" 2>&1
rc=$?
cat "$OUT/run.out" >> "$LOG"
if [ "$rc" != 0 ]; then
  bad "the $NAME harness did not complete (exit $rc)"
  sed -n '1,20p' "$OUT/run.out" | tee -a "$LOG"
else
  grep -qiE '^.*error' "$OUT/run.out" && bad "the $NAME harness reported an error"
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
      *sorryAx*) bad "sorryAx in the $NAME axiom report: $line" ;;
    esac
  done < "$OUT/run.out"
  if [ "$nthm" -gt 0 ]; then
    miss=0
    while IFS= read -r n; do
      [ -n "$n" ] || continue
      grep -q "'$n'" "$OUT/run.out" || { bad "the axiom report never mentions $n"; miss=$((miss+1)); }
      [ "$miss" -ge 5 ] && break
    done < "$AUD"
  fi
  grep -qF "$MARK" "$OUT/run.out" || bad "the agreement marker is absent: '$MARK'"
  nok=$(grep -c '^  ok' "$OUT/run.out")
  [ "$nok" = "$OKN" ] || bad "$nok ok-checks reported, expected $OKN — the harness changed shape"
  [ $fail -eq 0 ] && note "  ok    $nok checks, $nthm statements kernel-checked, allowed axioms only"
fi

note "----"
if [ $fail -eq 0 ]; then
  note "VERDICT: GREEN — the $NAME harness is GATED: $KAT.lean is what its generator produces from the"
  note "                committed vectors and evaluators, it runs clean with its own agreement marker and"
  note "                $OKN checks, and its $nthm theorems are on the allowed three axioms."
  note "                The claim each harness makes is in formal/kat/run_$NAME.sh and is not restated here."
  note "                NOT re-exported: the vectors are committed, as the two-block fixture is."
  [ -n "$EXPDIRTY" ] && note "                PROVENANCE: the covered sources were NOT this clone's HEAD: $EXPDIRTY"
  note "evidence retained at $OUT"
  exit 0
fi
note "VERDICT: RED — $fail check(s) failed; evidence retained at $OUT"
exit 1
