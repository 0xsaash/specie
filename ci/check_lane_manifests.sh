#!/usr/bin/env bash
# Gate: check each formal lane's `--print-manifest` against its actual inputs.
#
# A lane manifest lists the files whose bytes determine the lane's stamp. This gate checks digest
# format, distinctness across lanes, self-coverage, source coverage and the cross-lane dependency
# map. It mutates tracked files to test whether the lane stamps change, then restores them and
# compares every touched file, so it takes a lock and must not run twice at once.
#
# Usage: check_lane_manifests.sh [--selftest]
# --selftest perturbs the tree once per part and requires each part to fail for its own reason.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

if [ "${1:-}" = "--selftest" ]; then
  echo "=== check_lane_manifests.sh --selftest: every part must catch its own perturbation ==="
  sfail=0
  SB="$(mktemp -d "${TMPDIR:-/tmp}/lane-manifest-selftest.XXXXXX")" || exit 2
  trap '[ -f "$SB/target" ] && cp "$SB/p.bak" "$(cat "$SB/target")" 2>/dev/null; rm -rf "$SB"' EXIT

  sf_case() {
    local name="$1" parts="$2" f="$3" old="$4" new="$5" want="$6" out rc
    cp "$f" "$SB/p.bak" || { echo "  FAIL $name: could not back up $f"; sfail=$((sfail + 1)); return; }
    printf '%s' "$f" > "$SB/target"
    if ! python3 -I -c '
import sys, pathlib
p = pathlib.Path(sys.argv[1]); s = p.read_text()
if s.count(sys.argv[2]) != 1:
    raise SystemExit("the perturbation anchor matched %d times" % s.count(sys.argv[2]))
p.write_text(s.replace(sys.argv[2], sys.argv[3], 1))
' "$f" "$old" "$new"; then
      echo "  FAIL $name: the perturbation did not apply — this case tested NOTHING"
      sfail=$((sfail + 1)); cp "$SB/p.bak" "$f"; rm -f "$SB/target"; return
    fi
    out="$(LANE_MANIFEST_PARTS="$parts" bash "$0" 2>&1)"; rc=$?
    cp "$SB/p.bak" "$f"
    if ! cmp -s "$SB/p.bak" "$f"; then
      echo "  FAIL $name: $f did not come back byte-identical — CHECK THE TREE"
      sfail=$((sfail + 1)); rm -f "$SB/target"; return
    fi
    rm -f "$SB/target" "$SB/p.bak"
    if [ "$rc" = 0 ]; then
      echo "  FAIL $name: the gate stayed GREEN under the perturbation"
      sfail=$((sfail + 1))
    elif ! printf '%s\n' "$out" | grep -qF -- "$want"; then
      echo "  FAIL $name: the gate went red, but not for this reason (wanted: $want)"
      printf '%s\n' "$out" | grep -E '^  FAIL' | sed 's/^/        /'
      sfail=$((sfail + 1))
    else
      echo "  ok   $name"
    fi
  }

  sf_case "part 3 catches a lane that does not stamp its own script" 3 \
    ci/lean/validate_refchain_chain.sh \
    'ci/lean/validate_refchain_chain.sh ci/lean/source_manifest.sh ci/lean/corpus_stamp.sh)' \
    'ci/lean/source_manifest.sh ci/lean/corpus_stamp.sh)' \
    "refchain_chain: editing ci/lean/validate_refchain_chain.sh does NOT move its stamp"

  sf_case "part 4 catches an input that fell out of COVERED" 4 \
    ci/lean/validate_refchain_chain.sh \
    'COVERED=("$DATA" "$CHECK" ci/lean/kat_theorems.py' \
    'COVERED=("$DATA" ci/lean/kat_theorems.py' \
    "refchain_chain: reads these and does NOT stamp them: formal/instances/RefChainChainCheck.lean"

  sf_case "part 5 catches a lane that GAINED a dependency" 5 \
    ci/lean/validate_refchain_chain.sh \
    'COVERED=("$DATA" "$CHECK" ci/lean/kat_theorems.py' \
    'COVERED=("$DATA" "$CHECK" formal/instances/RefChainChain130.lean ci/lean/kat_theorems.py' \
    "GAINED: refchain_chain"

  sf_case "part 5 catches a lane that LOST a dependency" 5 \
    ci/lean/validate_refchain_sig.sh \
    $'\n         "$KAT/PermEval.lean"' $'\n        ' \
    "LOST:   refchain_sig"

  sf_case "part 6 catches an in-run pin that stopped comparing" 6 \
    ci/lean/validate_refchain_chain.sh \
    'if [ "$EXP" != "$SPECIE_REFCHAIN_EXP_SHA" ]; then' \
    'if false; then' \
    "refchain_chain: a MISMATCHED SPECIE_REFCHAIN_EXP_SHA did not stop the run"

  sf_case "part 7 catches a corpus stamp that stopped moving" 7 \
    ci/lean/corpus_stamp.sh \
    'corpus_files | LC_ALL=C sort -u \' \
    'printf "%s\\n" formal/Specie.lean | LC_ALL=C sort -u \' \
    "did NOT move the corpus stamp"

  sf_case "part 8 catches a closure that is no longer transitive" 8 \
    ci/lean/corpus_closure.py \
    'for dep in IMPORT.findall(p.read_text(encoding="utf-8", errors="ignore")):' \
    'for dep in []:' \
    "closure is blind to a transitive import"

  sf_case "part 8 catches a closure that swallows the whole corpus" 8 \
    ci/lean/corpus_closure.py \
    'todo = sorted(roots_of(root, files))' \
    'todo = sorted(roots_of(root, files)) + ["Specie"]' \
    "closure is the whole corpus"

  sf_case "part 2 catches a manifest helper that returns a constant" 12 \
    ci/lean/source_manifest.sh \
    "printf '%s\n' \"\$@\" | LC_ALL=C sort -u | ( cd \"\$ROOT\" && xargs \$_H ) | \$_H | cut -d' ' -f1" \
    "echo 1111111111111111111111111111111111111111111111111111111111111111" \
    "only 1 distinct stamps across"

  echo
  if [ "$sfail" = 0 ]; then
    echo "==== lane manifests SELFTEST: ok — every part caught its own perturbation ===="
    exit 0
  fi
  echo "==== lane manifests SELFTEST: $sfail case(s) did not bite ===="
  exit 1
fi

fail=0
ok()  { printf '  ok   %s\n' "$*"; }
bad() { printf '  FAIL %s\n' "$*"; fail=$((fail + 1)); }

BARE_PATH=/usr/bin:/bin:/usr/sbin:/sbin

PARTS="${LANE_MANIFEST_PARTS:-12345678}"
want_part() { case "$PARTS" in *"$1"*) return 0 ;; esac; return 1; }

if command -v sha256sum >/dev/null 2>&1; then _H=sha256sum; else _H="shasum -a 256"; fi

LOCKDIR="${LANE_MANIFEST_LOCK:-${TMPDIR:-/tmp}/lane-manifest.lock}"
TOOK_LOCK=0
if [ -z "${LANE_MANIFEST_LOCK_HELD:-}" ]; then
  if ! mkdir "$LOCKDIR" 2>/dev/null; then
    echo "check_lane_manifests.sh: another instance holds $LOCKDIR" >&2
    echo "  This gate mutates tracked files in place, so two runs would restore each other's" >&2
    echo "  perturbations and leave the tree wrong. Wait for it, or remove the directory if no" >&2
    echo "  run is live: $(cat "$LOCKDIR/owner" 2>/dev/null || echo 'no owner recorded')" >&2
    exit 2
  fi
  printf 'pid %s on %s at %s\n' "$$" "$(hostname)" "$(date -u +%Y-%m-%dT%H:%M:%SZ)" > "$LOCKDIR/owner"
  TOOK_LOCK=1
  export LANE_MANIFEST_LOCK_HELD=1
fi

BK="$(mktemp -d "${TMPDIR:-/tmp}/lane-manifest-backups.XXXXXX")" || exit 2
: > "$BK/digests.tsv"
TOUCHED=()
restore_all() {
  local f b st=0
  for f in "${TOUCHED[@]:-}"; do
    [ -n "$f" ] || continue
    b="$BK/$(printf '%s' "$f" | tr / _)"
    [ -f "$b" ] || continue
    cp "$b" "$f" || st=1
  done
  return $st
}
release_lock() { [ "$TOOK_LOCK" = 1 ] && { rm -f "$LOCKDIR/owner"; rmdir "$LOCKDIR" 2>/dev/null; }; return 0; }
trap 'restore_all || echo "  FAIL could not restore a mutated file — CHECK THE TREE: $BK" >&2; rm -rf "$BK"; release_lock' EXIT

mutate() {
  local f="$1" b="$BK/$(printf '%s' "$1" | tr / _)"
  [ -f "$f" ] || { bad "mutate: no such file: $f"; return 1; }
  [ -f "$b" ] && { bad "mutate: a backup of $f already exists — refusing to overwrite it"; return 1; }
  cp "$f" "$b" || { bad "mutate: could not back up $f"; return 1; }
  grep -q "	$f\$" "$BK/digests.tsv" 2>/dev/null \
    || printf '%s\t%s\n' "$($_H "$f" | cut -d" " -f1)" "$f" >> "$BK/digests.tsv"
  TOUCHED+=("$f")
  printf '\n# lane-manifest gate: one appended line, removed immediately\n' >> "$f"
}
unmutate() {
  local f="$1" b="$BK/$(printf '%s' "$1" | tr / _)"
  cp "$b" "$f" || { bad "unmutate: could not restore $f"; return 1; }
  cmp -s "$b" "$f" || { bad "unmutate: $f did not come back byte-identical"; return 1; }
  rm -f "$b"
}

LANE_NAME=(); LANE_CMD=()
add_lane() { LANE_NAME+=("$1"); shift; LANE_CMD+=("$*"); }
for l in chain native pow prim block complete parent ring sig tx tip \
         tip_two_coinbase_outputs tip_three_output_spend tip_register tip_two_matured_coins tip_lock tip_release; do
  add_lane "refchain_$l" "ci/lean/validate_refchain_$l.sh"
done
add_lane w24_trace ci/lean/validate_work24_trace.sh
add_lane refchain_regtest_tip ci/lean/validate_refchain_regtest_tip.sh
for k in dig accept bridge env exec payload pow; do
  add_lane "kat:$k" "ci/lean/validate_kat.sh $k"
done

stamp() {
  # shellcheck disable=SC2086
  env PATH="$BARE_PATH" bash ${LANE_CMD[$1]} --print-manifest 2>/dev/null
}

want_part 1 && echo "=== 1. every lane answers --print-manifest, with no lake on PATH ==="
BASE=()
for i in "${!LANE_NAME[@]}"; do
  s="$(stamp "$i")"; rc=$?
  BASE+=("$s")
  want_part 1 || continue
  if [ "$rc" != 0 ]; then
    bad "${LANE_NAME[$i]}: --print-manifest exited $rc"
  elif [ "$(printf '%s\n' "$s" | wc -l | tr -d ' ')" != 1 ]; then
    bad "${LANE_NAME[$i]}: --print-manifest printed $(printf '%s\n' "$s" | wc -l | tr -d ' ') lines, not 1"
  else
    case "$s" in
      *[^0-9a-f]* | "") bad "${LANE_NAME[$i]}: not a lowercase sha256 digest: '$s'" ;;
      *) [ "${#s}" = 64 ] && ok "${LANE_NAME[$i]}  ${s:0:16}" \
           || bad "${LANE_NAME[$i]}: ${#s} chars, not 64" ;;
    esac
  fi
done
want_part 1 && echo "  ..   ${#LANE_NAME[@]} lane instances"

if want_part 2; then
echo "=== 2. the stamps are distinct — a constant would have passed part 1 ==="
_u=$(printf '%s\n' "${BASE[@]}" | LC_ALL=C sort -u | grep -c . )
if [ "$_u" = "${#LANE_NAME[@]}" ]; then
  ok "all ${#LANE_NAME[@]} stamps differ"
else
  bad "only $_u distinct stamps across ${#LANE_NAME[@]} lanes — some lanes share a covered set, or the helper is not hashing the arguments"
  printf '%s\n' "${BASE[@]}" | LC_ALL=C sort | uniq -d | while read -r d; do
    echo "       duplicated: ${d:0:16}"
  done
fi
fi

moved() {
  [ "$(stamp "$1")" != "${BASE[$1]}" ]
}

if want_part 3; then
echo "=== 3. self-coverage: the lane script and the manifest helper are inside the stamp ==="
for i in "${!LANE_NAME[@]}"; do
  scr="${LANE_CMD[$i]%% *}"
  mutate "$scr" || continue
  if moved "$i"; then ok "${LANE_NAME[$i]}: its own script moves its stamp"
  else bad "${LANE_NAME[$i]}: editing $scr does NOT move its stamp — a verdict could be attributed to a lane whose own bytes had since changed"; fi
  unmutate "$scr"
done
mutate ci/lean/source_manifest.sh || bad "could not mutate the manifest helper"
_nm=""
for i in "${!LANE_NAME[@]}"; do moved "$i" || _nm="$_nm ${LANE_NAME[$i]}"; done
unmutate ci/lean/source_manifest.sh
[ -z "$_nm" ] && ok "the manifest helper moves all ${#LANE_NAME[@]} stamps" \
              || bad "the manifest helper does NOT move:$_nm"
fi

EXCEPT=(
  "kat:dig ci/lean/pow_kat_gen.py"
  "kat:accept ci/lean/pow_kat_gen.py"
  "kat:bridge ci/lean/pow_kat_gen.py"
  "kat:env ci/lean/pow_kat_gen.py"
  "kat:exec ci/lean/pow_kat_gen.py"
  "kat:payload ci/lean/pow_kat_gen.py"
  "refchain_native formal/Specie.lean"
  "refchain_pow formal/Specie.lean"
  "refchain_prim formal/Specie.lean"
  "refchain_block formal/Specie.lean"
  "refchain_parent formal/Specie.lean"
  "refchain_ring formal/Specie.lean"
  "refchain_sig formal/Specie.lean"
  "refchain_tx formal/Specie.lean"
  "refchain_pow formal/kat/run_pow.sh"
  "refchain_sig formal/kat/run_sig.sh"
)
excepted() { case " ${EXCEPT[*]} " in *" $1 $2 "*) return 0 ;; esac; return 1; }

if want_part 4; then
echo "=== 4. completeness: every repo path the lane's CODE names is inside its stamp ==="
for i in "${!LANE_NAME[@]}"; do
  scr="${LANE_CMD[$i]%% *}"
  mentions=$(grep -vE '^[[:space:]]*#' "$scr" \
    | grep -oE '(formal|ci|prover|conformance|tools)/[A-Za-z0-9_./-]+\.(lean|py|sh|json|rs)' \
    | LC_ALL=C sort -u)
  miss=""; skipped=0; checked=0
  for m in $mentions; do
    [ -f "$m" ] || continue
    if excepted "${LANE_NAME[$i]}" "$m"; then skipped=$((skipped + 1)); continue; fi
    mutate "$m" || continue
    checked=$((checked + 1))
    moved "$i" || miss="$miss $m"
    unmutate "$m"
  done
  if [ -z "$miss" ]; then
    ok "${LANE_NAME[$i]}: $checked named input(s) all inside the stamp$([ "$skipped" -gt 0 ] && printf ', %s excepted' "$skipped")"
  else
    bad "${LANE_NAME[$i]}: reads these and does NOT stamp them:$miss"
  fi
done
fi

MAP=(
"ci/lean/corpus_stamp.sh|refchain_chain refchain_native refchain_pow refchain_prim refchain_block refchain_complete refchain_parent refchain_ring refchain_sig refchain_tx refchain_tip refchain_tip_two_coinbase_outputs refchain_tip_three_output_spend refchain_tip_register refchain_tip_two_matured_coins refchain_tip_lock refchain_tip_release w24_trace refchain_regtest_tip kat:dig kat:accept kat:bridge kat:env kat:exec kat:payload kat:pow"
"ci/lean/source_manifest.sh|refchain_chain refchain_native refchain_pow refchain_prim refchain_block refchain_complete refchain_parent refchain_ring refchain_sig refchain_tx refchain_tip refchain_tip_two_coinbase_outputs refchain_tip_three_output_spend refchain_tip_register refchain_tip_two_matured_coins refchain_tip_lock refchain_tip_release w24_trace refchain_regtest_tip kat:dig kat:accept kat:bridge kat:env kat:exec kat:payload kat:pow"
"formal/instances/RefChainChainFixture.lean|refchain_chain refchain_native refchain_pow refchain_prim refchain_block refchain_complete refchain_parent refchain_ring refchain_tip refchain_tip_two_coinbase_outputs refchain_tip_three_output_spend refchain_tip_register refchain_tip_two_matured_coins refchain_tip_lock refchain_tip_release refchain_regtest_tip"
"formal/instances/RefChainNative.lean|refchain_native refchain_pow refchain_prim refchain_block refchain_complete refchain_parent refchain_ring refchain_tip refchain_tip_two_coinbase_outputs refchain_tip_three_output_spend refchain_tip_register refchain_tip_two_matured_coins refchain_tip_lock refchain_tip_release refchain_regtest_tip"
"formal/kat/PermEval.lean|refchain_pow refchain_prim refchain_block refchain_complete refchain_parent refchain_ring refchain_sig refchain_tx refchain_tip refchain_tip_two_coinbase_outputs refchain_tip_three_output_spend refchain_tip_register refchain_tip_two_matured_coins refchain_tip_lock refchain_tip_release refchain_regtest_tip kat:dig kat:accept kat:bridge kat:exec"
"ci/lean/kat_theorems.py|refchain_chain refchain_native refchain_pow refchain_prim refchain_block refchain_complete refchain_parent refchain_ring refchain_tx refchain_tip refchain_tip_two_coinbase_outputs refchain_tip_three_output_spend refchain_tip_register refchain_tip_two_matured_coins refchain_tip_lock refchain_tip_release refchain_regtest_tip kat:dig kat:accept kat:bridge kat:env kat:exec kat:payload kat:pow"
"formal/instances/RefChainChain130.lean|refchain_tip refchain_tip_two_coinbase_outputs refchain_tip_three_output_spend refchain_tip_register refchain_tip_lock refchain_tip_release"
"formal/instances/RefChainComplete.lean|refchain_complete"
"formal/instances/RefChainCompleteTip.lean|refchain_tip refchain_tip_two_coinbase_outputs refchain_tip_three_output_spend refchain_tip_register refchain_tip_lock refchain_tip_release"
"formal/instances/RefChainBlock.lean|refchain_block refchain_complete"
"formal/kat/chain130_vectors.json|refchain_tip refchain_tip_two_coinbase_outputs refchain_tip_three_output_spend refchain_tip_register refchain_tip_two_matured_coins refchain_tip_lock refchain_tip_release"
"formal/Specie/Protocol/ValidBlock.lean|refchain_tx refchain_tip refchain_tip_two_coinbase_outputs refchain_tip_three_output_spend refchain_tip_register refchain_tip_two_matured_coins refchain_tip_lock refchain_tip_release refchain_regtest_tip"
"formal/Specie/Block/AggFullHistory.lean|refchain_block"
"conformance/execution_kats.json|kat:exec"
)
if want_part 5; then
echo "=== 5. the cross-lane invalidation map, in both directions ==="
for row in "${MAP[@]}"; do
  pf="${row%%|*}"; want="${row#*|}"
  if [ ! -f "$pf" ]; then bad "map: no such probe file: $pf"; continue; fi
  mutate "$pf" || continue
  got=""
  for i in "${!LANE_NAME[@]}"; do moved "$i" && got="$got ${LANE_NAME[$i]}"; done
  unmutate "$pf"
  got="${got# }"
  if [ "$got" = "$want" ]; then
    ok "$pf invalidates $(printf '%s' "$got" | wc -w | tr -d ' ') lane(s), as declared"
  else
    bad "$pf: the invalidation set has CHANGED"
    echo "       declared:$(printf ' %s' $want)"
    echo "       actual:  $(printf ' %s' $got)"
    for l in $got;  do case " $want " in *" $l "*) ;; *) echo "       GAINED: $l" ;; esac; done
    for l in $want; do case " $got "  in *" $l "*) ;; *) echo "       LOST:   $l" ;; esac; done
  fi
done
fi

if want_part 6; then
echo "=== 6. the in-run pin, extracted from each lane and exercised without a toolchain ==="
for i in "${!LANE_NAME[@]}"; do
  scr="${LANE_CMD[$i]%% *}"
  blk="$BK/block.$(printf '%s' "${LANE_NAME[$i]}" | tr : _).sh"
  awk '/^_sfout=\$\(bash/ { p = 1 }
       /SPECIE_[A-Z0-9_]*_EXP_SHA\+set/ { seen = 1 }
       p { print; if ($0 == "fi" && seen) exit }' "$scr" \
    | sed 's|$(dirname "$0")|ci/lean|g' > "$blk"
  PINVAR="$(grep -oE 'SPECIE_[A-Z0-9_]*_EXP_SHA' "$blk" | head -1)"
  if [ -z "$PINVAR" ]; then
    bad "${LANE_NAME[$i]}: could not extract an in-run pin block from $scr — it has none, or its shape moved"
    continue
  fi
  pre="$BK/pre.$(printf '%s' "${LANE_NAME[$i]}" | tr : _).sh"
  awk '/^if \[ .*"--print-manifest" \]; then$/ { exit }
       /^if \[ "\$PRINT_MANIFEST" = 1 \]; then$/ { exit }
       { print }' "$scr" | sed 's|$(dirname "$0")|ci/lean|g' > "$pre"
  exp_rc_bad=2
  case "${LANE_NAME[$i]}" in refchain_tip|refchain_regtest_tip) exp_rc_bad=1 ;; esac
  LANE_ARG=""
  case "${LANE_CMD[$i]}" in *" "*) LANE_ARG="${LANE_CMD[$i]#* }" ;; esac
  run_block() {
    (
      set -uo pipefail
      cd "$ROOT"
      note() { :; }; say() { :; }; bad() { :; }; die() { exit 1; }
      fail=0
      set -- ${LANE_ARG:+"$LANE_ARG"}
      # shellcheck disable=SC1090
      . "$pre" >/dev/null 2>&1
      if [ "$PINVAL" = unset ]; then unset "$PINVAR"; else export "$PINVAR=$PINVAL"; fi
      # shellcheck disable=SC1090
      . "$blk" >/dev/null 2>&1
      printf '%s' "$EXP" > "$BK/exp.out"
    )
  }
  good="${BASE[$i]}"
  n_ok=0
  PINVAL=unset; run_block && [ "$(cat "$BK/exp.out" 2>/dev/null)" = "$good" ] && n_ok=$((n_ok + 1)) \
    || bad "${LANE_NAME[$i]}: unpinned, the in-run block did not reproduce --print-manifest's stamp"
  PINVAL="$good"; run_block && n_ok=$((n_ok + 1)) \
    || bad "${LANE_NAME[$i]}: a CORRECT $PINVAR was rejected"
  PINVAL="$(printf '%064d' 0)"; run_block; [ "$?" = "$exp_rc_bad" ] && n_ok=$((n_ok + 1)) \
    || bad "${LANE_NAME[$i]}: a MISMATCHED $PINVAR did not stop the run"
  PINVAL="nothex"; run_block; [ "$?" = "$exp_rc_bad" ] && n_ok=$((n_ok + 1)) \
    || bad "${LANE_NAME[$i]}: a MALFORMED $PINVAR was not a hard error — a caller whose --print-manifest failed would be let through"
  [ "$n_ok" = 4 ] && ok "${LANE_NAME[$i]}: in-run stamp reproduces; $PINVAR takes the right value and stops a wrong or malformed one"
done
fi

if want_part 7; then
echo "=== 7. the corpus stamp is the other half of the carry key ==="
_cs="$(env PATH="$BARE_PATH" bash ci/lean/corpus_stamp.sh 2>/dev/null)"
case "$_cs" in
  *[^0-9a-f]* | "") bad "the corpus stamp is not a lowercase sha256 digest: '$_cs'" ;;
  *) [ "${#_cs}" = 64 ] && ok "corpus stamp ${_cs:0:16} over $(find formal/Specie -name '*.lean' -type f | grep -c .) corpus files + the root module" \
       || bad "the corpus stamp is ${#_cs} chars, not 64" ;;
esac
if env PATH="$BARE_PATH" bash ci/lean/corpus_stamp.sh --selftest >/dev/null 2>&1; then
  ok "the corpus stamp DISCRIMINATES (its own selftest: an added file, an edit, and a return to the original value)"
else
  bad "corpus_stamp.sh --selftest failed — the stamp may not move on a corpus change"
fi

_probe=""
for _f in $(find formal/Specie -name '*.lean' -type f | LC_ALL=C sort); do
  grep -qF -- "$_f" ci/lean/validate_*.sh && continue
  _probe="$_f"; break
done
if [ -z "$_probe" ]; then
  bad "part 7 found no corpus file that no lane mentions — it cannot run, and the claim below is untested"
else
  if mutate "$_probe"; then
    _cs2="$(env PATH="$BARE_PATH" bash ci/lean/corpus_stamp.sh 2>/dev/null)"
    _moved=""
    for i in "${!LANE_NAME[@]}"; do moved "$i" && _moved="$_moved ${LANE_NAME[$i]}"; done
    unmutate "$_probe"
    [ "$_cs2" != "$_cs" ] && ok "editing $_probe MOVES the corpus stamp" \
                          || bad "editing $_probe did NOT move the corpus stamp — the corpus half of the key is blind"
    if [ -z "$_moved" ]; then
      ok "and moves NO lane's covered-source manifest — which is why the carry key is the PAIR, not either half"
    else
      bad "editing $_probe moved these lanes' manifests:$_moved — the probe is a lane input after all, so this case proved nothing; pick another or record why it is one"
    fi
  fi
fi

if mutate ci/lean/corpus_stamp.sh; then
  _nc=""
  for i in "${!LANE_NAME[@]}"; do moved "$i" || _nc="$_nc ${LANE_NAME[$i]}"; done
  unmutate ci/lean/corpus_stamp.sh
  [ -z "$_nc" ] && ok "all ${#LANE_NAME[@]} lanes have the corpus-stamp helper inside their own stamp" \
                || bad "these lanes do not stamp the corpus-stamp helper:$_nc"
fi
fi

if want_part 8; then
echo "=== 8. the corpus CLOSURE: a lane's own view of the corpus, the key that lets a corpus change carry the lanes it cannot reach ==="
cstamp() {
  # shellcheck disable=SC2086
  env PATH="$BARE_PATH" SPECIE_MANIFEST_CORPUS_CLOSURE=1 bash ${LANE_CMD[$1]} --print-manifest 2>/dev/null
}
cmoved() { [ "$(cstamp "$1")" != "${CBASE[$1]}" ]; }
CBASE=(); _with=0
for i in "${!LANE_NAME[@]}"; do
  c="$(cstamp "$i")"; CBASE+=("$c")
  case "$c" in
    "") ;;
    *[^0-9a-f]*) bad "${LANE_NAME[$i]}: the closure stamp is not a lowercase sha256 digest: '$c'" ;;
    *) if [ "${#c}" = 64 ]; then _with=$((_with + 1)); else bad "${LANE_NAME[$i]}: the closure stamp is ${#c} chars, not 64"; fi ;;
  esac
done
if [ "$_with" -ge 1 ]; then
  ok "$_with of ${#LANE_NAME[@]} lanes state a corpus closure (the rest name no corpus module and fall back to the whole-corpus key)"
else
  bad "NO lane states a corpus closure — the closure key is broken everywhere, and every corpus change would re-run everything"
fi

_union="$BK/closure_union.txt"; : > "$_union"
for i in "${!LANE_NAME[@]}"; do
  rm -f "$BK/cd.$i"
  # shellcheck disable=SC2086
  env PATH="$BARE_PATH" SPECIE_MANIFEST_CORPUS_CLOSURE=1 SPECIE_CLOSURE_DUMP="$BK/cd.$i" bash ${LANE_CMD[$i]} --print-manifest >/dev/null 2>&1
  [ -f "$BK/cd.$i" ] && cat "$BK/cd.$i" >> "$_union"
done
LC_ALL=C sort -u "$_union" | grep . > "$_union.s"

_total=$(( $(find formal/Specie -name '*.lean' -type f | grep -c .) + 1 ))
_strict=0
for i in "${!LANE_NAME[@]}"; do
  [ -f "$BK/cd.$i" ] || continue
  [ "$(grep -c . "$BK/cd.$i")" -lt "$_total" ] && _strict=$((_strict + 1))
done
if [ "$_strict" -ge 1 ]; then
  ok "$_strict lane(s) see strictly less than the whole corpus ($_total modules)"
else
  bad "every lane's closure is the whole corpus ($_total modules): the closure key degrades to the whole-corpus key"
fi

_outside=""
for _f in $(find formal/Specie -name '*.lean' -type f | LC_ALL=C sort); do
  _m="$(printf '%s' "${_f#formal/}" | sed 's|\.lean$||; s|/|.|g')"
  grep -qxF "$_m" "$_union.s" && continue
  _outside="$_f"; break
done
if [ -z "$_outside" ]; then
  echo "  ..   every corpus module is inside some lane's closure (a lane imports the root module): nothing to demonstrate a carry with"
else
  _cs0="$(env PATH="$BARE_PATH" bash ci/lean/corpus_stamp.sh 2>/dev/null)"
  if mutate "$_outside"; then
    _cs1="$(env PATH="$BARE_PATH" bash ci/lean/corpus_stamp.sh 2>/dev/null)"
    _cm=""
    for i in "${!LANE_NAME[@]}"; do cmoved "$i" && _cm="$_cm ${LANE_NAME[$i]}"; done
    unmutate "$_outside"
    [ "$_cs1" != "$_cs0" ] && ok "editing $_outside (outside every closure) MOVES the whole-corpus stamp" \
                           || bad "editing $_outside did not move the whole-corpus stamp"
    if [ -z "$_cm" ]; then
      ok "and moves NO lane's corpus closure: an edit the lanes cannot reach leaves every carry key alone"
    else
      bad "editing $_outside, which is outside every closure, moved a lane's corpus closure:$_cm"
    fi
  fi
fi

_trans=""; _tl=-1
for i in "${!LANE_NAME[@]}"; do
  [ -n "${CBASE[$i]}" ] || continue
  _scr="${LANE_CMD[$i]%% *}"
  for _r in $(grep -ohE 'import Specie\.[A-Za-z0-9_.]+' "$_scr" 2>/dev/null | sed 's|import ||' | LC_ALL=C sort -u); do
    _rf="formal/$(printf '%s' "$_r" | sed 's|\.|/|g').lean"
    [ -f "$_rf" ] || continue
    for _d in $(grep -E '^import Specie\.' "$_rf" | sed 's|import ||; s|[[:space:]].*||'); do
      _df="formal/$(printf '%s' "$_d" | sed 's|\.|/|g').lean"
      [ -f "$_df" ] || continue
      grep -qF -- "$_d" ci/lean/validate_*.sh formal/instances/*.lean 2>/dev/null && continue
      _trans="$_df"; _tl="$i"; break 3
    done
  done
done
if [ -z "$_trans" ]; then
  echo "  ..   no lane script names a module whose own import is reached only transitively: the transitive case is not demonstrated here"
else
  if mutate "$_trans"; then
    _hit=""
    cmoved "$_tl" || _hit="${LANE_NAME[$_tl]}"
    unmutate "$_trans"
    [ -z "$_hit" ] && ok "editing $_trans (reached by ${LANE_NAME[$_tl]} only through an import) moves that lane's closure"                    || bad "editing $_trans, a transitive import of $_hit, did NOT move its closure — the closure is blind to a transitive import"
  fi
fi
fi

echo "=== the tree is as it was ==="
if [ -s "$BK/digests.tsv" ]; then
  _left=""; _n=0
  while IFS=$'\t' read -r want f; do
    _n=$((_n + 1))
    have="$($_H "$f" | cut -d' ' -f1)"
    [ "$have" = "$want" ] || _left="$_left $f"
  done < "$BK/digests.tsv"
  [ -z "$_left" ] && ok "all $_n mutated file(s) are byte-identical to their pre-run state" \
                  || bad "these files did NOT come back:$_left"
elif want_part 3 || want_part 4 || want_part 5 || want_part 7 || want_part 8; then
  bad "no file was mutated — every assertion above that needed one was vacuous"
else
  echo "  ..   no part that mutates was selected; nothing to restore"
fi

echo
if [ "$fail" = 0 ]; then
  echo "==== lane manifests: GREEN ===="
  exit 0
fi
echo "==== lane manifests: $fail FAILED ===="
exit 1
