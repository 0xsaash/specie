#!/usr/bin/env bash
# Pins the formal audit's lane roster so a lane cannot leave the audit unnoticed.
#
# ci/formal_audit.sh checks only against itself: if a lane line is deleted, the audit queues, runs and
# reports one fewer lane and still passes. This static check compares a roster declared here (plain,
# lean and kat lanes, with an expected total) against the lane invocations in the driver, in both
# directions. It also checks that the opt-in per-kind tier and the scheduled production tier are
# declared in their own drivers and not invoked by the full audit, and that each lean lane script is
# executable in the git index. It does not check that a lane does anything useful.
# Exit 0 when green, 1 on a mismatch, 2 when the driver's shape cannot be parsed.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
AUDIT="$ROOT/ci/formal_audit.sh"

PLAIN=(fold_weld_faithfulness lean_span_pin premise_route_controls premise_transpose_control
       refchain_needles axiom_coverage splice_options grouping_differential witness_lane_differential
       sig_lane_differential builder_gates builder_wiring
       refchain_export_fresh wrapper_derived_fresh perm_wiring_fresh col_builder_fresh wire_attestation
       twin_differential lean_proofs
       premise_boundary compact_retained_replay)
LEAN=(validate_refchain_regtest_tip)
KATS=(dig accept bridge env exec payload pow)
# Every record that quotes the lane count must change together with this number.
EXPECTED_TOTAL=29

fail=0
ok()  { printf '  ok   %s\n' "$*"; }
bad() { printf '  FAIL %s\n' "$*"; fail=$((fail + 1)); }

[ -f "$AUDIT" ] || { echo "check_audit_roster: no $AUDIT"; exit 2; }

code() { grep -vE '^[[:space:]]*#' "$AUDIT"; }
got_plain=$(code | sed -nE 's/^[[:space:]]*plain_lane ([a-z_0-9]+).*/\1/p; s/^[[:space:]]*queue_lane plain ([a-z_0-9]+).*/\1/p' | LC_ALL=C sort)
got_lean=$(code  | grep -oE '^[[:space:]]*lean_lane ci/lean/[a-z_0-9]+\.sh' \
                 | sed 's|.*ci/lean/||; s|\.sh$||' | grep -vx validate_kat | LC_ALL=C sort -u)
got_kats=$(code  | sed -n 's/^[[:space:]]*for _kat in \(.*\); do$/\1/p' | tr ' ' '\n' | grep -v '^$' | LC_ALL=C sort)

want_plain=$(printf '%s\n' "${PLAIN[@]}" | LC_ALL=C sort)
want_lean=$(printf '%s\n' "${LEAN[@]}"  | LC_ALL=C sort)
want_kats=$(printf '%s\n' "${KATS[@]}"  | LC_ALL=C sort)

for pair in "plain:$got_plain" "lean:$got_lean" "kat:$got_kats"; do
  if [ -z "${pair#*:}" ]; then
    bad "parsed NO ${pair%%:*} lane invocations out of ci/formal_audit.sh — the driver's shape changed, so"
    printf '       every comparison below would be vacuous. Re-point this parse.\n'
  fi
done
[ "$fail" = 0 ] || { echo; echo "==== audit roster: CANNOT RUN ($fail) ===="; exit 2; }

cmp_set() {
  local label="$1" want="$2" got="$3" missing extra
  missing=$(comm -23 <(printf '%s\n' "$want") <(printf '%s\n' "$got") | tr '\n' ' ')
  extra=$(comm -13   <(printf '%s\n' "$want") <(printf '%s\n' "$got") | tr '\n' ' ')
  if [ -z "${missing// /}" ] && [ -z "${extra// /}" ]; then
    ok "$label: $(printf '%s\n' "$got" | grep -c .) invoked, exactly as declared"
  else
    [ -n "${missing// /}" ] && bad "$label: DECLARED but NOT INVOKED: $missing — a lane left the audit. If"\
      && printf '       that was intended, remove it from the roster in this file and say why in the commit.\n'
    [ -n "${extra// /}" ] && bad "$label: INVOKED but NOT DECLARED: $extra — a new lane. Add it to the"\
      && printf '       roster here, and to any record that quotes the lane count.\n'
  fi
}

echo "=== the driver invokes exactly the declared roster ==="
cmp_set "plain lanes" "$want_plain" "$got_plain"
cmp_set "lean lanes"  "$want_lean"  "$got_lean"
cmp_set "kat lanes"   "$want_kats"  "$got_kats"

if awk '
  $1 == "plain_lane" && $2 == "lean_proofs" { built = 1 }
  $1 == "plain_lane" && $2 ~ /^(grouping_differential|witness_lane_differential|sig_lane_differential|builder_gates|builder_wiring)$/ && !built { exit 1 }
' "$AUDIT"; then
  ok "the Lean build precedes every formal driver lane"
else
  bad "a formal driver lane runs before lean_proofs builds its imports"
fi

J2DRV="$ROOT/ci/formal_audit_per_kind.sh"
[ -f "$J2DRV" ] || { echo "check_audit_roster: no $J2DRV"; exit 2; }
echo "=== the J2 tier: declared in its own driver, absent from the full audit ==="
j2_decl=$(sed -n 's/^J2_SCRIPTS=(\(.*\))$/\1/p' "$J2DRV" | tr ' ' '\n' | sed 's|.*/||; s|\.sh$||' | grep -v '^$' | LC_ALL=C sort)
j2_files=$(ls "$ROOT"/ci/lean/validate_refchain_tip_*.sh 2>/dev/null | sed 's|.*/||; s|\.sh$||' | LC_ALL=C sort)
if [ -n "$j2_files" ] && [ "$j2_decl" = "$j2_files" ]; then ok "J2 lanes: $(printf '%s\n' "$j2_files" | grep -c .) script(s), exactly as declared in ci/formal_audit_per_kind.sh"
else bad "J2 lanes: scripts on disk ($(echo $j2_files)) differ from the driver's J2_SCRIPTS ($(echo $j2_decl))"; fi
if code | grep -qE 'validate_refchain_tip_(two_coinbase_outputs|three_output_spend|register|lock|release|two_matured_coins)'; then bad "the FULL AUDIT invokes a J2 lane — J2 is opt-in (ci/formal_audit_per_kind.sh)"; else ok "the full audit invokes no J2 lane"; fi

PDRV="$ROOT/ci/formal_audit_production.sh"
[ -f "$PDRV" ] || { echo "check_audit_roster: no $PDRV"; exit 2; }
echo "=== the production tier: declared in its own driver, absent from the full audit ==="
prod_decl=$(sed -n 's/^PROD_SCRIPTS=(\(.*\))$/\1/p' "$PDRV" | tr ' ' '\n' | sed 's|.*/||; s|\.sh$||' | grep -v '^$' | LC_ALL=C sort)
prod_files=$(ls "$ROOT"/ci/lean/validate_*.sh 2>/dev/null | sed 's|.*/||; s|\.sh$||' | LC_ALL=C sort \
             | grep -vx validate_kat | grep -vx validate_refchain_regtest_tip | grep -vE '^validate_refchain_tip_' \
             | grep -vx validate_compact_retained)
if [ -n "$prod_files" ] && [ "$prod_decl" = "$prod_files" ]; then
  ok "production lanes: $(printf '%s\n' "$prod_files" | grep -c .) script(s), exactly as declared in ci/formal_audit_production.sh"
else
  bad "production lanes: scripts on disk ($(echo $prod_files)) differ from the driver's PROD_SCRIPTS ($(echo $prod_decl))"
fi
PLINE=0
for p in validate_work24_trace validate_refchain_chain validate_refchain_native validate_refchain_pow validate_refchain_prim validate_refchain_ring validate_refchain_parent validate_refchain_block validate_refchain_complete validate_refchain_tx validate_refchain_sig validate_refchain_tip; do
  if code | grep -qE "lean_lane ci/lean/$p\.sh"; then bad "the FULL AUDIT invokes production lane $p — production is scheduled non-gating (ci/formal_audit_production.sh)"; PLINE=$((PLINE+1)); fi
done
[ "$PLINE" = 0 ] && ok "the full audit invokes no production lane"

echo "=== and the total is the figure every record quotes ==="
for lane in "${LEAN[@]}"; do
  rel="ci/lean/${lane}.sh"
  [ -f "$ROOT/$rel" ] || rel="ci/lean/validate_${lane#validate_}.sh"
  if [ ! -f "$ROOT/$rel" ]; then
    bad "lean lane '$lane' names no script: tried $ROOT/ci/lean/${lane}.sh"
    continue
  fi
  script="$rel"
  mode=$(git -C "$ROOT" ls-files -s -- "$script" 2>/dev/null | awk '{print $1}')
  case "$mode" in
    100755) ok "$script is executable in the index (100755)" ;;
    100644) bad "$script is 100644 in git's index, and the audit EXECS it — the lane will exit 126 in"
            printf '       zero seconds without running a check. Fix with:
'
            printf '         git update-index --chmod=+x %s
' "$script" ;;
    "")     bad "$script is not tracked by git, so CI will not have it" ;;
    *)      bad "$script has unexpected index mode '$mode'" ;;
  esac
done

n=$(( ${#PLAIN[@]} + ${#LEAN[@]} + ${#KATS[@]} ))
if [ "$n" = "$EXPECTED_TOTAL" ]; then
  ok "${#PLAIN[@]} plain + ${#LEAN[@]} lean + ${#KATS[@]} kat = $n"
else
  bad "the declared roster totals $n, but EXPECTED_TOTAL says $EXPECTED_TOTAL. Every checkpoint record,"
  printf '       waiter and evidence review quotes that number; change both together or they diverge.\n'
fi

echo
if [ "$fail" = 0 ]; then echo "==== audit roster: GREEN ===="; exit 0; fi
echo "==== audit roster: $fail FAILED ===="
exit 1
