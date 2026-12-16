#!/usr/bin/env bash
# Checks committed RefChain fixtures against their production producers.
# A re-exported fixture (txsig_vectors.json, Work24TraceData.lean) is regenerated and compared.
# RefChainChainFixture.lean is mined, so only its producer file is pinned by hash.
# A pin detects producer changes but not changes in the producer's dependencies.
#
# usage: check_refchain_export_fresh.sh             pins + every re-export in REEXPORTS (needs cargo)
#        check_refchain_export_fresh.sh --pins-only  pins alone: no cargo, fast, release-gateable
#        check_refchain_export_fresh.sh --selftest    test both modes without cargo
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

MODE=full
case "${1:-}" in
  --pins-only) MODE=pins ;;
  --selftest)  MODE=selftest ;;
  "")          ;;
  *)           echo "check_refchain_export_fresh: unknown argument '$1'" >&2; exit 2 ;;
esac

PINS=(
  "formal/kat/txsig_vectors.json|prover/validity/tests/lean_txsig_export.rs|3896f4f6d06b8032c7b897edf4b9889a4006ed44b93d2824e1212e0f702793fa"
  "formal/instances/Work24TraceData.lean|prover/validity/tests/w24_trace_export.rs|66a2d7469e47fce98fd075e7a217e7a4c4c5ea2c76fcef26f0f557749e7d7665"
  "formal/instances/Work24TraceDataAdmitted.lean|prover/validity/tests/w24_trace_export.rs|66a2d7469e47fce98fd075e7a217e7a4c4c5ea2c76fcef26f0f557749e7d7665"
  "formal/instances/RefChainChainFixture.lean|prover/validity/tests/joint_fixture_produce.rs|733c9cc6923114a84fae47f572bcc662869e7990f696074af20ae7e661c96280"
)
REEXPORTS=(
  "formal/kat/txsig_vectors.json|lean_txsig_export|export_reference_tx_authorization|rewrites|"
  "formal/instances/Work24TraceData.lean|w24_trace_export|export_w24_trace|asserts|W24_TRACE_WRITE"
)

fail=0
ok()  { printf '  ok   %s\n' "$*"; }
bad() { printf '  FAIL %s\n' "$*"; fail=$((fail + 1)); }
if command -v sha256sum >/dev/null 2>&1; then _H=sha256sum; else _H="shasum -a 256"; fi
dig() { $_H "$1" | cut -d' ' -f1; }

check_pins() {
  local row artifact producer want got n=0
  for row in "${PINS[@]}"; do
    artifact="${row%%|*}"; row="${row#*|}"; producer="${row%%|*}"; want="${row##*|}"
    if [ ! -f "$artifact" ]; then
      bad "pinned artifact is missing: $artifact — it was renamed or removed; re-point the pin rather than dropping it"
      continue
    fi
    if [ ! -f "$producer" ]; then
      bad "pinned producer is missing: $producer — the artifact above now has no recorded origin at all"
      continue
    fi
    got="$(dig "$producer")"
    n=$((n + 1))
    if [ "$got" = "$want" ]; then
      ok "$producer unchanged since $artifact was exported (${got:0:16})"
    else
      bad "$producer has CHANGED since $artifact was exported"
      printf '       pinned %s, now %s\n' "${want:0:16}" "${got:0:16}"
      printf '       The artifact may be stale. RE-EXPORT and commit both, or — if the change cannot affect\n'
      printf '       the output — update the pin in this file and say which in the commit message.\n'
    fi
  done
  [ "$n" -gt 0 ] || bad "no pin was checked — PINS is empty or every path is wrong, so this half is vacuous"
}

reexport_and_compare() {
  local art="${1:-${REEXPORT_ARTIFACT:-}}" REEXPORT_TEST="${2:-${REEXPORT_TEST:-}}"
  local REEXPORT_TEST_FN="${3:-${REEXPORT_TEST_FN:-}}" mode="${4:-rewrites}" unsetv="${5:-}"
  local bk before after
  if [ ! -f "$art" ]; then bad "re-export target is missing: $art"; return; fi
  bk="$(mktemp "${TMPDIR:-/tmp}/refchainfresh.XXXXXX")" || { bad "could not make a backup"; return; }
  cp "$art" "$bk"
  before="$(dig "$art")"
  local rc=0
  if ! ( cd "$ROOT/prover/validity" \
         && for _v in ${unsetv//,/ }; do unset "$_v"; done \
         && ${CARGO_TEST:-cargo test --release --test "$REEXPORT_TEST"} ) \
        > "$bk.log" 2>&1; then
    rc=1
  fi
  after="$(dig "$art")"
  cp "$bk" "$art"
  if ! cmp -s "$bk" "$art"; then
    bad "could not restore $art from its backup — CHECK THE TREE: $bk"
    return
  fi
  if [ "$rc" != 0 ]; then
    bad "the producer ($REEXPORT_TEST) did not run cleanly; see $bk.log — a producer that cannot run is not"
    printf '       evidence that the artifact is fresh, in either direction\n'
    return
  fi

  local res passed
  res="$(grep -aE '^test result:' "$bk.log" | tail -1)"
  if [ -z "$res" ]; then
    bad "the producer printed no 'test result:' line, so it never ran tests — the artifact is unchanged"
    printf '       because NOTHING REWROTE IT, which is not freshness (log: %s)\n' "$bk.log"
    return
  fi
  passed="$(printf '%s' "$res" | sed -n 's/.*[^0-9]\([0-9][0-9]*\) passed.*/\1/p')"
  [ -n "$passed" ] || passed=0
  if [ "$passed" -lt 1 ]; then
    bad "the producer executed ZERO tests — exit 0 with nothing run is not freshness"
    printf '       %s\n' "$res"
    printf '       The test was renamed, filtered out, or the target no longer contains it.\n'
    return
  fi
  if ! grep -qaE "^test ([a-z_0-9:]+::)?${REEXPORT_TEST_FN} \.\.\. ok" "$bk.log"; then
    bad "the producer ran $passed test(s) but NOT $REEXPORT_TEST_FN — it was renamed or filtered out, so"
    printf '       whatever did run says nothing about this artifact (log: %s)\n' "$bk.log"
    return
  fi
  rm -f "$bk" "$bk.log"
  if [ "$mode" = asserts ]; then
    if [ "$before" != "$after" ]; then
      bad "$art was REWRITTEN by $REEXPORT_TEST_FN, so its exit 0 is not a drift verdict — it took its"
      printf '       write branch and then agreed with what it had just written. A write switch is still\n'
      printf '       set despite being cleared for the run, or the producer no longer has a check branch.\n'
      printf '       committed %s, after the run %s\n' "${before:0:16}" "${after:0:16}"
      return
    fi
    ok "$art: the producer re-checked it against what production emits today and agreed, without writing \
(its own drift assertion, $REEXPORT_TEST_FN)"
  elif [ "$before" = "$after" ]; then
    ok "$art is BYTE-IDENTICAL to what production exports today (${after:0:16}) — re-exported and compared"
  else
    bad "$art is STALE: production exports something else today"
    printf '       committed %s, re-exported %s\n' "${before:0:16}" "${after:0:16}"
    printf '       Run the producer, commit the new vector, and re-run the RefChain lanes that consume it — the\n'
    printf '       generated Lean is regenerated from this vector, so it moves too.\n'
  fi
}

if [ "$MODE" = selftest ]; then
  echo "=== check_refchain_export_fresh --selftest: both halves must BITE ==="
  sf=0
  SB="$(mktemp -d "${TMPDIR:-/tmp}/refchainfresh-selftest.XXXXXX")" || exit 2
  trap 'rm -rf "$SB"' EXIT
  _r0="${REEXPORTS[0]}"
  REEXPORT_ARTIFACT="${_r0%%|*}"
  _r0r="${_r0#*|}"
  REEXPORT_TEST="${_r0r%%|*}"
  _r0r="${_r0r#*|}"
  REEXPORT_TEST_FN="${_r0r%%|*}"
  ORIG_DIG="$(dig "$REEXPORT_ARTIFACT")"
  [ -n "$ORIG_DIG" ] || { echo "  FAIL could not read $REEXPORT_ARTIFACT to capture its digest"; exit 1; }

  prod="prover/validity/tests/lean_txsig_export.rs"
  cp "$prod" "$SB/prod.bak"
  printf '\n// selftest perturbation\n' >> "$prod"
  out="$( { check_pins; } 2>&1 )"
  cp "$SB/prod.bak" "$prod"
  if cmp -s "$SB/prod.bak" "$prod"; then
    case "$out" in
      *"has CHANGED since"*) echo "  ok   a changed producer is caught" ;;
      *) echo "  FAIL a changed producer was NOT caught"; sf=$((sf + 1)) ;;
    esac
  else
    echo "  FAIL the selftest did not restore $prod — CHECK THE TREE"; sf=$((sf + 1))
  fi

  fail=0
  cat > "$SB/stub.sh" <<STUB
#!/bin/sh
printf '{"stale":1}' > "$ROOT/$REEXPORT_ARTIFACT"
echo "test $REEXPORT_TEST_FN ... ok"
echo "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out"
STUB
  chmod +x "$SB/stub.sh"
  CARGO_TEST="$SB/stub.sh" out2="$( reexport_and_compare 2>&1 )" || true
  case "$out2" in
    *"is STALE: production exports something else today"*) echo "  ok   a stale vector is caught" ;;
    *) echo "  FAIL a rewritten vector was NOT reported stale"; echo "$out2" | sed 's/^/        /'; sf=$((sf + 1)) ;;
  esac
  if [ "$(dig "$REEXPORT_ARTIFACT")" = "$ORIG_DIG" ]; then
    echo "  ok   the artifact was restored after the stub rewrote it"
  else
    echo "  FAIL the artifact was NOT restored — CHECK THE TREE"; sf=$((sf + 1))
  fi

  fail=0
  CARGO_TEST="false" out3="$( reexport_and_compare 2>&1 )" || true
  case "$out3" in
    *"did not run cleanly"*) echo "  ok   a producer that cannot run is not evidence of freshness" ;;
    *) echo "  FAIL a failing producer was not reported"; sf=$((sf + 1)) ;;
  esac

  cat > "$SB/zero.sh" <<'STUB'
#!/bin/sh
echo "test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 1 filtered out"
exit 0
STUB
  chmod +x "$SB/zero.sh"
  fail=0
  CARGO_TEST="$SB/zero.sh" out4="$( reexport_and_compare 2>&1 )" || true
  case "$out4" in
    *"executed ZERO tests"*) echo "  ok   exit 0 with zero tests run is NOT reported fresh" ;;
    *) echo "  FAIL zero tests executed was accepted"; echo "$out4" | sed 's/^/        /'; sf=$((sf + 1)) ;;
  esac

  cat > "$SB/other.sh" <<'STUB'
#!/bin/sh
echo "test some_other_test ... ok"
echo "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out"
exit 0
STUB
  chmod +x "$SB/other.sh"
  fail=0
  CARGO_TEST="$SB/other.sh" out5="$( reexport_and_compare 2>&1 )" || true
  case "$out5" in
    *"but NOT $REEXPORT_TEST_FN"*) echo "  ok   a run of some OTHER test is not evidence about this artifact" ;;
    *) echo "  FAIL a different test was accepted as the export"; echo "$out5" | sed 's/^/        /'; sf=$((sf + 1)) ;;
  esac

  cat > "$SB/noresult.sh" <<'STUB'
#!/bin/sh
echo "error[E0599]: no method named ..."
exit 0
STUB
  chmod +x "$SB/noresult.sh"
  fail=0
  CARGO_TEST="$SB/noresult.sh" out6="$( reexport_and_compare 2>&1 )" || true
  case "$out6" in
    *"no 'test result:' line"*) echo "  ok   a run that never reached tests is reported as such" ;;
    *) echo "  FAIL a missing result line was not reported"; echo "$out6" | sed 's/^/        /'; sf=$((sf + 1)) ;;
  esac

  cat > "$SB/wrote.sh" <<STUB
#!/bin/sh
printf '{"rewritten-by-the-write-branch":1}' > "$ROOT/$REEXPORT_ARTIFACT"
echo "test $REEXPORT_TEST_FN ... ok"
echo "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out"
STUB
  chmod +x "$SB/wrote.sh"
  fail=0
  CARGO_TEST="$SB/wrote.sh" out7="$( reexport_and_compare \
    "$REEXPORT_ARTIFACT" "$REEXPORT_TEST" "$REEXPORT_TEST_FN" asserts W24_TRACE_WRITE 2>&1 )" || true
  case "$out7" in
    *"was REWRITTEN by"*) echo "  ok   an asserts-mode producer that WROTE is not a drift verdict" ;;
    *) echo "  FAIL an asserts-mode producer that rewrote the artifact was credited"
       echo "$out7" | sed 's/^/        /'; sf=$((sf + 1)) ;;
  esac
  if [ "$(dig "$REEXPORT_ARTIFACT")" != "$ORIG_DIG" ]; then
    echo "  FAIL the artifact was NOT restored after case 7 — CHECK THE TREE"; sf=$((sf + 1))
  fi

  cat > "$SB/checked.sh" <<STUB
#!/bin/sh
echo "test $REEXPORT_TEST_FN ... ok"
echo "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out"
STUB
  chmod +x "$SB/checked.sh"
  fail=0
  CARGO_TEST="$SB/checked.sh" out8="$( reexport_and_compare \
    "$REEXPORT_ARTIFACT" "$REEXPORT_TEST" "$REEXPORT_TEST_FN" asserts W24_TRACE_WRITE 2>&1 )" || true
  case "$out8" in
    *"agreed, without writing"*) echo "  ok   an asserts-mode producer that only checked is accepted" ;;
    *) echo "  FAIL an asserts-mode check was not accepted, so the mode rejects everything"
       echo "$out8" | sed 's/^/        /'; sf=$((sf + 1)) ;;
  esac

  cat > "$SB/switch.sh" <<STUB
#!/bin/sh
if [ -n "\$W24_TRACE_WRITE" ]; then
  printf '{"took-the-write-branch":1}' > "$ROOT/$REEXPORT_ARTIFACT"
fi
echo "test $REEXPORT_TEST_FN ... ok"
echo "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out"
STUB
  chmod +x "$SB/switch.sh"
  fail=0
  out9="$( W24_TRACE_WRITE=1 CARGO_TEST="$SB/switch.sh" reexport_and_compare \
    "$REEXPORT_ARTIFACT" "$REEXPORT_TEST" "$REEXPORT_TEST_FN" asserts W24_TRACE_WRITE 2>&1 )" || true
  case "$out9" in
    *"agreed, without writing"*) echo "  ok   an ambient write switch is cleared for the producer" ;;
    *) echo "  FAIL an ambient W24_TRACE_WRITE reached the producer, so the run was a regeneration"
       echo "$out9" | sed 's/^/        /'; sf=$((sf + 1)) ;;
  esac
  if [ "$(dig "$REEXPORT_ARTIFACT")" != "$ORIG_DIG" ]; then
    echo "  FAIL the artifact was NOT restored after case 9 — CHECK THE TREE"; sf=$((sf + 1))
  fi

  echo
  if [ "$sf" = 0 ]; then echo "==== refchain export freshness SELFTEST: ok — both halves bite ===="; exit 0; fi
  echo "==== refchain export freshness SELFTEST: $sf case(s) did not bite ===="
  exit 1
fi

echo "=== the producers have not moved since the fixtures were exported ==="
check_pins

if [ "$MODE" = full ]; then
  echo "=== and each exported fixture is what production emits today ==="
  for _row in "${REEXPORTS[@]}"; do
    _a="${_row%%|*}"; _rest="${_row#*|}"
    _t="${_rest%%|*}"; _rest="${_rest#*|}"
    _fn="${_rest%%|*}"; _rest="${_rest#*|}"
    _m="${_rest%%|*}"; _u="${_rest##*|}"
    [ "$_u" != "$_m" ] || _u=""
    reexport_and_compare "$_a" "$_t" "$_fn" "$_m" "$_u"
  done
else
  echo "=== (--pins-only: no producer was RUN, so this covers producer drift, not freshness) ==="
fi

echo
if [ "$fail" = 0 ]; then echo "==== refchain export freshness: GREEN ($MODE) ===="; exit 0; fi
echo "==== refchain export freshness: $fail FAILED ($MODE) ===="
exit 1
