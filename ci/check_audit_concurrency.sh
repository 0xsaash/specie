#!/usr/bin/env bash
# Tests the formal-audit scheduler and the tip-lane accounting.
# It extracts the current functions from ci/formal_audit.sh and ci/lean/validate_refchain_tip.sh
# and runs them against stub lanes, checking lane accounting, the concurrency cap, carry-forward
# of earlier PASS results, and the verdict word.
#
#   ci/check_audit_concurrency.sh              # run the checks
#   ci/check_audit_concurrency.sh --selftest   # perturb one guard (SELFTEST_CASE) and expect failure
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
AUDIT="$ROOT/ci/formal_audit.sh"
TIP="$ROOT/ci/lean/validate_refchain_tip.sh"
SELFTEST=0
[ "${1:-}" = "--selftest" ] && SELFTEST=1

WORK=$(mktemp -d "${TMPDIR:-/tmp}/audit_conc.XXXXXX")
trap 'rm -rf "$WORK"' EXIT
pass=0; bad=0
ck(){ if [ "$2" = "$3" ]; then echo "  ok   $1"; pass=$((pass+1)); else echo "  FAIL $1 (got '$2' want '$3')"; bad=$((bad+1)); fi; }

extract(){
  awk -v fn="$2" 'index($0, fn "() {")==1 {inf=1} inf {print; if ($0=="}") exit}' "$1"
}

FN="$WORK/funcs.sh"
: > "$FN"
for f in queue_lane run_queue adjudicate_queue carry_decide carry_lookup verdict_word; do
  extract "$AUDIT" "$f" >> "$FN"; echo >> "$FN"
done
CTL="$WORK/ctl.sh"
: > "$CTL"
for f in start_control await_control; do extract "$TIP" "$f" >> "$CTL"; echo >> "$CTL"; done

for pair in "$FN:queue_lane run_queue adjudicate_queue carry_decide carry_lookup verdict_word" "$CTL:start_control await_control"; do
  file="${pair%%:*}"; names="${pair#*:}"
  bash -n "$file" 2>/dev/null || { echo "  FAIL extracted functions from ${file##*/} do not parse"; bad=$((bad+1)); }
  for n in $names; do
    grep -q "^$n() {" "$file" || { echo "  FAIL could not extract $n — has the layout changed?"; bad=$((bad+1)); }
  done
done
[ "$bad" = 0 ] || { echo "==== audit concurrency: CANNOT RUN — extraction failed ===="; exit 2; }

if [ "$SELFTEST" = 1 ]; then
  case "${SELFTEST_CASE:-status}" in
    status)
      sed -i.bak 's|if \[ ! -f "\$LOG_DIR/\$tag.rc" \]; then|if false; then|' "$FN"
      grep -q 'if false; then' "$FN" || { echo "  selftest: could not perturb the missing-status guard"; exit 2; } ;;
    carry)
      sed -i.bak 's|\[ "\$rec_verdict" = "PASS" \]|[ -n "$rec_verdict" ]|' "$FN"
      grep -q '\[ -n "\$rec_verdict" \]' "$FN" || { echo "  selftest: could not perturb the carry PASS guard"; exit 2; } ;;
    closure)
      sed -i.bak 's|if \[ -z "\$rec_closure" \] \|\| \[ -z "\$cur_closure" \]; then|if false; then|' "$FN"
      grep -q 'if false; then' "$FN" || { echo "  selftest: could not perturb the missing-closure guard"; exit 2; } ;;
    closure_eq)
      sed -i.bak 's|\[ "\$rec_closure" = "\$cur_closure" \]|[ -n "$rec_closure" ]|' "$FN"
      grep -q '\[ -n "\$rec_closure" \]' "$FN" || { echo "  selftest: could not perturb the closure comparison"; exit 2; } ;;
    *) echo "  selftest: unknown SELFTEST_CASE '${SELFTEST_CASE:-}'"; exit 2 ;;
  esac
fi

echo "=== driver: the lane-header prefix is not borrowed ==="
borrowed=$(grep -nE '^[[:space:]]*echo "==== formal audit:' "$AUDIT" \
  | grep -vE 'formal audit: \$(label|name)' \
  | grep -vE 'formal audit: (GREEN|FAILED|CONDITIONAL|ABORTED)' || true)
if [ -n "$borrowed" ]; then
  echo "  FAIL a non-lane line wears the lane-header prefix:"; printf '    %s\n' "$borrowed"; bad=$((bad+1))
else
  echo "  ok   only lane headers and the final verdict use '==== formal audit:'"; pass=$((pass+1))
fi

echo "=== driver: lane accounting ==="
(
  ROOT="$WORK"; LOG_DIR="$WORK/logs"; mkdir -p "$LOG_DIR"; LEAN_JOBS=6
  fail=0; conditional=0; now(){ date +%s; }; note_time(){ :; }
  Q_TAG=(); Q_LABEL=(); Q_KIND=(); Q_STAMP=(); Q_CARRY=(); carried=0
  CARRY_FROM=""; CARRY_TSV="$LOG_DIR/carry.tsv"; CARRY_COMMIT=""; CARRY_CORPUS=""
  CORPUS_STAMP="$(printf 'c%063d' 1)"; STAMP_TSV="$LOG_DIR/stamps.tsv"; : > "$STAMP_TSV"
  . "$FN"
  mk(){ printf '#!/bin/sh\ncat <<BODY\n%s\nBODY\nexit %s\n' "$3" "$2" > "$WORK/$1.sh"; chmod +x "$WORK/$1.sh"; }
  mk green 0 'VERDICT: GREEN'; mk nogreen 0 'said nothing'; mk red 1 'VERDICT: GREEN'
  mk pb 3 '==== Premise boundary: CONDITIONAL — 2 declared'
  queue_lane plain premise_boundary premise_boundary "$WORK/pb.sh"
  queue_lane lean tip 'tip ' "$WORK/green.sh"
  queue_lane lean nogreen 'nogreen ' "$WORK/nogreen.sh"
  queue_lane lean red 'red ' "$WORK/red.sh"
  for i in $(seq 1 24); do queue_lane lean "ok$i" "ok$i " "$WORK/green.sh"; done
  run_queue >/dev/null 2>&1
  adjudicate_queue > "$WORK/out1.txt" 2>&1
  echo "$fail $conditional" > "$WORK/counters"
  rm -f "$LOG_DIR/ok1.rc"
  fail=0
  adjudicate_queue > "$WORK/out2.txt" 2>&1
  echo "$fail" > "$WORK/counters2"
)
ck "28 lanes adjudicated"            "$(grep -c '^==== formal audit:' "$WORK/out1.txt")" 28
ck "25 PASS, 2 FAIL, 1 CONDITIONAL" "$(grep -c '^  PASS  ' "$WORK/out1.txt")/$(grep -c '^  FAIL  ' "$WORK/out1.txt")/$(grep -c '^  CONDITIONAL  ' "$WORK/out1.txt")" "25/2/1"
ck "counters survive the queue"      "$(cat "$WORK/counters")" "2 1"
ck "rc=0 without a green verdict FAILS" "$(grep -c 'no green verdict' "$WORK/out1.txt")" 1
ck "a vanished exit status FAILS"    "$(grep -c 'no exit status recorded' "$WORK/out2.txt")" 1
ck "and still reports every lane"    "$(grep -c '^==== formal audit:' "$WORK/out2.txt")" 28

echo "=== driver: the concurrency cap binds ==="
for cap in 3 7; do
  (
    ROOT="$WORK"; LOG_DIR="$WORK/cap$cap"; mkdir -p "$LOG_DIR"; LEAN_JOBS=$cap
    fail=0; conditional=0; now(){ date +%s; }; note_time(){ :; }
    Q_TAG=(); Q_LABEL=(); Q_KIND=(); Q_STAMP=(); Q_CARRY=(); carried=0
  CARRY_FROM=""; CARRY_TSV="$LOG_DIR/carry.tsv"; CARRY_COMMIT=""; CARRY_CORPUS=""
  CORPUS_STAMP="$(printf 'c%063d' 1)"; STAMP_TSV="$LOG_DIR/stamps.tsv"; : > "$STAMP_TSV"
    . "$FN"
    printf '#!/bin/sh\necho "S $(date +%%s.%%N)" >> "%s/trace"\nsleep 1\necho "E $(date +%%s.%%N)" >> "%s/trace"\necho "VERDICT: GREEN"\n' "$LOG_DIR" "$LOG_DIR" > "$WORK/l$cap.sh"
    chmod +x "$WORK/l$cap.sh"
    for i in $(seq 1 18); do queue_lane lean "l$i" "l$i " "$WORK/l$cap.sh"; done
    run_queue >/dev/null 2>&1
  )
  peak=$(awk '$1=="S"{c++; if(c>m)m=c} $1=="E"{c--} END{print m+0}' "$WORK/cap$cap/trace")
  ck "cap $cap binds (peak $peak)" "$([ "$peak" -le "$cap" ] && [ "$peak" -gt 1 ] && echo yes || echo no)" yes
done

echo "=== driver: carry-forward keys on the PAIR, and only carries a PASS ==="
echo "=== driver: the verdict word over its whole table ==="
vw(){ ( . "$FN"; verdict_word "$1" "$2" ) 2>/dev/null; }
vw_rc(){ ( . "$FN"; verdict_word "$1" "$2" >/dev/null ) 2>/dev/null; echo $?; }
ck "0 fail, 0 obligations -> GREEN"       "$(vw 0 0)" GREEN
ck "0 fail, 1 obligation  -> CONDITIONAL" "$(vw 0 1)" CONDITIONAL
ck "0 fail, 9 obligations -> CONDITIONAL" "$(vw 0 9)" CONDITIONAL
ck "1 fail, 0 obligations -> FAILED"      "$(vw 1 0)" FAILED
ck "1 fail, 1 obligation  -> FAILED"      "$(vw 1 1)" FAILED
ck "7 fail, 3 obligations -> FAILED"      "$(vw 7 3)" FAILED
ck "the word is never INCOMPLETE"         "$( { vw 0 0; vw 0 1; vw 1 1; } | grep -c INCOMPLETE)" 0
ck "a non-numeric count is a breach"      "$(vw_rc 0 x)" 1
ck "  and an empty one too"               "$(vw_rc "" 1)" 1

A="$(printf 'a%063d' 1)"; B="$(printf 'b%063d' 2)"
S1="$(printf '1%063d' 1)"; S2="$(printf '2%063d' 2)"
cd_say(){ ( . "$FN"; carry_decide "$1" "$2" "$3" "$4" "$5" ) 2>/dev/null; }
cd_rc(){  ( . "$FN"; carry_decide "$1" "$2" "$3" "$4" "$5" >/dev/null ) 2>/dev/null; echo $?; }

ck "unchanged key + PASS carries"        "$(cd_say "$A" "$A" "$S1" "$S1" PASS)" CARRY
ck "and its status is 0"                 "$(cd_rc  "$A" "$A" "$S1" "$S1" PASS)" 0
ck "a recorded FAIL never carries"       "$(cd_rc  "$A" "$A" "$S1" "$S1" FAIL)" 1
ck "  and says why"                      "$(cd_say "$A" "$A" "$S1" "$S1" FAIL | grep -c "not PASS")" 1
ck "a recorded CONDITIONAL never carries" "$(cd_rc  "$A" "$A" "$S1" "$S1" CONDITIONAL)" 1
ck "  nor its legacy spelling"            "$(cd_rc  "$A" "$A" "$S1" "$S1" INCOMPLETE)" 1
ck "a MOVED CORPUS re-runs"              "$(cd_rc  "$A" "$B" "$S1" "$S1" PASS)" 1
ck "  and names the corpus"              "$(cd_say "$A" "$B" "$S1" "$S1" PASS | grep -c "corpus moved")" 1
ck "MOVED COVERED SOURCES re-run"        "$(cd_rc  "$A" "$A" "$S1" "$S2" PASS)" 1
ck "  and name the sources"              "$(cd_say "$A" "$A" "$S1" "$S2" PASS | grep -c "covered sources moved")" 1
ck "no recorded stamp re-runs"           "$(cd_rc  "$A" "$A" "" "$S1" PASS)" 1
ck "a lane with no stamp re-runs"        "$(cd_rc  "$A" "$A" "$S1" "" PASS)" 1
ck "no recorded corpus re-runs"          "$(cd_rc  "" "$A" "$S1" "$S1" PASS)" 1
ck "an ALL-EMPTY key never carries"      "$(cd_rc  "" "" "" "" PASS)" 1

C1="$(printf 'c%063d' 1)"; C2="$(printf 'd%063d' 2)"
cd_say2(){ ( . "$FN"; carry_decide "$1" "$2" "$3" "$4" "$5" "$6" "$7" ) 2>/dev/null; }
cd_rc2(){  ( . "$FN"; carry_decide "$1" "$2" "$3" "$4" "$5" "$6" "$7" >/dev/null ) 2>/dev/null; echo $?; }
echo "=== driver: a lane is carried across a moved corpus only on its own unchanged closure ==="
ck "moved corpus, SAME closure + PASS carries"      "$(cd_say2 "$A" "$B" "$S1" "$S1" PASS "$C1" "$C1")" CARRY
ck "moved corpus, MOVED closure re-runs"            "$(cd_rc2  "$A" "$B" "$S1" "$S1" PASS "$C1" "$C2")" 1
ck "  and names the closure"                        "$(cd_say2 "$A" "$B" "$S1" "$S1" PASS "$C1" "$C2" | grep -c "closure moved")" 1
ck "moved corpus, no RECORDED closure re-runs"      "$(cd_rc2  "$A" "$B" "$S1" "$S1" PASS "" "$C1")" 1
ck "moved corpus, no CURRENT closure re-runs"       "$(cd_rc2  "$A" "$B" "$S1" "$S1" PASS "$C1" "")" 1
ck "  and says no closure is recorded"              "$(cd_say2 "$A" "$B" "$S1" "$S1" PASS "" "" | grep -c "no corpus closure")" 1
ck "two EMPTY closures never carry a moved corpus"  "$(cd_rc2  "$A" "$B" "$S1" "$S1" PASS "" "")" 1
ck "same closure but MOVED covered sources re-runs" "$(cd_rc2  "$A" "$B" "$S1" "$S2" PASS "$C1" "$C1")" 1
ck "  and names the sources"                        "$(cd_say2 "$A" "$B" "$S1" "$S2" PASS "$C1" "$C1" | grep -c "covered sources moved")" 1
ck "same closure but a recorded FAIL re-runs"       "$(cd_rc2  "$A" "$B" "$S1" "$S1" FAIL "$C1" "$C1")" 1
ck "an unchanged corpus ignores the closure"        "$(cd_say2 "$A" "$A" "$S1" "$S1" PASS "$C1" "$C2")" CARRY
ck "  and a lane with no closure still carries"     "$(cd_say2 "$A" "$A" "$S1" "$S1" PASS "" "")" CARRY

echo "=== driver: a carried lane is reported but not run ==="
(
  set -euo pipefail
  ROOT="$WORK"; LOG_DIR="$WORK/carry"; mkdir -p "$LOG_DIR"; LEAN_JOBS=4
  fail=0; conditional=0; now(){ date +%s; }; note_time(){ :; }
  Q_TAG=(); Q_LABEL=(); Q_KIND=(); Q_STAMP=(); Q_CARRY=(); carried=0
  STAMP_TSV="$LOG_DIR/stamps.tsv"; : > "$STAMP_TSV"
  CORPUS_STAMP="$(printf 'a%063d' 1)"
  CARRY_FROM=yes; CARRY_TSV="$LOG_DIR/carry.tsv"; CARRY_COMMIT=aaaaaaaabbbbbbbb; CARRY_CORPUS="$CORPUS_STAMP"
  . "$FN"
  ST="$(printf '1%063d' 1)"
  printf '#!/bin/sh\nif [ "$1" = --print-manifest ]; then echo %s; exit 0; fi\necho "VERDICT: GREEN"\n' "$ST" > "$WORK/keyed.sh"
  printf '#!/bin/sh\necho "VERDICT: GREEN"\n' > "$WORK/unkeyed.sh"
  chmod +x "$WORK/keyed.sh" "$WORK/unkeyed.sh"
  printf 'keyed \t%s\tPASS\tORIG1234abcd\n' "$ST" > "$CARRY_TSV"
  queue_lane lean keyed   'keyed '   "$WORK/keyed.sh"
  queue_lane lean unkeyed 'unkeyed ' "$WORK/unkeyed.sh"
  run_queue > "$WORK/carry_run.txt" 2>&1
  adjudicate_queue > "$WORK/carry_adj.txt" 2>&1
  echo "$carried $fail" > "$WORK/carry_counters"
  echo reached > "$WORK/carry_end"
)
ck "the queue survives a lane that must RUN" "$(cat "$WORK/carry_end" 2>/dev/null || echo ABORTED)" reached
ck "both lanes still get a header"   "$(grep -c '^==== formal audit:' "$WORK/carry_adj.txt")" 2
ck "the keyed lane is CARRIED"       "$(grep -c '^  CARRIED  keyed' "$WORK/carry_adj.txt")" 1
ck "the unkeyed lane PASSES for real" "$(grep -c '^  PASS  unkeyed' "$WORK/carry_adj.txt")" 1
ck "the carried lane was NOT started" "$([ -f "$WORK/carry/keyed.rc" ] && echo ran || echo skipped)" skipped
ck "the run lane WAS started"         "$([ -f "$WORK/carry/unkeyed.rc" ] && echo ran || echo skipped)" ran
ck "carried counter survives"         "$(cat "$WORK/carry_counters")" "1 0"
ck "provenance is the ORIGIN audit"   "$(grep -c 'produced by ORIG1234abcd' "$WORK/carry_adj.txt")" 1
ck "and the unkeyed lane said why"    "$(grep -c 'will run unkeyed' "$WORK/carry_run.txt")$(grep -c 'will run unkeyed' "$WORK/carry_adj.txt")" "00"

echo "=== driver: across a MOVED corpus a lane is carried on its own closure, and re-runs when its closure moved ==="
(
  set -euo pipefail
  ROOT="$WORK"; LOG_DIR="$WORK/closure"; mkdir -p "$LOG_DIR"; LEAN_JOBS=4
  fail=0; conditional=0; now(){ date +%s; }; note_time(){ :; }
  Q_TAG=(); Q_LABEL=(); Q_KIND=(); Q_STAMP=(); Q_CSTAMP=(); Q_CARRY=(); carried=0
  STAMP_TSV="$LOG_DIR/stamps.tsv"; : > "$STAMP_TSV"
  CORPUS_STAMP="$(printf 'b%063d' 2)"
  CARRY_FROM=yes; CARRY_TSV="$LOG_DIR/carry.tsv"; CARRY_COMMIT=aaaaaaaabbbbbbbb; CARRY_CORPUS="$(printf 'a%063d' 1)"
  . "$FN"
  ST="$(printf '1%063d' 1)"; CL1="$(printf 'c%063d' 1)"; CL2="$(printf 'd%063d' 2)"
  mk() { printf '#!/bin/sh\nif [ "$1" = --print-manifest ]; then if [ "${SPECIE_MANIFEST_CORPUS_CLOSURE:-0}" = 1 ]; then echo %s; else echo %s; fi; exit 0; fi\necho "VERDICT: GREEN"\n' "$2" "$ST" > "$WORK/$1.sh"; chmod +x "$WORK/$1.sh"; }
  mk samecl "$CL1"; mk movedcl "$CL2"; mk nocl ""
  printf 'samecl \t%s\tPASS\tORIGAAAA\t%s\n' "$ST" "$CL1" > "$CARRY_TSV"
  printf 'movedcl \t%s\tPASS\tORIGBBBB\t%s\n' "$ST" "$CL1" >> "$CARRY_TSV"
  printf 'nocl \t%s\tPASS\tORIGCCCC\t%s\n' "$ST" "$CL1" >> "$CARRY_TSV"
  queue_lane lean samecl  'samecl '  "$WORK/samecl.sh"
  queue_lane lean movedcl 'movedcl ' "$WORK/movedcl.sh"
  queue_lane lean nocl    'nocl '    "$WORK/nocl.sh"
  run_queue > "$WORK/closure_run.txt" 2>&1
  adjudicate_queue > "$WORK/closure_adj.txt" 2>&1
  echo "$carried $fail" > "$WORK/closure_counters"
  echo reached > "$WORK/closure_end"
)
ck "the closure harness reached its end"                 "$(cat "$WORK/closure_end" 2>/dev/null || echo ABORTED)" reached
ck "same closure, moved corpus: CARRIED"                 "$(grep -c '^  CARRIED  samecl' "$WORK/closure_adj.txt")" 1
ck "  and was NOT started"                               "$([ -f "$WORK/closure/samecl.rc" ] && echo ran || echo skipped)" skipped
ck "moved closure, moved corpus: RE-RUN for real"        "$(grep -c '^  PASS  movedcl' "$WORK/closure_adj.txt")" 1
ck "  and WAS started"                                   "$([ -f "$WORK/closure/movedcl.rc" ] && echo ran || echo skipped)" ran
ck "a lane with no closure re-runs across a moved corpus" "$(grep -c '^  PASS  nocl' "$WORK/closure_adj.txt")" 1
ck "only the matching lane was carried"                  "$(cat "$WORK/closure_counters")" "1 0"
ck "the carried row records its closure"                 "$(cut -f1,3,5 "$WORK/closure/stamps.tsv" | grep -c 'samecl.*PASS.*'"$(printf 'c%063d' 1)")" 1
ck "a lane that RAN records the closure it ran on"       "$(cut -f1,5 "$WORK/closure/stamps.tsv" | grep -c 'movedcl.*'"$(printf 'd%063d' 2)")" 1
ck "a carried lane records its key"   "$(cut -f1,3,4 "$WORK/carry/stamps.tsv" | grep -c 'keyed.*PASS.ORIG1234abcd')" 1

echo "=== driver: the --carry-from reader is fail-closed, and keeps each lane's provenance ==="
RD="$WORK/reader.py"
sed -n "/<<'PYCARRY'/,/^PYCARRY$/p" "$AUDIT" | sed '1d;$d' > "$RD"
if ! grep -q 'carried_from' "$RD"; then
  echo "  FAIL could not slice the --carry-from reader out of the driver — has its shape changed?"
  bad=$((bad+1))
else
  python3 -I - "$WORK" <<'PYFIX'
import json, pathlib, sys
w = pathlib.Path(sys.argv[1])
base = {"schema": 3, "audit_commit": "a" * 40, "corpus_stamp": "c" * 64, "carried": 0,
        "verdict": "GREEN", "lanes": [
            {"cmd": "lane_run ",     "stamp": "1" * 64, "verdict": "PASS", "carried_from": ""},
            {"cmd": "lane_red ",     "stamp": "2" * 64, "verdict": "FAIL", "carried_from": ""},
            {"cmd": "lane_carried ", "stamp": "3" * 64, "verdict": "PASS", "carried_from": "b" * 40},
            {"cmd": "lane_nostamp",  "stamp": "",       "verdict": "PASS", "carried_from": ""}]}
(w / "ev3.json").write_text(json.dumps(base))
(w / "ev2.json").write_text(json.dumps(dict(base, schema=2)))
nc = dict(base); nc.pop("corpus_stamp")
(w / "evnc.json").write_text(json.dumps(nc))
(w / "evbad.json").write_text("{ not json")
PYFIX
  rows(){ python3 -I "$RD" "$WORK/$1" "$WORK/t.tsv" >/dev/null 2>&1; awk 'NF{n++} END{print n+0}' "$WORK/t.tsv"; }
  ck "schema 3 yields every recorded lane"  "$(rows ev3.json)"   4
  ck "an OLDER schema yields nothing"       "$(rows ev2.json)"   0
  ck "no corpus stamp yields nothing"       "$(rows evnc.json)"  0
  ck "a file that is not JSON yields nothing" "$(rows evbad.json)" 0
  python3 -I "$RD" "$WORK/ev3.json" "$WORK/t.tsv" > "$WORK/reader.out" 2>&1
  ck "the reader exits 0 on every fixture"  "$(for f in ev3 ev2 evnc evbad; do python3 -I "$RD" "$WORK/$f.json" "$WORK/t.tsv" >/dev/null 2>&1; printf '%s' "$?"; done)" "0000"
  python3 -I "$RD" "$WORK/ev3.json" "$WORK/t.tsv" >/dev/null 2>&1
  ck "a lane that audit RAN gets its commit" \
     "$(awk -F'\t' '$1=="lane_run " {print substr($4,1,8)}' "$WORK/t.tsv")" aaaaaaaa
  ck "a lane it CARRIED keeps its origin" \
     "$(awk -F'\t' '$1=="lane_carried " {print substr($4,1,8)}' "$WORK/t.tsv")" bbbbbbbb
  ck "a recorded FAIL is passed through for the decision to refuse" \
     "$(awk -F'\t' '$1=="lane_red " {print $3}' "$WORK/t.tsv")" FAIL
  ck "a stampless lane is recorded with no stamp" \
     "$(awk -F'\t' '$1=="lane_nostamp" {print ($2=="" ? "empty" : "set")}' "$WORK/t.tsv")" empty
  ck "the reader states the corpus it keyed on" \
     "$(sed -n 's/^CARRY_CORPUS=//p' "$WORK/reader.out" | cut -c1-8)" cccccccc
  ck "and the audit it is carrying from" \
     "$(sed -n 's/^CARRY_COMMIT=//p' "$WORK/reader.out" | cut -c1-8)" aaaaaaaa
fi

echo "=== tip lane: control adjudication ==="
ctl_case(){
  (
    W="$WORK/c$$_$RANDOM"; mkdir -p "$W/bin"; LOG="$W/lane.log"; : > "$LOG"
    say(){ printf '%s\n' "$*" >> "$LOG"; }; die(){ say "LANE RED: $*"; exit 1; }
    now(){ date +%s; }; record(){ :; }; CTL_PIDS=()
    MODE="$1"
    corrupt(){ [ "$MODE" = corrupt_fails ] && return 1; echo '{}' > "$2"; }
    build_splice(){ [ "$MODE" = splice_fails ] && return 1; echo s > "$2"; }
    run_lean(){
      sleep 0.2
      case "$MODE" in
        silent)      printf '  ok  something else\n' > "$2"; echo 0 > "$2.exit" ;;
        lean_timeout) printf '  ok  something else\n  FAIL  marker\n' > "$2"; echo 124 > "$2.exit" ;;
        lean_crash)  printf '  ok  something else\n  FAIL  marker\n' > "$2"; echo 1 > "$2.exit" ;;
        lean_noexit) printf '  ok  something else\n  FAIL  marker\n' > "$2" ;;
        elab_error)  printf 'foo.lean:3:1: error: unknown identifier\n  FAIL  marker\n' > "$2"; echo 0 > "$2.exit" ;;
        broke_all)   printf '  FAIL  marker\n' > "$2"; echo 0 > "$2.exit" ;;
        *)           printf '  ok  something else\n  FAIL  marker\n' > "$2"; echo 0 > "$2.exit" ;;
      esac
    }
    if [ "$MODE" = gen_fails ]; then printf '#!/bin/sh\nexit 1\n' > "$W/bin/python3"; else printf '#!/bin/sh\nexit 0\n' > "$W/bin/python3"; fi
    chmod +x "$W/bin/python3"; PATH="$W/bin:$PATH"
    . "$CTL"
    start_control exec execution_root; start_control state state_root; start_control nonce n_nonce
    for p in "${CTL_PIDS[@]}"; do wait "$p"; done
    [ "$MODE" = lost_status ] && rm -f "$W/exec.ctl.status"
    await_control exec execution_root "FAIL  marker"
    await_control state state_root "FAIL  marker"
    await_control nonce n_nonce "FAIL  marker"
    exit 0
  ) >/dev/null 2>&1
  echo $?
}
ck "all three controls fire -> survives" "$(ctl_case ok)" 0
ck "a silent control -> RED"             "$(ctl_case silent)" 1
ck "a TIMED-OUT run that printed the line -> RED" "$(ctl_case lean_timeout)" 1
ck "a CRASHED run that printed the line -> RED"   "$(ctl_case lean_crash)" 1
ck "no recorded Lean exit status -> RED"          "$(ctl_case lean_noexit)" 1
ck "a splice that did not ELABORATE -> RED"       "$(ctl_case elab_error)" 1
ck "a corruption that broke every check -> RED"   "$(ctl_case broke_all)" 1
ck "corrupt() fails -> RED"              "$(ctl_case corrupt_fails)" 1
ck "generator refuses -> RED"            "$(ctl_case gen_fails)" 1
ck "build_splice fails -> RED"           "$(ctl_case splice_fails)" 1
ck "a vanished status -> RED"            "$(ctl_case lost_status)" 1

echo "=== tip lane: the controls actually overlap ==="
ov=$(
  (
    W="$WORK/ov"; mkdir -p "$W/bin"; LOG="$W/lane.log"; : > "$LOG"
    say(){ :; }; die(){ exit 1; }; now(){ date +%s; }; record(){ :; }; CTL_PIDS=()
    corrupt(){ echo '{}' > "$2"; }; build_splice(){ echo s > "$2"; }
    run_lean(){ sleep 2; printf 'FAIL  marker\n' > "$2"; }
    printf '#!/bin/sh\nexit 0\n' > "$W/bin/python3"; chmod +x "$W/bin/python3"; PATH="$W/bin:$PATH"
    . "$CTL"
    t0=$(date +%s)
    start_control exec execution_root; start_control state state_root; start_control nonce n_nonce
    for p in "${CTL_PIDS[@]}"; do wait "$p"; done
    echo $(( $(date +%s) - t0 ))
  )
)
ck "3 x 2s controls finish in <=3s (serial would be ~6s): ${ov}s" "$([ "$ov" -le 3 ] && echo yes || echo no)" yes

echo "--- $pass passed, $bad failed ---"
if [ "$SELFTEST" = 1 ]; then
  if [ "$bad" -gt 0 ]; then
    echo "==== audit concurrency SELFTEST(${SELFTEST_CASE:-status}): ok — the perturbed driver was caught ===="; exit 0
  else
    echo "==== audit concurrency SELFTEST(${SELFTEST_CASE:-status}): FAILED — the guard was removed and nothing noticed ===="; exit 1
  fi
fi
[ "$bad" = 0 ] || { echo "==== audit concurrency: FAILED ===="; exit 1; }
echo "==== audit concurrency: GREEN ===="
