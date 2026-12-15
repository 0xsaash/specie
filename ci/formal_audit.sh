#!/usr/bin/env bash
# Run the formal audit on a Lean-enabled runner and record the source revision.
# GREEN: all checks pass and obligations close. CONDITIONAL: all lanes pass with declared
# obligations (exit 3). FAILED: a check or KAT fails (exit 1). Exit 2: cannot run (dirty tree,
# untracked formal inputs, missing tools).
#
#   ci/formal_audit.sh [--carry-from <evidence.json>]
#
# With --carry-from, a lane recorded GREEN is reused when its stamp and the corpus key are
# unchanged; otherwise every lane runs. Environment: FORMAL_AUDIT_JOBS (parallel lanes, default 6),
# FORMAL_AUDIT_OUT_DIR (where logs and formal-audit-evidence.json are written).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
fail=0; conditional=0
trap 'rc=$?; echo "==== formal audit: ABORTED — unexpected failure at ${BASH_SOURCE[0]}:${LINENO} (rc $rc); lanes after this point did NOT run ===="' ERR
SOURCE_COMMIT=$(git -C "$ROOT" rev-parse HEAD)
echo "formal audit source: $SOURCE_COMMIT"
if [ -n "$(git -C "$ROOT" status --porcelain --untracked-files=no)" ]; then
  echo "formal audit source: DIRTY — run individual lanes for diagnosis; the full verdict requires a committed tree"
  exit 2
fi
UNTRACKED_FORMAL=$(git -C "$ROOT" ls-files --others --exclude-standard -- formal ci/lean)
if [ -n "$UNTRACKED_FORMAL" ]; then
  echo "formal audit source: untracked formal inputs — commit or remove these before a full verdict:"
  printf '  %s\n' "$UNTRACKED_FORMAL"
  exit 2
fi
missing=""
for tool in git lake cargo python3; do
  command -v "$tool" >/dev/null 2>&1 || missing="$missing $tool"
done
if [ -n "$missing" ]; then
  echo "formal audit: CANNOT RUN — not on PATH:$missing"
  echo "  Every lane needing one of these would report FAIL, indistinguishable from a real finding."
  echo "  PATH=$PATH"
  exit 2
fi

LOG_DIR=$(mktemp -d "${TMPDIR:-/tmp}/specie_formal_audit.XXXXXX")
echo "formal audit logs: $LOG_DIR"

preserve_control_logs() {
  if [ -n "${FORMAL_AUDIT_OUT_DIR:-}" ]; then
    mkdir -p "$FORMAL_AUDIT_OUT_DIR"
    cp "$LOG_DIR"/*.log "$FORMAL_AUDIT_OUT_DIR/"
  fi
}
audit_control() {
  local name="$1"; shift
  if "$@" > "$LOG_DIR/$name.log" 2>&1; then
    echo "  PASS  $name"
  else
    echo "  FAIL  $name (log: $LOG_DIR/$name.log)"
    tail -20 "$LOG_DIR/$name.log"
    preserve_control_logs
    exit 1
  fi
}
audit_control concurrency bash "$ROOT/ci/check_audit_concurrency.sh"
audit_control concurrency_status_selftest env SELFTEST_CASE=status bash "$ROOT/ci/check_audit_concurrency.sh" --selftest
audit_control concurrency_carry_selftest env SELFTEST_CASE=carry bash "$ROOT/ci/check_audit_concurrency.sh" --selftest
audit_control concurrency_closure_selftest env SELFTEST_CASE=closure bash "$ROOT/ci/check_audit_concurrency.sh" --selftest
audit_control concurrency_closure_eq_selftest env SELFTEST_CASE=closure_eq bash "$ROOT/ci/check_audit_concurrency.sh" --selftest
audit_control corpus_closure_selftest python3 -I "$ROOT/ci/lean/corpus_closure.py" --selftest
audit_control lane_manifests bash "$ROOT/ci/check_lane_manifests.sh"
audit_control lane_manifests_selftest bash "$ROOT/ci/check_lane_manifests.sh" --selftest
if [ -n "$(git -C "$ROOT" status --porcelain --untracked-files=no)" ]; then
  echo "formal audit: a bookkeeping control changed tracked source"
  preserve_control_logs
  exit 1
fi

LEAN_JOBS="${FORMAL_AUDIT_JOBS:-6}"
case "$LEAN_JOBS" in ''|*[!0-9]*) echo "formal audit: FORMAL_AUDIT_JOBS must be a number, got '$LEAN_JOBS'"; exit 2 ;; esac
[ "$LEAN_JOBS" -ge 1 ] || { echo "formal audit: FORMAL_AUDIT_JOBS must be >= 1"; exit 2; }
echo "formal audit concurrency: $LEAN_JOBS lane(s) at once"

CORPUS_STAMP="$(bash "$ROOT/ci/lean/corpus_stamp.sh")" || {
  echo "formal audit: the corpus stamp failed — refusing to run without the corpus half of the key"; exit 2; }
echo "formal audit corpus stamp: $CORPUS_STAMP"

CARRY_FROM=""
CARRY_TSV="$LOG_DIR/carry.tsv"
CARRY_COMMIT=""
CARRY_CORPUS=""
: > "$CARRY_TSV"
while [ "$#" -gt 0 ]; do
  case "$1" in
    --carry-from) shift; CARRY_FROM="${1:-}"; [ -n "$CARRY_FROM" ] || { echo "formal audit: --carry-from needs a path"; exit 2; } ;;
    --carry-from=*) CARRY_FROM="${1#*=}" ;;
    *) echo "formal audit: unknown argument '$1'"; exit 2 ;;
  esac
  shift
done

if [ -n "$CARRY_FROM" ]; then
  [ -f "$CARRY_FROM" ] || { echo "formal audit: no such evidence file: $CARRY_FROM"; exit 2; }
  if ! python3 -I - "$CARRY_FROM" "$CARRY_TSV" <<'PYCARRY'
import json, sys
src, out = sys.argv[1], sys.argv[2]
try:
    d = json.load(open(src))
except Exception as e:
    print("formal audit: --carry-from could not be parsed (%s) — nothing will be carried" % e)
    open(out, "w").close()
    raise SystemExit(0)
if int(d.get("schema", 0)) < 3:
    print("formal audit: --carry-from is schema %s, which records no lane stamps — nothing will be carried"
          % d.get("schema"))
    open(out, "w").close()
    raise SystemExit(0)
corpus = d.get("corpus_stamp") or ""
if not corpus:
    print("formal audit: --carry-from records no corpus stamp — nothing will be carried")
    open(out, "w").close()
    raise SystemExit(0)
rows = []
for lane in d.get("lanes") or []:
    cmd, stamp, verdict = lane.get("cmd") or "", lane.get("stamp") or "", lane.get("verdict") or ""
    if "\t" in cmd or "\n" in cmd:
        continue
    origin = lane.get("carried_from") or d.get("audit_commit") or ""
    closure = lane.get("corpus_closure") or ""
    rows.append("%s\t%s\t%s\t%s\t%s" % (cmd, stamp, verdict, origin, closure))
with open(out, "w") as f:
    f.write("\n".join(rows) + ("\n" if rows else ""))
print("formal audit: carrying from %s (%s), %d recorded lane(s), corpus %s"
      % (src, (d.get("audit_commit") or "?")[:12], len(rows), corpus[:16]))
print("CARRY_COMMIT=%s" % (d.get("audit_commit") or ""))
print("CARRY_CORPUS=%s" % corpus)
PYCARRY
  then
    echo "formal audit: --carry-from reader failed — nothing will be carried"
    : > "$CARRY_TSV"
  fi > "$LOG_DIR/carry_read.log" 2>&1
  sed -n '/^CARRY_COMMIT=/!p;' "$LOG_DIR/carry_read.log" | grep -v '^CARRY_CORPUS=' || true
  CARRY_COMMIT="$(sed -n 's/^CARRY_COMMIT=//p' "$LOG_DIR/carry_read.log" | head -1)"
  CARRY_CORPUS="$(sed -n 's/^CARRY_CORPUS=//p' "$LOG_DIR/carry_read.log" | head -1)"
fi

carry_decide() {
  local rec_corpus="$1" cur_corpus="$2" rec_stamp="$3" cur_stamp="$4" rec_verdict="$5" rec_closure="${6:-}" cur_closure="${7:-}"
  # A missing record is never a match: two empty stamps compare equal and would carry unseen lanes.
  [ -n "$rec_corpus" ] || { echo "the evidence records no corpus stamp"; return 1; }
  [ -n "$rec_stamp" ]  || { echo "no recorded stamp for this lane"; return 1; }
  [ -n "$cur_stamp" ]  || { echo "this lane cannot state its own stamp"; return 1; }
  # Only a PASS carries; carrying a recorded failure would silence it.
  [ "$rec_verdict" = "PASS" ] || { echo "the recorded verdict was '$rec_verdict', not PASS"; return 1; }
  if [ "$rec_corpus" != "$cur_corpus" ]; then
    if [ -z "$rec_closure" ] || [ -z "$cur_closure" ]; then
      echo "the corpus moved (${rec_corpus:0:16} -> ${cur_corpus:0:16}) and no corpus closure is recorded for this lane"; return 1
    fi
    [ "$rec_closure" = "$cur_closure" ] \
      || { echo "the corpus moved and its corpus closure moved (${rec_closure:0:16} -> ${cur_closure:0:16})"; return 1; }
  fi
  [ "$rec_stamp" = "$cur_stamp" ] \
    || { echo "its covered sources moved (${rec_stamp:0:16} -> ${cur_stamp:0:16})"; return 1; }
  echo "CARRY"
  return 0
}

verdict_word() {
  local f="$1" c="$2"
  case "$f" in ''|*[!0-9]*) echo "CONTRACT: fail count is not a number ('$f')" >&2; return 1;; esac
  case "$c" in ''|*[!0-9]*) echo "CONTRACT: obligation count is not a number ('$c')" >&2; return 1;; esac
  if   [ "$f" -ne 0 ]; then echo FAILED
  elif [ "$c" -ne 0 ]; then echo CONDITIONAL
  else echo GREEN
  fi
}

carry_lookup() {
  [ -s "$CARRY_TSV" ] || return 0
  awk -F'\t' -v c="$1" '$1 == c { print $2 "\t" $3 "\t" $4 "\t" $5; exit }' "$CARRY_TSV"
}

TIMING_LOG="$LOG_DIR/lane_timings.log"
: > "$TIMING_LOG"
STAMP_TSV="$LOG_DIR/lane_stamps.tsv"
: > "$STAMP_TSV"
now() { date +%s; }
note_time() { printf '%-44s %6ss\n' "$1" "$2" >> "$TIMING_LOG"; }

plain_lane() {
  local name="$1"; shift
  echo "==== formal audit: $name ===="
  local _t0; _t0=$(now)
  if ( cd "$ROOT" && "$@" ) > "$LOG_DIR/$name.log" 2>&1; then
    note_time "$name" "$(( $(now) - _t0 ))"
    echo "  PASS  $name"
  else
    local rc=$?
    note_time "$name" "$(( $(now) - _t0 ))"
    if [ "$name" = lean_proofs ] && [ "$rc" -eq 3 ] \
       && grep -qE '^==== Lean proofs: (CONDITIONAL|INCOMPLETE)' "$LOG_DIR/$name.log"; then
      echo "  CONDITIONAL  $name (declared obligation; log: $LOG_DIR/$name.log)"
      conditional=$((conditional+1))
    elif [ "$name" = premise_boundary ] && [ "$rc" -eq 3 ] \
       && grep -qE '^==== Premise boundary: (CONDITIONAL|INCOMPLETE)' "$LOG_DIR/$name.log"; then
      echo "  CONDITIONAL  $name ($(grep -oE '(CONDITIONAL|INCOMPLETE) — .*' "$LOG_DIR/$name.log" | head -1); log: $LOG_DIR/$name.log)"
      conditional=$((conditional+1))
    else
      echo "  FAIL  $name (rc $rc; log: $LOG_DIR/$name.log)"
      fail=$((fail+1))
    fi
  fi
}

plain_lane fold_weld_faithfulness ./ci/check_fold_weld_faithfulness.sh
plain_lane lean_span_pin ./ci/lean_span_pin.sh
plain_lane premise_route_controls python3 ./ci/lean/premise_route_controls.py --keep-going
plain_lane premise_transpose_control python3 ./ci/lean/premise_transpose_control.py
plain_lane refchain_needles python3 ./ci/lean/check_refchain_needles.py --selftest
plain_lane axiom_coverage python3 ./ci/lean/check_axiom_coverage.py --selftest
plain_lane splice_options python3 ./ci/lean/check_splice_options.py --selftest
# These drivers import the Specie library built by lean_proofs.
plain_lane lean_proofs env SPECIE_NO_STAMPS=1 SPECIE_SKIP_AUDIT_CONTROLS=0 SPECIE_REQUIRE_EXPORT=1 ./ci/check_lean_proofs.sh --require-lean
plain_lane grouping_differential bash -c 'cd prover/validity && LEAN_REQUIRED=1 cargo test --release --test pq_w24_grouping_differential -- --nocapture'
if ! grep -Eq '^test result: ok\. [1-9][0-9]* passed; 0 failed;' "$LOG_DIR/grouping_differential.log"; then
  echo "  FAIL  grouping_differential reported no passing test (or no successful test summary)"
  fail=$((fail+1))
fi
if ! grep -q 'model differential: grouping=' "$LOG_DIR/grouping_differential.log"; then
  echo "  FAIL  grouping_differential produced no model-vs-builder evidence line — the Lean model did not run"
  fail=$((fail+1))
fi
plain_lane witness_lane_differential bash -c 'cd prover/validity && LEAN_REQUIRED=1 cargo test --release --test witness_lane_differential -- --nocapture'
if ! grep -Eq '^test result: ok\. [1-9][0-9]* passed; 0 failed;' "$LOG_DIR/witness_lane_differential.log"; then
  echo "  FAIL  witness_lane_differential reported no passing test"
  fail=$((fail+1))
fi
if ! grep -q 'witness lane differential: 1528 cells, 41 lanes, 6 fixtures' "$LOG_DIR/witness_lane_differential.log"; then
  echo "  FAIL  witness_lane_differential produced no Lean-vs-builder evidence line"
  fail=$((fail+1))
fi
plain_lane sig_lane_differential bash -c 'cd prover/validity && LEAN_REQUIRED=1 cargo test --release --test sig_lane_differential -- --nocapture'
if ! grep -Fxq 'test sig_lane_model_matches_the_composed_trace ... ok' "$LOG_DIR/sig_lane_differential.log"; then
  echo "  FAIL  sig_lane_differential produced no passing signature comparison"
  fail=$((fail+1))
fi
plain_lane builder_gates env TMPDIR="$LOG_DIR" FIXTURES="spend lock register" bash ci/lean/builder_gate_check_all.sh --with-message-lane
plain_lane builder_wiring env TMPDIR="$LOG_DIR" bash ci/lean/builder_wired_check.sh
plain_lane refchain_export_fresh ./ci/check_refchain_export_fresh.sh
plain_lane wrapper_derived_fresh ./ci/check_wrapper_derived_fresh.py
plain_lane perm_wiring_fresh python3 ./ci/lean/check_perm_wiring_fresh.py
plain_lane col_builder_fresh python3 ./ci/lean/check_col_builder_fresh.py
plain_lane wire_attestation ./ci/check_wire_attestation.sh
plain_lane twin_differential ./formal/wire/twin_differential.sh
if ! grep -Eq '^test result: ok\. 1 passed; 0 failed;' "$LOG_DIR/twin_differential.log"; then
  echo "  FAIL  twin_differential reported no passing test"
  fail=$((fail+1))
fi
if ! grep -qE 'twin differential: [0-9]+ cases .*DIFFER 0$' "$LOG_DIR/twin_differential.log"; then
  echo "  FAIL  twin_differential produced no zero-difference evidence line"
  fail=$((fail+1))
fi

Q_TAG=(); Q_LABEL=(); Q_KIND=(); Q_STAMP=(); Q_CSTAMP=(); Q_CARRY=()
carried=0

queue_lane() {
  local kind="$1" tag="$2" label="$3"; shift 3
  local stamp="" cstamp="" rec="" rec_stamp="" rec_verdict="" rec_origin="" rec_closure="" why=""
  if [ "$kind" = lean ]; then
    stamp="$("$@" --print-manifest 2>/dev/null)" || stamp=""
    case "$stamp" in *[^0-9a-f]* | "") stamp="" ;; esac
    [ "${#stamp}" = 64 ] || stamp=""
    cstamp="$(SPECIE_MANIFEST_CORPUS_CLOSURE=1 "$@" --print-manifest 2>/dev/null)" || cstamp=""
    case "$cstamp" in *[^0-9a-f]* | "") cstamp="" ;; esac
    [ "${#cstamp}" = 64 ] || cstamp=""
  fi
  Q_KIND+=("$kind"); Q_TAG+=("$tag"); Q_LABEL+=("$label"); Q_STAMP+=("$stamp"); Q_CSTAMP+=("$cstamp")
  if [ -n "$CARRY_FROM" ]; then
    rec="$(carry_lookup "$label")"
    rec_stamp="$(printf '%s' "$rec" | cut -f1)"
    rec_verdict="$(printf '%s' "$rec" | cut -f2)"
    rec_origin="$(printf '%s' "$rec" | cut -f3)"
    rec_closure="$(printf '%s' "$rec" | cut -f4)"
    [ -n "$rec_origin" ] || rec_origin="$CARRY_COMMIT"
    if why="$(carry_decide "$CARRY_CORPUS" "$CORPUS_STAMP" "$rec_stamp" "$stamp" "$rec_verdict" "$rec_closure" "$cstamp")" \
       && [ "$why" = CARRY ]; then
      Q_CARRY+=("$rec_origin")
    else
      Q_CARRY+=("")
      echo "  ..    will run $tag — ${why:-carry_decide said nothing}"
    fi
  else
    Q_CARRY+=("")
  fi
  { printf 'cd %q\n' "$ROOT"; printf 'exec'; printf ' %q' "$@"; printf '\n'; } > "$LOG_DIR/$tag.cmd"
}

run_queue() {
  local i tag started=0
  for i in "${!Q_TAG[@]}"; do
    tag="${Q_TAG[$i]}"
    if [ -n "${Q_CARRY[$i]}" ]; then echo "  ..    carried $tag (not run)"; continue; fi
    while [ "$(jobs -rp | wc -l | tr -d ' ')" -ge "$LEAN_JOBS" ]; do sleep 2; done
    (
      set +e
      _t0=$(date +%s)
      bash "$LOG_DIR/$tag.cmd" > "$LOG_DIR/$tag.log" 2>&1
      _rc=$?
      echo "$_rc" > "$LOG_DIR/$tag.rc"
      echo $(( $(date +%s) - _t0 )) > "$LOG_DIR/$tag.sec"
      echo "  ..    done $tag (rc $_rc, $(( $(date +%s) - _t0 ))s)"
    ) &
    started=$((started+1))
    echo "  ..    started $tag ($started/${#Q_TAG[@]})"
  done
  wait
  local want=0 j
  for j in "${!Q_TAG[@]}"; do [ -z "${Q_CARRY[$j]}" ] && want=$((want+1)); done
  if [ "$started" -ne "$want" ]; then
    echo "  FAIL  queued ${#Q_TAG[@]} lanes, $want to run, but started $started"
    fail=$((fail+1))
  fi
}

adjudicate_queue() {
  local i tag kind label rc adjudicated=0
  for i in "${!Q_TAG[@]}"; do
    tag="${Q_TAG[$i]}"; kind="${Q_KIND[$i]}"; label="${Q_LABEL[$i]}"
    echo "==== formal audit: $label ===="
    adjudicated=$((adjudicated+1))
    if [ -n "${Q_CARRY[$i]}" ]; then
      echo "  CARRIED  $label (stamp ${Q_STAMP[$i]:0:16}, corpus ${CORPUS_STAMP:0:16}, closure ${Q_CSTAMP[$i]:0:16}, produced by ${Q_CARRY[$i]:0:12})"
      printf '%s\t%s\t%s\t%s\t%s\n' "$label" "${Q_STAMP[$i]}" PASS "${Q_CARRY[$i]}" "${Q_CSTAMP[$i]}" >> "$STAMP_TSV"
      carried=$((carried+1))
      continue
    fi
    if [ -f "$LOG_DIR/$tag.sec" ]; then note_time "$label" "$(cat "$LOG_DIR/$tag.sec")"; fi
    if [ ! -f "$LOG_DIR/$tag.rc" ]; then
      echo "  FAIL  $label (no exit status recorded — the lane crashed or was killed; log: $LOG_DIR/$tag.log)"
      fail=$((fail+1)); continue
    fi
    rc="$(cat "$LOG_DIR/$tag.rc")"
    if [ "$kind" = plain ]; then
      if [ "$rc" -eq 0 ]; then
        echo "  PASS  $label"
        printf '%s\t%s\t%s\t\t%s\n' "$label" "${Q_STAMP[$i]}" PASS "${Q_CSTAMP[$i]}" >> "$STAMP_TSV"
      elif [ "$tag" = premise_boundary ] && [ "$rc" -eq 3 ] \
         && grep -qE '^==== Premise boundary: (CONDITIONAL|INCOMPLETE)' "$LOG_DIR/$tag.log"; then
        echo "  CONDITIONAL  $label ($(grep -oE '(CONDITIONAL|INCOMPLETE) — .*' "$LOG_DIR/$tag.log" | head -1); log: $LOG_DIR/$tag.log)"
        conditional=$((conditional+1))
      else
        echo "  FAIL  $label (rc $rc; log: $LOG_DIR/$tag.log)"
        fail=$((fail+1))
      fi
    else
      if [ "$rc" -eq 0 ] && grep -q '^VERDICT: GREEN' "$LOG_DIR/$tag.log"; then
        echo "  PASS  $label"
        printf '%s\t%s\t%s\t\t%s\n' "$label" "${Q_STAMP[$i]}" PASS "${Q_CSTAMP[$i]}" >> "$STAMP_TSV"
      elif [ "$rc" -eq 0 ]; then
        echo "  FAIL  $label (no green verdict; log: $LOG_DIR/$tag.log)"
        fail=$((fail+1))
      else
        echo "  FAIL  $label (log: $LOG_DIR/$tag.log)"
        fail=$((fail+1))
      fi
    fi
  done
  if [ "$adjudicated" -ne "${#Q_TAG[@]}" ]; then
    echo "  FAIL  queued ${#Q_TAG[@]} lanes but adjudicated $adjudicated"
    fail=$((fail+1))
  fi
}

queue_lane plain premise_boundary premise_boundary ./ci/lean/check_premise_boundary.sh

lean_lane() {
  local lane="$1"; shift
  local tag; tag="$(basename "$lane" .sh)"
  if [ $# -gt 0 ]; then tag="${tag}_$*"; fi
  if ! grep -Eq '^[[:space:]]*(note|say) "VERDICT: GREEN' "$ROOT/$lane"; then
    echo "  FAIL  $lane $* (cannot emit 'VERDICT: GREEN' — its pass condition here is unreachable)"
    fail=$((fail+1))
    return 0
  fi
  queue_lane lean "$tag" "$lane $*" "$lane" "$@"
}

lean_lane ci/lean/validate_refchain_regtest_tip.sh
for _kat in dig accept bridge env exec payload pow; do
  lean_lane ci/lean/validate_kat.sh "$_kat"
done

QUEUED=${#Q_TAG[@]}
echo "  ..    second phase: $QUEUED lanes, $LEAN_JOBS at a time"
PHASE2_T0=$(now)
run_queue
note_time "second-phase wall clock ($QUEUED lanes)" "$(( $(now) - PHASE2_T0 ))"
adjudicate_queue

if [ "$(git -C "$ROOT" rev-parse HEAD)" != "$SOURCE_COMMIT" ] \
   || [ -n "$(git -C "$ROOT" status --porcelain --untracked-files=no)" ] \
   || [ -n "$(git -C "$ROOT" ls-files --others --exclude-standard -- formal ci/lean)" ]; then
  echo "  FAIL  source changed while the audit was running"
  fail=$((fail+1))
fi

VERDICT=$(verdict_word "$fail" "$conditional") || { echo "==== formal audit: FAILED — the verdict counters are not countable ===="; exit 1; }
case "$VERDICT" in
  GREEN)       [ "$fail" -eq 0 ] && [ "$conditional" -eq 0 ] || VERDICT=CONTRACT_BREACH ;;
  CONDITIONAL) [ "$fail" -eq 0 ] && [ "$conditional" -ge 1 ] || VERDICT=CONTRACT_BREACH ;;
  FAILED)      [ "$fail" -ne 0 ]                             || VERDICT=CONTRACT_BREACH ;;
  *)           VERDICT=CONTRACT_BREACH ;;
esac
if [ "$VERDICT" = CONTRACT_BREACH ]; then
  echo "==== formal audit: FAILED — CONTRACT: the verdict word contradicts its own counters"
  echo "     (fail=$fail, declared obligations=$conditional). GREEN requires both at zero; CONDITIONAL"
  echo "     requires no failure and at least one declared obligation; FAILED requires a failure. ===="
  exit 1
fi
OUT_DIR=${FORMAL_AUDIT_OUT_DIR:-$LOG_DIR}
mkdir -p "$OUT_DIR"
echo "  ..    $carried lane(s) carried forward, $(( ${#Q_TAG[@]} - carried )) run"
python3 - "$ROOT" "$LOG_DIR" "$OUT_DIR" "$SOURCE_COMMIT" "$VERDICT" "$CORPUS_STAMP" "$carried" <<'PY'
import hashlib, json, pathlib, subprocess, sys, tarfile
root, logs, out = map(pathlib.Path, sys.argv[1:4])
commit, verdict = sys.argv[4:6]
corpus_stamp, carried = sys.argv[6], int(sys.argv[7])
lanes = []
stamp_tsv = logs / "lane_stamps.tsv"
if stamp_tsv.exists():
    for line in stamp_tsv.read_text().splitlines():
        if not line.strip():
            continue
        parts = line.split("\t")
        while len(parts) < 5:
            parts.append("")
        lanes.append({"cmd": parts[0], "stamp": parts[1], "verdict": parts[2],
                      "carried_from": parts[3], "corpus_closure": parts[4]})
out.mkdir(parents=True, exist_ok=True)
archive = out / "formal-audit-logs.tar.gz"
with tarfile.open(archive, "w:gz") as tar:
    for path in sorted(logs.glob("*.log")):
        tar.add(path, arcname=path.name)
log_digest = hashlib.sha256()
with archive.open("rb") as handle:
    for chunk in iter(lambda: handle.read(1 << 20), b""):
        log_digest.update(chunk)
def oid(tree):
    return subprocess.check_output(["git", "rev-parse", f"{commit}:{tree}"], cwd=root, text=True).strip()
sys.path.insert(0, str(root / "ci"))
from release_scope import RELEASE_TREES, object_oid_at
trees = [object_oid_at(root, commit, t) for t in RELEASE_TREES]
evidence = {
    "schema": 3,
    "release_scope": list(RELEASE_TREES),
    "audit_commit": commit,
    "formal_tree": oid("formal"),
    "release_trees_hash": hashlib.sha256("\n".join(trees).encode()).hexdigest(),
    "verdict": verdict,
    "log_file": archive.name,
    "log_sha256": log_digest.hexdigest(),
    "corpus_stamp": corpus_stamp,
    "carried": carried,
    "lanes": lanes,
}
(out / "formal-audit-evidence.json").write_text(json.dumps(evidence, indent=2) + "\n")
print(f"formal audit evidence: {out / 'formal-audit-evidence.json'}")
PY

if [ "$fail" -ne 0 ]; then echo "==== formal audit: FAILED ($fail) ===="; exit 1; fi
if [ "$conditional" -ne 0 ]; then
  echo "==== formal audit: CONDITIONAL — every lane PASSED; $conditional declared obligation(s) stand ===="
  exit 3
fi
echo "==== formal audit: GREEN ===="
