#!/usr/bin/env bash
# Gate: the Lean proofs are machine-checked and free of sorry and custom axioms.
#
# Covers the `provable => node_valid` seam theorems and the extracted-constraint faithfulness
# proofs under formal/Specie. Layers: a comment-aware source scan for sorry/axiom (needs no
# toolchain), several drift detectors comparing the model with production and its goldens, the PoW
# production comparison, and `lake build` followed by an axiom audit that allows only propext,
# Classical.choice and Quot.sound, with negative controls.
#
# Usage: check_lean_proofs.sh [--require-lean] [--scan-only] [--drift-only]
# Without the toolchain the lake layer is skipped with a warning unless --require-lean (or
# LEAN_REQUIRED=1) is set. --scan-only runs the source layer; --drift-only runs only the drift
# detectors. Exit 3 means a declared standing obligation remains; exit 1 means a regression.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT/formal"
REQUIRE=${LEAN_REQUIRED:-0}; SCAN_ONLY=0; DRIFT_ONLY=0
for a in "$@"; do case "$a" in --require-lean) REQUIRE=1;; --scan-only) SCAN_ONLY=1;;
  --drift-only) DRIFT_ONLY=1; SCAN_ONLY=1;; *) echo "unknown arg $a"; exit 2;; esac; done
fail=0; owed=0

GATE_CLONE=$(basename "$ROOT")
LOCK_KIND=""; [ "$DRIFT_ONLY" = "1" ] && LOCK_KIND=".drift"
GATE_LOCK="${TMPDIR:-/tmp}/$GATE_CLONE$LOCK_KIND.lock"
if ! mkdir "$GATE_LOCK" 2>/dev/null; then
  echo "  LOCK     another build or gate holds $GATE_LOCK for this clone — refusing to run concurrently."
  [ -f "$GATE_LOCK/owner" ] && sed 's/^/           holder: /' "$GATE_LOCK/owner"
  exit 1
fi
{ echo "GATE_PID=$$"; date -u +gate_started=%Y%m%dT%H%M%SZ; } > "$GATE_LOCK/owner" 2>/dev/null || true
TMPD=$(mktemp -d "${TMPDIR:-/tmp}/specie_lean_gate.XXXXXX") || {
  echo "  TMPDIR   could not create a private scratch directory — refusing to run with shared paths"
  exit 1
}
trap 'if [ -n "${TMPD:-}" ]; then
        if [ "${GATE_OK:-0}" = "1" ]; then rm -rf "$TMPD";
        else echo "  (gate scratch KEPT for diagnosis: $TMPD)" >&2; fi
      fi
      if [ -n "${GATE_LOCK:-}" ]; then rm -f "$GATE_LOCK/owner"; rmdir "$GATE_LOCK" 2>/dev/null || true; fi' EXIT

if command -v sha256sum >/dev/null 2>&1; then HASHER="sha256sum"; else HASHER="shasum -a 256"; fi
STAMPDIR="${XDG_CACHE_HOME:-$HOME/.cache}/specie-gate"
mkdir -p "$STAMPDIR" 2>/dev/null || STAMPDIR=""
STAMP_SKIPPED=""
stage_digest() {
  ( cd "$ROOT" && for f in "$@"; do
      printf '%s ' "$f"
      if [ -f "$f" ]; then $HASHER "$f" | cut -d' ' -f1; else echo MISSING; fi
    done ) | $HASHER | cut -d' ' -f1
}
stage_fresh() {
  [ "${SPECIE_NO_STAMPS:-0}" = "1" ] && return 1
  [ -n "$STAMPDIR" ] || return 1
  [ "$(cat "$STAMPDIR/$1" 2>/dev/null)" = "$2" ]
}
stage_pass() {
  [ -n "$STAMPDIR" ] && printf '%s' "$2" > "$STAMPDIR/$1" 2>/dev/null || true
}

_H=$(command -v sha256sum || command -v shasum)
AUDITED_SRC=$( { find "$ROOT/formal/Specie" -name "*.lean" -type f | sed "s|^$ROOT/||"; \
                 find "$ROOT/formal" "$ROOT/formal/drivers" -maxdepth 1 -name "*.lean" -type f | sed "s|^$ROOT/||"; \
                 find "$ROOT/formal/instances" "$ROOT/formal/kat" -name "*.lean" -type f | sed "s|^$ROOT/||"; } \
  | LC_ALL=C sort -u | ( cd "$ROOT" && xargs $_H ) | $_H | cut -d" " -f1 )
echo "  src      formal/ source stamp: ${AUDITED_SRC:0:16}  (this verdict covers THIS tree and no other)"

SCAN="$ROOT/ci/lean/strip_comments_scan.py"

if ! python3 "$SCAN" --selftest; then
  echo "  SELFCHK  the comment/string tokenizer violates its own invariant (above)"
  fail=$((fail+1))
fi

T=$(mktemp -d)
printf '/- no sorry here -/\n/-- docstring, also no `sorry` -/\n-- sorry\ntheorem t : True := trivial /- /- nested sorry -/ -/\n' > "$T/ok.lean"
printf 'theorem t : True := by sorry\n' > "$T/bad1.lean"
printf 'axiom bad : False\n' > "$T/bad2.lean"
if ! python3 "$SCAN" "$T/ok.lean" >/dev/null; then echo "  SELFCHK  scanner flagged a COMMENTED sorry (false positive) — scanner broken"; fail=$((fail+1)); fi
if python3 "$SCAN" "$T/bad1.lean" >/dev/null; then echo "  SELFCHK  scanner MISSED a real sorry — scanner broken"; fail=$((fail+1)); fi
if python3 "$SCAN" "$T/bad2.lean" >/dev/null; then echo "  SELFCHK  scanner MISSED an axiom declaration — scanner broken"; fail=$((fail+1)); fi
rm -rf "$T"

if ! python3 "$SCAN" Specie/ Specie.lean drivers/ kat/ instances/; then
  echo "  SORRY/AXIOM   a Lean source admits a goal or asserts a custom axiom (see hits above)"
  fail=$((fail+1))
else
  echo "  ok       source scan: no sorry / no custom axiom in code (Specie/ + drivers/ + kat/ + instances/, comments stripped)"
fi

if ! python3 "$ROOT/ci/lean/check_axiom_boundary.py"; then
  echo "  AXIOMS   the axiom boundary moved, or the lanes disagree on the trusted set (above)"
  fail=$((fail+1))
fi
if ! python3 "$ROOT/ci/lean/check_module_closure.py"; then
  echo "  CLOSURE  a Specie/ module is outside Specie.lean's import closure (so lake and the axiom audit never see it)"
  fail=$((fail+1))
elif ! python3 "$ROOT/ci/lean/check_module_closure.py" --selftest > /dev/null; then
  echo "  DEAD     the module-closure check did not detect its own negative controls"
  fail=$((fail+1))
else
  echo "  ok       every Specie/ module is in Specie.lean's import closure (by name, negative-controlled)"
fi
if ! python3 "$ROOT/ci/lean/check_generator_enumeration.py"; then
  echo "  ENUM     a gate reachable from ModPremises/Owed is in NO generator's universe (so it is neither proved nor listed as owed)"
  fail=$((fail+1))
elif ! python3 "$ROOT/ci/lean/check_generator_enumeration.py" --selftest > /dev/null; then
  echo "  DEAD     the generator-enumeration check did not detect its own negative controls"
  fail=$((fail+1))
else
  echo "  ok       every gate reachable from ModPremises/Owed is in some generator's universe (count pinned, negative-controlled)"
fi
if ! python3 "$ROOT/ci/lean/check_witness_surface.py"; then
  echo "  SURFACE  a builder definition reads an unsupplied column, or the zero-valued/gated counts moved"
  fail=$((fail+1))
elif ! python3 "$ROOT/ci/lean/check_witness_surface.py" --selftest > /dev/null; then
  echo "  DEAD     the witness-surface check did not detect its own negative controls"
  fail=$((fail+1))
else
  echo "  ok       every column a builder definition reads is supplied; 104 zero-valued, 4 gated (pinned, negative-controlled)"
fi
if ! python3 "$ROOT/ci/lean/reconcile_block_claims.py" --selftest > /dev/null; then
  python3 "$ROOT/ci/lean/reconcile_block_claims.py" --selftest || true
  echo "  RECONCIL the derives/assumes/excludes statement fails its own controls — its columns mean nothing"
  fail=$((fail+1))
else
  echo "  ok       the reconciliation statement's columns partition the AIR and match the premise pins"
fi
if ! python3 "$ROOT/ci/lean/check_level_bounds.py"; then
  echo "  LEVEL    a predicate quantifies a level unbounded over a row-offset accessor (so it holds of no multi-instance trace)"
  fail=$((fail+1))
elif ! python3 "$ROOT/ci/lean/check_level_bounds.py" --selftest > /dev/null; then
  echo "  DEAD     the level-bound check did not detect its own negative controls"
  fail=$((fail+1))
else
  echo "  ok       every level quantifier over a row-offset accessor is bounded (pinned, negative-controlled)"
fi
if ! python3 "$ROOT/ci/lean/gen_hold_sat.py" --selftest > /dev/null; then
  echo "  HOLDGEN  gen_hold_sat.py's guard comparator fails its own controls (a broken one is SILENT: it under-emits)"
  fail=$((fail+1))
else
  echo "  ok       the hold generator's guard comparator discriminates (order, operators, soundness)"
fi
if ! python3 -I "$ROOT/ci/lean/check_terminal_carried.py" --selftest > /dev/null \
   || ! python3 -I "$ROOT/ci/lean/check_terminal_carried.py" > /dev/null; then
  echo "  CARRIED  the terminal theorem's carried-condition list moved, or its controls fail (run ci/lean/check_terminal_carried.py)"
  fail=$((fail+1))
else
  echo "  ok       the terminal theorem's carried conditions match their pin (added/removed/ValidBlock controlled)"
fi
if ! python3 -I "$ROOT/ci/lean/check_class_shape.py" --selftest > /dev/null \
   || ! python3 -I "$ROOT/ci/lean/check_class_shape.py" > /dev/null; then
  echo "  CLASSSHAPE  ClassShape's class table / capacity formula disagrees with state_machine.rs, or its controls fail (run ci/lean/check_class_shape.py)"
  fail=$((fail+1))
else
  echo "  ok       the class table and the capacity formula match production (mutation-controlled)"
fi
if ! python3 -I "$ROOT/ci/lean/check_threaded_guards.py" --selftest > /dev/null \
   || ! python3 -I "$ROOT/ci/lean/check_threaded_guards.py" > /dev/null; then
  echo "  THREADED  a free-assignment theorem is missing a threaded hold guard, or a generator stopped using the helper (run ci/lean/check_threaded_guards.py)"
  fail=$((fail+1))
else
  echo "  ok       every free-assignment theorem declares every threaded hold guard (mutation-controlled)"
fi
# (1c) the field lift's hand-written gate premises are AIR gates, in one of two forms. LITERAL: a `-- GOLDEN:`
#      translation. IDENTITY: a `-- IDENTITY: <region> <alias>` line and a body that is just that region's
if ! python3 "$ROOT/ci/lean/check_derived_gates.py"; then
  echo "  GOLDEN   a hand-written lift premise is not a gate of the deployed AIR (or not its translation)"
  fail=$((fail+1))
else
  echo "  ok       derived-gate lint: every hand-written lift premise is an AIR gate (literal or identity-pinned)"
fi
if ! python3 "$ROOT/ci/lean/check_derived_gates.py" --selftest >/dev/null; then
  echo "  DGCTL    the derived-gate lint fails its own controls — a hand premise could name a non-gate,"
  echo "           or an identity-pinned one could resolve to nothing (ci/lean/check_derived_gates.py --selftest)"
  fail=$((fail+1))
fi
if ! python3 "$ROOT/ci/lean/check_region_consumers.py" --selftest > /dev/null; then
  python3 "$ROOT/ci/lean/check_region_consumers.py" --selftest || true
  echo "  CONSUMERS the region-consumer detector's own controls FAIL — its verdict means nothing"
  fail=$((fail+1))
elif ! python3 "$ROOT/ci/lean/check_region_consumers.py"; then
  echo "  CONSUMERS the positional AIR-consumer surface changed — a renumber could re-point a proof"
  fail=$((fail+1))
fi
if ! bash "$ROOT/ci/check_audit_roster.sh" > /dev/null; then
  bash "$ROOT/ci/check_audit_roster.sh" || true
  echo "  ROSTER   the audit's lane roster has changed — a lane left or joined without being declared"
  fail=$((fail+1))
else
  echo "  ok       audit lane roster: all declared lanes invoked in dependency order"
fi
if ! python3 "$ROOT/ci/lean/check_nativechecks_inventory.py"; then
  echo "  INVENTORY the NativeChecks inventory and the structure disagree — a native assumption is untracked"
  fail=$((fail+1))
fi
if ! bash "$ROOT/ci/check_refchain_export_fresh.sh" --pins-only > /dev/null; then
  bash "$ROOT/ci/check_refchain_export_fresh.sh" --pins-only || true
  echo "  EXPORT   a RefChain fixture's producer has changed — the fixture may be stale against production"
  fail=$((fail+1))
else
  echo "  ok       RefChain fixture producers unchanged since export (pins only; freshness needs the cargo half)"
fi
if ! python3 "$ROOT/ci/check_wrapper_derived_fresh.py" > /dev/null; then
  python3 "$ROOT/ci/check_wrapper_derived_fresh.py" || true
  echo "  WRAPPER  a wrapper-derived fixture is stale beyond the pinned baseline"
  fail=$((fail+1))
else
  echo "  ok       every wrapper-derived fixture is bound to a wrapper digest; none stale beyond baseline"
fi
if ! python3 "$ROOT/ci/lean/gen_difficulty_vectors.py" --verify; then
  echo "  VECTORS  AsertSpec's generated difficulty vectors are stale vs conformance/difficulty_kats.json"
  fail=$((fail+1))
fi
if ! python3 "$ROOT/ci/lean/gen_history_consts.py" --verify; then
  echo "  HISTORY  HistoryConcrete's generated constants are stale vs conformance/history_accumulator_kats.json"
  fail=$((fail+1))
fi
if ! python3 "$ROOT/ci/lean/gen_bool_cols.py" --check; then
  echo "  BOOLCOLS Gen/LiftBoolCols.lean is not what the AIR's booleanity gates say (regenerate: ci/lean/gen_bool_cols.py)"
  fail=$((fail+1))
fi
if [ $DRIFT_ONLY -eq 1 ]; then
  echo "  (skipped in --drift-only: generated-lift freshness; the formal audit runs it)"
elif ! python3 "$ROOT/ci/lean/check_lifts_fresh.py"; then
  echo "  STALE    a generated Lift*.lean differs from the generator's output (regenerate: cd formal && python3 ../ci/lean/lift_regions.py <region>)"
  fail=$((fail+1))
else
  echo "  ok       generated lifts are current"
fi
if ! python3 "$ROOT/ci/lean/check_lift_subjects.py"; then
  echo "  SUBJECTS a generated lift no longer proves the subject set the ledger holds (ci/lean/lift_subjects.tsv)"
  fail=$((fail+1))
else
  echo "  ok       every generated lift proves its ledgered subject set"
fi
if ! python3 "$ROOT/ci/lean/check_no_positional_refs.py"; then
  echo "  POSREF   a consumer names a positional gate of a pinned region — use its \`ogcN\` alias"
  fail=$((fail+1))
else
  echo "  ok       no positional gate references in pinned regions"
fi
if ! python3 "$ROOT/ci/lean/check_identity_defs.py"; then
  echo "  IDDEFS   an identity alias is missing or defined with a different expression than its golden pins"
  fail=$((fail+1))
else
  echo "  ok       identity definitions match their goldens (all regions, all roles)"
fi
if [ $DRIFT_ONLY -eq 1 ]; then
  echo "  (skipped in --drift-only: the declared-obligation ledger blocks by design; the formal audit runs it)"
else
  python3 "$ROOT/ci/lean/check_premise_obligations.py"
  premise_rc=$?
  case "$premise_rc" in
    0) echo "  ok       assumption interface pinned; no obligation stands, threaded or external" ;;
    3) echo "  OWED     a DECLARED obligation stands; ledger shape and counts are intact"
       owed=$((owed+1)) ;;
    *) echo "  PREMISE  ModPremises' assumption interface or declared obligation count changed"
       fail=$((fail+1)) ;;
  esac
fi
if ! python3 "$ROOT/ci/lean/gen_extracted_air_spaces.py" --check; then
  echo "  AIRSPACE the extracted column-space table is stale against the extractor (ci/lean/gen_extracted_air_spaces.py)"
  fail=$((fail+1))
elif ! python3 "$ROOT/ci/lean/gen_extracted_air_spaces.py" --selftest > /dev/null; then
  echo "  AIRSPACE ci/lean/gen_extracted_air_spaces.py fails its own controls"
  fail=$((fail+1))
fi

if ! python3 "$ROOT/ci/lean/check_dead_columns.py"; then
  echo "  DEADCOL  handwritten Lean names a main column no gate constrains (retired, or unextracted)"
  fail=$((fail+1))
else
  echo "  ok       every handwritten column reference is constrained, or declared stale-and-owed"
fi
if ! python3 "$ROOT/ci/lean/check_dead_columns.py" --selftest >/dev/null; then
  echo "  DEADCTL  the dead-column control FAILED — the GOLDEN route may not be counting"
  fail=$((fail+1))
fi
if ! python3 "$ROOT/ci/lean/check_gate_lists.py"; then
  echo "  GATELIST a hand-written gate list names a gate that does not exist, or no longer covers its region"
  fail=$((fail+1))
else
  echo "  ok       every gate list names live gates; the whole-region lists cover theirs"
fi
if ! python3 "$ROOT/ci/lean/check_gate_lists.py" --selftest >/dev/null; then
  echo "  GLISTCTL the gate-list control FAILED — region sets may be parsing empty again"
  fail=$((fail+1))
fi
if ! python3 "$ROOT/ci/lean/gen_gate_identities.py" --selftest >/dev/null; then
  echo "  IDGENCTL gen_gate_identities.py fails its own controls — regenerating a region's identity golden"
  echo "           may DROP aliases whose consumers still name them (ci/lean/gen_gate_identities.py --selftest)"
  fail=$((fail+1))
fi
if ! python3 "$ROOT/ci/lean/check_identity_defs.py" --selftest >/dev/null; then
  echo "  IDDEFCTL the identity-definition control FAILED — no-lift regions may be unvalidated again"
  fail=$((fail+1))
fi
if ! python3 "$ROOT/ci/lean/check_no_positional_refs.py" --selftest >/dev/null; then
  echo "  POSCTL   the positional-guard control FAILED — a comment may be able to widen scope again"
  fail=$((fail+1))
fi
if ! python3 "$ROOT/ci/lean/check_lift_subjects.py" --selftest >/dev/null; then
  echo "  SUBJCTL  the lift-subject control FAILED — a narrowing may pass as freshness again"
  fail=$((fail+1))
fi
if ! python3 "$ROOT/ci/lean/lift_regions.py" --selftest >/dev/null; then
  echo "  IDCTRL   the identity-definition control FAILED — the def-vs-golden comparison is not working"
  fail=$((fail+1))
else
  echo "  ok       identity-definition control passes"
fi
if ! python3 "$ROOT/ci/lean/check_perm_wirings.py"; then
  echo "  DRIFT    a Lean perm premise's base/wiring lane is not the one the twin checks against the AIR"
  fail=$((fail+1))
elif ! python3 "$ROOT/ci/lean/check_perm_wirings.py" --selftest > /dev/null; then
  echo "  DEAD     the perm-wiring check did not detect its own negative controls (helper body / base mutations)"
  fail=$((fail+1))
else
  echo "  ok       perm-block bases and wiring LANES agree with the twin's AIR-checked table (negative-controlled)"
fi
if ! python3 "$ROOT/ci/lean/check_lean_consts.py"; then
  echo "  CONSTS   a Lean-pinned constant does not equal the production value"
  fail=$((fail+1))
elif ! python3 "$ROOT/ci/lean/check_lean_consts.py" --selftest > /dev/null; then
  echo "  DEAD     the Lean-constant check did not detect its own negative controls"
  fail=$((fail+1))
else
  echo "  ok       Lean-pinned constants equal production (negative-controlled, incl. the historical DOM_TREE)"
fi
if ! python3 "$ROOT/ci/lean/check_inline_consts.py"; then
  echo "  INLINE   a production constant is hand-typed in Lean with no name that check_lean_consts compares"
  fail=$((fail+1))
elif ! python3 "$ROOT/ci/lean/check_inline_consts.py" --selftest > /dev/null; then
  echo "  INLCTL   the inline-constant gate did not detect its own negative controls"
  fail=$((fail+1))
else
  echo "  ok       every production constant in handwritten Lean is pinned by a name, or declared a coincidence"
fi
# Which Lean sources are generated, decided in one place: every generated source must carry a marker form
# that ci/lean/leanfiles.py recognises.
if ! python3 "$ROOT/ci/lean/leanfiles.py"; then
  echo "  GENFORM  a generated Lean source carries a marker no form recognises, or a form's count moved"
  fail=$((fail+1))
else
  echo "  ok       every generated Lean source is recognised by a declared marker form"
fi

if ! python3 "$ROOT/ci/check_column_table.py"; then
  echo "  COLUMNS  block_tx24::COLUMNS does not name the main-trace chain (ci/check_column_table.py)"
  fail=$((fail+1))
elif ! python3 "$ROOT/ci/check_column_table.py" --selftest > /dev/null; then
  echo "  DEAD     the column-table check did not detect its own negative controls"
  fail=$((fail+1))
else
  echo "  ok       the AIR column table names every chain column (negative-controlled)"
fi

#       golden anchors (`-- GOLDEN:` and the `def g*` that follows one) are NOT re-pointed — they are
if ! python3 "$ROOT/ci/lean/gen_column_symbols.py" --check; then
  echo "  COLSYM   formal/Specie/Gen/AirColumnSymbols.lean is stale (ci/lean/gen_column_symbols.py)"
  fail=$((fail+1))
elif ! python3 "$ROOT/ci/lean/rename_to_column_symbols.py" --check; then
  echo "  COLREF   a declared file still names a column by literal (ci/lean/rename_to_column_symbols.py)"
  fail=$((fail+1))
elif ! python3 "$ROOT/ci/lean/rename_to_column_symbols.py" --selftest > /dev/null; then
  echo "  COLREF   ci/lean/rename_to_column_symbols.py fails its own controls (it reads BOTH \`l\` and \`hcanon\`)"
  fail=$((fail+1))
fi
if ! python3 "$ROOT/ci/lean/check_hcanon_space.py"; then
  echo "  HCANON   \`hcanon\` is used as a main-trace accessor where the file binds it over another space"
  fail=$((fail+1))
elif ! python3 "$ROOT/ci/lean/check_hcanon_space.py" --selftest > /dev/null; then
  echo "  HCANON   ci/lean/check_hcanon_space.py fails its own controls"
  fail=$((fail+1))
fi
if ! python3 "$ROOT/ci/lean/gen_symbol_tables.py" --check; then
  echo "  SYMTAB   a published column vocabulary is stale (python3 ci/lean/gen_symbol_tables.py)"
  fail=$((fail+1))
elif ! python3 "$ROOT/ci/lean/colsym.py" > /dev/null; then
  echo "  SYMTAB   ci/lean/colsym.py fails its own controls (the symbol/column round trip)"
  fail=$((fail+1))
fi
if ! python3 "$ROOT/ci/lean/check_golden_readers.py"; then
  echo "  GOLDRD   a tool reads an identity golden's expressions without translating its column names"
  fail=$((fail+1))
elif ! python3 "$ROOT/ci/lean/check_golden_readers.py" --selftest > /dev/null; then
  echo "  GOLDRD   ci/lean/check_golden_readers.py fails its own controls"
  fail=$((fail+1))
fi
if ! python3 "$ROOT/ci/lean/gen_work_column_symbols.py" --check; then
  echo "  WORKSYM  Gen/WorkColumnSymbols.lean is stale, or a Work symbol collides with a block_tx24 one"
  fail=$((fail+1))
fi

if ! python3 "$ROOT/ci/lean/check_base_fee_generators.py"; then
  echo "  BFNGEN   the base-fee modules are not what their generators produce (ci/lean/check_base_fee_generators.py)"
  fail=$((fail+1))
elif ! python3 "$ROOT/ci/lean/check_base_fee_generators.py" --selftest > /dev/null; then
  echo "  BFNGEN   ci/lean/check_base_fee_generators.py fails its own controls"
  fail=$((fail+1))
fi

if ! python3 "$ROOT/ci/lean/shift_drill.py" > /dev/null; then
  echo "  COLDRILL the column symbols do not survive a column insert as they must (ci/lean/shift_drill.py)"
  fail=$((fail+1))
else
  echo "  ok       column symbols survive a boundary insert, and a block split fails loudly (shift drill)"
fi

PERM_DIG=$(stage_digest ci/lean/perm_gen.py formal/extracted/poseidon2_perm_equations.txt \
  formal/Specie/Gen/Poseidon2Consts.lean formal/Specie/Gen/GenPerm.lean formal/Specie/Gen/GenPermPart.lean \
  formal/Specie/Gen/GenPermConnect.lean formal/Specie/Gen/GenPermRaw.lean)
if stage_fresh perm "$PERM_DIG"; then
  echo "  ok       perm equations + generator self-test: inputs unchanged since the last PASS (${PERM_DIG:0:12})"
  STAMP_SKIPPED="$STAMP_SKIPPED perm"
elif ! python3 "$ROOT/ci/lean/perm_gen.py" --verify; then
  echo "  STALE    a generated perm file is not the generator's output for the current export (run ci/lean/perm_gen.py)"
  fail=$((fail+1))
elif ! python3 "$ROOT/ci/lean/perm_gen.py" --selftest > /dev/null; then
  echo "  DEAD     the perm-equation generator did not detect its own negative controls"
  fail=$((fail+1))
else
  echo "  ok       generated perm equations are current (export-derived, negative-controlled)"
  stage_pass perm "$PERM_DIG"
fi
if [ $SCAN_ONLY -eq 1 ]; then
  MODE=scan-only; [ $DRIFT_ONLY -eq 1 ] && MODE=drift-only
  if [ $fail -ne 0 ]; then echo "==== LEAN PROOFS FAILED ($MODE) ===="; exit 1; fi
  GATE_OK=1
  if [ $owed -ne 0 ]; then echo "==== Lean proofs: $MODE CONDITIONAL (declared obligation stands) ===="; exit 3; fi
  echo "==== Lean proofs: $MODE GREEN ===="; exit 0
fi

LAKE=""
if command -v lake >/dev/null 2>&1; then LAKE="lake";
elif [ -x "$HOME/.elan/bin/lake" ]; then LAKE="$HOME/.elan/bin/lake"; fi
if [ -n "$LAKE" ] && [ "$LAKE" != "lake" ]; then PATH="$(dirname "$LAKE"):$PATH"; export PATH; fi
if [ -n "$LAKE" ]; then
  echo "  ..   lake build (formal/, Lean $(cat lean-toolchain 2>/dev/null))"
  if ! "$LAKE" build >"$TMPD/lean_build.log" 2>&1; then
    echo "  BUILD   lake build FAILED — a proof no longer type-checks:"
    tail -20 "$TMPD/lean_build.log" | sed 's/^/           /'
    fail=$((fail+1))
  else
    echo "  ok       lake build: all proofs type-check"
    if python3 "$ROOT/ci/lean/perm_gen.py" --out-probe >/dev/null 2>&1; then
      if ! "$LAKE" build Specie.GenPermOutProbePos >"$TMPD/lean_outprobe_pos.log" 2>&1; then
        echo "  BUILD   the UNMUTATED output projection does not type-check (positive control)"
        fail=$((fail+1))
      elif "$LAKE" build Specie.GenPermOutProbeNeg >"$TMPD/lean_outprobe_neg.log" 2>&1; then
        echo "  DEAD     a changed RETURNED lane still type-checks — the output-projection check is not live"
        fail=$((fail+1))
      elif ! grep -qiE "tactic .decide. proved that the proposition" "$TMPD/lean_outprobe_neg.log"; then
        echo "  DEAD     the mutated projection failed, but NOT with the \`decide\` rejection — the control is not"
        echo "           measuring what it claims:"
        tail -5 "$TMPD/lean_outprobe_neg.log" | sed 's/^/           /'
        fail=$((fail+1))
      else
        echo "  ok       output projection: unmutated accepted, a changed returned lane REJECTED by \`decide\`"
      fi
      rm -f "$ROOT/formal/Specie/GenPermOutProbePos.lean" "$ROOT/formal/Specie/GenPermOutProbeNeg.lean"
    else
      echo "  DEAD     could not emit the output-projection probe"
      fail=$((fail+1))
    fi
    POWARGS=""
    if command -v cargo >/dev/null 2>&1 || [ "${SPECIE_REQUIRE_EXPORT:-0}" = "1" ]; then
      POWARGS="--require-export"
    else
      POW_FRESH_UNVERIFIED=1
    fi
    if ! bash "$ROOT/formal/kat/run_pow.sh" $POWARGS; then
      echo "  POW      a PoW stage does not match the production export (see the line above)"
      fail=$((fail+1))
    fi

    sed 's/^@@NEGATIVE_CONTROL@@$//' "$ROOT/ci/lean/axiom_audit.lean.in" > "$TMPD/specie_axiom_audit.lean"
    if "$LAKE" env lean "$TMPD/specie_axiom_audit.lean" >"$TMPD/lean_axiom_audit.log" 2>&1 \
         && grep -q "axiom audit differential OK:" "$TMPD/lean_axiom_audit.log"; then
      echo "  ok       axiom audit: $(grep -o 'axiom audit: .*' "$TMPD/lean_axiom_audit.log" | head -1)"
      echo "  ok       $(grep -o 'axiom audit differential OK: .*' "$TMPD/lean_axiom_audit.log" | head -1)"
    else
      echo "  AXIOMS  axiom audit FAILED — a declaration depends on sorryAx or a custom axiom:"
      grep -E "BAD|error" "$TMPD/lean_axiom_audit.log" | head -20 | sed 's/^/           /'
      fail=$((fail+1))
    fi
    audit_control() {
      local slug nlean nlog
      slug=$(printf '%s' "$1" | tr -c 'a-zA-Z0-9' '_')
      nlean="$TMPD/audit_neg_$slug.lean"
      nlog="$TMPD/audit_neg_$slug.log"
      sed "s#^@@NEGATIVE_CONTROL@@\$#$2#" "$ROOT/ci/lean/axiom_audit.lean.in" > "$nlean"
      if "$LAKE" env lean "$nlean" >"$nlog" 2>&1; then
        echo "  SELFCHK  axiom audit PASSED with an injected $1 — that dependency route is NOT audited"
        fail=$((fail+1))
      elif ! grep -q "$3" "$nlog"; then
        echo "  SELFCHK  axiom audit control '$1' failed for the WRONG reason (expected: $3):"
        tail -6 "$nlog" | sed 's/^/           /'
        fail=$((fail+1))
      elif ! grep -q "axiom audit differential OK:" "$nlog"; then
        echo "  SELFCHK  axiom audit control '$1' reported the injection but its DIFFERENTIAL did not pass:"
        tail -6 "$nlog" | sed 's/^/           /'
        fail=$((fail+1))
      else
        echo "  ok       axiom audit control: $1 detected"
      fi
    }
    CTL_DIG=$(stage_digest ci/lean/axiom_audit.lean.in formal/lean-toolchain ci/check_lean_proofs.sh)
    CTL_FAIL0=$fail
    if stage_fresh auditctl "$CTL_DIG"; then
      echo "  ok       axiom audit controls: audit script + toolchain unchanged since the last PASS (${CTL_DIG:0:12})"
      STAMP_SKIPPED="$STAMP_SKIPPED audit-controls"
    elif [ "${SPECIE_SKIP_AUDIT_CONTROLS:-0}" = "1" ] && [ "${SPECIE_NO_STAMPS:-0}" != "1" ]; then
      echo "  SKIP     axiom audit negative controls NOT run (SPECIE_SKIP_AUDIT_CONTROLS=1): this run does"
      echo "           NOT re-establish that the audit CAN fail, so a clean audit here is weaker evidence."
      AUDIT_CONTROLS_SKIPPED=1
    else
    audit_control "sorry" \
      'theorem ci_negative_control_sorry : False := sorry' \
      "ci_negative_control_sorry  depends on  sorryAx"
    audit_control "opaque body" \
      'axiom ciCtlAx : Nat\nopaque ciCtlOpaque : Nat := ciCtlAx' \
      "ciCtlOpaque  depends on  ciCtlAx"
    audit_control "inductive constructor" \
      'axiom ciCtlTy : Type\nstructure CiCtlInd where\n  fld : ciCtlTy' \
      "CiCtlInd  depends on  ciCtlTy"
      if [ $fail -eq $CTL_FAIL0 ]; then stage_pass auditctl "$CTL_DIG"; fi
    fi
  fi
else
  if [ "$REQUIRE" = "1" ]; then
    echo "  NOLEAN  lake/elan not found and the Lean build is REQUIRED in this lane (--require-lean) — cannot claim the proofs hold"
    fail=$((fail+1))
  else
    echo "  SKIP     lake/elan not found — proof build + axiom audit NOT run here (source scan only). This is NOT a release-grade result; use --require-lean."
  fi
fi

[ $fail -eq 0 ] || { echo "==== LEAN PROOFS FAILED — a proof is broken, sorried, asserts a custom axiom, or the required build did not run ===="; exit 1; }
GATE_OK=1
if [ -n "$LAKE" ]; then
  if [ $owed -ne 0 ]; then
    echo "==== Lean proofs: CONDITIONAL (proofs type-check; axiom audit clean; declared obligation stands) ===="
    [ "${POW_FRESH_UNVERIFIED:-0}" != "1" ] || echo "     NOTE: the PoW export was not re-verified in this lane."
  elif [ "${POW_FRESH_UNVERIFIED:-0}" = "1" ]; then
    echo "==== Lean proofs: GREEN (proofs type-check; axiom audit clean) — BUT the PoW export was NOT"
    echo "     re-verified in this lane (no cargo here), so this verdict does NOT cover export freshness."
    echo "     Run ci/check_lean_proofs.sh where cargo exists, or with SPECIE_REQUIRE_EXPORT=1. ===="
  else
    echo "==== Lean proofs: GREEN (proofs type-check; axiom audit: no sorryAx / custom axiom in any Specie.* declaration) ===="
  fi
  if [ -n "${STAMP_SKIPPED// /}" ]; then
    echo "     NOTE: stage(s) carried forward by INPUT STAMP, NOT re-established here:$STAMP_SKIPPED."
    echo "     Those are HISTORICAL results for identical inputs — for the audit controls, historical"
    echo "     evidence about the audit SCRIPT and not about this tree. SPECIE_NO_STAMPS=1 forces all;"
    echo "     ci/formal_audit.sh sets it."
  fi
  if [ "${AUDIT_CONTROLS_SKIPPED:-0}" = "1" ]; then
    echo "     NOTE: the axiom audit's NEGATIVE CONTROLS were skipped in this run, so this verdict does not"
    echo "     cover whether the audit can fail. Re-run without SPECIE_SKIP_AUDIT_CONTROLS for a full formal audit."
  fi
elif [ $owed -ne 0 ]; then
  echo "==== Lean proofs: CONDITIONAL (declared obligation stands; toolchain unavailable) ===="
else echo "==== Lean proofs: source-scan GREEN only (no toolchain) ===="; fi
[ $owed -eq 0 ] || exit 3
