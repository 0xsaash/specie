#!/usr/bin/env bash
# Exhaustive TLC of BandedXMSS plus reachability witnesses and two mutants.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
JAR="${TLA2TOOLS_JAR:-/tmp/tla2tools.jar}"
OUT="${TLC_OUT_DIR:-/tmp/banded-xmss-tlc}"
mkdir -p "$OUT"
if [[ ! -f "$JAR" ]]; then
  echo "missing $JAR" >&2
  exit 1
fi
cd "$ROOT"
WORKERS="${TLC_WORKERS:-auto}"
JAVA_OPTS="${TLC_JAVA_OPTS:--XX:+UseParallelGC}"
META_ARGS=()
if [[ -n "${TLC_METADIR:-}" ]]; then
  mkdir -p "$TLC_METADIR"
  META_ARGS=(-metadir "$TLC_METADIR")
fi
# JAVA_OPTS is a space-separated list of JVM flags (e.g. -Xmx64G -XX:+UseParallelGC).
# shellcheck disable=SC2086
tlc() {
  local cfg="$1" out="$2" w="$3"
  shift 3
  java $JAVA_OPTS -cp "$JAR" tlc2.TLC \
    -config "$cfg" -workers "$w" -cleanup -noGenerateSpecTE \
    "${META_ARGS[@]}" "$@" BandedXMSS.tla 2>&1 | tee "$out"
}

set +e
echo "==== intact spec ===="
tlc BandedXMSS.cfg "$OUT/tlc.log" "$WORKERS"
intact=$?
echo "==== mutant emit-before-retire (expect invariant violation) ===="
tlc mutant-emit-before-retire.cfg "$OUT/mutant-emit-before-retire.log" 1
m1=$?
echo "==== mutant passive-promotes (expect invariant violation) ===="
tlc mutant-passive-promotes.cfg "$OUT/mutant-passive-promotes.log" 1
m2=$?
echo "==== mutant no-first-loss-guard (expect NoLeafReuse violation) ===="
tlc mutant-no-first-loss-guard.cfg "$OUT/mutant-no-first-loss-guard.log" 1
m3=$?
echo "==== mutant store-rollback (expect NoLeafReuse violation) ===="
tlc mutant-store-rollback.cfg "$OUT/mutant-store-rollback.log" 1
m4=$?
echo "==== witness A->B->C handoff (expect counterexample) ===="
tlc witness-handoff.cfg "$OUT/witness-handoff.log" 1
w1=$?
echo "==== witness descending Band-3 (expect counterexample) ===="
tlc witness-desc.cfg "$OUT/witness-desc.log" 1
w2=$?
echo "==== witness crash+replay (expect counterexample) ===="
tlc witness-replay.cfg "$OUT/witness-replay.log" 1
w3=$?
echo "==== witness A resurface while B evacuates (expect counterexample) ===="
tlc witness-resurface.cfg "$OUT/witness-resurface.log" 1
w4=$?
set -e

{
  echo "intact tlc exit must be 0 (got $intact)"
  echo "mutants and witnesses must be non-zero (counterexample found)"
  echo "mutant-emit-before-retire=$m1 mutant-passive-promotes=$m2 mutant-no-first-loss-guard=$m3 mutant-store-rollback=$m4"
  echo "witness-handoff=$w1 witness-desc=$w2 witness-replay=$w3 witness-resurface=$w4"
} | tee "$OUT/mutants.log"

# Append mutant counterexample tails to the summary log.
{
  echo "===== mutant-emit-before-retire ====="
  tail -40 "$OUT/mutant-emit-before-retire.log"
  echo "===== mutant-passive-promotes ====="
  tail -40 "$OUT/mutant-passive-promotes.log"
  echo "===== mutant-no-first-loss-guard ====="
  tail -40 "$OUT/mutant-no-first-loss-guard.log"
  echo "===== mutant-store-rollback ====="
  tail -40 "$OUT/mutant-store-rollback.log"
} >> "$OUT/mutants.log"

if [[ "$intact" -ne 0 ]] || [[ ! -s "$OUT/tlc.log" ]] || { ! grep -q "Error: 0" "$OUT/tlc.log" && ! grep -q "Model checking completed. No error has been found" "$OUT/tlc.log"; }; then
  echo "intact spec did not report success" >&2
  exit 1
fi
if [[ "$m1" -eq 0 || "$m2" -eq 0 || "$m3" -eq 0 || "$m4" -eq 0 ]]; then
  echo "a mutant was not caught" >&2
  exit 1
fi
if [[ "$w1" -eq 0 || "$w2" -eq 0 || "$w3" -eq 0 || "$w4" -eq 0 ]]; then
  echo "a witness was not reached" >&2
  exit 1
fi
echo "TLC OK"
