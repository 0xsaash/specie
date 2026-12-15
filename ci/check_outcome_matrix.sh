#!/usr/bin/env bash
# Checks that the gate-outcome page prover/docs/gate-outcomes.md names every variant of the listed
# bridge error enums (WrapReleaseError, VerifyError, ReleaseGateError, ReleaseError, RegisterError,
# RegistryError) as Enum::Variant, and that every Rust file the page cites exists.
# Exits 1 on any missing name or phantom file.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT"
MATRIX="prover/docs/gate-outcomes.md"

GATES=(
  "prover/fold/specie-fold/src/vk.rs:WrapReleaseError"
  "prover/validity/src/bridge_verify.rs:VerifyError"
  "prover/validity/src/bridge_verify.rs:ReleaseGateError"
  "prover/validity/src/bridge_release.rs:ReleaseError"
  "prover/validity/src/bridge_register.rs:RegisterError"
  "prover/validity/src/registry_w24.rs:RegistryError"
)

[ -f "$MATRIX" ] || { echo "MISSING matrix: $MATRIX"; exit 1; }
missing=0; checked=0

variants_of() {
  sed -n "/pub enum $2 /,/^}/p" "$1" \
    | grep -E '^    [A-Z][A-Za-z0-9]+' \
    | sed -E 's/^    ([A-Z][A-Za-z0-9]+).*/\1/'
}

for spec in "${GATES[@]}"; do
  f="${spec%%:*}"; e="${spec##*:}"
  [ -f "$f" ] || { echo "  MISSING  source file $f (for $e)"; missing=$((missing+1)); continue; }
  for v in $(variants_of "$f" "$e"); do
    checked=$((checked+1))
    if ! grep -qF "$e::$v" "$MATRIX"; then
      echo "  MISSING  $e::$v  (no row in $MATRIX)"; missing=$((missing+1))
    fi
  done
done

for tf in $(grep -oE '(prover|prover/fold/specie-fold)/[A-Za-z0-9_./-]+\.rs' "$MATRIX" | sort -u); do
  [ -f "$tf" ] || { echo "  PHANTOM  matrix references missing test file: $tf"; missing=$((missing+1)); }
done

echo "  outcome inventory: $checked configured variant name(s) checked, $missing gap(s)"
[ $missing -eq 0 ] || { echo "==== gate-outcome inventory: missing names or referenced files ===="; exit 1; }
echo "==== gate-outcome inventory: names and referenced files present ===="
