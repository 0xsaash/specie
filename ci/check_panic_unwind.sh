#!/usr/bin/env bash
# Guards against panic = "abort" in the crates the node links.
# The bridge-in defense wraps wrap-VK deserialization in catch_unwind, and the wire fuzzer relies on
# it too. catch_unwind only intercepts an unwinding panic: under panic = "abort" a peer's crafted
# bytes would abort the node, and the no-panic tests would pass vacuously.
# This script fails if any listed Cargo.toml sets panic = "abort". It also checks that its own
# matcher recognizes a known abort profile. It is a cheap source-level early warning; the runtime
# test panic_unwind_pinned.rs is the definitive check.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT"

FILES="prover/validity/Cargo.toml prover/fold/Cargo.toml prover/fold/specie-fold/Cargo.toml"
bad=0; checked=0
for f in $FILES; do
  [ -f "$f" ] || continue
  checked=$((checked+1))
  if grep -nE '^[[:space:]]*panic[[:space:]]*=[[:space:]]*"abort"' "$f" | grep -qv '^[[:space:]]*#'; then
    echo "  ABORT   $f sets panic = \"abort\" — this VOIDS the catch_unwind DoS defense in the linked staticlib"
    grep -nE 'panic[[:space:]]*=' "$f" | sed 's/^/           /'
    bad=$((bad+1))
  fi
done

canary="$(mktemp)"; trap 'rm -f "$canary"' EXIT
printf '[profile.release]\npanic = "abort"\n' > "$canary"
if ! grep -nE '^[[:space:]]*panic[[:space:]]*=[[:space:]]*"abort"' "$canary" >/dev/null; then
  echo "  VACUOUS canary: the panic=abort matcher failed to match a known-abort profile — this guard is not protecting anything"
  bad=$((bad+1))
fi

echo "  panic=unwind guard: $checked Cargo.toml checked; canary live"
[ $bad -eq 0 ] || { echo "==== PANIC=UNWIND GUARD FAILED — a linked crate would abort instead of unwinding (catch_unwind defense void) ===="; exit 1; }
echo "==== panic=unwind guard: GREEN (no crate sets panic=abort; catch_unwind defenses can work) ===="
