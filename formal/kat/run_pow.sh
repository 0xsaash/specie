#!/usr/bin/env bash
# Regenerates PowKat.lean from the production export and kernel-checks every proof-of-work stage.
#
# The generated file must be current for the checked-in export, and `lake env lean` elaborates it
# so each `by decide` is evaluated by the kernel, not merely executed. The exporter is re-run into
# a temp file and diffed, so production changes cannot leave the vectors stale.
# --require-export makes a missing cargo a failure instead of a tolerated skip.
# Not kernel-checked: limbs to digest, the eight Poseidon2 compressions (the fold seeds with the
# first of the nine words); that step is executed and licensed by a proved model equation.
# The BLAKE3 recursion needs --tstack because it exceeds the default worker stack.
set -uo pipefail
cd "$(dirname "$0")/../.."
REQUIRE_EXPORT=0
for a in "$@"; do [ "$a" = "--require-export" ] && REQUIRE_EXPORT=1; done

if command -v cargo >/dev/null 2>&1; then
  TMP=$(mktemp -d)
  if ! (cd prover/validity && POW_EXPORT_OUT="$TMP/pow_vectors.json" cargo test --release --test lean_pow_export \
        >"$TMP/export.log" 2>&1); then
    echo "  EXPORT  the production exporter FAILED to run:"; tail -15 "$TMP/export.log"; rm -rf "$TMP"; exit 1
  fi
  if ! diff -q "$TMP/pow_vectors.json" formal/kat/pow_vectors.json >/dev/null; then
    echo "  STALE   formal/kat/pow_vectors.json is NOT what production now exports — the comparison would"
    echo "          be against dead bytes. Re-run: (cd prover/validity && cargo test --release --test lean_pow_export)"
    diff "$TMP/pow_vectors.json" formal/kat/pow_vectors.json | head -20
    rm -rf "$TMP"; exit 1
  fi
  rm -rf "$TMP"
  echo "  ok       pow_vectors.json is a FRESH production export (re-run and diffed)"
elif [ "$REQUIRE_EXPORT" -eq 1 ]; then
  echo "  EXPORT  cargo is absent, so the export could not be re-run — the comparison may be against"
  echo "          stale bytes. Required by --require-export."
  exit 1
else
  echo "  ..       cargo absent: pow_vectors.json NOT re-verified against production (staleness tolerated)"
fi

python3 ci/lean/pow_kat_gen.py --check || { echo "  STALE   regenerate: python3 ci/lean/pow_kat_gen.py"; exit 1; }
cd formal
if ! lake build Specie.Machines.PowSpec >/tmp/pow_kat_build.log 2>&1; then
  echo "  BUILD   Specie.Machines.PowSpec does not build:"; tail -20 /tmp/pow_kat_build.log; exit 1
fi
if ! lake env lean --tstack=1048576 --run kat/PowKat.lean >/tmp/pow_kat.log 2>&1; then
  echo "  POWKAT  a stage does NOT match production:"; head -25 /tmp/pow_kat.log; exit 1
fi
grep -E "^  (ok|FAIL) " /tmp/pow_kat.log | sed 's/^/      /'
echo "  ok       PoW stages vs the production export: bytes/limbs/serialization/decode/BLAKE3"
echo "           KERNEL-checked (by decide); the limbs->digest FOLD EXECUTED (compiled), licensed by the"
echo "           proved PowEval.powDigestBytesA_eq_model. The fold applies EIGHT Poseidon2 permutations,"
echo "           not nine: foldWords SEEDS with the first of the nine Words and compresses the remaining"
echo "           eight (production agrees -- gadgets.rs:249 loops POW_WORDS-1). Kernel decide over them"
echo "           does not terminate, so the fold cannot be kernel-checked here."
