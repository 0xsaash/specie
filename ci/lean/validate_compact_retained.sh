#!/usr/bin/env bash
# Replays the prover's signed-spend trace against the Lean compact model, for a zero and a
# nonzero address: ci/lean/replay_compact_retained.lean on fixtures exported by
# class128_signed_all_constraints. Needs the Specie library already built (lake build).
set -uo pipefail
cd "$(dirname "$0")/../.."
ROOT=$(pwd)
OUT="$(mktemp -d "${TMPDIR:-/tmp}/compact_retained.XXXXXX")"
rc=0
for addr in zero nonzero; do
  # The export and the replay take the zero address by default and "nonzero" when asked.
  arg=(); env=(env -u COMPACT_REPLAY_ADDRESS)
  [ "$addr" = zero ] || { arg=(nonzero); env=(env COMPACT_REPLAY_ADDRESS=nonzero); }
  ( cd prover/validity && "${env[@]}" COMPACT_REPLAY_OUT="$OUT/$addr.txt" \
      cargo test --release --test class128_signed_all_constraints export_compact_retained_fixture \
      -- --ignored --exact ) > "$OUT/export-$addr.log" 2>&1 \
    || { echo "export ($addr) FAILED: $OUT/export-$addr.log"; tail -15 "$OUT/export-$addr.log"; rc=1; continue; }
  ( cd formal && lake env lean --run "$ROOT/ci/lean/replay_compact_retained.lean" "$OUT/$addr.txt" "${arg[@]}" ) \
      > "$OUT/replay-$addr.log" 2>&1 \
    && grep -q "reconstructed on 256 rows" "$OUT/replay-$addr.log" \
    || { echo "replay ($addr) FAILED: $OUT/replay-$addr.log"; tail -15 "$OUT/replay-$addr.log"; rc=1; continue; }
  echo "replay ($addr): PASS"
done
exit $rc
