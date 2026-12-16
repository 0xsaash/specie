#!/usr/bin/env bash
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
#
# Verus verification runner for prover/validity/src/indexed_tree_w24.rs::Allocator
# (smallest-free-slot allocation, deferred-free isolation, block-boundary commit_frees)
# and relayer/src/journal.rs::RelayerJournal::ingest_burn (idempotency, monotonic-age
# preservation, spent & cached-batch immutability).
# Checks mechanical source pins, runs verus --no-cheating, and kills 6 mutants.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"
TREE_SRC="$REPO_ROOT/prover/validity/src/indexed_tree_w24.rs"
JRN_SRC="$REPO_ROOT/relayer/src/journal.rs"
VERUS_SRC="$SCRIPT_DIR/state_allocator_journal_verus.rs"
VERUS_BIN="${VERUS:-$(command -v verus || true)}"

if [[ -z "$VERUS_BIN" || ! -x "$VERUS_BIN" ]]; then
  echo "ERROR: verus binary not found. Set VERUS=/path/to/verus." >&2
  exit 2
fi

echo "== 1. Mechanical source binding check =="
python3 - "$TREE_SRC" "$JRN_SRC" "$VERUS_SRC" <<'PY'
import hashlib, sys, pathlib

tree = pathlib.Path(sys.argv[1]).read_text()
jrn = pathlib.Path(sys.argv[2]).read_text()
verus = pathlib.Path(sys.argv[3]).read_text()

checks = [
    ("indexed_tree_w24.rs", tree, [
        "pub const DEPTH: usize = 30;",
        "pub const CAPACITY: u64 = 1u64 << DEPTH;",
        "let take_free = match (f, hole) { (Some(a), Some((s, _))) => a < s, (Some(_), None) => true, _ => false };",
        "if s + 1 < e { self.holes.insert(s + 1, e); }",
        "else if self.h < CAPACITY {",
        "Err(Reject::CapacityExhausted)",
    ]),
    ("journal.rs", jrn, [
        "if existing.first_seen_spent_unix.is_none() && !in_cached && existing.record != stored {",
        "existing.record = stored;",
        "first_seen_spent_unix: None,",
    ]),
]

expected_shas = {
    "indexed_tree_w24.rs": "312d009d980a0d6fb739921e95a5fb812ba93f25cdb3aeb5e6d73f691043d26c",
    "journal.rs": "31e0a48352cb36f384a276a8f4da6dfe33c183d9e2c24f5f92f9c995b9ddf5b3",
}
for name, text, required in checks:
    actual = hashlib.sha256(text.encode()).hexdigest()
    if actual != expected_shas[name]:
        raise SystemExit(f"ERROR: {name} SHA-256 drifted: got {actual}, expected {expected_shas[name]}")
    for line in required:
        if line not in text:
            raise SystemExit(f"ERROR: {name} drifted; missing: {line}")
    print(f"  source: {name:19s} sha256={actual} (PINNED OK)")

for forbidden in ("assume(", "admit(", "external_body", "assume_specification", "external_fn_specification"):
    if forbidden in verus:
        raise SystemExit(f"ERROR: forbidden trusted directive '{forbidden}' in {sys.argv[3]}")

print("  allocator & journal logic: all matched")
print("  trusted directives: 0 found")
PY

echo "== 2. Verus verification (--no-cheating --time) =="
"$VERUS_BIN" --no-cheating --triggers-mode silent --time "$VERUS_SRC"

echo "== 3. Negative mutation controls (6 mutants, each must fail) =="
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

run_mutant() {
  local label="$1"
  local old="$2"
  local new="$3"
  local mut_file="$TMP_DIR/${label}.rs"
  python3 - "$VERUS_SRC" "$mut_file" "$old" "$new" <<'PY'
import sys, pathlib
src = pathlib.Path(sys.argv[1]).read_text()
old, new = sys.argv[3], sys.argv[4]
if src.count(old) != 1:
    raise SystemExit(f"ERROR: mutant target did not match uniquely ({src.count(old)} hits): {old!r}")
pathlib.Path(sys.argv[2]).write_text(src.replace(old, new, 1))
PY
  if "$VERUS_BIN" --no-cheating --triggers-mode silent "$mut_file" >/dev/null 2>&1; then
    echo "ERROR: mutant '$label' unexpectedly PASSED verification!" >&2
    exit 1
  fi
  echo "  KILLED: $label"
}

run_mutant "invert_free_vs_hole_priority" \
  "let take_free = if has_f && has_h { self.free[0] < self.holes[0].0 } else { has_f };" \
  "let take_free = if has_f && has_h { self.free[0] > self.holes[0].0 } else { has_f };"

run_mutant "skip_hole_decrement" \
  "self.holes.set(0, (s + 1, e));" \
  "self.holes.set(0, (s, e));"

run_mutant "allow_alloc_past_capacity" \
  "        } else if self.h < CAPACITY {
            let i = self.h;" \
  "        } else if self.h <= CAPACITY {
            let i = self.h;"

run_mutant "drop_spent_immutability_guard" \
  "if existing.first_seen_spent_unix.is_none() && !in_cached && existing.payload_hash != payload_hash {" \
  "if !in_cached && existing.payload_hash != payload_hash {"

run_mutant "drop_cached_batch_guard" \
  "if existing.first_seen_spent_unix.is_none() && !in_cached && existing.payload_hash != payload_hash {" \
  "if existing.first_seen_spent_unix.is_none() && existing.payload_hash != payload_hash {"

run_mutant "reset_ingested_unix_on_replace" \
  "                    ingested_unix: existing.ingested_unix," \
  "                    ingested_unix: now_unix,"

echo "VERUS STATE ALLOCATOR JOURNAL PASS"
