#!/usr/bin/env bash
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
#
# Verus verification runner for prover/validity/src/bridge_release.rs::apply_releases_12
# (rule:bridgein, rule:releaseheight, rule:transition): ramp-height no-op, atomic rollback
# on any reject, per-chain and global reserve conservation, nullifier freshness/uniqueness,
# and InactivePool non-emission.
# Checks mechanical source pins, runs verus --no-cheating, and kills 6 mutants.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"
BR_SRC="$REPO_ROOT/prover/validity/src/bridge_release.rs"
SM_SRC="$REPO_ROOT/prover/validity/src/state_machine.rs"
VERUS_SRC="$SCRIPT_DIR/bridge_release_verus.rs"
VERUS_BIN="${VERUS:-$(command -v verus || true)}"

if [[ -z "$VERUS_BIN" || ! -x "$VERUS_BIN" ]]; then
  echo "ERROR: verus binary not found. Set VERUS=/path/to/verus." >&2
  exit 2
fi

echo "== 1. Mechanical source binding check =="
python3 - "$BR_SRC" "$SM_SRC" "$VERUS_SRC" <<'PY'
import hashlib, sys, pathlib

br = pathlib.Path(sys.argv[1]).read_text()
sm = pathlib.Path(sys.argv[2]).read_text()
verus = pathlib.Path(sys.argv[3]).read_text()

checks = [
    ("bridge_release.rs", br, [
        "const RAMP_APPLY_H: u64 = crate::state_machine::AGG_LAG + 1;",
        "if height <= crate::state_machine::AGG_LAG {",
        "let r_cp = registry.checkpoint();",
        "let n_cp = nullifier.checkpoint();",
        "if !registry.contains(cid) {",
        "return Err(ReleaseError::NotRegistered);",
        "if bal < *sum {",
        "return Err(ReleaseError::ReserveUnderflow);",
        "if nullifier.insert(c, &r.chain_id, &r.nf).is_err() {",
        "return Err(ReleaseError::ReplayedNullifier);",
        "nullifier.revert_to(n_cp);",
        "registry.revert_to(r_cp);",
    ]),
    ("state_machine.rs", sm, [
        "pub const AGG_LAG: u64 = 6;",
        "pub const MAX_RELEASE_AMOUNT: u64 = 1_000_000_000;",
    ]),
]

expected_shas = {
    "bridge_release.rs": "3b4905b889d374f25c5059c88ede58b99b29641434436d6d34bd6de450a91824",
    "state_machine.rs": "afa64d4ca290792152ec904073d3b1eecf464177540116a127d2278b7786faea",
}
for name, text, required in checks:
    actual = hashlib.sha256(text.encode()).hexdigest()
    if actual != expected_shas[name]:
        raise SystemExit(f"ERROR: {name} SHA-256 drifted: got {actual}, expected {expected_shas[name]}")
    for line in required:
        if line not in text:
            raise SystemExit(f"ERROR: {name} drifted; missing: {line}")
    print(f"  source: {name:18s} sha256={actual} (PINNED OK)")

for forbidden in ("assume(", "admit(", "external_body", "assume_specification", "external_fn_specification"):
    if forbidden in verus:
        raise SystemExit(f"ERROR: forbidden trusted directive '{forbidden}' in {sys.argv[3]}")

print("  bridge release logic & constants: all matched")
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

run_mutant "off_by_one_agg_lag_boundary" \
  "    if height <= AGG_LAG {" \
  "    if height < AGG_LAG {"

run_mutant "reject_exact_balance_equality" \
  "        if registry[idx].balance < sum {" \
  "        if registry[idx].balance <= sum {"

run_mutant "skip_duplicate_nf_check" \
  "        if nf_contains(nullifier.as_slice(), key) {" \
  "        if false && nf_contains(nullifier.as_slice(), key) {"

run_mutant "drop_replayed_nf_registry_rollback" \
  "            *registry = reg_cp;
            *nullifier = nf_cp;
            return Err(ReleaseError::ReplayedNullifier);" \
  "            *nullifier = nf_cp;
            return Err(ReleaseError::ReplayedNullifier);"

run_mutant "drop_debit_balance_update" \
  "        registry.set(idx, RegEntry { chain_id: r.chain_id, balance: cur_bal - r.amount });" \
  "        registry.set(idx, RegEntry { chain_id: r.chain_id, balance: cur_bal });"

run_mutant "emit_reserved_inactive_pool" \
  "                *nullifier = nf_cp;
                return Err(ReleaseError::NotRegistered);
            }
        };
        let sum = compute_chain_sum(releases, cid);" \
  "                *nullifier = nf_cp;
                return Err(ReleaseError::InactivePool);
            }
        };
        let sum = compute_chain_sum(releases, cid);"

echo "VERUS BRIDGE RELEASE PASS"
