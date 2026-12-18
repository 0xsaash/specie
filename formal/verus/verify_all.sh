#!/usr/bin/env bash
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
#
# Runs all 14 isolated Verus verification suites under --no-cheating (including enforced
# file SHA-256 pins, 22+1 verbatim whole-body checks, and 84 negative mutation controls).
# Pass --with-diff-tests to also run formal/verus/diff_tests against the production crates.
# Pass --evidence-dir <dir> to capture verus.log and verus-evidence.json bound to HEAD
# for attachment to a release record with `ci/release_record.py attach-verus`.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
VERUS_BIN="${VERUS:-$(command -v verus || true)}"
WITH_DIFF=0
EVIDENCE_DIR=""

while [[ $# -gt 0 ]]; do
  case "$1" in
    --with-diff-tests) WITH_DIFF=1; shift ;;
    --evidence-dir)
      [[ $# -ge 2 ]] || { echo "ERROR: --evidence-dir requires a directory" >&2; exit 2; }
      EVIDENCE_DIR="$2"; shift 2 ;;
    --evidence-dir=*) EVIDENCE_DIR="${1#*=}"; shift ;;
    *) echo "usage: $0 [--with-diff-tests] [--evidence-dir <dir>]" >&2; exit 2 ;;
  esac
done

if [[ -z "$VERUS_BIN" || ! -x "$VERUS_BIN" ]]; then
  echo "ERROR: verus binary not found. Set VERUS=/path/to/verus." >&2
  exit 2
fi

SUITES=(
  base_fee
  relayer_wire
  fold_abi
  tx_wire
  fold_screen
  history_mmr
  state_machine_econ
  header_pow
  difficulty_asert
  xmss_wots
  domain_and_order
  state_allocator_journal
  bridge_release
  wallet_kdf
)

run_all() {
  local suite
  for suite in "${SUITES[@]}"; do
    echo "============================================================"
    echo "SUITE: formal/verus/$suite"
    echo "============================================================"
    VERUS="$VERUS_BIN" bash "$SCRIPT_DIR/$suite/verify.sh" || return $?
  done

  if [[ "$WITH_DIFF" -eq 1 ]]; then
    echo "============================================================"
    echo "DIFFERENTIAL TESTS: formal/verus/diff_tests"
    echo "============================================================"
    (cd "$REPO_ROOT" && cargo test --locked --manifest-path formal/verus/diff_tests/Cargo.toml) || return $?
  fi

  echo "============================================================"
  echo "ALL ${#SUITES[@]} VERUS SUITES PASSED"
  echo "============================================================"
}

if [[ -z "$EVIDENCE_DIR" ]]; then
  run_all
  exit 0
fi

if [[ -n "$(git -C "$REPO_ROOT" status --porcelain --untracked-files=no)" ]]; then
  echo "ERROR: working tree has uncommitted tracked changes — Verus evidence binds HEAD" >&2
  exit 2
fi
UNTRACKED_VERUS="$(git -C "$REPO_ROOT" ls-files --others --exclude-standard -- formal/verus)"
if [[ -n "$UNTRACKED_VERUS" ]]; then
  echo "ERROR: untracked files under formal/verus — commit or remove before recording evidence:" >&2
  printf '  %s\n' "$UNTRACKED_VERUS" >&2
  exit 2
fi

SOURCE_COMMIT="$(git -C "$REPO_ROOT" rev-parse HEAD)"
mkdir -p "$EVIDENCE_DIR"
EVIDENCE_DIR="$(cd "$EVIDENCE_DIR" && pwd)"
LOG_FILE="$EVIDENCE_DIR/verus.log"

set +e
run_all 2>&1 | tee "$LOG_FILE"
RUN_RC=${PIPESTATUS[0]}
set -e

if [[ "$(git -C "$REPO_ROOT" rev-parse HEAD)" != "$SOURCE_COMMIT" ]] \
   || [[ -n "$(git -C "$REPO_ROOT" status --porcelain --untracked-files=no)" ]] \
   || [[ -n "$(git -C "$REPO_ROOT" ls-files --others --exclude-standard -- formal/verus)" ]]; then
  echo "ERROR: source changed while Verus verification was running" >&2
  RUN_RC=1
fi

VERDICT="FAIL"
if [[ "$RUN_RC" -eq 0 ]]; then
  VERDICT="PASS"
fi

python3 - "$REPO_ROOT" "$EVIDENCE_DIR" "$LOG_FILE" "$SOURCE_COMMIT" "$VERDICT" "$WITH_DIFF" "${SUITES[@]}" <<'PY'
import hashlib, json, pathlib, subprocess, sys

root = pathlib.Path(sys.argv[1])
out = pathlib.Path(sys.argv[2])
log_path = pathlib.Path(sys.argv[3])
commit = sys.argv[4]
verdict = sys.argv[5]
with_diff = sys.argv[6] == "1"
suites = sys.argv[7:]

sys.path.insert(0, str(root / "ci"))
from release_scope import RELEASE_TREES, object_oid_at

def oid(tree):
    return subprocess.check_output(["git", "rev-parse", f"{commit}:{tree}"], cwd=root, text=True).strip()

trees = [object_oid_at(root, commit, t) for t in RELEASE_TREES]
digest = hashlib.sha256()
with log_path.open("rb") as f:
    for chunk in iter(lambda: f.read(1 << 20), b""):
        digest.update(chunk)

command = "formal/verus/verify_all.sh --with-diff-tests" if with_diff else "formal/verus/verify_all.sh"
evidence = {
    "schema": 1,
    "command": command,
    "with_diff_tests": with_diff,
    "release_scope": list(RELEASE_TREES),
    "verus_commit": commit,
    "verus_tree": oid("formal/verus"),
    "relayer_tree": oid("relayer"),
    "release_trees_hash": hashlib.sha256("\n".join(trees).encode()).hexdigest(),
    "suites": suites,
    "verdict": verdict,
    "log_file": log_path.name,
    "log_sha256": digest.hexdigest(),
}
dest = out / "verus-evidence.json"
dest.write_text(json.dumps(evidence, indent=2) + "\n")
print(f"verus evidence: {dest}")
PY

exit "$RUN_RC"
