#!/usr/bin/env bash
# Prove that the block-composition matrix (node/test/unit/node/block_shape_matrix_tests.cpp) can fail.
# For each consensus rule the matrix claims to cover, this script removes or weakens that rule in the
# node source, rebuilds the unit-test binary, and requires the matrix to report an error. A rule whose
# removal leaves the matrix green is reported as uncovered. Each mutation costs one incremental rebuild
# and one run of the matrix (under a minute). Every mutated file is restored
# by an exit trap and verified byte-identical at the end; the binary is rebuilt from the clean tree.
#
#   bash ci/block_shape_mutation.sh [build-dir]       (default: build; needs a configured node build)
set -uo pipefail
cd "$(dirname "$0")/.."
BUILD_DIR="${1:-build}"
JOBS="${SPECIE_BUILD_JOBS:-8}"
[ -d "$BUILD_DIR" ] || { echo "no build directory $BUILD_DIR (configure the node first)" >&2; exit 2; }

BAK=$(mktemp -d)
declare -a SAVED=()
key() { echo "$1" | tr '/' '_'; }
# Restores the saved bytes with a fresh mtime. Keeping the old mtime (cp -p) would leave the objects
# built from the mutant looking newer than the source, so the next build would keep the mutant.
put_back() { cp "$BAK/$(key "$1")" "$1" && touch "$1"; }
restore_all() {
  for rel in "${SAVED[@]:-}"; do
    [ -n "${rel:-}" ] && [ -f "$BAK/$(key "$rel")" ] && put_back "$rel"
  done
}
trap 'restore_all; rm -rf "$BAK"' EXIT

build() { cmake --build "$BUILD_DIR" --target specie_unit_tests --parallel "$JOBS" >"$BAK/build.log" 2>&1; }
# Succeeds when the matrix fails: a failed check, an abort or a timeout all count. The binary's own exit
# status decides; the output is kept for the report and never parsed.
matrix_red() {
  ! timeout 900 "$BUILD_DIR/specie_unit_tests" --run_test=block_shape_matrix >"$BAK/matrix.log" 2>&1
}

caught=0; missed=0; broken=0
mutate() {
  local name="$1" file="$2" old="$3" new="$4"
  [ -f "$BAK/$(key "$file")" ] || { cp -p "$file" "$BAK/$(key "$file")"; SAVED+=("$file"); }
  if ! python3 - "$file" "$old" "$new" <<'EOF'
import sys
p, old, new = sys.argv[1], sys.argv[2], sys.argv[3]
s = open(p).read()
if s.count(old) != 1:
    sys.exit(f"expected exactly one match in {p}, found {s.count(old)}")
open(p, "w").write(s.replace(old, new))
EOF
  then
    echo "  ✗ BROKEN: $name (the rule text was not found; update this script)"
    broken=$((broken+1))
  elif ! build; then
    echo "  ✗ BROKEN: $name (the mutant does not build; see below)"; tail -5 "$BAK/build.log"
    broken=$((broken+1))
  elif matrix_red; then
    echo "  ✓ caught: $name"
    caught=$((caught+1))
  else
    echo "  ✗ UNCOVERED: $name (the matrix stays green without this rule)"
    missed=$((missed+1))
  fi
  put_back "$file"
}

echo "== block_shape_matrix mutation check =="
build || { echo "the clean tree does not build" >&2; tail -20 "$BAK/build.log"; exit 2; }
if matrix_red; then echo "the matrix is red on the clean tree; fix that first" >&2; exit 2; fi

mutate "bridge-op ceiling (K)" node/src/consensus/bridge_op_ceiling.hpp \
  'return CountBridgeOps(bb) <= BridgeOpCeiling();' 'return true;'
mutate "no ordinary tx after a bridge tx" node/src/consensus/bridge_op_ceiling.hpp \
  $'if (seen_bridge && !is_bridge)\n      return false;' 'if (false) {}'
mutate "parser: at most M batches" node/src/tx/transaction.cpp \
  'if (nwit == 0 || nwit > static_cast<uint32_t>(specie::consensus::MAX_RELEASE_BATCHES))' 'if (nwit == 0)'
mutate "parser: batches cover exactly the releases" node/src/tx/transaction.cpp \
  $'  if (covered != nrel)\n    return false;\n  return true;\n}' $'  return true;\n}'
mutate "parser: no empty batch" node/src/tx/transaction.cpp \
  'if (w.b_cnt == 0 || w.b_cnt > static_cast<uint32_t>(specie::consensus::MAX_BRIDGE_PROOFS))' \
  'if (w.b_cnt > static_cast<uint32_t>(specie::consensus::MAX_BRIDGE_PROOFS))'
mutate "connect: one chain per batch" node/src/chainstate/bridge_state.cpp \
  '        if (r.chain_id != cid) {' '        if (false) {'
mutate "connect: each batch verified over its own releases" node/src/chainstate/bridge_state.cpp \
  'bb.releases.data() + cursor, w.b_cnt);' 'bb.releases.data(), w.b_cnt);'
mutate "coinbase pays every release fee" node/src/chainstate/block_prescreen.hpp \
  'inline uint64_t TotalReleaseFees(const tx::BlockBody& bb, uint64_t height) {' \
  $'inline uint64_t TotalReleaseFees(const tx::BlockBody& bb, uint64_t height) {\n  if (bb.releases.size() > 1) return 0;'
mutate "payloadRoot: release leaf takes its covering batch's witness" node/src/ledger/payload_root.cpp \
  'const size_t end = std::min(body.releases.size(), cursor + static_cast<size_t>(w.b_cnt));' \
  'const size_t end = std::min(body.releases.size(), cursor + 1);'
mutate "matured count subtracts every release" node/src/chainstate/block_commit.cpp \
  'uint64_t body_s_ops = bb.releases.size();' 'uint64_t body_s_ops = bb.witnesses.size();'

for rel in "${SAVED[@]}"; do
  cmp -s "$rel" "$BAK/$(key "$rel")" || { echo "RESTORE FAILED: $rel" >&2; exit 3; }
done
build || { echo "the restored tree does not build" >&2; exit 3; }
if matrix_red; then echo "the matrix is red after restoring the sources: a mutant is still in the binary" >&2; exit 3; fi
echo "-- $caught caught, $missed uncovered, $broken broken; sources restored and rebuilt"
[ "$caught" -gt 0 ] || echo "no mutation was caught at all: suspect matrix_red in this script before the matrix" >&2
[ "$missed" -eq 0 ] && [ "$broken" -eq 0 ]
