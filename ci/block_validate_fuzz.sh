#!/usr/bin/env bash
# Fuzzes the consensus layer behind the codec: arbitrary bytes go through DeserializeBlockBody
# and then specie_ledger_check_block_view, the C ABI the node itself calls.
# Unlike ci/tx_body_fuzz.sh, which stops at the parser, this asserts for every body that parses
# that validation never faults, never returns a local fault (a peer-triggerable halt rather than
# a reject), and is deterministic on one view.
#
#   ci/block_validate_fuzz.sh                 # default 2,000,000 runs
#   ci/block_validate_fuzz.sh --runs N        # fixed iteration budget
#   ci/block_validate_fuzz.sh --time SECONDS  # wall-clock budget
#
# Needs a clang with the libFuzzer runtime (Apple clang has none); it is auto-detected, and the
# run is skipped with a message when none is found.
set -u
REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
source "$REPO_ROOT/ci/fuzz_toolchain.sh"
select_fuzz_toolchain "$REPO_ROOT" || exit 2
[ -n "$FUZZ_CXX" ] || exit 0
LIMIT="-runs=2000000"
case "${1:-}" in
  --runs) LIMIT="-runs=${2:?}";;
  --time) LIMIT="-max_total_time=${2:?}";;
  "")     ;;
  *)      echo "block_validate_fuzz: unknown argument '$1'" >&2; exit 2;;
esac

WORK="$(mktemp -d "${TMPDIR:-/tmp}/specie-blockvalfuzz.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT
BIN="$WORK/block_validate_fuzz"
echo "== building fuzzer ($FUZZ_CXX) =="
SAN=fuzzer,address,undefined
[ "$(uname -s)" = Darwin ] && SAN=fuzzer
# -DDISABLE_OPTIMIZED_SHA256: the slimmed bitcoin_shell has no SSE4 SHA-256 transform (see
# ci/release_batch_fuzz.sh); the bridge state hashes release batch ids.
BS="$REPO_ROOT/node/src/bitcoin_shell"
"$FUZZ_CXX" -std=c++20 -O1 -g -UNDEBUG -DDISABLE_OPTIMIZED_SHA256 -fsanitize="$SAN" "${FUZZ_SYSROOT[@]}" "${FUZZ_CXX_ARGS[@]}" \
  -I"$REPO_ROOT" -I"$REPO_ROOT/node" -I"$REPO_ROOT/node/src" -I"$REPO_ROOT/node/src/ledger" -I"$BS" \
  "$REPO_ROOT/node/test/fuzz/block_validate_fuzz.cpp" \
  "$REPO_ROOT/node/src/chainstate/ledger_block_view.cpp" \
  "$REPO_ROOT/node/src/chainstate/bridge_state.cpp" \
  "$REPO_ROOT/node/src/tx/release_batch.cpp" \
  "$BS/crypto/sha256.cpp" \
  "$REPO_ROOT/node/src/tx/transaction.cpp" \
  "$REPO_ROOT/node/src/ledger/ledger_abi.cpp" \
  "$REPO_ROOT/node/src/ledger/xmss_verify.cpp" \
  "$REPO_ROOT/node/src/ledger/wots_verify.cpp" \
  -o "$BIN" || { echo "FAILED: fuzzer build"; exit 1; }

CORPUS="$WORK/corpus"; mkdir -p "$CORPUS"
source "$REPO_ROOT/ci/fixture_bodies.sh"
fixture_bodies "$REPO_ROOT" "$WORK" "$WORK/bodies" || { echo "FAILED: fixture bodies"; exit 1; }
# Each fixture body, and each K-scale body at the bridge-op ceiling and one past it, at its own height
# and the fixture base fee, under five prior bridge states: none, empty, chains registered, chains
# registered with reserves that cover the releases, and reserves one unit short. The prefix layout
# is in block_validate_fuzz.cpp.
python3 - "$REPO_ROOT/node/test/fixtures/bridge_release_e2e.json" "$WORK/bodies" "$CORPUS" <<'PY' || { echo "FAILED: seeds"; exit 1; }
import json, sys, pathlib
d = json.loads(pathlib.Path(sys.argv[1]).read_text())
bodies, corpus = pathlib.Path(sys.argv[2]), pathlib.Path(sys.argv[3])
heights = {k: d[k]["height"] for k in ("block1_register", "block2_lock", "block_release", "block_spend")}
for i, b in enumerate(d.get("ramp_noop_blocks", [])):
    heights["ramp_noop_%d" % i] = b["height"]
# The K-scale bodies written by fixture_bodies sit at the release height.
for f in sorted(bodies.glob("k32_*.bin")):
    heights[f.stem] = d["block_release"]["height"]
n = 0
for name, h in heights.items():
    f = bodies / (name + ".bin")
    if not f.exists():
        continue
    for flags in (0, 1, 3, 7, 15):
        prefix = (h - 1).to_bytes(2, "little") + int(d["base_fee"]).to_bytes(2, "little") + bytes([flags])
        (corpus / ("seed_%s_reg%d" % (name, flags))).write_bytes(prefix + f.read_bytes())
        n += 1
print("  wrote %d seed(s) from the fixture bodies" % n)
PY
head -c 8 /dev/zero > "$CORPUS/seed_empty"

echo "== fuzzing ($LIMIT) — abort on the first fault, local-fault return, or nondeterminism =="
"$BIN" "$CORPUS" $LIMIT -artifact_prefix="$WORK/" -print_final_stats=1
rc=$?
if [ "$rc" -ne 0 ]; then
  echo "FAILED: block-validation fuzz found an input (artifact under $WORK, copied below)"
  for a in "$WORK"/crash-* "$WORK"/leak-* "$WORK"/timeout-*; do
    [ -f "$a" ] && { cp "$a" "${TMPDIR:-/tmp}/" && echo "  artifact: ${TMPDIR:-/tmp}/$(basename "$a")"; }
  done
  exit 1
fi
echo "OK: no fault, no local-fault verdict, deterministic across the budget."
