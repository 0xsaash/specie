#!/usr/bin/env bash
# Sourced by the block-body fuzzers. fixture_bodies REPO_ROOT WORK OUT_DIR writes the bodies of
# node/test/fixtures/bridge_release_e2e.json to OUT_DIR as block bodies (the encoding peers relay),
# one file per body. Needs FUZZ_CXX, FUZZ_SYSROOT and FUZZ_CXX_ARGS from ci/fuzz_toolchain.sh.
# Returns 0 without writing anything if the fixture is absent.
fixture_bodies() {
  local root="$1" work="$2" out="$3"
  local fixture="$root/node/test/fixtures/bridge_release_e2e.json"
  [ -f "$fixture" ] || return 0
  mkdir -p "$work/producer_bodies" "$out"
  python3 - "$fixture" "$work/producer_bodies" <<'PY' || return 1
import json, sys, pathlib
d = json.loads(pathlib.Path(sys.argv[1]).read_text())
out = pathlib.Path(sys.argv[2])
bodies = {k: d[k]["body_hex"] for k in ("block1_register", "block2_lock", "block_release", "block_spend")}
for i, b in enumerate(d.get("ramp_noop_blocks", [])):
    bodies["ramp_noop_%d" % i] = b["body_hex"]
for name, h in bodies.items():
    (out / (name + ".bin")).write_bytes(bytes.fromhex(h))
PY
  local bin="$work/fixture_bodies"
  "$FUZZ_CXX" -std=c++20 -O1 -UNDEBUG "${FUZZ_SYSROOT[@]}" "${FUZZ_CXX_ARGS[@]}" \
    -I"$root" -I"$root/node" -I"$root/node/src" -I"$root/node/src/ledger" \
    "$root/node/test/fuzz/fixture_bodies.cpp" "$root/node/src/tx/transaction.cpp" \
    "$root/node/src/ledger/xmss_verify.cpp" "$root/node/src/ledger/wots_verify.cpp" \
    -o "$bin" || return 1
  "$bin" "$out" "$work"/producer_bodies/*.bin
}
