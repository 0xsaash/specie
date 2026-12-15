#!/usr/bin/env bash
# Check that Release builds keep assertions enabled in every node/src and miner/ translation unit.
# Reconfigures the build directory (default: build/) for Release, exports the compile database, and
# fails if any first-party TU, including the vendored leveldb, is compiled with -DNDEBUG.
# Code under third_party/ is exempt.
#
# Usage: ci/assert_policy.sh [build-dir]
set -uo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BUILD="${1:-$ROOT/build}"

cmake -S "$ROOT" -B "$BUILD" -DCMAKE_BUILD_TYPE=Release -DCMAKE_EXPORT_COMPILE_COMMANDS=ON >/dev/null || {
  echo "FAIL: configure"; exit 1; }

python3 - "$BUILD/compile_commands.json" "$ROOT" <<'PY'
import json, re, sys
cc = json.load(open(sys.argv[1]))
ROOT_PREFIX = sys.argv[2].rstrip('/') + '/'
# A TU is "ours" (must be asserts-ON) iff it lives under src/ and is not in a vendored subtree we keep at
# NDEBUG. leveldb is now IN-SCOPE (asserts-on); only third_party/ (libevent, blake3) is exempt.
VENDORED_OFF = ("/third_party/",)
def is_ours(f):
    return ("/node/src/" in f or "/miner/src/" in f) and not any(v in f for v in VENDORED_OFF)
offenders = []
for e in cc:
    f = e["file"]
    if not is_ours(f):
        continue
    cmd = e.get("command") or " ".join(e.get("arguments", []))
    toks = re.findall(r'-D ?NDEBUG|-U ?NDEBUG', cmd)
    asserts_on = (not toks) or toks[-1].startswith("-U")   # last flag on the line wins
    if not asserts_on:
        offenders.append(f.split(ROOT_PREFIX, 1)[-1])
if offenders:
    print("FAIL: the following OUR-code TUs would ship with assertions OFF (-DNDEBUG) in production:")
    for o in sorted(set(offenders)): print("   ", o)
    sys.exit(1)
ours = sum(1 for e in cc if is_ours(e["file"]))
print(f"OK: all {ours} of our node/src/ and miner/src/ TUs (incl. leveldb) build with assertions ON in the production "
      f"(Release) config (only vendored third_party deliberately NDEBUG).")
PY
