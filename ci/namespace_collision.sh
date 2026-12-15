#!/usr/bin/env bash
# Reject basename collisions between first-party and vendored Bitcoin include namespaces.
# Native directories precede bitcoin_shell on the include path, so a native header or source with
# the same name as a vendored one in the same namespace would silently shadow it.
# For every namespace present in both node/src/<ns> (or node/<ns>) and bitcoin_shell/<ns>, the
# script lists shared .h/.hpp/.cpp basenames and exits non-zero if any exist.
set -uo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
SRC="$ROOT/node/src"
SHELL_DIR="$SRC/bitcoin_shell"

status=0
for shelldir in "$SHELL_DIR"/*/; do
  ns="$(basename "$shelldir")"
  for native in "$SRC/$ns" "$ROOT/node/$ns"; do
    [ -d "$native" ] || continue
    collisions="$(comm -12 \
      <(find "$native" -maxdepth 1 -type f \( -name '*.h' -o -name '*.hpp' -o -name '*.cpp' \) -exec basename {} \; | sort -u) \
      <(find "$shelldir" -maxdepth 1 -type f \( -name '*.h' -o -name '*.hpp' -o -name '*.cpp' \) -exec basename {} \; | sort -u))"
    relative="${native#"$ROOT/"}"
    if [ -n "$collisions" ]; then
      echo "FAIL: $relative/ and node/src/bitcoin_shell/$ns/ share a basename:"
      echo "$collisions" | sed 's/^/    /'
      status=1
    else
      echo "ok: $relative/ vs node/src/bitcoin_shell/$ns/ — no basename collision"
    fi
  done
done

[ "$status" -eq 0 ] && echo "namespace_collision: PASS (no native file shadows a vendored Bitcoin header)"
exit "$status"
