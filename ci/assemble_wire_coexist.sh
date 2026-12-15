#!/usr/bin/env bash
# Assemble the wire track's build tree ($WIRE_COEXIST) from the repo's Lean sources.
#
# Usage: ci/assemble_wire_coexist.sh [target]          assemble (default target: $WIRE_COEXIST,
#                                                       else $WIRE_HOME/coexist; WIRE_HOME
#                                                       defaults to $HOME/.cache/specie-wire)
#        ci/assemble_wire_coexist.sh --check [target]  verify the tree against the repo
#        ci/assemble_wire_coexist.sh --build [target]  assemble and compile the support oleans
#
# verify_repo_state.sh copies this tree and builds only the 11 modules it attests, so the four support
# modules (TypesExternal, Types, FunsExternal, Funs) must already be compiled; --build does that using
# the pinned Aeneas toolchain at $WIRE_AENEAS (default $WIRE_HOME/aeneas). WC_CORPUS is optional.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SRC="$ROOT/formal/wire/integration"
MODE=run
case "${1:-}" in --check) MODE=check; shift ;; --build) MODE=build; shift ;; esac
WIRE_HOME="${WIRE_HOME:-$HOME/.cache/specie-wire}"
TARGET="${1:-${WIRE_COEXIST:-$WIRE_HOME/coexist}}"

MAP=(
  "Funs.lean:Funs.lean"
  "FunsExternal.lean:FunsExternal.lean"
  "Types_Template.lean:Types.lean"
  "TypesExternal_Template.lean:TypesExternal.lean"
)
# Dependency order, not alphabetical: each module imports the ones before it.
SUPPORT_ORDER="TypesExternal Types FunsExternal Funs"
TOOLCHAIN="leanprover/lean4:v4.35.0"

_h() { if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1; else shasum -a 256 "$1" | cut -d' ' -f1; fi; }

check() {
  local bad=0 pair from to
  echo "wire-coexist: $TARGET"
  for pair in "${MAP[@]}"; do
    from="$SRC/${pair%%:*}"; to="$TARGET/FullV2W/${pair#*:}"
    if [ ! -f "$from" ]; then echo "  FAIL repo source missing: $from"; bad=1; continue; fi
    if [ ! -f "$to" ]; then echo "  FAIL not assembled: FullV2W/${pair#*:}"; bad=1; continue; fi
    if [ "$(_h "$from")" = "$(_h "$to")" ]; then echo "  ok   FullV2W/${pair#*:} matches the repo"
    else
      echo "  FAIL FullV2W/${pair#*:} differs from $from — re-assemble"
      bad=1
    fi
  done
  for pair in $SUPPORT_ORDER; do
    if [ ! -f "$TARGET/.lake/build/lib/lean/FullV2W/$pair.olean" ]; then
      echo "  FAIL FullV2W/$pair.olean not built — sources alone are not a usable tree; run --build"
      bad=1
    fi
  done
  [ "$bad" -ne 0 ] || echo "  ok   support closure built ($SUPPORT_ORDER)"
  [ -f "$TARGET/lean-toolchain" ] && {
    [ "$(cat "$TARGET/lean-toolchain")" = "$TOOLCHAIN" ] \
      && echo "  ok   lean-toolchain $TOOLCHAIN" \
      || { echo "  FAIL lean-toolchain is $(cat "$TARGET/lean-toolchain"), want $TOOLCHAIN"; bad=1; }
  }
  [ "$bad" -eq 0 ]
}

assemble() {
  local pair
  mkdir -p "$TARGET/FullV2W" || exit 1
  for pair in "${MAP[@]}"; do
    cp -f "$SRC/${pair%%:*}" "$TARGET/FullV2W/${pair#*:}" || exit 1
  done
  echo "$TOOLCHAIN" > "$TARGET/lean-toolchain"
  echo "assembled $TARGET/FullV2W from $SRC"
}

build() {
  local A C m out rc
  A="${WIRE_AENEAS:-$WIRE_HOME/aeneas}/tools/backends/lean"
  C="${WC_CORPUS:-}"
  [ -d "$A/.lake/build/lib/lean" ] || { echo "  FAIL Aeneas backend not built at $A — run ci/provision_wire_deps.sh"; return 1; }
  if ! command -v lean >/dev/null 2>&1 && [ -x "$HOME/.elan/bin/lean" ]; then
    export PATH="$HOME/.elan/bin:$PATH"
  fi
  command -v lean >/dev/null 2>&1 || {
    echo "  FAIL no 'lean' on PATH and none at \$HOME/.elan/bin — install elan"
    return 1
  }
  P="$A/.lake/build/lib/lean"
  for pkg in $(ls "$A/.lake/packages" 2>/dev/null); do P="$P:$A/.lake/packages/$pkg/.lake/build/lib/lean"; done
  if [ -n "$C" ]; then
    P="$P:$C/.lake/build/lib/lean"
    for pkg in $(ls "$C/.lake/packages" 2>/dev/null); do P="$P:$C/.lake/packages/$pkg/.lake/build/lib/lean"; done
  fi
  export LEAN_PATH="$P:$TARGET/.lake/build/lib/lean"
  mkdir -p "$TARGET/.lake/build/lib/lean/FullV2W" || return 1
  for m in $SUPPORT_ORDER; do
    # Removed first so a module that fails to build cannot leave a stale olean for the next to link.
    rm -f "$TARGET/.lake/build/lib/lean/FullV2W/$m.olean"
    out=$( cd "$TARGET" && nice -n 15 timeout 1800 lean --tstack=262144 \
             -o ".lake/build/lib/lean/FullV2W/$m.olean" "FullV2W/$m.lean" 2>&1 ); rc=$?
    if [ "$rc" -ne 0 ] || [ ! -f "$TARGET/.lake/build/lib/lean/FullV2W/$m.olean" ]; then
      echo "  FAIL support module $m did not build (rc=$rc)"
      printf '%s\n' "$out" | head -8 | sed 's/^/        /'
      return 1
    fi
    echo "  ok   built FullV2W/$m.olean"
  done
}

case "$MODE" in
  check) check; exit $? ;;
  run)   assemble || exit 1; check; exit $? ;;
  build) assemble || exit 1; build || exit 1; check; exit $? ;;
esac
