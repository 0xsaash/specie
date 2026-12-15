#!/usr/bin/env bash
# Provision the wire track's Aeneas toolchain from ci/wire_deps.pin.
#
# Usage: ci/provision_wire_deps.sh [--check|--packages] [target-dir]
#   (none)      fetch the pinned release, verify its sha256, and unpack it into the target
#   --check     verify what is installed against the pin; change nothing (what the gate runs)
#   --packages  populate the backend's own dependency tree (mathlib and others), which the
#               release archive does not ship; without it Aeneas fails with an unknown module prefix
#   default target: $WIRE_AENEAS, else $WIRE_HOME/aeneas ($WIRE_HOME defaults to ~/.cache/specie-wire)
#
# This installs the toolchain only. The Lean corpus is the repo's own formal/ directory, and the
# build tree is assembled by ci/assemble_wire_coexist.sh.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
PIN="$ROOT/ci/wire_deps.pin"
[ -f "$PIN" ] || { echo "provision_wire_deps: no pin at $PIN"; exit 2; }
# shellcheck disable=SC1090
. "$PIN"

MODE=run
case "${1:-}" in
  --check)    MODE=check; shift ;;
  --packages) MODE=packages; shift ;;
esac
WIRE_HOME="${WIRE_HOME:-$HOME/.cache/specie-wire}"
TARGET="${1:-${WIRE_AENEAS:-$WIRE_HOME/aeneas}}"
BACKEND="$TARGET/tools/backends/lean"

_H() { if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1; else shasum -a 256 "$1" | cut -d' ' -f1; fi; }

backend_source_hash() {
  ( cd "$1" && find $AENEAS_BACKEND_ROOTS -name '*.lean' -not -path '*/.lake/*' -print0 2>/dev/null \
      | LC_ALL=C sort -z | xargs -0 sha256sum \
      | { if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi; } | cut -d' ' -f1 )
}

backend_overlay() {
  ( cd "$1" && for e in *; do
      case " $AENEAS_BACKEND_ROOTS .lake lake-manifest.json lean-toolchain .gitignore " in
        *" $e "*) ;; *) printf '%s ' "$e" ;;
      esac
    done )
}

check() {
  local bad=0 got n
  echo "pin: $AENEAS_RELEASE  ($AENEAS_ASSET, $AENEAS_BYTES bytes)"
  if [ ! -d "$BACKEND" ]; then
    echo "  FAIL Aeneas Lean backend absent: $BACKEND — run ci/provision_wire_deps.sh"; return 1
  fi
  n=$(cd "$BACKEND" && find $AENEAS_BACKEND_ROOTS -name '*.lean' -not -path '*/.lake/*' 2>/dev/null | wc -l | tr -d ' ')
  got=$(backend_source_hash "$BACKEND")
  if [ "$got" = "$AENEAS_BACKEND_SOURCE_SHA256" ]; then
    echo "  ok   Aeneas backend matches the pin ($n files, ${got:0:16})"
    ov=$(backend_overlay "$BACKEND")
    [ -z "$ov" ] || echo "  note project overlay in the toolchain tree: $ov (in the repo; see formal/wire/)"
  else
    echo "  FAIL Aeneas backend does NOT match the pin — the toolchain changed with no record"
    echo "       pinned:    $AENEAS_BACKEND_SOURCE_SHA256 ($AENEAS_BACKEND_LEAN_FILES files)"
    echo "       installed: $got ($n files)"
    echo "       either re-provision from the pin, or update the pin DELIBERATELY and say why"
    bad=1
  fi
  if [ -f "$BACKEND/lake-manifest.json" ]; then
    got=$(_H "$BACKEND/lake-manifest.json"); got=${got:0:16}
    [ "$got" = "$AENEAS_BACKEND_MANIFEST_SHA256" ] \
      && echo "  ok   backend lake-manifest matches the pin (mathlib $AENEAS_MATHLIB_REV)" \
      || { echo "  FAIL backend lake-manifest is $got, pin says $AENEAS_BACKEND_MANIFEST_SHA256"; bad=1; }
  fi
  if [ -f "$BACKEND/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ]; then
    echo "  ok   backend packages populated ($(ls "$BACKEND/.lake/packages" 2>/dev/null | wc -l | tr -d ' ') of 9)"
  else
    echo "  FAIL backend packages NOT populated — Aeneas cannot elaborate; run ci/provision_wire_deps.sh --packages"
    bad=1
  fi
  if [ -f "$TARGET/tools/rust-toolchain" ]; then
    got=$(grep -E '^[[:space:]]*channel' "$TARGET/tools/rust-toolchain" | tr -d ' "' | cut -d= -f2)
    [ "$got" = "$AENEAS_RUST_TOOLCHAIN" ] \
      && echo "  ok   rust toolchain $got" \
      || { echo "  FAIL rust toolchain is $got, pin says $AENEAS_RUST_TOOLCHAIN"; bad=1; }
  fi
  if [ -f "$BACKEND/lean-toolchain" ]; then
    got=$(cat "$BACKEND/lean-toolchain")
    [ "$got" = "$AENEAS_LEAN_TOOLCHAIN" ] \
      && echo "  ok   lean toolchain $got" \
      || { echo "  FAIL lean toolchain is $got, pin says $AENEAS_LEAN_TOOLCHAIN"; bad=1; }
  fi
  [ "$bad" -eq 0 ]
}

provision() {
  local tmp url
  mkdir -p "$TARGET" || exit 1
  tmp="$TARGET/$AENEAS_ASSET"
  if [ -f "$tmp" ] && [ "$(_H "$tmp")" = "$AENEAS_SHA256" ]; then
    echo "already have a verified $AENEAS_ASSET"
  else
    for url in ${WIRE_AENEAS_MIRROR:+"$WIRE_AENEAS_MIRROR"} "$AENEAS_URL"; do
      echo "fetching $url"
      curl -sSL -o "$tmp.part" "$url" && mv -f "$tmp.part" "$tmp" && break
      rm -f "$tmp.part"
    done
    [ -f "$tmp" ] || { echo "FAIL could not fetch $AENEAS_ASSET from the mirror or upstream"; exit 1; }
    got=$(_H "$tmp")
    if [ "$got" != "$AENEAS_SHA256" ]; then
      echo "FAIL the fetched asset does not match the pin — refusing to install"
      echo "     pinned:  $AENEAS_SHA256"
      echo "     fetched: $got"
      rm -f "$tmp"; exit 1
    fi
    echo "verified $AENEAS_ASSET against the pin"
  fi
  mkdir -p "$TARGET/tools" || exit 1
  tar xzf "$tmp" -C "$TARGET/tools" || exit 1
  check
}

packages() {
  local got
  [ -d "$BACKEND" ] || { echo "FAIL no backend at $BACKEND — provision first"; exit 1; }
  got=$(_H "$BACKEND/lake-manifest.json"); got=${got:0:16}
  [ "$got" = "$AENEAS_BACKEND_MANIFEST_SHA256" ] || {
    echo "FAIL backend lake-manifest is $got, pin says $AENEAS_BACKEND_MANIFEST_SHA256 — refusing to fetch"
    echo "     the manifest is the pin for these 9 packages; fetching against an unrecorded one would"
    echo "     leave the packages tree unversioned"
    exit 1
  }
  if ! command -v lake >/dev/null 2>&1; then
    [ -x "$HOME/.elan/bin/lake" ] && export PATH="$HOME/.elan/bin:$PATH"
  fi
  command -v lake >/dev/null 2>&1 || { echo "FAIL no 'lake' on PATH — install elan"; exit 1; }
  echo "populating the backend's packages (mathlib $AENEAS_MATHLIB_REV; several GB)"
  ( cd "$BACKEND" && lake exe cache get ) || { echo "FAIL 'lake exe cache get' failed in $BACKEND"; exit 1; }
  check
}

case "$MODE" in
  check)    check; exit $? ;;
  packages) packages; exit $? ;;
  run)      provision; exit $? ;;
esac
