#!/usr/bin/env bash
# Make a machine able to run the Lean proof gates, starting from nothing.
#
# Modes: `--check` verifies the host is ready, `--prime [SOURCE]` installs the Lean dependencies
# (from a built clone or over the network), `--warm SOURCE` seeds built oleans from a nearby
# clone, and `--bundle OUT` writes a standalone git bundle for a host without repository access.
# Readiness is judged by `ci/lean_deps_preflight.sh`, which is the authority on what is needed.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT"
MODE="${1:---check}"; shift 2>/dev/null || true

elan_path() {
  command -v lake >/dev/null 2>&1 && return 0
  for d in "$HOME/.elan/bin"; do [ -x "$d/lake" ] && { export PATH="$d:$PATH"; return 0; }; done
  return 1
}

# Report whether this host can run the Lean gates, changing nothing.
check() {
  local bad=0
  echo "lean host: $(hostname)  tree: $(git rev-parse --short HEAD 2>/dev/null || echo 'NOT a git tree')"
  if elan_path; then
    echo "  ok   lake present ($(lake --version 2>/dev/null | head -1))"
    local want got
    want=$(cat formal/lean-toolchain 2>/dev/null)
    got=$( (cd formal && lean --version 2>/dev/null | head -1) )
    echo "  ..   formal/ wants $want; lean there reports: ${got:-unknown}"
  else
    echo "  FAIL no lake/lean on PATH and none under ~/.elan/bin — install elan"; bad=1
  fi
  if bash ci/lean_deps_preflight.sh --quiet >/dev/null 2>&1; then
    echo "  ok   Lean deps OFFLINE-ready (ci/lean_deps_preflight.sh)"
  else
    echo "  FAIL Lean deps not offline-ready:"
    bash ci/lean_deps_preflight.sh 2>&1 | head -4 | sed 's/^/       /'
    bad=1
  fi
  local n
  n=$(find formal/.lake/build/lib/lean/Specie -name '*.olean' 2>/dev/null | wc -l | tr -d ' ')
  echo "  ..   Specie oleans present: $n (0 is fine — a cold gate builds them; it is the long step)"
  [ "$bad" -eq 0 ] && echo "  READY: ci/check_lean_proofs.sh --require-lean can run here"
  return "$bad"
}

# Install the Lean dependencies from a built clone or via lake, then re-check.
prime() {
  local src="${1:-}"
  if [ -n "$src" ]; then
    [ -f "$src/formal/lake-manifest.json" ] || { echo "FAIL $src has no formal/lake-manifest.json — not a primed clone"; return 1; }
    cp "$src/formal/lake-manifest.json" formal/ || return 1
    mkdir -p formal/.lake/packages || return 1
    rsync -a "$src/formal/.lake/packages/" formal/.lake/packages/ || return 1
    echo "primed from $src: $(ls formal/.lake/packages | wc -l | tr -d ' ') packages"
  else
    elan_path || { echo "FAIL no lake on PATH"; return 1; }
    ( cd formal && lake update && lake exe cache get ) || return 1
  fi
  check
}

# Seed the Specie build outputs from a built clone at a nearby revision.
warm() {
  local src="${1:?a built clone is required}"
  echo "source delta vs $src: $(diff -rq --no-dereference "$src/formal/Specie" formal/Specie 2>/dev/null | wc -l | tr -d ' ') file(s) differ"
  echo "lake keys staleness on INPUT HASHES, so it rebuilds what differs -- but an olean cutoff can be"
  echo "unsound for unfolding, so treat a green gate after a warm start as evidence about THIS tree only."
  rsync -a "$src/formal/.lake/build/" formal/.lake/build/ || return 1
  echo "seeded $(find formal/.lake/build/lib/lean/Specie -name '*.olean' 2>/dev/null | wc -l | tr -d ' ') Specie oleans"
}

# Write a standalone git bundle of this checkout, refusing shallow history.
bundle() {
  local out="${1:?an output path is required}" ref
  ref=$(git rev-parse --abbrev-ref HEAD)
  [ "$ref" = HEAD ] && ref=$(git rev-parse HEAD)
  git bundle create "$out" "$ref" || return 1
  git bundle verify "$out" 2>&1 | grep -q 'records a complete history' || {
    echo "FAIL the bundle has prerequisites: this checkout is shallow. git fetch --unshallow first." >&2
    return 1
  }
  echo "standalone bundle: $out ($(du -sh "$out" | cut -f1))"
  echo "on the clean machine:  mkdir R && cd R && git init -q . && \\"
  echo "    git fetch -q /path/to/$(basename "$out") '+refs/heads/*:refs/heads/*' && \\"
  echo "    git checkout --detach \$(git show-ref | head -1 | cut -d' ' -f1)"
}

case "$MODE" in
  --check)  check; exit $? ;;
  --prime)  prime "${1:-}"; exit $? ;;
  --warm)   warm "${1:-}"; exit $? ;;
  --bundle) bundle "${1:-}"; exit $? ;;
  *) echo "usage: $0 [--check | --prime [SOURCE] | --warm SOURCE | --bundle OUT]"; exit 2 ;;
esac
