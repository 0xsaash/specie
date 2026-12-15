#!/usr/bin/env bash
# Check that the Rust prover static library linked by CMake comes from this checkout's pinned source.
#
# Compares the git tree of `prover/validity` with the tree recorded in `ci/prover_pin.manifest`,
# requires that directory to have no uncommitted changes, and asks Cargo to confirm the linked
# archive is fresh. `--source-only` stops after the source checks, before any build. `--regen`
# records the current tree as the new pin and is meant only for a deliberate bump.

set -u
case "${1:-}" in
  ""|--regen|--source-only) ;;
  *) echo "usage: ci/prover_pin.sh [--regen|--source-only]" >&2; exit 2 ;;
esac
REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
MANIFEST="$REPO_ROOT/ci/prover_pin.manifest"
PROVER_DIR="$REPO_ROOT/prover/validity"
if [ -n "${SPECIE_PROVER_DIR:-}" ]; then
  supplied="$(cd "$SPECIE_PROVER_DIR" 2>/dev/null && pwd -P)" || {
    echo "FAILED: SPECIE_PROVER_DIR does not exist: $SPECIE_PROVER_DIR"; exit 1;
  }
  if [ "$supplied" != "$PROVER_DIR" ]; then
    echo "FAILED: SPECIE_PROVER_DIR points outside this monorepo ($supplied); expected $PROVER_DIR"; exit 1
  fi
fi
[ -f "$PROVER_DIR/Cargo.toml" ] || { echo "FAILED: in-tree prover/validity/Cargo.toml is missing"; exit 1; }

field() { grep "^$1"$'\t' "$MANIFEST" 2>/dev/null | cut -f2; }

if [ -n "${SPECIE_PROVER_PREBUILT:-}" ]; then
  echo "FAILED: the monorepo gate requires an in-tree prover build; external prebuilt .a is not accepted"; exit 1
fi

REPO="$REPO_ROOT"
HEAD="$(git -C "$REPO" rev-parse HEAD)"
REL_PROVER=prover/validity
LIB="$PROVER_DIR/target/release/libspecie_prover.a"

# Succeeds only if the prover source tree has no uncommitted changes.
source_clean() {
  [ -z "$(git -C "$REPO" status --porcelain -- "$REL_PROVER")" ] || {
    echo "FAILED: prover/validity/ has uncommitted source; commit it before pinning or accepting this build"; return 1;
  }
}

if [ "${1:-}" = "--regen" ]; then
  source_clean || exit 1
  [ -f "$LIB" ] || { echo "FAILED: build $LIB before regenerating the source pin"; exit 1; }
  tree="$(git -C "$REPO" rev-parse HEAD:prover/validity)" || exit 1
  {
    echo "# Committed source of the in-tree Rust prover static library."
    echo "# Refresh after source changes and the required C++/Rust agreement tests."
    printf 'prover_source_tree\t%s\n'   "$tree"
    printf 'prover_source_commit\t%s\n' "$HEAD"
    printf 'prover_lib_relpath\t%s\n'   "target/release/libspecie_prover.a"
  } > "$MANIFEST"
  echo "regenerated $MANIFEST (prover tree ${tree:0:12}, commit ${HEAD:0:12})"
  exit 0
fi

[ -f "$MANIFEST" ] || { echo "FAILED: missing $MANIFEST (run: ci/prover_pin.sh --regen)"; exit 1; }

pinned_commit="$(field prover_source_commit)"
pinned_tree="$(field prover_source_tree)"
fail=0

echo "== prover_pin: Rust prover provenance vs recorded pin (ci/prover_pin.manifest) =="
echo "   prover dir: $PROVER_DIR"

got_tree="$(git -C "$REPO" rev-parse HEAD:prover/validity)" || exit 1
if [ -z "$pinned_tree" ] || [ "$got_tree" != "$pinned_tree" ]; then
  echo "  DRIFT  prover source tree ${got_tree:0:16}… != pinned ${pinned_tree:0:16}…"; fail=1
else
  echo "  OK     prover source tree ${got_tree:0:16}…"
fi
source_clean || fail=1

if [ "${1:-}" = --source-only ]; then
  [ "$fail" -eq 0 ] || { echo "FAILED: prover source does not match its pin"; exit 1; }
  echo "prover_pin: SOURCE PASS (tree ${pinned_tree:0:16}…)"
  exit 0
fi

build_log="$(mktemp "${TMPDIR:-/tmp}/specie-prover-pin.XXXXXX")" || exit 1
if [ "$fail" -eq 0 ] && ! (cd "$PROVER_DIR" && env MAKEFLAGS= cargo build --release --lib --quiet >"$build_log" 2>&1); then
  echo "  FAILED  cargo could not build the pinned prover source"; tail -n 30 "$build_log"; fail=1
fi
rm -f "$build_log"
if [ ! -f "$LIB" ]; then
  echo "  MISSING  linked prover .a at $LIB"; fail=1
else
  got_sha="$(shasum -a 256 "$LIB" | cut -d' ' -f1)"
  echo "  OK     in-tree linked .a exists (${got_sha:0:16}… on $(uname -sm))"
fi

if [ "$HEAD" != "$pinned_commit" ] && [ "$got_tree" = "$pinned_tree" ]; then
  echo "  note   repo HEAD $HEAD advanced past recorded $pinned_commit (prover tree unchanged)"
fi

if [ "$fail" -ne 0 ]; then
  echo "FAILED: prover source/build is not the pinned in-tree version. If intentional, re-run"
  echo "        derust_equivalence_test + wallet_signer_kat_test + bridge_lock, then ci/prover_pin.sh --regen"
  exit 1
fi
echo "OK: linked prover .a was built from the pinned in-tree source (tree ${pinned_tree:0:16}…)."
exit 0
