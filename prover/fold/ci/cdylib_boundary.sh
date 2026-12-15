#!/usr/bin/env bash
# cdylib isolation-boundary gate.
#
# Builds the specie-fold cdylib and asserts that the only globally exported symbols are the
# specie_* C ABI: no blake3_*, compiler-rt builtins or NEON SIMD symbols may leak into the node's
# namespace. Such a leak is the static-link symbol interference the cdylib exists to prevent
# (it caused a SIMD witness-generation vs circuit divergence and a prove panic).
# On macOS it also checks that the install_name is @rpath/libspecie_fold.dylib.
#
# Usage: fold/ci/cdylib_boundary.sh   (run in CI so the boundary cannot regress)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT/specie-fold"
red(){ printf '\033[31m%s\033[0m\n' "$*"; }
grn(){ printf '\033[32m%s\033[0m\n' "$*"; }

echo "== building the specie-fold cdylib =="
cargo build --release --quiet

os="$(uname -s)"
if [ "$os" = "Darwin" ]; then
  dylib="$ROOT/target/release/libspecie_fold.dylib"
  [ -f "$dylib" ] || { red "cdylib not built: $dylib"; exit 1; }
  inm="$(otool -D "$dylib" | tail -1)"
  [ "$inm" = "@rpath/libspecie_fold.dylib" ] \
    || { red "install_name is '$inm', expected @rpath/libspecie_fold.dylib"; exit 1; }
  grn "  install_name = @rpath/libspecie_fold.dylib"
  leaks="$(nm -gU "$dylib" | grep -vE ' _specie_' || true)"
else
  dylib="$ROOT/target/release/libspecie_fold.so"
  [ -f "$dylib" ] || { red "cdylib not built: $dylib"; exit 1; }
  leaks="$(nm -D --defined-only "$dylib" | grep -E ' T ' | grep -vE ' specie_' || true)"
fi

if [ -n "$leaks" ]; then
  red "SPECIE-FOLD CDYLIB BOUNDARY LEAK — non-specie_* symbols are globally exported:"
  echo "$leaks"
  red "A staticlib-class leak (blake3 / compiler-rt / PackedMontyField31Neon) re-enables the symbol"
  red "interference the cdylib prevents. Ensure only #[no_mangle] extern \"C\" specie_* symbols export."
  exit 1
fi
grn "CDYLIB BOUNDARY CLEAN: only the specie_* C ABI is globally exported."
