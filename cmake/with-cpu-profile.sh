#!/usr/bin/env bash
# Run a build command with an explicit native CPU baseline.
#
# Usage: with-cpu-profile.sh baseline|avx2|avx512 COMMAND [ARGS...]
# Sets the Rust target-cpu flags for the profile (avx2 and avx512 on x86_64 only) and execs COMMAND.
# The avx512 profile also needs the simd-avx512 cargo feature, which the caller passes.
# Native builds only; refuses to run if RUSTFLAGS or a cross target is already set.
set -euo pipefail
profile="${1:-}"
case "$profile" in
  baseline|avx2|avx512) shift ;;
  *) echo "usage: $0 baseline|avx2|avx512 COMMAND [ARGS...]" >&2; exit 2 ;;
esac
[ "$#" -gt 0 ] || { echo "missing build command" >&2; exit 2; }
if [ -n "${RUSTFLAGS:-}${CARGO_ENCODED_RUSTFLAGS:-}" ]; then
  echo "CPU profiles require RUSTFLAGS and CARGO_ENCODED_RUSTFLAGS to be unset" >&2
  exit 2
fi
host="$("${RUSTC:-rustc}" -vV | sed -n 's/^host: //p')"
if [ -n "${CARGO_BUILD_TARGET:-}" ] && [ "$CARGO_BUILD_TARGET" != "$host" ]; then
  echo "CPU profiles support native builds; CARGO_BUILD_TARGET differs from $host" >&2
  exit 2
fi
case "$host:$profile" in
  x86_64-*:baseline) flags='-Ctarget-cpu=x86-64' ;;
  x86_64-*:avx2) flags=$'-Ctarget-cpu=x86-64\x1f-Ctarget-feature=+avx2' ;;
  x86_64-*:avx512) flags='-Ctarget-cpu=x86-64-v4' ;;
  aarch64-*:baseline) flags='-Ctarget-cpu=generic' ;;
  *) echo "CPU profile $profile is unsupported for $host" >&2; exit 2 ;;
esac
export CARGO_ENCODED_RUSTFLAGS="$flags"
exec "$@"
