#!/usr/bin/env bash
# Run the test suite with TMPDIR on a memory-backed filesystem.
# Test datadirs live under TMPDIR, so a ramdisk cuts fsync latency while the durable-write
# code path still runs. The volume is removed on exit, including on failure.
#
# Usage: ci/run-tests-ramdisk.sh [command args...]
#   With no arguments, runs ctest from $BUILD_DIR (default build); otherwise runs the command given.
#   RAMDISK_MB sets the size (default 4096). macOS uses hdiutil; Linux uses /dev/shm or tmpfs.
set -euo pipefail

RAMDISK_MB="${RAMDISK_MB:-4096}"
BUILD_DIR="${BUILD_DIR:-build}"
VOL_NAME="specieram-$$"

if [[ $# -gt 0 ]]; then
  CMD=("$@")
else
  CMD=(ctest --test-dir "$BUILD_DIR" --output-on-failure)
fi

os="$(uname -s)"
RAM_MNT=""
RAM_DEV=""

cleanup() {
  set +e
  if [[ "$os" == "Darwin" && -n "$RAM_DEV" ]]; then
    hdiutil detach "$RAM_DEV" >/dev/null 2>&1 || hdiutil detach -force "$RAM_DEV" >/dev/null 2>&1
  elif [[ "$os" == "Linux" && -n "$RAM_MNT" && -d "$RAM_MNT" ]]; then
    if mountpoint -q "$RAM_MNT" 2>/dev/null; then umount "$RAM_MNT" 2>/dev/null; fi
    rmdir "$RAM_MNT" 2>/dev/null
  fi
}
trap cleanup EXIT INT TERM

case "$os" in
  Darwin)
    sectors=$(( RAMDISK_MB * 1024 * 1024 / 512 ))
    RAM_DEV="$(hdiutil attach -nomount "ram://${sectors}" | tr -d '[:space:]')"
    diskutil eraseVolume HFS+ "$VOL_NAME" "$RAM_DEV" >/dev/null
    RAM_MNT="/Volumes/${VOL_NAME}"
    ;;
  Linux)
    if [[ -d /dev/shm && -w /dev/shm ]]; then
      RAM_MNT="$(mktemp -d /dev/shm/${VOL_NAME}.XXXXXX)"
    else
      RAM_MNT="$(mktemp -d)"
      mount -t tmpfs -o "size=${RAMDISK_MB}m" tmpfs "$RAM_MNT"
    fi
    ;;
  *)
    echo "run-tests-ramdisk: unsupported OS '$os' — running WITHOUT a ramdisk (no speedup)." >&2
    exec "${CMD[@]}"
    ;;
esac

echo "run-tests-ramdisk: TMPDIR -> $RAM_MNT (${RAMDISK_MB} MiB, $os)"
echo "run-tests-ramdisk: running: ${CMD[*]}"
TMPDIR="$RAM_MNT" TMP="$RAM_MNT" TEMP="$RAM_MNT" "${CMD[@]}"
