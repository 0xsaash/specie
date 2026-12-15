#!/usr/bin/env bash
# Checks that the committed fold verification-key pins match the current circuit.
# Re-derives both production fold VKs (mainnet and regtest) with gen_fold_vk and compares them with
# conformance/{mainnet,regtest}/fold_vk.{json,bin}. The pins are restored afterwards.
# Exit 0: fresh. Exit 1: stale (run ci/rebake.sh). Exit 2: pins already dirty or generation failed.
# Slow: it builds and runs the full VK generation for both networks.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT"
FOLD="prover/fold/specie-fold/Cargo.toml"
PINS=(conformance/mainnet/fold_vk.json conformance/mainnet/fold_vk.bin conformance/regtest/fold_vk.json conformance/regtest/fold_vk.bin)

# A dirty pin cannot be told apart from circuit drift, so the check refuses to start.
if ! git diff --quiet -- "${PINS[@]}" 2>/dev/null; then
  echo "check_vk_fresh: committed fold_vk.* already has uncommitted changes — commit or revert first"; exit 2
fi

echo "check_vk_fresh: re-deriving the production fold VK from the HEAD circuit (both networks; this is slow)..."
SPECIE_FOLD_PROD=1 cargo run --release --manifest-path "$FOLD" --bin gen_fold_vk -- --full >/dev/null 2>&1 \
  || { echo "check_vk_fresh: mainnet gen_fold_vk FAILED"; git checkout -- "${PINS[@]}" 2>/dev/null; exit 2; }
SPECIE_FOLD_PROD=1 RING_DEPTH=3 cargo run --release --manifest-path "$FOLD" --bin gen_fold_vk -- --full >/dev/null 2>&1 \
  || { echo "check_vk_fresh: regtest gen_fold_vk FAILED"; git checkout -- "${PINS[@]}" 2>/dev/null; exit 2; }

if git diff --quiet -- "${PINS[@]}"; then
  echo "==== fold VK pin is FRESH — HEAD circuit == committed pin (mainnet + regtest) ===="
  rc=0
else
  echo "==== STALE fold VK pin — HEAD circuit != committed pin. Run ci/rebake.sh. ===="
  git --no-pager diff --stat -- "${PINS[@]}"
  rc=1
fi
git checkout -- "${PINS[@]}" 2>/dev/null
exit $rc
