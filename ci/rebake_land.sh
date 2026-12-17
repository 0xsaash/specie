#!/usr/bin/env bash
# Run the post-bake checks and report the changelog, spec digest and commit updates that
# require review.
#
# Usage: rebake_land.sh [--check]
#   --check  report what would change and exit non-zero if anything is stale; change nothing.
# Acceptance-vector reproduction proves a burn wrapper; run on the Linux prover host.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT"
CHECK=0; [ "${1:-}" = "--check" ] && CHECK=1
sha() { shasum -a 256 "$1" | cut -d' ' -f1; }
step() { printf '\n==== %s\n' "$*"; }
note() { printf '  %s\n' "$*"; }

OLD_MAIN=$(git show HEAD:conformance/mainnet/fold_vk.json 2>/dev/null | sed -n 's/.*"fold_vk_sha256": "\(........\).*/\1/p' || echo "")
OLD_EXPORT=$(git show HEAD:conformance/VERSION 2>/dev/null | sed -n 's/.*"export_version": *\([0-9]*\).*/\1/p' || echo "")
NEW_MAIN=$(sha conformance/mainnet/fold_vk.bin)
NEW_REG=$(sha conformance/regtest/fold_vk.bin)
ROTATED=0
[ -n "$OLD_MAIN" ] && [ "${NEW_MAIN:0:8}" != "$OLD_MAIN" ] && ROTATED=1

step "the artifacts are internally consistent (the bake's own VK-MATCH, re-checked here)"
python3 ci/check_genesis_network_pins.py
for pair in "conformance/mainnet/fold_vk.bin conformance/mainnet/aggregate_kats/vk.bin mainnet" \
            "conformance/regtest/fold_vk.bin conformance/regtest/aggregate_kats/vk.bin regtest"; do
  set -- $pair
  a=$(sha "$1"); b=$(sha "$2")
  [ "$a" = "$b" ] || { echo "  !! $3: aggregate_kats/vk.bin ($b) != fold_vk.bin ($a) — MIXED SET, refusing to land"; exit 1; }
  note "$3 fold VK = aggregate KAT VK: ${a:0:16}…"
done

step "EXPORT_VERSION bumped in the SOURCE constant, and conformance re-vendored from it"
CUR=$(sed -n 's/^const EXPORT_VERSION: u32 = \([0-9]*\);.*/\1/p' prover/validity/src/bin/gen_conformance.rs)
STAMPED=$(sed -n 's/.*"export_version": *\([0-9]*\).*/\1/p' conformance/VERSION)
note "gen_conformance.rs says v$CUR; conformance/VERSION says v$STAMPED"
if [ "$ROTATED" = 1 ]; then
  [ -n "$OLD_EXPORT" ] || { echo "  !! cannot read HEAD's export version for a VK rotation"; exit 1; }
  WANT=$((OLD_EXPORT + 1))
  note "fold VK rotated (HEAD had ${OLD_MAIN}…, tree has ${NEW_MAIN:0:8}…) -> EXPORT_VERSION must be v$WANT"
  if [ "$CHECK" = 1 ]; then
    [ "$CUR" = "$WANT" ] || { echo "  !! STALE: bump EXPORT_VERSION to $WANT"; exit 1; }
  else
    if [ "$CUR" != "$WANT" ]; then
      sed -i.bak "s/^const EXPORT_VERSION: u32 = $CUR;/const EXPORT_VERSION: u32 = $WANT;/" prover/validity/src/bin/gen_conformance.rs
      rm -f prover/validity/src/bin/gen_conformance.rs.bak
      note "bumped EXPORT_VERSION $CUR -> $WANT"
    else
      note "EXPORT_VERSION already v$CUR — nothing to bump"
    fi
  fi
else
  note "fold VK unchanged against HEAD — no version bump owed"
fi
if [ "$CHECK" = 0 ]; then
  ( cd prover/validity && cargo run --release --bin gen_conformance >/dev/null 2>&1 ) \
    || { echo "  !! gen_conformance FAILED"; exit 1; }
  note "conformance re-vendored; VERSION now $(cat conformance/VERSION)"
fi

step "the derived pins — every 'source changed, derived artifact did not' site"
if [ "$CHECK" = 0 ]; then
  python3 cmake/gen_consensus_constants.py conformance/consensus_constants.json \
    node/src/consensus/consensus_constants.h >/dev/null
  note "node's consensus_constants.h regenerated from the conformance constants"
  python3 docs/spec/tools/gen_spec_consts.py >/dev/null
  note "docs/spec/generated/consts.tex regenerated"
  python3 docs/spec/tools/gen_spec_artifacts.py --write >/dev/null
  note "docs/spec/spec-artifacts.json re-pinned"
  python3 cmake/gen_fold_vk.py conformance/mainnet/fold_vk.bin conformance/mainnet/fold_vk.json \
    node/src/consensus/fold/fold_vk.gen.h conformance/regtest/fold_vk.bin conformance/regtest/fold_vk.json \
    >/dev/null
  note "node's embedded fold_vk.gen.h regenerated from both VK pins"
  python3 cmake/gen_release_profile_pin.py docs/spec/verifier-profile.json \
    docs/spec/verifier-profile/release-common.bin node/src/consensus/fold/release_profile_pin.gen.h \
    >/dev/null
  note "node's embedded release_profile_pin.gen.h regenerated from verifier-profile.json"
  if [ -f conformance/rebake_provenance.json ] && git rev-parse --is-inside-work-tree >/dev/null 2>&1; then
    STAMP_COMMIT=$(sed -n 's/.*"snapshot_commit": *"\([^"]*\)".*/\1/p' conformance/rebake_provenance.json)
    if [ -z "$STAMP_COMMIT" ] || ! git merge-base --is-ancestor "$STAMP_COMMIT" HEAD 2>/dev/null; then
      echo "  !! conformance/rebake_provenance.json records snapshot_commit '${STAMP_COMMIT:-<missing>}'," >&2
      echo "     which is not reachable from HEAD; re-bake or re-stamp by hand with ci/rebake_stamp.sh" >&2
      exit 1
    fi
  fi
  bash ci/vendor_integrity.sh --regen >/dev/null
  note "ci/vendor_pin.manifest regenerated from the current artifacts"
else
  CONSTANTS_CHECK_TMP="$(mktemp "${TMPDIR:-/tmp}/specie-rebake-constants.XXXXXX")"
  python3 cmake/gen_consensus_constants.py conformance/consensus_constants.json \
    "$CONSTANTS_CHECK_TMP" >/dev/null
  cmp -s node/src/consensus/consensus_constants.h "$CONSTANTS_CHECK_TMP" \
    || { rm -f "$CONSTANTS_CHECK_TMP"; echo "  !! STALE node/src/consensus/consensus_constants.h"; exit 1; }
  rm -f "$CONSTANTS_CHECK_TMP"
  python3 docs/spec/tools/gen_spec_consts.py --check >/dev/null 2>&1 || { echo "  !! STALE docs/spec/generated/consts.tex"; exit 1; }
  SA=$(python3 docs/spec/tools/gen_spec_artifacts.py 2>&1 || true)
  case "$SA" in
    *"spec-artifacts.json"*) echo "  !! STALE docs/spec/spec-artifacts.json"; exit 1 ;;
    *"specification bundle digest"*) note "bundle digest not republished in the spec document" ;;
  esac
  note "derived pins current (ours)"
  VK_CHECK_TMP="${TMPDIR:-/tmp}/specie-bake-fold-vk-check.$$.h"
  python3 cmake/gen_fold_vk.py conformance/mainnet/fold_vk.bin conformance/mainnet/fold_vk.json \
    "$VK_CHECK_TMP" conformance/regtest/fold_vk.bin conformance/regtest/fold_vk.json \
    >/dev/null
  cmp -s node/src/consensus/fold/fold_vk.gen.h "$VK_CHECK_TMP" \
    || { rm -f "$VK_CHECK_TMP"; echo "  !! STALE node/src/consensus/fold/fold_vk.gen.h"; exit 1; }
  rm -f "$VK_CHECK_TMP"
  RPP_CHECK_TMP="${TMPDIR:-/tmp}/specie-bake-release-pin-check.$$.h"
  python3 cmake/gen_release_profile_pin.py docs/spec/verifier-profile.json \
    docs/spec/verifier-profile/release-common.bin "$RPP_CHECK_TMP" >/dev/null
  cmp -s node/src/consensus/fold/release_profile_pin.gen.h "$RPP_CHECK_TMP" \
    || { rm -f "$RPP_CHECK_TMP"; echo "  !! STALE node/src/consensus/fold/release_profile_pin.gen.h"; exit 1; }
  rm -f "$RPP_CHECK_TMP"
  bash ci/vendor_integrity.sh >/dev/null \
    || { echo "  !! STALE ci/vendor_pin.manifest"; exit 1; }
fi

ACCEPT_TMP="$(mktemp -d "${TMPDIR:-/tmp}/specie-rebake-accept.XXXXXX")"
if ! env -u SPECIE_FOLD_PROD SPECIE_ACCEPT_EXPORT_OUT="$ACCEPT_TMP/accept_vectors.json" \
  cargo test --release --manifest-path prover/fold/Cargo.toml -p specie-fold --test lean_accept_export \
  > "$ACCEPT_TMP/export.log" 2>&1; then
  tail -n 30 "$ACCEPT_TMP/export.log"
  echo "  !! acceptance comparison export FAILED (log: $ACCEPT_TMP/export.log)"; exit 1
fi
if [ "$CHECK" = 0 ]; then
  cp "$ACCEPT_TMP/accept_vectors.json" formal/kat/accept_vectors.json
  python3 formal/kat/gen_acceptkat.py >/dev/null
  note "formal/kat acceptance vectors and generated Lean literals refreshed"
else
  cmp -s "$ACCEPT_TMP/accept_vectors.json" formal/kat/accept_vectors.json \
    || { echo "  !! STALE formal/kat/accept_vectors.json"; exit 1; }
  python3 formal/kat/gen_acceptkat.py --check >/dev/null \
    || { echo "  !! STALE formal/kat/AcceptKat.lean"; exit 1; }
fi
rm -rf "$ACCEPT_TMP"

step "the digest's OTHER homes — the copies no single gate can see"
if [ "$ROTATED" = 1 ]; then
  HITS=$(grep -rl "$OLD_MAIN" --exclude-dir=.git --exclude-dir=target --exclude-dir=.lake --exclude-dir=archive \
           --exclude="*.bak" . 2>/dev/null \
           | grep -vE '^./conformance/rebake_provenance.json$' || true)
  if [ -n "$HITS" ]; then
    note "files still naming the previous digest ${OLD_MAIN}…; review each reference:"
    echo "$HITS" | sed 's/^/     /'
  else
    note "no file names the superseded digest"
  fi
else
  note "no rotation against HEAD — the landing commit already carries this digest, nothing to re-point"
fi

step "what this script will NOT do for you"
note "1. the EXPORT_VERSION changelog entry in prover/validity/src/bin/gen_conformance.rs — it needs PROSE:"
if [ "$ROTATED" = 1 ]; then
  note "     mainnet -> $NEW_MAIN (supersedes ${OLD_MAIN}…)"
else
  note "     (no rotation against HEAD — if this bake is already landed, the entry exists)"
fi
note "     mainnet    $NEW_MAIN"
note "     regtest -> $NEW_REG"
note "     plus a NODE IMPACT line, and whether THE BLOCK AIR MOVED. Check it, do not guess:"
note "     the fingerprint is $(sed -n 's/.*content=\([0-9a-f]*\).*/\1/p' formal/extracted/block_tx24_full_fingerprint.txt 2>/dev/null)"
note "     — if that is unchanged against HEAD this is a FOLD-CIRCUIT-ONLY rotation and no AIR, Lean or"
note "     mutation row moved. Say which, because the digests alone do not tell the reader."
note "2. '% SPEC_ARTIFACT_BUNDLE_SHA256' in the spec document."
note "3. commit the artifact set and run GATE_TIER=fast ci/gate.sh; that is all a circuit update needs."
note "   Pre-launch only, once at the release commit: ci/prelaunch.sh."

printf '\n'
if [ "$CHECK" = 1 ]; then
  note "--check: the mechanical cascade is current."
else
  note "mechanical cascade done. Changed:"
  git status --porcelain | sed 's/^/     /'
fi
