#!/usr/bin/env bash
# The pre-launch checks, run once at the release commit and never per change (docs/changes.md).
#
# Usage: ci/prelaunch.sh <tag> <checkout>... [--node-evidence <file>]
#   (the arguments are ci/release.sh's: a new tag and two or more shard checkouts)
#
# 1. ci/check_vk_fresh.sh      re-derives both production fold VKs from source (about 2 h)
# 2. ci/formal_audit.sh        every Lean lane, proofs and axiom audit (about 3 h on 40 cores)
# 3. ci/release.sh             mutation matrices, full gate, prover suite, release acceptance and
#                              node evidence, assembled into release-evidence/<tag>/RELEASE-RECORD.md
# Stops at the first failure. Needs a large Linux machine with the Lean dependencies installed.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT"
[ $# -ge 3 ] || { sed -n '2,11p' "$0"; exit 2; }
[ -z "$(git status --porcelain --untracked-files=no)" ] || { echo "prelaunch.sh: commit first; the record binds HEAD" >&2; exit 1; }
T0=$(date +%s)
mins() { echo "$(( ($(date +%s) - T0) / 60 )) min"; }
echo "==== [1/3] fold VK freshness ===="
bash ci/check_vk_fresh.sh
echo "==== [2/3] formal audit ($(mins) so far) ===="
bash ci/formal_audit.sh
echo "==== [3/3] release record ($(mins) so far) ===="
bash ci/release.sh "$@"
echo "PRE-LAUNCH COMPLETE in $(mins): release-evidence/$1/RELEASE-RECORD.md"
