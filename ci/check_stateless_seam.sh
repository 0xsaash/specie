#!/usr/bin/env bash
# Lint that keeps the stateless fold core free of chain state.
# The core `FoldCore` (prover/fold/specie-fold/src/fold_core.rs) is verification-key side only.
# It must not hold `self.{tree,ring,reg,null,matured_buf}`; the adapter (prove.rs) may hold them.
# The grep covers the core module only, so the module boundary is the externalization guarantee.
# Usage: check_stateless_seam.sh [repo-root]    Exits 1 if any chain-state field is referenced.
set -euo pipefail
ROOT="${1:-$(cd "$(dirname "$0")/.." && pwd)}"
CORE="$ROOT/prover/fold/specie-fold/src/fold_core.rs"
if [ ! -f "$CORE" ]; then
  echo "FAIL: stateless-seam target missing: $CORE"
  exit 1
fi
# The trailing \b skips bake constants such as self.ring_DEPTH or self.reg_GENESIS,
# which share a prefix with chain-state fields but are legitimate in the core.
PAT='self\.(tree|ring|reg|null|matured_buf)\b'
N=$(grep -cE "$PAT" "$CORE" || true)
if [ "$N" -ne 0 ]; then
  echo "FAIL: fold_core.rs holds chain-state (self.{tree,ring,reg,null,matured_buf}) — the stateless core must not."
  grep -nE "$PAT" "$CORE"
  exit 1
fi
echo "STATELESS-SEAM: fold_core.rs holds no chain-state (0 self.{tree|ring|reg|null|matured_buf}) ✓"
