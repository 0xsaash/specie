#!/usr/bin/env bash
# Checks that every reject reason is classified by enforcement channel.
# Every variant of the RejectReason and BlockReject enums in prover/validity/src/state_machine.rs
# must be named in docs/reject-reasons.md and in docs/security/REJECT-REASON-CHANNELS.md, the two
# tables that record where each reject rule is enforced. Fails when a variant has no row in either,
# so a new consensus reject cannot be added unclassified.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT"
DOCS="docs/reject-reasons.md docs/security/REJECT-REASON-CHANNELS.md"
SM="prover/validity/src/state_machine.rs"

for DOC in $DOCS; do [ -f "$DOC" ] || { echo "  MISSING $DOC"; exit 1; }; done
[ -f "$SM" ]  || { echo "  MISSING $SM"; exit 1; }

variants_of() {
  sed -n "/pub enum $1 /,/^}/p" "$SM" \
    | grep -oE '^    [A-Z][A-Za-z0-9]+' \
    | sed -E 's/^ *//'
}

missing=0; checked=0
for v in $(variants_of RejectReason) $(variants_of BlockReject); do
  checked=$((checked+1))
  for DOC in $DOCS; do
    if ! grep -qE "\`?\b${v}\b" "$DOC"; then
      echo "  MISSING  reject reason \`$v\` not classified in $DOC"
      missing=$((missing+1))
    fi
  done
done

echo "  reject-reason channels: $checked reason(s) checked, $missing unclassified"
[ $missing -eq 0 ] || { echo "==== REJECT-REASON CHANNELS INCOMPLETE — a consensus reject reason has no enforcement-channel row ===="; exit 1; }
echo "==== reject-reason channels: COMPLETE (every reason classified by channel) ===="
