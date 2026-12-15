#!/usr/bin/env bash
# Controls for the Lean re-bake diagnostics, ci/lean_deps_preflight.sh and ci/lean_fail_cause.sh.
# A gate can pass while testing nothing, so each check is run on inputs where it must fail,
# plus a positive control showing the preflight accepts a complete, built dependency set.
# Cases 1-5 cover the preflight (missing manifest, absent package, unbuilt mathlib, empty list,
# complete set); the rest cover the cause classifier (dependency failure, proof error with an
# unchanged or moved model, missing log, successful clone followed by a proof error).
# Runs entirely in temporary directories and never touches the real formal/ tree.
# Usage: ci/lean_gate_diag_controls.sh
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
PRE="$ROOT/ci/lean_deps_preflight.sh"
CAUSE="$ROOT/ci/lean_fail_cause.sh"
fails=0
ok()   { echo "  ok       $1"; }
bad()  { echo "  FAIL     $1"; fails=$((fails+1)); }

scaffold() {
  local d=$1
  mkdir -p "$d/ci" "$d/formal/.lake/packages" "$d/formal/extracted" "$d/formal/Specie"
  cp "$PRE" "$CAUSE" "$d/ci/"
  ( cd "$d" && git init -q . && git config user.email c@c && git config user.name c )
}
manifest() {
  local d=$1; shift
  python3 - "$d" "$@" <<'EOF'
import json, sys
d, names = sys.argv[1], sys.argv[2:]
json.dump({"version": "1.1.0", "packages": [{"name": n, "rev": "0"*40} for n in names]},
          open(d + "/formal/lake-manifest.json", "w"))
EOF
}
pkg() { mkdir -p "$1/formal/.lake/packages/$2/.lake/build/lib"; [ "${3:-}" = built ] && touch "$1/formal/.lake/packages/$2/.lake/build/lib/X.olean"; return 0; }

echo "== ci/lean_deps_preflight.sh =="

D=$(mktemp -d); scaffold "$D"
( cd "$D" && ./ci/lean_deps_preflight.sh >/dev/null 2>&1 ) \
  && bad "A missing manifest: PASSED (fail-open)" || ok "A missing manifest: rejected"
rm -rf "$D"

D=$(mktemp -d); scaffold "$D"; manifest "$D" mathlib plausible; pkg "$D" mathlib built
( cd "$D" && ./ci/lean_deps_preflight.sh >/dev/null 2>&1 ) \
  && bad "B absent package (plausible): PASSED (fail-open)" || ok "B absent package: rejected"
rm -rf "$D"

D=$(mktemp -d); scaffold "$D"; manifest "$D" mathlib; pkg "$D" mathlib
( cd "$D" && ./ci/lean_deps_preflight.sh >/dev/null 2>&1 ) \
  && bad "C unbuilt mathlib: PASSED (fail-open)" || ok "C unbuilt mathlib: rejected"
rm -rf "$D"

D=$(mktemp -d); scaffold "$D"; manifest "$D"; pkg "$D" mathlib built
( cd "$D" && ./ci/lean_deps_preflight.sh >/dev/null 2>&1 ) \
  && bad "D empty package list: PASSED VACUOUSLY" || ok "D empty package list: rejected"
rm -rf "$D"

D=$(mktemp -d); scaffold "$D"; manifest "$D" mathlib plausible aesop
pkg "$D" mathlib built; pkg "$D" plausible; pkg "$D" aesop
( cd "$D" && ./ci/lean_deps_preflight.sh >/dev/null 2>&1 ) \
  && ok "E complete built dep set: accepted (positive control)" \
  || bad "E complete built dep set: REJECTED — the script cannot pass anything"
rm -rf "$D"

echo "== ci/lean_fail_cause.sh =="

D=$(mktemp -d); scaffold "$D"
cat > "$D/log" <<'EOF'
info: specie-formal: no previous manifest, creating one from scratch
info: mathlib: cloning https://github.com/leanprover-community/mathlib4.git
info: plausible: cloning https://github.com/leanprover-community/plausible
error: external command 'git' exited with code 128
EOF
got=$( cd "$D" && ./ci/lean_fail_cause.sh log )
[ "$got" = NOT_RUN ] && ok "F attempt-4 dep-clone log => NOT_RUN" || bad "F attempt-4 log => $got (want NOT_RUN)"
rm -rf "$D"

D=$(mktemp -d); scaffold "$D"
mkdir -p "$D/formal/extracted"; echo pinned > "$D/formal/extracted/fingerprint.txt"
echo "theorem x : True := trivial" > "$D/formal/Specie/Gen/ExtractedConservation.lean"
( cd "$D" && git add -A && git commit -qm base )
cat > "$D/log" <<'EOF'
error: ././././Specie/Foo.lean:12:4: linarith failed to find a contradiction
EOF
got=$( cd "$D" && ./ci/lean_fail_cause.sh log )
[ "$got" = RED_MODEL_UNCHANGED ] && ok "G proof error, model unchanged => RED_MODEL_UNCHANGED" \
  || bad "G proof error, model unchanged => $got (want RED_MODEL_UNCHANGED)"

echo "moved" >> "$D/formal/extracted/fingerprint.txt"
got=$( cd "$D" && ./ci/lean_fail_cause.sh log )
[ "$got" = MODEL_CHANGED ] && ok "H same log, model moved => MODEL_CHANGED (reacts to the tree)" \
  || bad "H same log, model moved => $got (want MODEL_CHANGED)"

cat > "$D/log" <<'EOF'
info: plausible: cloning https://github.com/leanprover-community/plausible
error: external command 'git' exited with code 128
EOF
got=$( cd "$D" && ./ci/lean_fail_cause.sh log )
[ "$got" = NOT_RUN ] && ok "I dep failure + changed model => NOT_RUN (claims no model verdict)" \
  || bad "I dep failure + changed model => $got (want NOT_RUN)"
rm -rf "$D"

D=$(mktemp -d); scaffold "$D"
got=$( cd "$D" && ./ci/lean_fail_cause.sh /nonexistent-log-$$ )
[ "$got" = NOT_RUN ] && ok "J missing log => NOT_RUN" || bad "J missing log => $got (want NOT_RUN)"
rm -rf "$D"

D=$(mktemp -d); scaffold "$D"
( cd "$D" && git add -A && git commit -qm base )
cat > "$D/log" <<'EOF'
info: mathlib: cloning https://github.com/leanprover-community/mathlib4.git
info: mathlib: checking out revision '9837ca9d'
error: ././././Specie/Foo.lean:3:1: unknown identifier 'foo'
EOF
got=$( cd "$D" && ./ci/lean_fail_cause.sh log )
[ "$got" = RED_MODEL_UNCHANGED ] && ok "K successful clone + proof error => RED_MODEL_UNCHANGED" \
  || bad "K successful clone + proof error => $got (want RED_MODEL_UNCHANGED)"
rm -rf "$D"

echo ""
if [ $fails -eq 0 ]; then
  echo "  ok       Lean diagnostics: every control behaves (fail-closed where it must, positive control passes)"
  exit 0
fi
echo "  !! $fails control(s) FAILED — the diagnostics are not trustworthy"
exit 1
