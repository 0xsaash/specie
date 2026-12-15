#!/usr/bin/env bash
# Mutation controls for the bridge-state Lean harness (BridgeKat).
#
# usage: formal/kat/mutate_bridge.sh [remote-checkout-dir]   (default: SPECIE_REMOTE_CHECKOUT)
#
# Edits the bridge model, its evaluator, or the production registry leaf hash, and checks that the
# mutation is caught by the intended mechanism: the Lean proofs (evaluator and model must agree
# operand for operand) or the exported vectors (model against production). A control caught by the
# other mechanism fails. The mutated files are restored, hash-verified and rebuilt on exit.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
REMOTE_HOST="${SPECIE_REMOTE_HOST:?set SPECIE_REMOTE_HOST to the Lean SSH host}"
CLONE="${1:-${SPECIE_REMOTE_CHECKOUT:?set SPECIE_REMOTE_CHECKOUT to the Lean checkout}}"
SSHSOCK="/tmp/bmux-$$"
SSHOPT=(-o ControlMaster=auto -o "ControlPath=$SSHSOCK" -o ControlPersist=120
        -o ConnectTimeout=30 -o ServerAliveInterval=30 -o ServerAliveCountMax=6)
ssh() { command ssh "${SSHOPT[@]}" "$@"; }
drop_master() { command ssh "${SSHOPT[@]}" -O exit "$REMOTE_HOST" >/dev/null 2>&1 || true; rm -f "$SSHSOCK"; }
trap drop_master EXIT

BK="/tmp/bridge-mut-$$"
LOCAL_TARGETS=(formal/Specie/Machines/BridgeModel.lean formal/kat/BridgeEval.lean prover/validity/src/registry_w24.rs)
REMOTE_TARGETS=(formal/Specie/Machines/BridgeModel.lean)
rc=0
BUILD_LOG="/tmp/bridge-mut-$$-build.log"

regen() { ( cd "$HERE" && python3 gen_bridgekat.py >/dev/null ) && rsync -a "$HERE/BridgeKat.lean" "${REMOTE_HOST}:$CLONE/formal/kat/"; }

build_status() {
  local out st
  set +e
  out="$(ssh "$REMOTE_HOST" "export PATH=\$HOME/.elan/bin:\$PATH; cd $CLONE/formal && lake build Specie.Machines.BridgeModel Specie.Machines.Merkle Specie.Machines.Poseidon2Spec Specie.Machines.FieldCollision 2>&1")"
  st=$?
  set -e
  printf '%s\n' "$out" > "$BUILD_LOG"
  if [ "$st" -eq 255 ]; then return 2; fi
  if [ "$st" -eq 0 ]; then grep -q "Build completed successfully" "$BUILD_LOG" || return 2; return 0; fi
  grep -qE '^error: .*\.lean:[0-9]+:[0-9]+: ' "$BUILD_LOG" || return 2
  return 1
}

run_harness() {
  ssh "$REMOTE_HOST" "export PATH=\$HOME/.elan/bin:\$PATH; cd $CLONE/formal && timeout 3600 lake env lean --tstack=1048576 --run kat/BridgeKat.lean 2>&1"
}

clean_tree() {
  local t
  for t in "${LOCAL_TARGETS[@]}"; do cp "$BK/local-$(basename "$t")" "$ROOT/$t"; done
  for t in "${REMOTE_TARGETS[@]}"; do
    ssh "$REMOTE_HOST" "cp $BK/$(basename "$t") $CLONE/$t" || { echo "FATAL: could not restore $(basename "$t")"; exit 1; }
  done
  regen
  if ! build_status; then echo "FATAL: the clone does not rebuild from the restored sources"; exit 1; fi
}

restore() {
  local st=$? t want got orig failed=0
  echo "-- restoring and verifying against the repository"
  for t in "${LOCAL_TARGETS[@]}"; do
    cp "$BK/local-$(basename "$t")" "$ROOT/$t" || failed=1
    want="$(shasum -a 256 "$ROOT/$t" | cut -d' ' -f1)"
    orig="$(shasum -a 256 "$BK/local-$(basename "$t")" | cut -d' ' -f1)"
    [ "$want" = "$orig" ] || { echo "   FATAL: local $t differs after restore"; failed=1; }
  done
  for t in "${REMOTE_TARGETS[@]}"; do
    ssh "$REMOTE_HOST" "cp $BK/$(basename "$t") $CLONE/$t" || failed=1
    want="$(shasum -a 256 "$ROOT/$t" | cut -d' ' -f1)"
    got="$(ssh "$REMOTE_HOST" "sha256sum $CLONE/$t" | cut -d' ' -f1)" || got="<unreadable>"
    [ "$want" = "$got" ] || { echo "   FATAL: $t differs after restore ($want vs $got)"; failed=1; }
  done
  regen || failed=1
  if ! build_status; then echo "   FATAL: the clone does not rebuild after restore"; failed=1; fi
  if [ "$failed" -ne 0 ]; then
    echo "==== RESTORATION FAILED — repair $CLONE and $ROOT before reuse (backups in $BK) ===="
    drop_master; exit 1
  fi
  echo "   restored and verified; the clone rebuilds"
  drop_master
  [ "$st" -eq 0 ] || exit "$st"
}

mkdir -p "$BK"
ssh "$REMOTE_HOST" "mkdir -p $BK"
for t in "${LOCAL_TARGETS[@]}"; do cp "$ROOT/$t" "$BK/local-$(basename "$t")"; done
for t in "${REMOTE_TARGETS[@]}"; do
  want="$(shasum -a 256 "$ROOT/$t" | cut -d' ' -f1)"
  got="$(ssh "$REMOTE_HOST" "sha256sum $CLONE/$t" | cut -d' ' -f1)"
  if [ "$want" != "$got" ]; then
    echo "FATAL: $CLONE/$t differs from the repository before any mutation — sync first"; exit 1
  fi
  ssh "$REMOTE_HOST" "cp $CLONE/$t $BK/$(basename "$t")"
done
trap restore EXIT

proof_control() {
  local name="$1" sed_bm="$2" sed_be="$3" out
  echo "-- control (the PROOFS must refuse it): $name"
  clean_tree
  [ -n "$sed_bm" ] && sed -i '' "$sed_bm" "$ROOT/formal/Specie/Machines/BridgeModel.lean"
  [ -n "$sed_be" ] && sed -i '' "$sed_be" "$ROOT/formal/kat/BridgeEval.lean"
  rsync -a "$ROOT/formal/Specie/Machines/BridgeModel.lean" "${REMOTE_HOST}:$CLONE/formal/Specie/"
  regen
  out="$(run_harness)" || true
  if echo "$out" | grep -qE "BridgeKat\.lean:[0-9]+:[0-9]+: error:"; then
    echo "   refused during elaboration"
    echo "$out" | grep -E "BridgeKat\.lean:[0-9]+:[0-9]+: error:" | head -1 | sed 's/^/     /'
    echo "$out" | grep -qE "timeout at .whnf" && echo "     (by heartbeat exhaustion on an unsatisfiable unification, not a clean type error)"
  elif echo "$out" | grep -q "VALUES AGREE"; then
    echo "   FAIL: it elaborated AND agreed — the proofs do not pin the evaluator to the model here"; rc=1
  elif echo "$out" | grep -q "MISMATCH"; then
    echo "   FAIL: it elaborated and only the VECTORS caught it — declare this one a vector control"; rc=1
  else
    echo "   FAIL: neither a diagnostic nor a harness verdict — inconclusive"
    echo "$out" | tail -6 | sed 's/^/     /'; rc=1
  fi
  return 0
}

control() {
  local name="$1" sed_bm="$2" sed_be="$3" want="$4" out st=0
  echo "-- control: $name"
  clean_tree
  [ -n "$sed_bm" ] && sed -i '' "$sed_bm" "$ROOT/formal/Specie/Machines/BridgeModel.lean"
  [ -n "$sed_be" ] && sed -i '' "$sed_be" "$ROOT/formal/kat/BridgeEval.lean"
  rsync -a "$ROOT/formal/Specie/Machines/BridgeModel.lean" "${REMOTE_HOST}:$CLONE/formal/Specie/"
  regen
  build_status || st=$?
  if [ "$st" -eq 2 ]; then echo "   FAIL: transport/tooling failure, not evidence"; tail -6 "$BUILD_LOG" | sed 's/^/     /'; rc=1; return 0; fi
  if [ "$st" -eq 1 ]; then
    echo "   FAIL: the coherent mutation did not COMPILE — this control is meant to reach the vectors"
    grep -E '^error: ' "$BUILD_LOG" | head -3 | sed 's/^/     /'; rc=1; return 0
  fi
  out="$(run_harness)" || true
  if echo "$out" | grep -q "VALUES AGREE"; then
    echo "   FAIL: the harness still agrees under this mutation"; rc=1; return 0
  fi
  if ! echo "$out" | grep -q "MISMATCH"; then
    echo "   FAIL: no mismatch marker — the run did not complete"; echo "$out" | tail -6 | sed 's/^/     /'; rc=1; return 0
  fi
  echo "$out" | grep '^  FAIL' | head -4 | sed 's/^/     /'
  if echo "$out" | grep '^  FAIL' | grep -q "$want"; then
    echo "   red, including '$want'"
  else
    echo "   FAIL: expected '$want' among the red checks"; rc=1
  fi
  return 0
}

proof_control "the registry leaf's successor pair exchanged, on both sides" \
  's|(H.P e.nextValue (limb0 e.nextIndex))|(H.P (limb0 e.nextIndex) e.nextValue)|' \
  's|(pzA (toA12 e.nextValue) (limb0A e.nextIndex))|(pzA (limb0A e.nextIndex) (toA12 e.nextValue))|'

proof_control "registryRoot and nullifierRoot exchanged in bridgeStateRoot, on both sides" \
  's|H.P (H.P (registryRootM Q H b.reg) (nullifierRootM H b.null)) (limb0 Q.DOM_BRIDGE_ROOT)|H.P (H.P (nullifierRootM H b.null) (registryRootM Q H b.reg)) (limb0 Q.DOM_BRIDGE_ROOT)|' \
  's|def bridgeStateRootA (Q : Params) (rr nr : Array K) : Array K := pzA (pzA rr nr) (limb0A Q.DOM_BRIDGE_ROOT)|def bridgeStateRootA (Q : Params) (rr nr : Array K) : Array K := pzA (pzA nr rr) (limb0A Q.DOM_BRIDGE_ROOT)|'

control "the nullifier key loses its chain separation, on both sides" \
  's|def nfKey (Q : Params) (H : Prim) (chainId nf : Word) : Word := H.P chainId (H.P nf (limb0 Q.DOM_NULLIFIER))|def nfKey (Q : Params) (H : Prim) (chainId nf : Word) : Word := H.P nf (H.P nf (limb0 Q.DOM_NULLIFIER))|' \
  's|  pzA (toA12 chainId) (pzA (toA12 nf) (limb0A Q.DOM_NULLIFIER))|  pzA (toA12 nf) (pzA (toA12 nf) (limb0A Q.DOM_NULLIFIER))|' \
  "nf_key"

proof_control "the evaluator changed WITHOUT the model" \
  '' \
  's|  pzA (toA12 chainId) (pzA (toA12 nf) (limb0A Q.DOM_NULLIFIER))|  pzA (toA12 nf) (pzA (toA12 nf) (limb0A Q.DOM_NULLIFIER))|'

echo "-- control (the VECTORS must catch it): production registry_w24::leaf_hash exchanges its two halves"
clean_tree
PSRC="$ROOT/prover/validity/src/registry_w24.rs"
PBK="$BK/local-registry_w24.rs"
cp "$PSRC" "$PBK"
sed -i '' 's|hash_two_n12(c, \&vslot, \&ptr)|hash_two_n12(c, \&ptr, \&vslot)|' "$PSRC"
if ! grep -q 'hash_two_n12(c, &ptr, &vslot)' "$PSRC"; then
  echo "   FAIL: the production mutation did not apply — the leaf_hash call was reworded"; rc=1
  cp "$PBK" "$PSRC"
else
  eout="$( cd "$ROOT/prover/validity" && cargo test --release --test lean_bridge_export 2>&1 | tail -3 )"
  cp "$PBK" "$PSRC"
  pback="$(shasum -a 256 "$PSRC" | cut -d' ' -f1)"
  porig="$(shasum -a 256 "$PBK" | cut -d' ' -f1)"
  [ "$pback" = "$porig" ] || { echo "   FATAL: registry_w24.rs not restored"; drop_master; exit 1; }
  if ! echo "$eout" | grep -q "1 passed"; then
    echo "   FAIL: the mutated export did not run"; echo "$eout" | sed 's/^/     /'; rc=1
  else
    regen
    out="$(run_harness)" || true
    if echo "$out" | grep -q "VALUES AGREE"; then
      echo "   FAIL: the harness AGREED with a mutated production leaf_hash — the vectors are not comparing it"; rc=1
    elif echo "$out" | grep -q "MISMATCH"; then
      echo "$out" | grep '^  FAIL' | head -3 | sed 's/^/     /'
      if echo "$out" | grep '^  FAIL' | grep -q "registry leaf"; then
        echo "   red on the registry leaf, as the vectors must be"
      else
        echo "   FAIL: red, but not on a registry leaf check"; rc=1
      fi
    else
      echo "   FAIL: neither agreement nor a mismatch marker"; echo "$out" | tail -6 | sed 's/^/     /'; rc=1
    fi
  fi
fi
( cd "$ROOT/prover/validity" && cargo test --release --test lean_bridge_export >/dev/null 2>&1 ) || {
  echo "   FATAL: could not regenerate the export from the restored source"; drop_master; exit 1; }
regen

echo
if [ "$rc" -eq 0 ]; then
  echo "==== BRIDGE MUTATION CONTROLS: 2 CAUGHT BY THE VECTORS, 3 REFUSED BY THE PROOFS ===="
else
  echo "==== BRIDGE MUTATION CONTROLS: FAILED ===="
fi
exit $rc
