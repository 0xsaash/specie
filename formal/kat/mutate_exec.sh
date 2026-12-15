#!/usr/bin/env bash
# Mutation controls for the execution-root Lean harness (ExecKat).
#
# usage: formal/kat/mutate_exec.sh [remote-checkout-dir]   (default: SPECIE_REMOTE_CHECKOUT)
#
# Shows which mechanism rejects which mutation. Changing the evaluator without the model is a type
# error, because the proofs pin evaluator to model. A coherent change to both still compiles and only
# the production vectors can catch it. The mutated files are restored, hash-verified and rebuilt on
# exit.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
REMOTE_HOST="${SPECIE_REMOTE_HOST:?set SPECIE_REMOTE_HOST to the Lean SSH host}"
CLONE="${1:-${SPECIE_REMOTE_CHECKOUT:?set SPECIE_REMOTE_CHECKOUT to the Lean checkout}}"
SSHSOCK="/tmp/emux-$$"
SSHOPT=(-o ControlMaster=auto -o "ControlPath=$SSHSOCK" -o ControlPersist=120)
ssh() { command ssh "${SSHOPT[@]}" "$@"; }
drop_master() { command ssh "${SSHOPT[@]}" -O exit "$REMOTE_HOST" >/dev/null 2>&1 || true; rm -f "$SSHSOCK"; }
trap drop_master EXIT

BK="/tmp/exec-mut-$$"
LOCAL_TARGETS=(formal/Specie/Protocol/ValidBlock.lean formal/kat/ExecEval.lean)
REMOTE_TARGETS=(formal/Specie/Protocol/ValidBlock.lean)
rc=0
BUILD_LOG="/tmp/exec-mut-$$-build.log"

regen() { ( cd "$HERE" && python3 gen_execkat.py >/dev/null ) && rsync -a "$HERE/ExecKat.lean" "${REMOTE_HOST}:$CLONE/formal/kat/"; }

build_status() {
  local out st
  set +e
  out="$(ssh "$REMOTE_HOST" "export PATH=\$HOME/.elan/bin:\$PATH; cd $CLONE/formal && lake build Specie.Protocol.ValidBlock Specie.Machines.Poseidon2Spec Specie.Machines.FieldCollision 2>&1")"
  st=$?
  set -e
  printf '%s\n' "$out" > "$BUILD_LOG"
  if [ "$st" -eq 255 ]; then return 2; fi
  if [ "$st" -eq 0 ]; then grep -q "Build completed successfully" "$BUILD_LOG" || return 2; return 0; fi
  grep -qE '^error: .*\.lean:[0-9]+:[0-9]+: ' "$BUILD_LOG" || return 2
  return 1
}

run_harness() {
  ssh "$REMOTE_HOST" "export PATH=\$HOME/.elan/bin:\$PATH; cd $CLONE/formal && timeout 2400 lake env lean --run kat/ExecKat.lean 2>&1"
}

clean_tree() {
  local t
  for t in "${LOCAL_TARGETS[@]}"; do cp "$BK/local-$(basename "$t")" "$ROOT/$t"; done
  for t in "${REMOTE_TARGETS[@]}"; do
    ssh "$REMOTE_HOST" "cp $BK/$(basename "$t") $CLONE/$t" || { echo "FATAL: could not restore $(basename "$t")"; exit 1; }
  done
  regen
  if ! build_status; then
    echo "FATAL: the clone does not rebuild from the restored sources"; exit 1
  fi
}

restore() {
  local st=$? t want got failed=0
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
  if ! build_status; then
    echo "   FATAL: the clone does not rebuild after restore"; failed=1
  fi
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

control() {
  local name="$1" sed_vb="$2" sed_ee="$3" want="$4" out st=0
  echo "-- control: $name"
  clean_tree
  [ -n "$sed_vb" ] && sed -i '' "$sed_vb" "$ROOT/formal/Specie/Protocol/ValidBlock.lean"
  [ -n "$sed_ee" ] && sed -i '' "$sed_ee" "$ROOT/formal/kat/ExecEval.lean"
  rsync -a "$ROOT/formal/Specie/Protocol/ValidBlock.lean" "${REMOTE_HOST}:$CLONE/formal/Specie/"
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
    echo "   FAIL: no mismatch marker — the run did not complete"; echo "$out" | tail -5 | sed 's/^/     /'; rc=1; return 0
  fi
  echo "$out" | grep '^  FAIL' | head -4 | sed 's/^/     /'
  if echo "$out" | grep '^  FAIL' | grep -q "$want"; then
    echo "   red, including '$want'"
  else
    echo "   FAIL: expected '$want' among the red checks"; rc=1
  fi
  return 0
}

control "slot limbs exchanged, coherently in model + evaluator" \
  's|if i = 2 then (slot % 65536 : Nat) else if i = 3 then (slot / 65536 : Nat)|if i = 2 then (slot / 65536 : Nat) else if i = 3 then (slot % 65536 : Nat)|' \
  's|else if i = 2 then ((slot % 65536 : Nat) : Int)|else if i = 2 then ((slot / 65536 : Nat) : Int)|; s|else if i = 3 then ((slot / 65536 : Nat) : Int)|else if i = 3 then ((slot % 65536 : Nat) : Int)|' \
  "both slot limbs non-zero"

control "tx index dropped from the A word, coherently" \
  's|else if i = 1 then txIdx|else if i = 1 then 0|' \
  's|else if i = 1 then (txIdx : Int)|else if i = 1 then 0|' \
  "tx_index"

control "the transaction order reversed, coherently in model + evaluator" \
  's|(List.range b.txs.length).flatMap|(List.range b.txs.length).reverse.flatMap|' \
  's|(List.range b.txs.length).flatMap|(List.range b.txs.length).reverse.flatMap|g' \
  "\[PROD\] op 1"

echo "-- control (the proof must reject it): evaluator changed WITHOUT the model"
clean_tree
sed -i '' 's|else if i = 1 then (txIdx : Int)|else if i = 1 then 0|' "$ROOT/formal/kat/ExecEval.lean"
regen
out3="$(run_harness)" || true
if echo "$out3" | grep -qE "ExecKat\.lean:[0-9]+:[0-9]+: error:"; then
  echo "   rejected during elaboration, as opLeaf_eq requires"
  echo "$out3" | grep -E "ExecKat\.lean:[0-9]+:[0-9]+: error:" | head -1 | sed 's/^/     /'
  echo "$out3" | grep -A 4 "error: type mismatch" | tail -3 | sed 's/^/     /'
elif echo "$out3" | grep -q "VALUES AGREE"; then
  echo "   FAIL: it elaborated AND agreed — opLeaf_eq does not pin the evaluator to the model"; rc=1
elif echo "$out3" | grep -q "MISMATCH"; then
  echo "   FAIL: it elaborated and only the VECTORS caught it — this control is meant to be a PROOF failure"; rc=1
else
  echo "   FAIL: neither an elaboration error nor a harness verdict — inconclusive"
  echo "$out3" | tail -6 | sed 's/^/     /'; rc=1
fi

echo
if [ "$rc" -eq 0 ]; then
  echo "==== EXEC MUTATION CONTROLS: 3 CAUGHT BY THE VECTORS, 1 REJECTED BY THE PROOF ===="
else
  echo "==== EXEC MUTATION CONTROLS: FAILED ===="
fi
exit $rc
