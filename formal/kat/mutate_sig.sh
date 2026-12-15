#!/usr/bin/env bash
# Mutation controls for the wire-signature Lean harness (SigKat).
#
# usage: formal/kat/mutate_sig.sh [remote-checkout-dir]   (default: SPECIE_REMOTE_CHECKOUT)
#
# Each control declares which of three mechanisms must reject it: the corpus proofs (a changed model
# definition), the exported vectors (a changed constant no proof pins), or the harness proofs (a
# changed evaluator alone). The script asserts that mechanism. Mutated files are restored,
# hash-verified and rebuilt on exit.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
REMOTE_HOST="${SPECIE_REMOTE_HOST:?set SPECIE_REMOTE_HOST to the Lean SSH host}"
CLONE="${1:-${SPECIE_REMOTE_CHECKOUT:?set SPECIE_REMOTE_CHECKOUT to the Lean checkout}}"
SSHSOCK="/tmp/smux-$$"
SSHOPT=(-o ControlMaster=auto -o "ControlPath=$SSHSOCK" -o ControlPersist=120)
ssh() { command ssh "${SSHOPT[@]}" "$@"; }
drop_master() { command ssh "${SSHOPT[@]}" -O exit "$REMOTE_HOST" >/dev/null 2>&1 || true; rm -f "$SSHSOCK"; }
trap drop_master EXIT

BK="/tmp/sig-mut-$$"
LOCAL_TARGETS=(formal/Specie/Machines/WotsChainEndpoint.lean formal/Specie/Machines/DigitExtraction.lean
               formal/Specie/Machines/AuthPathFold.lean formal/Specie/Machines/WotsPermLiftRaw.lean formal/kat/SigEval.lean)
REMOTE_TARGETS=(formal/Specie/Machines/WotsChainEndpoint.lean formal/Specie/Machines/DigitExtraction.lean
                formal/Specie/Machines/AuthPathFold.lean formal/Specie/Machines/WotsPermLiftRaw.lean)
rc=0
BUILD_LOG="/tmp/sig-mut-$$-build.log"

regen() { ( cd "$HERE" && python3 gen_sigkat.py >/dev/null ) && rsync -a "$HERE/SigKat.lean" "${REMOTE_HOST}:$CLONE/formal/kat/"; }

build_status() {
  local out st
  set +e
  out="$(ssh "$REMOTE_HOST" "export PATH=\$HOME/.elan/bin:\$PATH; cd $CLONE/formal && lake build Specie.Protocol.SigVerifyInst Specie.Block.NativeBlock Specie.Machines.ExpandLiftRaw Specie.Machines.AuthPathFold Specie.Machines.MsgConnection Specie.Machines.DigitExtraction Specie.Machines.Poseidon2Spec Specie.Machines.FieldCollision 2>&1")"
  st=$?
  set -e
  printf '%s\n' "$out" > "$BUILD_LOG"
  if [ "$st" -eq 255 ]; then return 2; fi
  if [ "$st" -eq 0 ]; then grep -q "Build completed successfully" "$BUILD_LOG" || return 2; return 0; fi
  grep -qE '^error: .*\.lean:[0-9]+:[0-9]+: ' "$BUILD_LOG" || return 2
  return 1
}

run_harness() {
  ssh "$REMOTE_HOST" "export PATH=\$HOME/.elan/bin:\$PATH; cd $CLONE/formal && timeout 3600 lake env lean --run kat/SigKat.lean 2>&1"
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
  local name="$1" mfile="$2" sed_m="$3" sed_ee="$4" mech="$5" want="$6" out st=0
  echo "-- control: $name   [expect: $mech]"
  clean_tree
  sed -i '' "$sed_m" "$ROOT/formal/Specie/$mfile"
  [ -n "$sed_ee" ] && sed -i '' "$sed_ee" "$ROOT/formal/kat/SigEval.lean"
  rsync -a "$ROOT/formal/Specie/$mfile" "${REMOTE_HOST}:$CLONE/formal/Specie/"
  regen
  build_status || st=$?
  if [ "$st" -eq 2 ]; then
    echo "   FAIL: transport/tooling failure, not evidence"; tail -6 "$BUILD_LOG" | sed 's/^/     /'; rc=1; return 0
  fi
  if [ "$mech" = "corpus" ]; then
    if [ "$st" -eq 0 ]; then
      echo "   FAIL: the corpus still COMPILES — its proofs do not pin this definition after all"; rc=1; return 0
    fi
    if ! grep -qE "^error: .*$mfile:[0-9]+:[0-9]+: " "$BUILD_LOG"; then
      echo "   FAIL: the build failed, but not in $mfile — so this is not the rejection claimed"
      grep -E '^error: ' "$BUILD_LOG" | head -3 | sed 's/^/     /'; rc=1; return 0
    fi
    echo "   rejected by the corpus's OWN proofs, which derive this definition from the AIR's gates:"
    grep -E "^error: .*$mfile:[0-9]+:[0-9]+: " "$BUILD_LOG" | head -2 | sed 's/^/     /'
    return 0
  fi
  if [ "$st" -ne 0 ]; then
    echo "   FAIL: it did not COMPILE — this control is meant to reach the vectors"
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
    echo "   red, including '$want' — only agreement with production could notice this"
  else
    echo "   FAIL: expected '$want' among the red checks"; rc=1
  fi
  return 0
}

control "chain steps exchanged at d = 1, coherently in model + evaluator" \
  Machines/WotsChainEndpoint.lean \
  's|else if d = 1 then P (P x (tw 1)) (tw 2)|else if d = 1 then P (P x (tw 2)) (tw 1)|' \
  's|else if d = 1 then pzA (pzA x (tw 1)) (tw 2)|else if d = 1 then pzA (pzA x (tw 2)) (tw 1)|' \
  corpus "Machines/WotsChainEndpoint.lean"

control "the checksum constant 384 -> 383, coherently in model + evaluator" \
  Machines/DigitExtraction.lean \
  's|def csOf (words : List Int) : Int := 384 - msgSum (msgDigitOf words) 128|def csOf (words : List Int) : Int := 383 - msgSum (msgDigitOf words) 128|' \
  's|def csOfA (m : List Int) : Int := 384 - (List.range 128).foldl|def csOfA (m : List Int) : Int := 383 - (List.range 128).foldl|' \
  corpus "Machines/DigitExtraction.lean"

control "the tree fold's left rail selector complemented, coherently in model + evaluator" \
  Machines/AuthPathFold.lean \
  's|Specie.Machines.StateRail.orderL (bits k)|Specie.Machines.StateRail.orderL (1 - bits k)|' \
  's|(ordLA b n sib)|(ordLA (1 - b) n sib)|' \
  corpus "Machines/AuthPathFold.lean"

control "the DOM_PK domain tag incremented (no proof pins its VALUE)" \
  Machines/WotsPermLiftRaw.lean \
  's|def DOM_PK : Int := 1464815691|def DOM_PK : Int := 1464815692|' \
  '' \
  vectors "the WOTS leaf"

echo "-- control: evaluator changed WITHOUT the model   [expect: the harness proofs]"
clean_tree
sed -i '' 's|else if d = 2 then pzA x (tw 2)|else if d = 2 then pzA x (tw 1)|' "$ROOT/formal/kat/SigEval.lean"
regen
out4="$(run_harness)" || true
if echo "$out4" | grep -qE "SigKat\.lean:[0-9]+:[0-9]+: error:"; then
  echo "   rejected during elaboration, as chainFromA_holds requires"
  echo "$out4" | grep -E "SigKat\.lean:[0-9]+:[0-9]+: error:" | head -1 | sed 's/^/     /'
elif echo "$out4" | grep -q "VALUES AGREE"; then
  echo "   FAIL: it elaborated AND agreed — chainFromA_holds does not pin the evaluator to the model"; rc=1
elif echo "$out4" | grep -q "MISMATCH"; then
  echo "   FAIL: it elaborated and only the VECTORS caught it — this control is meant to be a PROOF failure"; rc=1
else
  echo "   FAIL: neither an elaboration error nor a harness verdict — inconclusive"
  echo "$out4" | tail -6 | sed 's/^/     /'; rc=1
fi

echo
if [ "$rc" -eq 0 ]; then
  echo "==== SIGNATURE MUTATION CONTROLS: 3 REJECTED BY THE CORPUS'S PROOFS, 1 CAUGHT BY THE"
  echo "     VECTORS, 1 REJECTED BY THE HARNESS'S PROOFS ===="
else
  echo "==== SIGNATURE MUTATION CONTROLS: FAILED ===="
fi
exit $rc
