#!/usr/bin/env bash
# Mutation controls for the payload-supplier Lean harness (formal/kat/PayloadKat.lean).
#
# usage: formal/kat/mutate_payload.sh [remote-checkout-dir] [name-filter]
#        (default: SPECIE_REMOTE_CHECKOUT; all controls)
#
# Each control breaks one thing in the Lean suppliers and requires the harness to fail on exactly a
# named set of checks. `control` mutations must compile and turn those checks red;
# `control_build_fails` mutations must be rejected by a named proof. A filtered run says so in its
# summary. Mutated files are restored, hash-verified and rebuilt on exit; run verify_clone.sh after
# a killed run.
set -euo pipefail

SSHSOCK="/tmp/pmux-$$"
SSHOPT=(-o ControlMaster=auto -o "ControlPath=$SSHSOCK" -o ControlPersist=120)
ssh() { command ssh "${SSHOPT[@]}" "$@"; }
drop_master() { command ssh "${SSHOPT[@]}" -O exit "$REMOTE_HOST" >/dev/null 2>&1 || true; rm -f "$SSHSOCK"; }
trap drop_master EXIT

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
REMOTE_HOST="${SPECIE_REMOTE_HOST:?set SPECIE_REMOTE_HOST to the Lean SSH host}"
CLONE="${1:-${SPECIE_REMOTE_CHECKOUT:?set SPECIE_REMOTE_CHECKOUT to the Lean checkout}}"
ONLY="${2:-}"
n_ran=0; n_skipped=0
BK="/tmp/payload-mut-$$-$(date +%s)"

TARGETS=(formal/Specie/Block/CV2PayloadEnc.lean formal/Specie/Block/CV2PayloadInst.lean)
rc=0

remote_of() { echo "$CLONE/$1"; }

BUILD_LOG="/tmp/payload-mut-$$-build.log"

build_status() {
  local out st
  set +e
  out="$(ssh "$REMOTE_HOST" "export PATH=\$HOME/.elan/bin:\$PATH; cd $CLONE/formal && lake build Specie.Block.CV2PayloadInst 2>&1")"
  st=$?
  set -e
  printf '%s\n' "$out" > "$BUILD_LOG"
  if [ "$st" -eq 255 ]; then return 2; fi
  if [ "$st" -eq 0 ]; then
    grep -q "Build completed successfully" "$BUILD_LOG" || return 2
    return 0
  fi
  grep -qE '^error: .*\.lean:[0-9]+:[0-9]+: ' "$BUILD_LOG" || return 2
  return 1
}

build() { build_status; }

run() {
  local st=0
  build_status || st=$?
  if [ "$st" -ne 0 ]; then echo "__BUILD_FAILED__ status=$st"; return 0; fi
  ssh "$REMOTE_HOST" "export PATH=\$HOME/.elan/bin:\$PATH; cd $CLONE/formal && \
           timeout 1800 lake env lean --run kat/PayloadKat.lean 2>&1"
}

clean_tree() {
  local t
  for t in "${TARGETS[@]}"; do
    ssh "$REMOTE_HOST" "cp $BK/$(basename "$t") $(remote_of "$t")" \
      || { echo "FATAL: could not restore $(basename "$t") from the backup"; exit 1; }
  done
}

restore() {
  local st=$? t want got failed=0
  echo "-- restoring the mutated modules and verifying against the repository"
  for t in "${TARGETS[@]}"; do
    if ! ssh "$REMOTE_HOST" "cp $BK/$(basename "$t") $(remote_of "$t")"; then
      echo "   FATAL: cp failed for $(basename "$t")"; failed=1; continue
    fi
    want="$(shasum -a 256 "$ROOT/$t" | cut -d' ' -f1)"
    got="$(ssh "$REMOTE_HOST" "sha256sum $(remote_of "$t")" | cut -d' ' -f1)" || got="<unreadable>"
    if [ "$want" != "$got" ]; then
      echo "   FATAL: $(basename "$t") does NOT match the repository after restore"
      echo "          repo $want"
      echo "          clone $got"
      failed=1
    fi
  done
  if ! build; then
    echo "   FATAL: the clone does not rebuild after restore — it is left in a broken state"; failed=1
  fi
  if [ "$failed" -ne 0 ]; then
    echo "==== RESTORATION FAILED — $CLONE must be repaired before it is used again (backups in $BK) ===="
    exit 1
  fi
  echo "   restored and verified; the clone rebuilds"
  drop_master
  [ "$st" -eq 0 ] || exit "$st"
}

ssh "$REMOTE_HOST" "mkdir -p $BK" || { echo "FATAL: could not create the backup directory $BK"; exit 1; }
for t in "${TARGETS[@]}"; do
  want="$(shasum -a 256 "$ROOT/$t" | cut -d' ' -f1)"
  got="$(ssh "$REMOTE_HOST" "sha256sum $(remote_of "$t")" | cut -d' ' -f1)"
  if [ "$want" != "$got" ]; then
    echo "FATAL: $CLONE/$t differs from the repository before any mutation."
    echo "       repo $want"
    echo "       clone $got"
    echo "       Sync the clone first — backing up a stale file would restore the wrong content."
    exit 1
  fi
  ssh "$REMOTE_HOST" "cp $(remote_of "$t") $BK/$(basename "$t")" \
    || { echo "FATAL: could not back up $t"; exit 1; }
done
trap restore EXIT

control() {
  local tgt="$1" name="$2" expr="$3" expected="$4" out reds n_red n_exp pat hits
  if [ -n "$ONLY" ] && [[ "$name" != *"$ONLY"* ]]; then n_skipped=$((n_skipped+1)); return 0; fi
  n_ran=$((n_ran+1))
  echo "-- control: $name"
  clean_tree
  ssh "$REMOTE_HOST" "sed -i '$expr' $(remote_of "$tgt")" || { echo "   FAIL: sed failed"; rc=1; return 0; }
  if ssh "$REMOTE_HOST" "diff -q $BK/$(basename "$tgt") $(remote_of "$tgt") >/dev/null 2>&1"; then
    echo "   FAIL: the mutation changed nothing (the sed did not match)"; rc=1; return 0
  fi
  out="$(run)" || true
  if echo "$out" | grep -q "__BUILD_FAILED__"; then
    echo "   FAIL: the mutated module does not compile, so this control proves nothing"; rc=1; return 0
  fi
  if echo "$out" | grep -q "AGREE ===="; then
    echo "   FAIL: the harness still reports agreement under this mutation"; rc=1; return 0
  fi
  if ! echo "$out" | grep -q "MISMATCH"; then
    echo "   FAIL: no mismatch marker — the run did not complete"; echo "$out" | tail -5 | sed 's/^/     /'
    rc=1; return 0
  fi
  reds="$(echo "$out" | grep '^  FAIL' || true)"
  n_red="$(echo "$reds" | grep -c . || true)"
  n_exp="$(echo "$expected" | grep -c . || true)"
  local ok=1
  while IFS= read -r pat; do
    [ -n "$pat" ] || continue
    hits="$(echo "$reds" | grep -cF -- "$pat" || true)"
    if [ "$hits" -ne 1 ]; then
      echo "   FAIL: expected exactly one red check matching '$pat', found $hits"; ok=0
    fi
  done <<< "$expected"
  if [ "$n_red" -ne "$n_exp" ]; then
    echo "   FAIL: $n_red checks went red, $n_exp were predicted — the scope is not what was claimed"
    echo "$reds" | sed 's/^/     /'
    ok=0
  fi
  if [ "$ok" -eq 1 ]; then
    echo "   red on exactly the $n_exp predicted check(s)"
  else
    rc=1
    echo "$reds" | sed 's/^/     observed: /'
  fi
  return 0
}

control_build_fails() {
  local tgt="$1" name="$2" expr="$3" expected="$4" proof_file="${5:-$1}" errs lineno decl msg ok=1 st=0
  if [ -n "$ONLY" ] && [[ "$name" != *"$ONLY"* ]]; then n_skipped=$((n_skipped+1)); return 0; fi
  n_ran=$((n_ran+1))
  echo "-- control (the proof must reject it): $name"
  clean_tree
  build_status || st=$?
  if [ "$st" -ne 0 ]; then
    echo "   FAIL: the BASELINE build of the clean tree did not succeed (status $st) — this control cannot"
    echo "         distinguish a rejected mutation from a broken environment. Diagnostics:"
    tail -8 "$BUILD_LOG" | sed 's/^/     /'
    rc=1; return 0
  fi
  ssh "$REMOTE_HOST" "sed -i '$expr' $(remote_of "$tgt")" || { echo "   FAIL: sed failed"; rc=1; return 0; }
  if ssh "$REMOTE_HOST" "diff -q $BK/$(basename "$tgt") $(remote_of "$tgt") >/dev/null 2>&1"; then
    echo "   FAIL: the mutation changed nothing (the sed did not match)"; rc=1; return 0
  fi
  st=0; build_status || st=$?
  case "$st" in
    0) echo "   FAIL: it COMPILED — the proof does not pin this after all"; rc=1; return 0 ;;
    2) echo "   FAIL: the build did not produce a Lean diagnostic — transport or tooling failure, so this"
       echo "         control proves nothing about the proof. Diagnostics:"
       tail -8 "$BUILD_LOG" | sed 's/^/     /'
       rc=1; return 0 ;;
  esac
  errs="$(grep -E "^error: .*$(basename "$proof_file"):[0-9]+:[0-9]+: " "$BUILD_LOG" || true)"
  if [ -z "$errs" ]; then
    echo "   FAIL: Lean rejected something, but not in $(basename "$proof_file"). Diagnostics:"
    grep -E '^error: ' "$BUILD_LOG" | head -5 | sed 's/^/     /'
    rc=1; return 0
  fi
  while IFS= read -r line; do
    [ -n "$line" ] || continue
    lineno="$(echo "$line" | sed -E "s@^error: .*$(basename "$proof_file"):([0-9]+):[0-9]+: .*@\1@")"
    msg="$(echo "$line" | sed -E "s@^error: .*$(basename "$proof_file"):[0-9]+:[0-9]+: @@")"
    decl="$(python3 "$HERE/attrib_error.py" "$ROOT/$proof_file" "$lineno" || true)"
    case "$msg" in
      *"unsolved goals"*|*"omega could not"*|*"simp made no progress"*|*"linarith failed"*|*"failed to synthesize"*)
        : ;;
      *) echo "   FAIL: the diagnostic at line $lineno is not a proof failure: $msg"; ok=0; continue ;;
    esac
    if ! echo "$expected" | grep -qxF -- "$decl"; then
      echo "   FAIL: the broken proof is '$decl' (line $lineno), which is not one of the pinning"
      echo "         declarations this control expects"
      ok=0; continue
    fi
    echo "   rejected in '$decl': $msg"
  done <<< "$errs"
  if [ "$ok" -ne 1 ]; then rc=1; fi
  return 0
}

ENC=formal/Specie/Block/CV2PayloadEnc.lean
INST=formal/Specie/Block/CV2PayloadInst.lean

control "$ENC" "split rule -> floor(m/2)" \
  's@let k := splitPoint ds.length@let k := ds.length / 2@' \
"MTH tree shape, 3 leaves
MTH tree shape, 5 leaves
MTH tree shape, 6 leaves
MTH tree shape, 7 leaves
MTH over body_vector (3 real leaves)
MTH over a 5-leaf real body
two-release production payload root"

control_build_fails "$ENC" "leaf tag 0x00 -> 0x01" \
  's@#\[(0 : UInt8)\] ++ d@#[(1 : UInt8)] ++ d@' \
  "payloadRootOf_empty" "$INST"

control "$ENC" "releaseLeaf drops the idx field (the node's 184-byte format)" \
  's@++ u32le idx ++ sha256@++ sha256@' \
"releaseLeaf bytes (chain_id/net/dest/nf/idx
releaseLeaf bytes [F-J
INST releaseLeafC
INST payloadLeaves
batch witness hash and gross in placed leaf 1
batch witness hash and gross in placed leaf 2
two-release production payload root"

control "$ENC" "coinbaseLeaf drops the u8 count prefix" \
  's@#\[(UInt8.ofNat outs.length)\]@#[]@' \
"coinbaseLeaf bytes (1 output
INST coinbaseLeafC
INST payloadLeaves"

control "$ENC" "split rule -> balanced ceil(m/2) [F-I: only the 5/6-leaf vectors see this]" \
  's@let k := splitPoint ds.length@let k := (ds.length + 1) / 2@' \
"MTH tree shape, 5 leaves
MTH tree shape, 6 leaves
MTH over a 5-leaf real body"

control "$INST" "release witness swaps the burn contract and anchor" \
  's@\[limbsOf p.burnContract, limbsOf p.anchorGenesis@[limbsOf p.anchorGenesis, limbsOf p.burnContract@' \
"INST releaseLeafC
batch witness hash and gross in placed leaf 1
batch witness hash and gross in placed leaf 2
two-release production payload root"

control "$INST" "releaseLeafC swaps dest and nf (an Inst field mix-up)" \
  's@(limbsOf r.dest) (limbsOf r.nf)@(limbsOf r.nf) (limbsOf r.dest)@' \
"INST releaseLeafC
INST payloadLeaves
batch witness hash and gross in placed leaf 1
batch witness hash and gross in placed leaf 2
two-release production payload root"

control "$ENC" "u64le byte order reversed (the scalar encoding)" \
  's@(List.range 8).foldl (fun a i => a.push (UInt8.ofNat ((x / (256 ^ i)) % 256)))@(List.range 8).foldl (fun a i => a.push (UInt8.ofNat ((x / (256 ^ (7 - i))) % 256)))@' \
"coinbaseLeaf bytes (1 output
releaseLeaf bytes (chain_id/net/dest/nf/idx
releaseLeaf bytes [F-J
INST coinbaseLeafC
INST releaseLeafC
INST payloadLeaves
batch witness hash and gross in placed leaf 1
batch witness hash and gross in placed leaf 2
two-release production payload root"

control_build_fails "$INST" "the Word -> 48-byte limb order reversed" \
  's@List.ofFn (fun i : Fin 12 => (x i).toNat)@(List.ofFn (fun i : Fin 12 => (x i).toNat)).reverse@' \
"limbsOf_get
wordBytes_faithful
wordBytes_inj"

echo
if [ "$rc" -ne 0 ]; then
  echo "==== PAYLOAD MUTATION CONTROLS: FAILED ===="
elif [ -n "$ONLY" ]; then
  echo "==== FILTERED RUN ('$ONLY'): $n_ran control(s) passed, $n_skipped SKIPPED — this is NOT the full suite ===="
else
  echo "==== PAYLOAD MUTATION CONTROLS: 7 RED ON EXACTLY THE PREDICTED SETS, 2 REJECTED BY THEIR NAMED PROOFS ===="
fi
exit $rc
