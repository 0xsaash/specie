#!/usr/bin/env bash
# Fail-closed validation lane for the regtest tip of the reference chain.
# Checks the `ValidBlock` instance at height 10 of the depth-3 chain (8 ring slots, maturity
# at h+8) over a fixture mined at ring depth 3. It is the regtest twin of
# `validate_refchain_tip.sh`, generated from it by `ci/lean/clone_refchain_regtest_lane.py`.
# It claims the same field discharges, ValidBlock structures, Chained steps, composed run,
# completeness instantiation, and corruption controls as the mainnet lane, at regtest scale.
# It does not claim the production op order, work at genesis, or wire-format inversion.
# Cost is per theorem, not per header. Each long step records its wall-clock seconds in
# `timings.tsv`; do not copy figures from the mainnet lane into this header.
set -uo pipefail

export PATH="${REFCHAIN_REGTEST_TIP_ELAN:-$HOME/.elan/bin}:$PATH"

R="${REFCHAIN_REGTEST_TIP_REPO:-$(cd "$(dirname "$0")/../.." && pwd)}"
cd "$R"

DATA="${REFCHAIN_REGTEST_TIP_DATA:-formal/instances/RefChainRegtestChain.lean}"
SOURCES=(
  formal/instances/RefChainRingPre.lean
  formal/kat/PermEval.lean
  formal/kat/DigEval.lean
  formal/kat/PowEval.lean
  formal/kat/BridgeEval.lean
  formal/kat/SigEval.lean
  formal/instances/RefChainChainFixture.lean
  formal/instances/RefChainNative.lean
  formal/instances/RefChainPrim.lean
  formal/instances/RefChainFields.lean
  formal/instances/RefChainDecode.lean
  formal/instances/RefChainRingTwin.lean
  formal/instances/RefChainTxSigData.lean
  formal/instances/RefChainTx.lean
  "$DATA"
  formal/instances/RefChainRegtestHistory.lean
  formal/instances/RefChainTxParse.lean
  formal/instances/RefChainRegtestTip.lean
  formal/instances/RefChainRegtestBlock9.lean
  formal/instances/RefChainRegtestUniform.lean
  formal/instances/RefChainRegtestJoin.lean
  formal/instances/RefChainPayloadBinds.lean
  formal/instances/RefChainRegtestCompleteTip.lean
)

# **HOISTED ABOVE THE WORK DIRECTORY, ON PURPOSE.** `--print-manifest` reads these arrays, and asking what
# the lane covers must not create a run directory or take the lock that serialises the real runs.

COVERED=("${SOURCES[@]}"
         formal/kat/chain_regtest_vectors.json formal/kat/txsig_vectors.json
         formal/Specie/Protocol/ValidBlock.lean
         ci/lean/refchain_tip/history-local.lean ci/lean/refchain_tip/fixture-checks.lean
         ci/lean/refchain_tip/history-tip130.lean ci/lean/refchain_tip/check-height130.py
         formal/Specie/Block/Sha256CR.lean formal/Specie/Block/PayloadLeafInj.lean formal/Specie/Block/PayloadRootBindsOfCR.lean
         formal/kat/gen_chain130.py formal/kat/gen_txsigkat.py ci/lean/gen_refchain_join.py
         prover/validity/tests/joint_fixture_produce.rs
         ci/lean/kat_theorems.py
         ci/lean/validate_refchain_regtest_tip.sh ci/lean/clone_refchain_regtest_lane.py ci/lean/source_manifest.sh ci/lean/corpus_stamp.sh)

if [ "${1:-}" = "--print-manifest" ]; then
  _pmraw=$(bash "$(dirname "$0")/source_manifest.sh" --stamp-only "${COVERED[@]}") \
    || { echo "validate_refchain_regtest_tip.sh: the covered-source manifest failed" >&2; exit 2; }
  _pm=$(printf '%s\n' "$_pmraw" | sed -n 1p)
  case "$_pm" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_regtest_tip.sh: the manifest is not a sha256 digest: '$_pm'" >&2; exit 2 ;;
  esac
  [ "${#_pm}" = 64 ] || { echo "validate_refchain_regtest_tip.sh: the manifest is ${#_pm} chars, not 64" >&2; exit 2; }
  printf '%s\n' "$_pm"
  exit 0
fi
RID="$(date -u +%Y%m%dT%H%M%SZ)"
W="${REFCHAIN_REGTEST_TIP_WORK:-/tmp/refchaintip-$RID}"
mkdir -p "$W"
LOG="$W/lane.log"
CONTROLS="${REFCHAIN_REGTEST_TIP_CONTROLS:-1}"
LEAN_TIMEOUT="${REFCHAIN_REGTEST_TIP_LEAN_TIMEOUT:-14400}"
SWEEP="${REFCHAIN_REGTEST_TIP_SWEEP:-1}"

say() { printf '%s\n' "$*" | tee -a "$LOG"; }
die() { say "LANE RED: $*"; exit 1; }

TIMINGS="$W/timings.tsv"
: > "$TIMINGS"
now()    { date +%s; }
hms()    { printf '%dh%02dm%02ds' $(( $1 / 3600 )) $(( ($1 % 3600) / 60 )) $(( $1 % 60 )); }
record() { printf '%s\t%s\n' "$1" "$2" >> "$TIMINGS"; say "  [time] $1: $(hms "$2")"; }
CTL_PIDS=()

say "=== validate_refchain_tip  run=$RID ==="
say "repo=$R"
say "rev=$(git rev-parse HEAD 2>/dev/null || echo UNKNOWN)"
say "dirty=$(git status --porcelain 2>/dev/null | wc -l | tr -d ' ') tracked files modified"
say "work=$W  controls=$CONTROLS  sweep=$SWEEP  lean_timeout=${LEAN_TIMEOUT}s"

LOCKDIR="${REFCHAIN_REGTEST_TIP_LOCK:-/tmp/m1.lock}"
if ! mkdir "$LOCKDIR" 2>/dev/null; then
  die "lock $LOCKDIR held by: $(cat "$LOCKDIR/owner" 2>/dev/null || echo '(unknown)')"
fi
echo "$RID $$" > "$LOCKDIR/owner"
cleanup() {
  [ "${#CTL_PIDS[@]}" -gt 0 ] && kill "${CTL_PIDS[@]}" 2>/dev/null
  rm -f "$LOCKDIR/owner"; rmdir "$LOCKDIR" 2>/dev/null || true
}
trap cleanup EXIT

command -v lake >/dev/null 2>&1 || die "lake is not on PATH (tried ${REFCHAIN_REGTEST_TIP_ELAN:-$HOME/.elan/bin}); the Lean step would exit 7"
say "lake=$(command -v lake)"

say "--- manifest (${#SOURCES[@]} sources) ---"
for f in "${SOURCES[@]}"; do
  [ -f "$f" ] || die "manifest: $f is missing (renamed or deleted)"
  say "  $(sha256sum "$f" | cut -c1-16)  $f"
done
say "  $(sha256sum formal/kat/chain_regtest_vectors.json | cut -c1-16)  formal/kat/chain_regtest_vectors.json"
for _g in formal/kat/gen_chain130.py ci/lean/gen_refchain_join.py formal/kat/gen_txsigkat.py \
          prover/validity/tests/joint_fixture_produce.rs; do
  [ -f "$_g" ] || die "manifest: $_g is missing (the generator of a generated source)"
  say "  $(sha256sum "$_g" | cut -c1-16)  $_g"
done

[ -f ci/lean/kat_theorems.py ] || die "manifest: ci/lean/kat_theorems.py is missing (it decides the audit set)"
say "  $(sha256sum ci/lean/kat_theorems.py | cut -c1-16)  ci/lean/kat_theorems.py"

SRC=$(bash "$(dirname "$0")/corpus_stamp.sh") || die "the corpus stamp failed"
say "  src  formal/Specie corpus stamp: ${SRC:0:16}  (the theory this splice imports)"
bash "$(dirname "$0")/corpus_stamp.sh" --selftest >/dev/null 2>&1 \
  || die "the corpus stamp does not DISCRIMINATE — its selftest failed"

_sfout=$(bash "$(dirname "$0")/source_manifest.sh" --selftest 2>&1) \
  || die "the source-manifest selftest failed: $_sfout"
say "  ok  control manifest: $_sfout"
_man=$(bash "$(dirname "$0")/source_manifest.sh" "${COVERED[@]}") \
  || die "the covered-source manifest failed"
EXP=$(printf '%s\n' "$_man" | sed -n 1p)
EXPDIRTY=$(printf '%s\n' "$_man" | sed -n 2p)
say "  exp  covered source manifest: ${EXP:0:16}  (${#COVERED[@]} files: the splice, its vectors, its"
say "       generators, the audit-set tool, ValidBlock's field list, and this lane)"
[ -n "$EXPDIRTY" ] \
  && say "  WARN NOT this clone's HEAD, so this verdict covers UNCOMMITTED sources: $EXPDIRTY"
if [ -n "${SPECIE_REFCHAIN_EXP_SHA+set}" ]; then
  case "${SPECIE_REFCHAIN_EXP_SHA}" in
    *[^0-9a-f]* | "") die "SPECIE_REFCHAIN_EXP_SHA is set but is not a sha256 digest" ;;
  esac
  [ "${#SPECIE_REFCHAIN_EXP_SHA}" = 64 ] \
    || die "SPECIE_REFCHAIN_EXP_SHA is ${#SPECIE_REFCHAIN_EXP_SHA} chars, not 64"
  [ "$EXP" = "$SPECIE_REFCHAIN_EXP_SHA" ] \
    || die "the covered sources are NOT the ones this run was asked to verify (manifest ${EXP:0:16}, expected ${SPECIE_REFCHAIN_EXP_SHA:0:16})"
  say "  ok   the covered sources ARE the ones this run was asked to verify (${EXP:0:16})"
fi

python3 - "$R/formal/kat/chain_regtest_vectors.json" <<'PY' || die "the fixture is a SMOKE fixture: its work is FAKE"
import json, sys
raise SystemExit(0 if json.load(open(sys.argv[1])).get("smoke") is False else 1)
PY

cp "$DATA" "$W/data.before"
CHAIN130_VECTORS="$R/formal/kat/chain_regtest_vectors.json" CHAIN130_NS="Specie.RefChainRegtestChain" \
  CHAIN130_OUT="$W/data.regen" python3 -I formal/kat/gen_chain130.py >/dev/null 2>&1 \
  || die "gen_chain130.py failed on the committed regtest fixture"
cmp -s "$W/data.before" "$W/data.regen" \
  || die "$DATA is NOT what gen_chain130.py produces from chain_regtest_vectors.json"
say "  regenerated: $DATA matches the fixture byte for byte"

JOIN=formal/instances/RefChainRegtestJoin.lean
cp "$JOIN" "$W/join.before"
RefChainJOIN_SRC=formal/instances/RefChainRegtestUniform.lean \
  RefChainJOIN_HDR='Specie.RefChainRegtestHistory.hdrOf 10' RefChainJOIN_EXIT=10 \
  RefChainJOIN_TIP=Specie.RefChainRegtestTip \
  RefChainJOIN_OUT="$W/join.regen" python3 -I ci/lean/gen_refchain_join.py >/dev/null 2>&1 \
  || die "gen_refchain_join.py failed (its slice of chained_to_tip's signature did not parse)"
cmp -s "$W/join.before" "$W/join.regen" \
  || die "$JOIN is NOT what gen_refchain_join.py produces from RefChainRegtestUniform.lean's signature"
say "  regenerated: $JOIN matches its generator byte for byte"

TXSIG=formal/instances/RefChainTxSigData.lean
cp "$TXSIG" "$W/txsig.before"
TXSIG_OUT="$W/txsig.regen" python3 -I formal/kat/gen_txsigkat.py >/dev/null 2>&1 \
  || die "gen_txsigkat.py failed on the committed vector"
cmp -s "$W/txsig.before" "$W/txsig.regen" \
  || die "$TXSIG is NOT what gen_txsigkat.py produces from txsig_vectors.json (regenerate and commit it)"
say "  regenerated: $TXSIG matches its generator byte for byte"


say "  note: RefChainChainFixture.lean comes from a cargo test; digested here, not regenerated"

TIPLEAN="$W/tip.lean"
strip() { sed '/^import /d; /^set_option /d' "$1"; }
nomain() { sed -e '\|^/-- `--run` looks for `main` at the ROOT namespace -/$|d' -e '/^def main : IO Unit :=/d'; }

cat > "$W/driver.lean" <<'EOF_DRIVER'

namespace Specie.RefChainRegtestTip
open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.PowEval Specie.BridgeEval
open Specie.DigEval (toA12 holds_toA12 Holds)

def step (name : String) (act : Unit → String) : IO Unit := do
  IO.eprintln s!"  .... {name}"
  let t0 ← IO.monoNanosNow
  let r := act ()
  let t1 ← IO.monoNanosNow
  IO.eprintln s!"  done  {name}  [{(t1 - t0) / 1000000}ms]  -> {r}"

def tipMain : IO Unit := do
  IO.eprintln "  ==== elaboration finished ===="
  -- (the regtest chain module exports no per-height ringSlots list; the occupancy fact the
  --  mainnet lane prints here is checked by the uniform theorems instead)
  IO.eprintln s!"  info  matured coin slot   = {tipInSlot}"
  -- ONE leaf, to separate leaf cost from tree cost
  step "tipLeafA 0 (a single slot's leaf)"
    (fun _ => toString ((tipLeafA 0).getD 0 0 |>.val))
  -- the DENSE depth-3 ring: 7 internal compressions, no shortcut
  step "tipRingRootA (DENSE depth-3, all 8 slots)"
    (fun _ => toString (powDigestBytesA tipRingRootA |>.take 4))
  -- the SPARSE depth-30 state: the shortcut fires off the path
  step "tipStateRootA (SPARSE depth-30, one occupied leaf)"
    (fun _ => toString (powDigestBytesA tipStateRootA |>.take 4))
  -- and the comparisons that matter: do they MATCH the headers production exported?
  let hdr129 := Specie.RefChainRegtestHistory.rawAt 9
  step "ring root == header 9's ringRoot"
    (fun _ => toString (decide (powDigestBytesA tipRingRootA = hdr129.ringRoot)))
  step "state root == header 9's stateRoot"
    (fun _ => toString (decide (powDigestBytesA tipStateRootA = hdr129.stateRoot)))
  -- DISCRIMINATION: the two roots must differ, and neither may be the empty-tree root
  step "discrimination: ring root ≠ state root"
    (fun _ => toString (decide (powDigestBytesA tipRingRootA ≠ powDigestBytesA tipStateRootA)))
  step "discrimination: ring root ≠ the EMPTY depth-3 root"
    (fun _ => toString (decide (powDigestBytesA tipRingRootA ≠ powDigestBytesA (zRoot 3))))
  step "discrimination: state root ≠ the EMPTY depth-30 root"
    (fun _ => toString (decide (powDigestBytesA tipStateRootA ≠ powDigestBytesA (zRoot 30))))
  -- APPLY the composed statements to the comparisons actually run
  if h : powDigestBytesA tipRingRootA = parentRaw.ringRoot then
    have _ := tip_parent_ring h
    IO.eprintln "  ok    tip_parent_ring APPLIED — Specie.Protocol.ValidBlock.parent_ring holds at the tip"
  else IO.eprintln "  FAIL  the ring root is NOT header 9's field"
  if h : powDigestBytesA tipStateRootA = parentRaw.stateRoot then
    have _ := tip_parent_state h
    IO.eprintln "  ok    tip_parent_state APPLIED — Specie.Protocol.ValidBlock.parent_state holds at the tip"
  else IO.eprintln "  FAIL  the state root is NOT header 9's field"
  IO.eprintln "  ---- package B: the body decodings ----"
  IO.eprintln s!"  info  tip body bytes = {Specie.RefChainRegtestChain.tipBodyBytes.length}, parent = {Specie.RefChainRegtestChain.parentBodyBytes.length}"
  step "encodeBodyBytes (tip, ~5 KB incl. a 4916-byte signature)"
    (fun _ => toString tipWords.length)
  step "encodeBodyBytes (parent)"
    (fun _ => toString parentWords.length)
  step "decodeOfWords (tip) -- FIRST decode over a signature"
    (fun _ => toString ((Specie.RefChainPrim.decodeOfWords tipWords).map (fun d => d.txs.length)))
  step "decodeOfWords (parent)"
    (fun _ => toString ((Specie.RefChainPrim.decodeOfWords parentWords).map (fun d => d.maturedSlots.length)))
  step "the tip's decoded coinbase + matured slots"
    (fun _ => toString ((Specie.RefChainPrim.decodeOfWords tipWords).map
                 (fun d => (d.coinbase.length, d.maturedSlots, d.releases.length))))
  -- and the payload roots, which is what `payload` and `parent_body` compare
  step "H.payloadRoot (tip) == header 10's payloadRoot"
    (fun _ => toString (decide (Specie.Block.PowHeaderRel.digestWord (Specie.RefChainRegtestHistory.rawAt 10).payloadRoot
                                  = Specie.RefChainPrim.H.payloadRoot tipWords)))
  step "H.payloadRoot (parent) == header 9's payloadRoot"
    (fun _ => toString (decide (Specie.Block.PowHeaderRel.digestWord parentRaw.payloadRoot
                                  = Specie.RefChainPrim.H.payloadRoot parentWords)))
  have _ := tip_height
  IO.eprintln "  ok    height: kernel-proved (hdrOf takes the index AS the height)"
  step "time: the tip exceeds the median of the last eleven" (fun _ => toString (decide timeProp))
  step "bridge_root: unchanged from the parent (no bridge op in this chain)"
    (fun _ => toString (decide bridgeRootSameProp))
  IO.eprintln "  ---- the transaction wire parser ----"
  step "midDecTxRaw on the tip's body (after the coinbase)"
    (fun _ => toString ((Specie.RefChainTxParse.midDecTxRaw
                 (Specie.RefChainFields.bytesOf (Specie.RefChainRegtestChain.tipBodyBytes.drop 65))).map
                 (fun r => (r.1.1, r.1.2.length, r.2.length))))
  step "the parsed tx's shape (version, n_in, n_out, fee, expiry)"
    (fun _ => toString ((Specie.RefChainTxParse.midDecTxRaw
                 (Specie.RefChainFields.bytesOf (Specie.RefChainRegtestChain.tipBodyBytes.drop 65))).bind
                 (fun r => r.1.2.head?) |>.map
                 (fun t => (t.version, t.inputs.length, t.outputs.length, t.feeMax, t.expiry))))
  step "the parsed input's amount and slot vs the fixture's own"
    (fun _ => toString ((Specie.RefChainTxParse.midDecTxRaw
                 (Specie.RefChainFields.bytesOf (Specie.RefChainRegtestChain.tipBodyBytes.drop 65))).bind
                 (fun r => r.1.2.head?) |>.bind (fun t => t.inputs.head?) |>.map
                 (fun i => (i.1, i.2.2.2.1))))
  step "the parsed signature's shape (sigma, kp, auth, kpx, leafIndex)"
    (fun _ => toString ((Specie.RefChainTxParse.midDecTxRaw
                 (Specie.RefChainFields.bytesOf (Specie.RefChainRegtestChain.tipBodyBytes.drop 65))).bind
                 (fun r => r.1.2.head?) |>.bind (fun t => t.inputs.head?) |>.map
                 (fun i => (i.2.2.2.2.sigma.length, i.2.2.2.2.kp.length,
                            i.2.2.2.2.auth.length, i.2.2.2.2.kpx.length,
                            i.2.2.2.2.leafIndex))))
  IO.eprintln "  ---- the DECISIVE pair: does the tip's body decode, and does its root match? ----"
  step "decodeOfWordsTx (tip) -- was `none` under midDecNoTx"
    (fun _ => toString ((Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H
                 tipWords).map (fun d => (d.coinbase.length, d.maturedSlots, d.txs.length))))
  step "Htx.payloadRoot (tip) == header 10's payloadRoot -- was `false`"
    (fun _ => toString (decide (Specie.Block.PowHeaderRel.digestWord (Specie.RefChainRegtestHistory.rawAt 10).payloadRoot
                 = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot tipWords)))
  step "and the PARENT still decodes under the new decoder (no regression)"
    (fun _ => toString ((Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H
                 parentWords).map (fun d => (d.coinbase.length, d.maturedSlots, d.txs.length))))
  step "Htx.payloadRoot (parent) == header 9's payloadRoot (no regression)"
    (fun _ => toString (decide (Specie.Block.PowHeaderRel.digestWord parentRaw.payloadRoot
                 = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot parentWords)))
  IO.eprintln "  ---- payload and parses at the tip ----"
  match h : tipDecoded with
  | none => IO.eprintln "  FAIL  the tip's body does not decode"
  | some d =>
    IO.eprintln s!"  info  decoded: {d.coinbase.length} coinbase, matured {d.maturedSlots}, {d.txs.length} tx"
    step "ring pop and decoded slots agree in length (matured_from_ring will need this)"
      (fun _ => toString (decide ((Specie.RingModel.ringPopM 3 tipRing tipHeightI).length
                          = d.maturedSlots.length)))
    if hx : Specie.Block.PowHeaderRel.digestWord (Specie.RefChainRegtestHistory.rawAt 10).payloadRoot
              = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot tipWords then
      have _ := tip_payload d hx
      IO.eprintln "  ok    tip_payload APPLIED — Specie.Protocol.ValidBlock.payload holds at the tip"
    else IO.eprintln "  FAIL  the tip's payload root is not the header's"
    have _ := tip_parses d h
    IO.eprintln "  ok    tip_parses APPLIED — Specie.Protocol.ValidBlock.parses holds at the tip"
    if hl : d.maturedSlots.length = (Specie.RingModel.ringPopM 3 tipRing tipHeightI).length then
      have _ := tip_matured_from_ring d hl
      IO.eprintln "  ok    tip_matured_from_ring APPLIED — the matured commitments ARE the ring's pop"
    else IO.eprintln "  FAIL  the decoded slots and the ring's pop differ in length"
    have _ := tip_cb_salt d
    IO.eprintln "  ok    tip_cb_salt: by construction (salt := coinbaseSalt height k)"
    if hc1 : 1 ≤ d.coinbase.length then
      if hc2 : d.coinbase.length ≤ Specie.RefChainPrim.Qprod.MAXCB then
        have _ := tip_cb_count d hc1 hc2
        IO.eprintln "  ok    tip_cb_count APPLIED — one coinbase output, within MAXCB"
      else IO.eprintln "  FAIL  the coinbase exceeds MAXCB"
    else IO.eprintln "  FAIL  the coinbase is empty"
    match hr : d.releases with
    | [] =>
      have _ := tip_release_fields_vacuous (fun _ _ => True) () d hr
      IO.eprintln "  ok    the three RELEASE fields are VACUOUS (no releases in this body)"
    | _ :: _ => IO.eprintln "  FAIL  this body unexpectedly carries releases"
    -- the header-only fields
    step "version" (fun _ => toString (decide versionProp))
    step "difficulty (both conjuncts; the height-1 anchor is in the authenticated list)"
      (fun _ => toString (decide difficultyProp))
    -- the body-dependent decidable group, at the tip's body
    let b := tipBodyOf d
    step "cb_amounts" (fun _ => toString (decide (cbAmountsProp b)))
    step "cb_emission (emission + the LIVE secFee on the tip's one spend)"
      (fun _ => toString (decide (cbEmissionProp b)))
    step "size" (fun _ => toString (decide (sizeProp b)))
    step "capacity" (fun _ => toString (decide (capacityProp b)))
    step "no_reuse" (fun _ => toString (decide (noReuseProp b)))
    step "no_double_write (FALSE before the output slots came from the allocator)"
      (fun _ => toString (decide (noDoubleWriteProp b)))
    step "inserts_empty" (fun _ => toString (decide (insertsEmptyProp b)))
    IO.eprintln s!"  info  consumedSlots = {consumedSlots b}, writtenSlots = {writtenSlots b}"
    -- the parent's body: parent_body and parent_parses
    match hp : parentDecoded with
    | none => IO.eprintln "  FAIL  the parent's body does not decode"
    | some pd =>
      let pb := parentBodyOf pd (Specie.RingModel.ringPopM 3 tipRing (tipHeightI - 1))
      step "base_fee (reads the PARENT's body only)" (fun _ => toString (decide (baseFeeProp pb)))
      if hpe : Specie.Block.PowHeaderRel.digestWord parentRaw.payloadRoot
                 = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot parentWords then
        have _ := tip_parent_body pd (Specie.RingModel.ringPopM 3 tipRing (tipHeightI - 1)) hpe
        IO.eprintln "  ok    tip_parent_body APPLIED — Specie.Protocol.ValidBlock.parent_body holds"
      else IO.eprintln "  FAIL  the parent's payload root is not its header's"
      have _ := tip_parent_parses pd (Specie.RingModel.ringPopM 3 tipRing (tipHeightI - 1)) hp
      IO.eprintln "  ok    tip_parent_parses APPLIED — Specie.Protocol.ValidBlock.parent_parses holds"
    if hone1 : d.coinbase.length = 1 then
      step "cb_leaves (the single coinbase commitment is non-ZERO)"
        (fun _ => toString (decide (cbLeavesProp d)))
      if hcl : cbLeavesProp d then
        have _ := tip_cb_leaves d hone1 hcl
        IO.eprintln "  ok    tip_cb_leaves APPLIED — Specie.Protocol.ValidBlock.cb_leaves holds"
      else IO.eprintln "  FAIL  the coinbase commitment IS the zero word"
      have _ := tip_ring_step d hone1
      IO.eprintln "  ok    tip_ring_step APPLIED — Specie.Protocol.ValidBlock.ring holds"
      step "ring_root: the POST-push dense depth-3 root vs header 10's field"
        (fun _ => toString (decide (powDigestBytesA (tipRingNextRootA d)
                     = (Specie.RefChainRegtestHistory.rawAt 10).ringRoot)))
      if hrr : powDigestBytesA (tipRingNextRootA d) = (Specie.RefChainRegtestHistory.rawAt 10).ringRoot then
        have _ := tip_ring_root d hrr
        IO.eprintln "  ok    tip_ring_root APPLIED — Specie.Protocol.ValidBlock.ring_root holds"
      else IO.eprintln "  FAIL  the post-push ring root is not header 10's field"
    else IO.eprintln "  FAIL  the coinbase does not have exactly one output"
    if ht : timeProp then
      have _ := ht
      IO.eprintln "  ok    time: Specie.Protocol.ValidBlock.time holds (executed)"
    else IO.eprintln "  FAIL  the tip does not exceed the median"
    if hb2 : bridgeRootSameProp then
      have _ := hb2
      IO.eprintln "  ok    bridge_root: unchanged from the parent (executed)"
    else IO.eprintln "  FAIL  the bridge root moved"
    IO.eprintln "  ---- the tip transaction's AUTHORIZATION ----"
    match hkd2 : d.txs with
    | [tx] =>
      match htin : tx.inputs with
      | [i0] =>
        IO.eprintln s!"  info  the input: amount {i0.coin.amount}, slot {i0.slot}"
        if (← IO.getEnv "SKIP_ROOT") == some "1" then
          IO.eprintln "  SKIP  the XMSS root comparison (verified true twice; 5.2 min) — SKIP_ROOT=1"
        else
          step "the witness's XMSS root IS the exported owner root (12 limbs)"
            (fun _ => toString (decide (tipRootIsOwnerProp i0.sig)))
        step "the input's OWNER is that same root"
          (fun _ => toString (decide (tipOwnerIsRootProp i0.coin)))
        step "the witness's digits are derived from its words"
          (fun _ => toString (decide (tipDigitsProp i0.sig)))
        step "the leaf index is in range"
          (fun _ => toString (decide (0 ≤ i0.sig.leafIndex ∧ i0.sig.leafIndex < 2 ^ 16)))
        step "the twelve ARITHMETIC fields of ValidTx"
          (fun _ => toString (decide (txArithProp tx)))
        step "the witness components are field-canonical (a property of the DATA, not the representation)"
          (fun _ => toString (decide (witCanonProp i0.sig)))
        step "the two COMMITMENT comparisons (inputs_exist, outputs_nonzero)"
          (fun _ => toString (decide (txCommitProp tx)))
        step "the witness's words ARE the Array digest's expansion"
          (fun _ => toString (decide (txWordsProp tx i0.sig)))
        step "the exported owner root's limbs are below the field order"
          (fun _ => toString (decide ownerRootCanonProp))
        if hcm : txCommitProp tx then
          have _ := tip_inputs_exist tx hcm
          have _ := tip_outputs_nonzero tx hcm
          IO.eprintln "  ok    inputs_exist and outputs_nonzero APPLIED"
        else IO.eprintln "  FAIL  a commitment comparison does not hold"
        -- **APPLY `txs`** — the field the 11-block chain exists for
        match hsp : tx.kind with
        | Kind.spend =>
          if ha : txArithProp tx then
          if hc2 : txCommitProp tx then
          if hwc : witCanonProp i0.sig then
          if hwd : txWordsProp tx i0.sig then
          if hdg2 : tipDigitsProp i0.sig then
          if hix2 : 0 ≤ i0.sig.leafIndex ∧ i0.sig.leafIndex < 2 ^ 16 then
          if hr2 : tipRootIsOwnerProp i0.sig then
          if ho2 : tipOwnerIsRootProp i0.coin then
          if hcn : ownerRootCanonProp then
            have _ := tip_txs_of_facts d tx i0 hkd2 htin hsp ha hc2 hwc hwd hdg2 hix2 hr2 ho2 hcn
            IO.eprintln "  ok    tip_txs_of_facts APPLIED — Specie.Protocol.ValidBlock.txs HOLDS over a real transaction"
          else IO.eprintln "  FAIL  owner root canonicality"
          else IO.eprintln "  FAIL  owner is root"
          else IO.eprintln "  FAIL  root is owner"
          else IO.eprintln "  FAIL  leaf index"
          else IO.eprintln "  FAIL  digits"
          else IO.eprintln "  FAIL  words"
          else IO.eprintln "  FAIL  witness canonicality"
          else IO.eprintln "  FAIL  commitments"
          else IO.eprintln "  FAIL  arithmetic"
        | _ => IO.eprintln "  info  the tip's tx is not a spend"
      | _ => IO.eprintln "  info  the tx does not have exactly one input"
    | _ => IO.eprintln "  info  the tip does not have exactly one tx"
  IO.eprintln "  ==== done ===="


-- **TWO DEFINITIONS, NOT ONE.** `def tipMain` grew to 344 lines of nested dependent `if` and the code
-- generator rejected it entirely: `unknown free variable: _kernel_fresh`, reported against the definition
-- and naming no line inside it. The fields added last are therefore driven from their own definition, which
-- re-decodes the body (~1 s) rather than sharing the first one's bindings.
def tipMainB : IO Unit := do
  IO.eprintln "  ---- pow and the bridge roots (neither reads a body) ----"
  -- ONE Bool, so nothing proof-shaped crosses into the executable and every `match` on an `Option` lives
  -- inside `powOkB` and its bridge lemma instead of here. This replaced a five-argument application whose
  -- preimage was bound by a `let`; that was NOT what the code generator objected to — removing it changed
  -- nothing — but the Bool-witness shape is the corpus's own (`linkOkB` / `linked_of_linkOkB`) and leaves
  -- the executed fact unable to drift from the statement it discharges.
  step "powOkB (header 10's own work against its own target)"
    (fun _ => toString powOkB)
  step "discrimination: an all-ZERO 348-byte preimage does NOT meet that target"
    (fun _ => toString powTargetDiscriminates)
  if hp : powOkB = true then
    have _ := tip_pow_of_powOkB hp
    IO.eprintln "  ok    tip_pow APPLIED -- Specie.Protocol.ValidBlock.pow holds at the tip"
  else IO.eprintln "  FAIL  header 10's hash does not meet its own target"
  step "the empty bridge's root (Array) == header 10's bridgeRoot"
    (fun _ => toString (decide (powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
      (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
      (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
      = (Specie.RefChainRegtestHistory.rawAt 10).bridgeRoot)))
  step "headers 9 and 10 carry the SAME bridgeRoot bytes"
    (fun _ => toString (decide ((Specie.RefChainRegtestHistory.rawAt 9).bridgeRoot
      = (Specie.RefChainRegtestHistory.rawAt 10).bridgeRoot)))
  if hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
      (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
      (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
      = (Specie.RefChainRegtestHistory.rawAt 10).bridgeRoot then
    have _ := tip_bridge_root Specie.RefChainPrim.Qprod hbr
    IO.eprintln "  ok    tip_bridge_root APPLIED -- Specie.Protocol.ValidBlock.bridge_root holds"
    if hbs : (Specie.RefChainRegtestHistory.rawAt 9).bridgeRoot = (Specie.RefChainRegtestHistory.rawAt 10).bridgeRoot then
      have _ := tip_parent_bridge Specie.RefChainPrim.Qprod hbs hbr
      IO.eprintln "  ok    tip_parent_bridge APPLIED -- Specie.Protocol.ValidBlock.parent_bridge holds"
    else IO.eprintln "  FAIL  the two headers' bridge roots differ"
  else IO.eprintln "  FAIL  the empty bridge root is not header 10's field"
  IO.eprintln "  ---- the state transition and the executed op table ----"
  match tipDecoded with
  | none => IO.eprintln "  FAIL  the tip's body does not decode"
  | some d =>
    match hkd2 : d.txs with
    | [tx] =>
      match htin : tx.inputs with
      | [i0] =>
        match hsp3 : tx.kind with
        | Kind.spend =>
          have _ := tip_bridge Specie.RefChainPrim.Qprod tx hsp3
          IO.eprintln "  ok    tip_bridge APPLIED -- Specie.Protocol.ValidBlock.bridge holds (the step is the identity)"
          match hout3 : tx.outputs with
          | [o1, o2] =>
            match hmat3 : (tipBodyOf d).matured with
            | [m] =>
              match hrel3 : d.releases with
              | [] =>
                IO.eprintln s!"  info  matured at slot {m.2}; outputs at slots {o1.slot}, {o2.slot}; input at {i0.slot}"
                if hisl : i0.slot = tipInSlot then
                  have _ := tip_next_state d tx i0 o1 o2 m.1 m.2 hkd2 hrel3 hmat3 htin hisl hout3
                  IO.eprintln "  ok    tip_next_state APPLIED -- Specie.Protocol.ValidBlock.next_state holds"
                  step "state_root: the POST-transition depth-30 root (three occupied slots)"
                    (fun _ => toString (powDigestBytesA (tipStateNextRootA o1.slot o2.slot m.2
                      (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) m.1)
                      |>.take 4))
                  step "state_root == header 10's stateRoot"
                    (fun _ => toString (decide (powDigestBytesA (tipStateNextRootA o1.slot o2.slot m.2
                      (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) m.1)
                      = (Specie.RefChainRegtestHistory.rawAt 10).stateRoot)))
                  step "discrimination: the post root ≠ the ENTERING root"
                    (fun _ => toString (decide (powDigestBytesA (tipStateNextRootA o1.slot o2.slot m.2
                      (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) m.1)
                      ≠ powDigestBytesA tipStateRootA)))
                  if hsr : powDigestBytesA (tipStateNextRootA o1.slot o2.slot m.2
                      (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) m.1)
                      = (Specie.RefChainRegtestHistory.rawAt 10).stateRoot then
                    have _ := tip_state_root o1.slot o2.slot m.2
                      (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o1.coin)
                      (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o2.coin) m.1 hsr
                    IO.eprintln "  ok    tip_state_root APPLIED -- Specie.Protocol.ValidBlock.state_root holds"
                  else IO.eprintln "  FAIL  the post-transition state root is not header 10's field"
                else IO.eprintln "  FAIL  the input's slot is not the entering state's occupied one"
                -- the executed op table
                have _ := tip_opTable_fold d tx i0 o1 o2 m.1 m.2 hkd2 hrel3 hmat3 htin hout3 hsp3
                IO.eprintln "  ok    tip_opTable_fold APPLIED -- the table IS the four leaves"
                step "execution_root: the MD fold over the four ops"
                  (fun _ => toString (powDigestBytesA (tipExecA m.2 i0.slot o1.slot o2.slot
                    (toA12 m.1) (Specie.DigEval.commitA i0.coin)
                    (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin)) |>.take 4))
                step "execution_root == header 10's executionRoot (ZERO before the re-mine)"
                  (fun _ => toString (decide (powDigestBytesA (tipExecA m.2 i0.slot o1.slot o2.slot
                    (toA12 m.1) (Specie.DigEval.commitA i0.coin)
                    (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin))
                    = (Specie.RefChainRegtestHistory.rawAt 10).executionRoot)))
                step "discrimination: the tip's op fold ≠ the EMPTY table's ZERO"
                  (fun _ => toString (decide (powDigestBytesA (tipExecA m.2 i0.slot o1.slot o2.slot
                    (toA12 m.1) (Specie.DigEval.commitA i0.coin)
                    (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin))
                    ≠ List.replicate 48 0)))
                if her : powDigestBytesA (tipExecA m.2 i0.slot o1.slot o2.slot
                    (toA12 m.1) (Specie.DigEval.commitA i0.coin)
                    (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin))
                    = (Specie.RefChainRegtestHistory.rawAt 10).executionRoot then
                  have _ := tip_execution_root m.2 i0.slot o1.slot o2.slot
                    (holds_toA12 m.1)
                    (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl i0.coin)
                    (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o1.coin)
                    (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o2.coin) her
                  IO.eprintln "  ok    tip_execution_root APPLIED -- Specie.Protocol.ValidBlock.execution_root holds"
                else IO.eprintln "  FAIL  the op fold is not header 10's executionRoot"
              | _ => IO.eprintln "  info  the tip carries releases"
            | _ => IO.eprintln "  info  the tip's matured list is not a singleton"
          | _ => IO.eprintln "  info  the tx does not have exactly two outputs"
        | _ => IO.eprintln "  info  the tip's tx is not a spend"
      | _ => IO.eprintln "  info  the tx does not have exactly one input"
    | _ => IO.eprintln "  info  the tip does not have exactly one tx"

end Specie.RefChainRegtestTip


namespace Specie.RefChainRegtestBlock9
open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.PowEval Specie.BridgeEval
open Specie.DigEval (toA12 holds_toA12 Holds)

def step2 (name : String) (act : Unit → String) : IO Unit := do
  IO.eprintln s!"  .... {name}"
  let t0 ← IO.monoNanosNow
  let r := act ()
  let t1 ← IO.monoNanosNow
  IO.eprintln s!"  done  {name}  [{(t1 - t0) / 1000000}ms]  -> {r}"

def main129 : IO Unit := do
  IO.eprintln "  ==== TIER 2: the block at height 9 ===="
  IO.eprintln s!"  info  slotOf 9 = {Specie.RingModel.slotOf 3 h9}; the maturing coin's slot = {Specie.RefChainRegtestTip.tipInSlot}"
  -- the chain context
  have _ := covered129_holds
  IO.eprintln "  ok    covered129: kernel-proved (rfl) — the history reaches genesis"
  have _ := height_129
  IO.eprintln "  ok    height: rfl"
  step2 "chainOkB (shared with the tip; 9 links)"
    (fun _ => toString Specie.RefChainRegtestHistory.chainOkB)
  step2 "linkOkB 8 (the link Specie.Protocol.ValidBlock.prev at 9 reads)"
    (fun _ => toString (Specie.RefChainRegtestHistory.linkOkB 8))
  if hl : Specie.RefChainRegtestHistory.linkOkB 8 = true then
    have _ := p129_prev hl
    IO.eprintln "  ok    p129_prev APPLIED -- Specie.Protocol.ValidBlock.prev holds at 9"
  else IO.eprintln "  FAIL  the link from 9 to 8 is not true"
  if hco : Specie.RefChainRegtestHistory.chainOkB = true then
    have _ := chain129_of_chainOkB hco
    IO.eprintln "  ok    chain129_of_chainOkB APPLIED -- Specie.Protocol.ValidBlock.chain holds at 9"
  else IO.eprintln "  FAIL  chainOkB is false"
  -- pow at 9, general in the index
  step2 "powOkBAt 9" (fun _ => toString (powOkBAt 9))
  step2 "discrimination: an all-ZERO preimage does NOT meet header 9's target"
    (fun _ => toString (powTargetDiscriminatesAt 9))
  if hp : powOkBAt 9 = true then
    have _ := pow_of_powOkBAt 9 hp
    IO.eprintln "  ok    pow_of_powOkBAt APPLIED -- Specie.Protocol.ValidBlock.pow holds at 9"
  else IO.eprintln "  FAIL  header 9's work does not meet its own target"
  -- the EMPTY entering state, against header 8
  step2 "st129RootA (the EMPTY depth-30 ladder)"
    (fun _ => toString (powDigestBytesA st129RootA |>.take 4))
  step2 "empty state root == header 8's stateRoot"
    (fun _ => toString (decide (powDigestBytesA st129RootA = raw128.stateRoot)))
  if hs : powDigestBytesA st129RootA = raw128.stateRoot then
    have _ := p129_parent_state hs
    IO.eprintln "  ok    p129_parent_state APPLIED -- the state entering 9 is EMPTY and is header 8's"
  else IO.eprintln "  FAIL  the empty state root is not header 8's field"
  -- the ring entering 9, derived
  step2 "ring129_pop == the commitment the state receives"
    (fun _ => toString (decide (Specie.RingModel.ringPopM 3 ring129 h9 = [Specie.RefChainRegtestTip.tipInCommit])))
  step2 "ring129RootA (DENSE depth-3, slot 1 put back)"
    (fun _ => toString (powDigestBytesA ring129RootA |>.take 4))
  step2 "ring129 root == header 8's ringRoot"
    (fun _ => toString (decide (powDigestBytesA ring129RootA = raw128.ringRoot)))
  step2 "discrimination: ring129 root /= the TIP's ring root (slot 1 really differs)"
    (fun _ => toString (powDigestBytesA ring129RootA
                 != powDigestBytesA Specie.RefChainRegtestTip.tipRingRootA))
  if hr : powDigestBytesA ring129RootA = raw128.ringRoot then
    have _ := p129_parent_ring hr
    IO.eprintln "  ok    p129_parent_ring APPLIED -- Specie.Protocol.ValidBlock.parent_ring holds at 9"
  else IO.eprintln "  FAIL  the derived ring's root is not header 8's field"
  -- height 8's body
  IO.eprintln s!"  info  grandparent body bytes = {Specie.RefChainRegtestChain.grandparentBodyBytes.length}"
  step2 "gpWords (height 8's body re-encoded)" (fun _ => toString gpWords.length)
  step2 "gpDecoded (height 8): coinbase, matured, txs"
    (fun _ => toString (gpDecoded.map (fun d => (d.coinbase.length, d.maturedSlots, d.txs.length))))
  step2 "Htx.payloadRoot (height 8) == header 8's payloadRoot"
    (fun _ => toString (decide (Specie.Block.PowHeaderRel.digestWord raw128.payloadRoot
                 = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot gpWords)))
  -- the bridge
  step2 "headers 8 and 9 carry the SAME bridgeRoot bytes"
    (fun _ => toString (decide (raw128.bridgeRoot = raw129.bridgeRoot)))
  if hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
      (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
      (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
      = raw129.bridgeRoot then
    have _ := bridgeRoot_at Specie.RefChainPrim.Qprod 9 hbr
    IO.eprintln "  ok    bridgeRoot_at 9 APPLIED -- Specie.Protocol.ValidBlock.bridge_root holds at 9"
    if hbs : raw128.bridgeRoot = raw129.bridgeRoot then
      have _ := p129_parent_bridge Specie.RefChainPrim.Qprod hbs hbr
      IO.eprintln "  ok    p129_parent_bridge APPLIED -- Specie.Protocol.ValidBlock.parent_bridge holds at 9"
    else IO.eprintln "  FAIL  the two bridge roots differ"
  else IO.eprintln "  FAIL  the empty bridge root is not header 9's field"
  have _ := p129_bridge Specie.RefChainPrim.Qprod
  IO.eprintln "  ok    p129_bridge APPLIED -- Specie.Protocol.ValidBlock.bridge holds (empty tx list, corpus lemma)"
  IO.eprintln "  ==== done (9) ===="


/-- the body-dependent fields at 9, in their own definition for the same reason the tip's are split -/
def main129b : IO Unit := do
  IO.eprintln "  ---- the body-dependent fields at 9 ----"
  match hgd : gpDecoded with
  | none => IO.eprintln "  FAIL  height 8's body does not decode"
  | some gd =>
    let gpb := gpBodyOf gd
    IO.eprintln s!"  info  height 8 decoded: {gd.coinbase.length} coinbase, matured {gd.maturedSlots}, {gd.txs.length} tx"
    step2 "base_fee at 9 (reads height 8's body)"
      (fun _ => toString (decide (baseFeePropAt hdr129 hdr128 gpb)))
    if hgx : Specie.Block.PowHeaderRel.digestWord raw128.payloadRoot
               = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot gpWords then
      have _ := p129_parent_body gd hgx
      IO.eprintln "  ok    p129_parent_body APPLIED -- Specie.Protocol.ValidBlock.parent_body holds at 9"
    else IO.eprintln "  FAIL  height 8's payload root is not its header's"
    have _ := p129_parent_parses gd hgd
    IO.eprintln "  ok    p129_parent_parses APPLIED -- Specie.Protocol.ValidBlock.parent_parses holds at 9"
  match hd : Specie.RefChainRegtestTip.parentDecoded with
  | none => IO.eprintln "  FAIL  height 9's body does not decode"
  | some d =>
    let b := body129 d
    IO.eprintln s!"  info  height 9 decoded: {d.coinbase.length} coinbase, matured {d.maturedSlots}, {d.txs.length} tx"
    -- the header-only and body-decidable group
    step2 "version"    (fun _ => toString (decide (versionPropAt hdr129)))
    step2 "difficulty" (fun _ => toString (decide (difficultyPropAt hdr129 hdr128 anc129)))
    step2 "time"       (fun _ => toString (decide (timePropAt hdr129 anc129)))
    step2 "cb_amounts" (fun _ => toString (decide (cbAmountsPropAt b)))
    step2 "cb_emission" (fun _ => toString (decide (cbEmissionPropAt hdr129 b)))
    step2 "size"       (fun _ => toString (decide (sizePropAt b)))
    step2 "capacity"   (fun _ => toString (decide (capacityPropAt b)))
    step2 "no_reuse"   (fun _ => toString (decide (noReusePropAt b)))
    step2 "no_double_write" (fun _ => toString (decide (noDoubleWritePropAt b)))
    step2 "inserts_empty"   (fun _ => toString (decide (insertsEmptyPropAt st129 b)))
    IO.eprintln s!"  info  consumedSlots = {consumedSlots b}, writtenSlots = {writtenSlots b}"
    -- payload and parses are the TIP's parent obligations, reused
    if hpx : Specie.Block.PowHeaderRel.digestWord Specie.RefChainRegtestTip.parentRaw.payloadRoot
               = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot Specie.RefChainRegtestTip.parentWords then
      have _ := p129_payload d hpx
      IO.eprintln "  ok    p129_payload APPLIED -- Specie.Protocol.ValidBlock.payload holds at 9 (the tip's parent_body)"
    else IO.eprintln "  FAIL  height 9's payload root is not its header's"
    have _ := p129_parses d hd
    IO.eprintln "  ok    p129_parses APPLIED -- Specie.Protocol.ValidBlock.parses holds at 9"
    -- the coinbase
    have _ := p129_cb_salt d
    IO.eprintln "  ok    p129_cb_salt APPLIED -- Specie.Protocol.ValidBlock.cb_salt holds at 9 (by construction)"
    if hc1 : 1 ≤ d.coinbase.length then
      if hc2 : d.coinbase.length ≤ Specie.RefChainPrim.Qprod.MAXCB then
        have _ := p129_cb_count d hc1 hc2
        IO.eprintln "  ok    p129_cb_count APPLIED -- Specie.Protocol.ValidBlock.cb_count holds at 9"
      else IO.eprintln "  FAIL  height 9's coinbase exceeds MAXCB"
    else IO.eprintln "  FAIL  height 9's coinbase is empty"
    if hone : d.coinbase.length = 1 then
      step2 "cb_leaves at 9" (fun _ => toString (decide (cbLeavesProp129 d)))
      if hcl : cbLeavesProp129 d then
        have _ := p129_cb_leaves d hone hcl
        IO.eprintln "  ok    p129_cb_leaves APPLIED -- Specie.Protocol.ValidBlock.cb_leaves holds at 9"
      else IO.eprintln "  FAIL  the coinbase commitment IS zero"
      step2 "the coinbase commitment IS slot 1 of the exported ring"
        (fun _ => toString (decide (ringPushMatchesProp d)))
      step2 "the exported ring slot 1 is a singleton"
        (fun _ => toString (decide ringSlotSingletonProp))
      if hm : ringPushMatchesProp d then
      if hsg : ringSlotSingletonProp then
        have _ := p129_ring d hone hm hsg
        IO.eprintln "  ok    p129_ring APPLIED -- Specie.Protocol.ValidBlock.ring holds at 9"
      else IO.eprintln "  FAIL  ring slot 1 is not a singleton"
      else IO.eprintln "  FAIL  the coinbase commitment is not ring slot 1"
    else IO.eprintln "  FAIL  height 9's coinbase is not a single output"
    -- matured_from_ring, next_state, state_root, execution_root
    step2 "maturedIsTipProp (the matured pair IS the tip state's)"
      (fun _ => toString (decide (maturedIsTipProp d)))
    step2 "matured length == the ring pop's length"
      (fun _ => toString (decide (d.maturedSlots.length = (Specie.RingModel.ringPopM 3 ring129 h9).length)))
    if hlen : d.maturedSlots.length = (Specie.RingModel.ringPopM 3 ring129 h9).length then
      have _ := p129_matured_from_ring d hlen
      IO.eprintln "  ok    p129_matured_from_ring APPLIED -- the coin came from the RING's pop"
    else IO.eprintln "  FAIL  the matured slots and the ring pop differ in length"
    if hrs : powDigestBytesA Specie.RefChainRegtestTip.tipStateRootA = Specie.RefChainRegtestTip.parentRaw.stateRoot then
      have _ := p129_state_root hrs
      IO.eprintln "  ok    p129_state_root APPLIED -- Specie.Protocol.ValidBlock.state_root holds at 9 (= the tip's parent_state)"
    else IO.eprintln "  FAIL  the post state's root is not header 9's field"
    if hrr : powDigestBytesA Specie.RefChainRegtestTip.tipRingRootA = Specie.RefChainRegtestTip.parentRaw.ringRoot then
      have _ := p129_ring_root hrr
      IO.eprintln "  ok    p129_ring_root APPLIED -- Specie.Protocol.ValidBlock.ring_root holds at 9 (= the tip's parent_ring)"
    else IO.eprintln "  FAIL  the post-push ring root is not header 9's field"
    step2 "execution_root at 9: the ONE-op fold"
      (fun _ => toString (powDigestBytesA (exec129A Specie.RefChainRegtestTip.tipInSlot
                   (toA12 Specie.RefChainRegtestTip.tipInCommit)) |>.take 4))
    step2 "execution_root at 9 == header 9's field (ZERO before the re-mine)"
      (fun _ => toString (decide (powDigestBytesA (exec129A Specie.RefChainRegtestTip.tipInSlot
                   (toA12 Specie.RefChainRegtestTip.tipInCommit)) = raw129.executionRoot)))
    if hex : powDigestBytesA (exec129A Specie.RefChainRegtestTip.tipInSlot
                 (toA12 Specie.RefChainRegtestTip.tipInCommit)) = raw129.executionRoot then
      have _ := p129_execution_root Specie.RefChainRegtestTip.tipInSlot
        (holds_toA12 Specie.RefChainRegtestTip.tipInCommit) hex
      IO.eprintln "  ok    p129_execution_root APPLIED -- Specie.Protocol.ValidBlock.execution_root holds at 9"
    else IO.eprintln "  FAIL  the one-op fold is not header 9's executionRoot"
    -- THE COMPOSITION
    match htx : d.txs with
    | [] =>
      match hrel : d.releases with
      | [] =>
        have _ := p129_tx_fields_vacuous Specie.RefChainPrim.Qprod
          (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ) d htx
        IO.eprintln "  ok    p129_tx_fields_vacuous APPLIED -- Specie.Protocol.ValidBlock.txs holds at 9 (no txs)"
        have _ := p129_release_fields_vacuous Specie.RefChainPrim.Qprod
          Specie.Machines.BridgeModel.genesisBridge (fun _ _ => True) d hrel
        IO.eprintln "  ok    p129_release_fields_vacuous APPLIED -- the three release fields hold at 9"
        if hmt : maturedIsTipProp d then
          have _ := p129_next_state d htx hrel hmt
          IO.eprintln "  ok    p129_next_state APPLIED -- Specie.Protocol.ValidBlock.next_state holds, and it IS tipState"
          have _ := p129_opTable_fold d htx hrel hmt
          IO.eprintln "  ok    p129_opTable_fold APPLIED -- the table IS the one matured leaf"
          if hln : d.maturedSlots.length = (Specie.RingModel.ringPopM 3 ring129 h9).length then
            have _ := tip_entering_state_is_derived d htx hrel hmt hln
            IO.eprintln "  ****  tip_entering_state_is_derived APPLIED"
            IO.eprintln "        the tip's entering state IS the post state of height 9, and the"
            IO.eprintln "        commitment it wrote IS the ring's own pop. Tier 2 holds."
          else IO.eprintln "  FAIL  matured length"
        else IO.eprintln "  FAIL  the matured pair is not the tip state's"
      | _ => IO.eprintln "  info  height 9 carries releases"
    | _ => IO.eprintln "  info  height 9 carries transactions"
  IO.eprintln "  ==== done (9, bodies) ===="

end Specie.RefChainRegtestBlock9


namespace Specie.RefChainRegtestUniform
open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.PowEval Specie.BridgeEval
open Specie.DigEval (toA12 holds_toA12 Holds)
open Specie.RingModel (ringPopM slotOf)

def stepV (name : String) (act : Unit → String) : IO Unit := do
  IO.eprintln s!"  .... {name}"
  let t0 ← IO.monoNanosNow
  let r := act ()
  let t1 ← IO.monoNanosNow
  IO.eprintln s!"  done  {name}  [{(t1 - t0) / 1000000}ms]  -> {r}"

def RA : Specie.Machines.BridgeModel.BridgeM → Release → Prop :=
  Specie.Machines.BridgeModel.ReleaseAcceptedM Specie.RefChainPrim.Qprod Specie.RefChainPrim.H (fun _ _ => True)

def main129V : IO Unit := do
  IO.eprintln "  ==== elaboration finished (tier 3, the 9 step) ===="
  match hd : Specie.RefChainRegtestTip.parentDecoded with
  | none => IO.eprintln "  FAIL  height 9's body does not decode"
  | some d =>
    match hgp : Specie.RefChainRegtestBlock9.gpDecoded with
    | none => IO.eprintln "  FAIL  height 8's body does not decode"
    | some gpd =>
      stepV "facts129 (the whole decidable bundle at 9)"
        (fun _ => toString (decide (facts129 d gpd)))
      stepV "powOkBAt 9" (fun _ => toString (Specie.RefChainRegtestBlock9.powOkBAt 9))
      stepV "st129RootA == header 8's stateRoot"
        (fun _ => toString (decide (powDigestBytesA Specie.RefChainRegtestBlock9.st129RootA
                     = Specie.RefChainRegtestBlock9.raw128.stateRoot)))
      stepV "ring129RootA == header 8's ringRoot"
        (fun _ => toString (decide (powDigestBytesA Specie.RefChainRegtestBlock9.ring129RootA
                     = Specie.RefChainRegtestBlock9.raw128.ringRoot)))
      stepV "tipStateRootA == header 9's stateRoot"
        (fun _ => toString (decide (powDigestBytesA Specie.RefChainRegtestTip.tipStateRootA
                     = Specie.RefChainRegtestTip.parentRaw.stateRoot)))
      stepV "tipRingRootA == header 9's ringRoot"
        (fun _ => toString (decide (powDigestBytesA Specie.RefChainRegtestTip.tipRingRootA
                     = Specie.RefChainRegtestTip.parentRaw.ringRoot)))
      stepV "exec129A == header 9's executionRoot"
        (fun _ => toString (decide (powDigestBytesA (Specie.RefChainRegtestBlock9.exec129A
                     Specie.RefChainRegtestTip.tipInSlot (toA12 Specie.RefChainRegtestTip.tipInCommit))
                     = Specie.RefChainRegtestBlock9.raw129.executionRoot)))
      stepV "bridgeRootA == header 9's bridgeRoot"
        (fun _ => toString (decide (powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
                     (registryRootS Specie.RefChainPrim.Qprod
                       [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
                     (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
                     = Specie.RefChainRegtestBlock9.raw129.bridgeRoot)))
      stepV "ringAt129_eq_ring129B (the recursive ring at 9)"
        (fun _ => toString ringAt129_eq_ring129B)
      stepV "accOkB at parent height 8" (fun _ => toString
        (accOkB (accGroups 8) workGroups (accGroups 9) 0 0))
      match htx : d.txs with
      | t :: ts => IO.eprintln s!"  info  height 9 carries {(t :: ts).length} transactions"
      | [] =>
        match hrel : d.releases with
        | r :: rs => IO.eprintln s!"  info  height 9 carries {(r :: rs).length} releases"
        | [] =>
          if hF : facts129 d gpd then
          if hp : Specie.RefChainRegtestBlock9.powOkBAt 9 = true then
          if hst : powDigestBytesA Specie.RefChainRegtestBlock9.st129RootA
                     = Specie.RefChainRegtestBlock9.raw128.stateRoot then
          if hrg : powDigestBytesA Specie.RefChainRegtestBlock9.ring129RootA
                     = Specie.RefChainRegtestBlock9.raw128.ringRoot then
          if hsr : powDigestBytesA Specie.RefChainRegtestTip.tipStateRootA
                     = Specie.RefChainRegtestTip.parentRaw.stateRoot then
          if hrr : powDigestBytesA Specie.RefChainRegtestTip.tipRingRootA
                     = Specie.RefChainRegtestTip.parentRaw.ringRoot then
          if hex : powDigestBytesA (Specie.RefChainRegtestBlock9.exec129A Specie.RefChainRegtestTip.tipInSlot
                     (toA12 Specie.RefChainRegtestTip.tipInCommit))
                     = Specie.RefChainRegtestBlock9.raw129.executionRoot then
          if hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
                     (registryRootS Specie.RefChainPrim.Qprod
                       [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
                     (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
                     = Specie.RefChainRegtestBlock9.raw129.bridgeRoot then
            have _ := valid_block_129 RA d gpd hd hgp htx hrel hF hp hst hrg hsr hrr hex hbr
            IO.eprintln "  ****  valid_block_129 APPLIED"
            IO.eprintln "        ALL FORTY ValidBlock fields at height 9 as ONE STRUCTURE —"
            IO.eprintln "        the block that matures the first coinbase, which is NOT uniform."
            stepV "targetOfNBits on header 9"
              (fun _ => toString (Specie.Machines.PowSpec.targetOfNBits
                 Specie.RefChainRegtestBlock9.hdr129.nBits.toNat))
            match hT : Specie.Machines.PowSpec.targetOfNBits Specie.RefChainRegtestBlock9.hdr129.nBits.toNat with
            | none => IO.eprintln "  FAIL  header 9's nBits does not decode"
            | some Tgt =>
              if hnb : 0 ≤ Specie.RefChainRegtestBlock9.hdr129.nBits then
              if hw : Specie.Machines.WorkSpec.ofGroups workGroups
                        = Specie.Machines.WorkSpec.workFromTarget Tgt then
              if hac : accOkB (accGroups 8) workGroups (accGroups 9) 0 0 = true then
              if hrb : ringAt129_eq_ring129B = true then
              if hmc : Specie.RefChainPrim.Qprod.MAXCB = 2 then
                have _ := chained_129 Tgt
                  Specie.Protocol.SupplyLedger.genesisLedger (fun _ => []) RA
                  d gpd hd hgp htx hrel hF hp hst hrg hsr hrr hex hbr hrb hnb hT hw hac hmc
                IO.eprintln "  ****  chained_129 APPLIED"
                IO.eprintln "        a `Chained` STEP over height 9, ending at the tip's entering"
                IO.eprintln "        state as a TERM — tipState, not a state with the same root."
                -- THE SWEEP IS NOT RUN HERE. `runOkB Tgt 0 8` is timed in timings.tsv and `lake env lean
                -- --run` memoises nothing across two evaluations, so a second `if hfull` in this file
                -- would pay for it twice. The driver owns the ONE evaluation and applies both
                -- `chained_to_129` and `chained_to_tip` under it.
              else IO.eprintln "  FAIL  MAXCB is not 2"
              else IO.eprintln "  FAIL  ringAt 9 differs from ring129"
              else IO.eprintln "  FAIL  the accumulator does not close at 8"
              else IO.eprintln "  FAIL  the work groups are not this target's work"
              else IO.eprintln "  FAIL  header 9's nBits is negative"
          else IO.eprintln "  FAIL  the bridge root is not header 9's"
          else IO.eprintln "  FAIL  the one-op fold is not header 9's executionRoot"
          else IO.eprintln "  FAIL  tipRingRootA is not header 9's ringRoot"
          else IO.eprintln "  FAIL  tipStateRootA is not header 9's stateRoot"
          else IO.eprintln "  FAIL  ring129RootA is not header 8's ringRoot"
          else IO.eprintln "  FAIL  st129RootA is not header 8's stateRoot"
          else IO.eprintln "  FAIL  powOkBAt 9 is false"
          else IO.eprintln "  FAIL  the facts129 bundle does not hold"
  IO.eprintln "  ==== done (tier 3, the 9 step) ===="

def main130V : IO Unit := do
  IO.eprintln "  ==== the tip as a STRUCTURE (10) ===="
  match hd : Specie.RefChainRegtestTip.tipDecoded with
  | none => IO.eprintln "  FAIL  the tip's body does not decode"
  | some d =>
    match hpd : Specie.RefChainRegtestTip.parentDecoded with
    | none => IO.eprintln "  FAIL  height 9's body does not decode"
    | some pd =>
      stepV "facts130 (the header/body bundle at the tip)"
        (fun _ => toString (decide (facts130 d pd)))
      stepV "powOkB (the tip's own work against its own target)"
        (fun _ => toString Specie.RefChainRegtestTip.powOkB)
      match htx : d.txs with
      | [] => IO.eprintln "  FAIL  the tip carries no transaction"
      | [tx] =>
        match hin : tx.inputs with
        | [i0] =>
          match hout : tx.outputs with
          | [o1, o2] =>
            match hmat : (Specie.RefChainRegtestTip.tipBodyOf d).matured with
            | [m] =>
              match hrel : d.releases with
              | [] =>
                match hsp : tx.kind with
                | Kind.spend =>
                  stepV "txFacts130 (the nine facts about the ONE transaction)"
                    (fun _ => toString (decide (txFacts130 tx i0)))
                  stepV "the spent commitment is not ZERO"
                    (fun _ => toString (decide (Specie.RefChainRegtestTip.tipInCommit ≠ ZERO)))
                  stepV "tipRingNextRootA == header 10's ringRoot"
                    (fun _ => toString (decide (powDigestBytesA
                       (Specie.RefChainRegtestTip.tipRingNextRootA d)
                       = (Specie.RefChainRegtestHistory.rawAt 10).ringRoot)))
                  stepV "tipStateNextRootA == header 10's stateRoot"
                    (fun _ => toString (decide (powDigestBytesA
                       (Specie.RefChainRegtestTip.tipStateNextRootA o1.slot o2.slot m.2
                         (Specie.DigEval.commitA o1.coin)
                         (Specie.DigEval.commitA o2.coin) m.1)
                       = (Specie.RefChainRegtestHistory.rawAt 10).stateRoot)))
                  stepV "tipExecA == header 10's executionRoot"
                    (fun _ => toString (decide (powDigestBytesA
                       (Specie.RefChainRegtestTip.tipExecA m.2 i0.slot o1.slot o2.slot (toA12 m.1)
                         (Specie.DigEval.commitA i0.coin)
                         (Specie.DigEval.commitA o1.coin)
                         (Specie.DigEval.commitA o2.coin))
                       = (Specie.RefChainRegtestHistory.rawAt 10).executionRoot)))
                  if hisl : i0.slot = Specie.RefChainRegtestTip.tipInSlot then
                  if hF : facts130 d pd then
                  if hT : txFacts130 tx i0 then
                  if hp : Specie.RefChainRegtestTip.powOkB = true then
                  if hps : powDigestBytesA Specie.RefChainRegtestTip.tipStateRootA
                             = Specie.RefChainRegtestTip.parentRaw.stateRoot then
                  if hpr : powDigestBytesA Specie.RefChainRegtestTip.tipRingRootA
                             = Specie.RefChainRegtestTip.parentRaw.ringRoot then
                  if hrr : powDigestBytesA (Specie.RefChainRegtestTip.tipRingNextRootA d)
                             = (Specie.RefChainRegtestHistory.rawAt 10).ringRoot then
                  if hsr : powDigestBytesA (Specie.RefChainRegtestTip.tipStateNextRootA o1.slot o2.slot m.2
                             (Specie.DigEval.commitA o1.coin)
                             (Specie.DigEval.commitA o2.coin) m.1)
                             = (Specie.RefChainRegtestHistory.rawAt 10).stateRoot then
                  if hex : powDigestBytesA (Specie.RefChainRegtestTip.tipExecA m.2 i0.slot o1.slot o2.slot
                             (toA12 m.1) (Specie.DigEval.commitA i0.coin)
                             (Specie.DigEval.commitA o1.coin)
                             (Specie.DigEval.commitA o2.coin))
                             = (Specie.RefChainRegtestHistory.rawAt 10).executionRoot then
                  if hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
                             (registryRootS Specie.RefChainPrim.Qprod
                               [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
                             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30)
                             (toA12 ZERO)) = (Specie.RefChainRegtestHistory.rawAt 10).bridgeRoot then
                  if hnz : Specie.RefChainRegtestTip.tipInCommit ≠ ZERO then
                    have _ := valid_block_130 RA d pd tx i0 o1 o2 m.1 m.2 hd hpd htx hrel hin
                      hout hmat hsp hisl hF hT hp hps hpr hrr hsr hex hbr
                    IO.eprintln "  ****  valid_block_130 APPLIED"
                    IO.eprintln "        ALL FORTY ValidBlock fields at the TIP as ONE"
                    IO.eprintln "        STRUCTURE, over a real transaction."
                    stepV "completeFacts130 (the facts completeness_130 assumes about the decoded tip)"
                      (fun _ => toString (decide (Specie.RefChainRegtestCompleteTip.completeFacts130 d pd tx i0 o1 o2 m.1 m.2)))
                    stepV "coinsCheckB (heights 1..129: one coinbase, its push is the exported commitment, its coin is canonical)"
                      (fun _ => toString Specie.RefChainRegtestCompleteTip.coinsCheckB)
                    if hcf : Specie.RefChainRegtestCompleteTip.completeFacts130 d pd tx i0 o1 o2 m.1 m.2 then
                    if hcc : Specie.RefChainRegtestCompleteTip.coinsCheckB = true then
                    if hr130 : Specie.RefChainRegtestUniform.ringAt130_eq_tipRingB = true then
                      have _ := Specie.RefChainRegtestCompleteTip.completeness_130_at RA d pd tx i0 o1 o2 m.1 m.2 hd hpd htx
                        hrel hin hout hmat hsp hisl hF hT hp hps hpr hrr hsr hex hbr hcf hcc hr130
                      IO.eprintln "  ****  completeness_130 APPLIED"
                      IO.eprintln "        the completeness theorem at the TIP, over a real transaction: BC TC hSig"
                      IO.eprintln "        hst carry content, not vacuity."
                    else IO.eprintln "  FAIL  ringAt 10 is not the exported ring"
                    else IO.eprintln "  FAIL  coinsCheckB did not hold"
                    else IO.eprintln "  FAIL  completeFacts130 did not hold"
                    stepV "completeFacts130 REJECTS an expiry past 2^32-1"
                      (fun _ => toString (decide (¬ Specie.RefChainRegtestCompleteTip.completeFacts130 d pd
                        { tx with expiry := 4294967296 } i0 o1 o2 m.1 m.2)))
                    stepV "completeFacts130 REJECTS a matured slot past 2^30"
                      (fun _ => toString (decide (¬ Specie.RefChainRegtestCompleteTip.completeFacts130 d pd tx i0 o1 o2 m.1
                        1073741824)))
                    stepV "completeFacts130 REJECTS a non-canonical input owner"
                      (fun _ => toString (decide (¬ Specie.RefChainRegtestCompleteTip.completeFacts130 d pd tx
                        { i0 with coin := { i0.coin with owner := fun _ => 2130706433 } } o1 o2 m.1 m.2)))
                    stepV "completeFacts130 REJECTS a non-canonical matured word"
                      (fun _ => toString (decide (¬ Specie.RefChainRegtestCompleteTip.completeFacts130 d pd tx i0 o1 o2
                        (fun _ => 2130706433) m.2)))
                    stepV "completeFacts130 REJECTS a non-canonical signature word"
                      (fun _ => toString (decide (¬ Specie.RefChainRegtestCompleteTip.completeFacts130 d pd tx
                        { i0 with sig := { i0.sig with words := [2130706433] } } o1 o2 m.1 m.2)))
                    have _ := tip_input_commit_ne_zero tx i0 hin hisl hT.2.1 hnz
                    IO.eprintln "  ok    tip_input_commit_ne_zero APPLIED -- Chained's hinz at the tip"
                    match hT2 : Specie.Machines.PowSpec.targetOfNBits Specie.RefChainRegtestTip.tipHdr.nBits.toNat with
                    | none => IO.eprintln "  FAIL  header 10's nBits does not decode"
                    | some Tgt =>
                      if hnb : 0 ≤ Specie.RefChainRegtestTip.tipHdr.nBits then
                      if hw : Specie.Machines.WorkSpec.ofGroups workGroups
                                = Specie.Machines.WorkSpec.workFromTarget Tgt then
                      if hac : accOkB (accGroups 9) workGroups (accGroups 10) 0 0 = true then
                      if hmc : Specie.RefChainPrim.Qprod.MAXCB = 2 then
                        have hsa := spendsAgree_empty_ledger (Specie.RefChainRegtestTip.tipBodyOf d).txs tx
                          (by show d.txs = [tx]; exact htx)
                        have _ := chained_130 Tgt
                          Specie.Protocol.SupplyLedger.genesisLedger (fun _ => []) RA
                          d pd tx i0 o1 o2 m.1 m.2 hd hpd htx hrel hin hout hmat hsp hisl
                          hF hT hp hps hpr hrr hsr hex hbr hnz hsa hnb hT2 hw hac hmc
                        IO.eprintln "  ****  chained_130 APPLIED"
                        IO.eprintln "        a `Chained` STEP over the TIP — a real spend, its"
                        IO.eprintln "        signature verified at the owner the chain paid."
                      else IO.eprintln "  FAIL  MAXCB is not 2"
                      else IO.eprintln "  FAIL  the accumulator does not close at 9"
                      else IO.eprintln "  FAIL  the work groups are not this target's work"
                      else IO.eprintln "  FAIL  header 10's nBits is negative"
                  else IO.eprintln "  FAIL  the spent commitment IS ZERO"
                  else IO.eprintln "  FAIL  the bridge root is not header 10's"
                  else IO.eprintln "  FAIL  the op fold is not header 10's executionRoot"
                  else IO.eprintln "  FAIL  the post state root is not header 10's"
                  else IO.eprintln "  FAIL  the post ring root is not header 10's"
                  else IO.eprintln "  FAIL  tipRingRootA is not header 9's ringRoot"
                  else IO.eprintln "  FAIL  tipStateRootA is not header 9's stateRoot"
                  else IO.eprintln "  FAIL  powOkB is false"
                  else IO.eprintln "  FAIL  txFacts130 does not hold"
                  else IO.eprintln "  FAIL  facts130 does not hold"
                  else IO.eprintln "  FAIL  the input's slot is not the entering state's"
                | _ => IO.eprintln "  info  the tip's tx is not a spend"
              | _ :: _ => IO.eprintln "  info  the tip carries releases"
            | _ => IO.eprintln "  info  the matured list is not a singleton"
          | _ => IO.eprintln "  info  the tx does not have exactly two outputs"
        | _ => IO.eprintln "  info  the tx does not have exactly one input"
      | _ :: _ :: _ => IO.eprintln "  info  the tip has more than one tx"
  IO.eprintln "  ==== done (the tip as a structure) ===="

def main93 : IO Unit := do
  IO.eprintln "  ==== genesis to the tip (the ledger, named) ===="
  stepV "slotsOkB (slot 1 is written at height 1 and at no height 2..128)"
    (fun _ => toString slotsOkB)
  match hcb1 : (bodyAtD 1).coinbase with
  | [c1] =>
    IO.eprintln s!"  info  height 1's coinbase amount = {c1.amount}"
    match hd : Specie.RefChainRegtestTip.parentDecoded with
    | none => IO.eprintln "  FAIL  height 9's body does not decode"
    | some d =>
      match hgp : Specie.RefChainRegtestBlock9.gpDecoded with
      | none => IO.eprintln "  FAIL  height 8's body does not decode"
      | some gpd =>
        match hdT : Specie.RefChainRegtestTip.tipDecoded with
        | none => IO.eprintln "  FAIL  the tip's body does not decode"
        | some dT =>
          match htxT : dT.txs with
          | [tx] =>
            match hinT : tx.inputs with
            | [i0] =>
              IO.eprintln s!"  info  the tip's input claims amount = {i0.coin.amount}"
              stepV "the minted amount == the amount the tip's input claims"
                (fun _ => toString (decide (c1.amount = i0.coin.amount)))
              match houtT : tx.outputs with
              | [o1, o2] =>
                match hmatT : (Specie.RefChainRegtestTip.tipBodyOf dT).matured with
                | [m] =>
                  match hrelT : dT.releases with
                  | [] =>
                    match hspendT : tx.kind with
                    | Kind.spend =>
                      match htx : d.txs with
                      | [] =>
                        match hrel : d.releases with
                        | [] =>
                          -- the 9 body's shape, which the ledger argument reads
                          stepV "the 9 body matures exactly the tip's entering pair"
                            (fun _ => toString (decide
                              ((Specie.RefChainRegtestBlock9.body129 d).matured
                                = [(Specie.RefChainRegtestTip.tipInCommit, Specie.RefChainRegtestTip.tipInSlot)])))
                          if hm129 : (Specie.RefChainRegtestBlock9.body129 d).matured
                               = [(Specie.RefChainRegtestTip.tipInCommit, Specie.RefChainRegtestTip.tipInSlot)] then
                          if hs : slotsOkB = true then
                          if hamt : c1.amount = i0.coin.amount then
                          if hF : facts129 d gpd then
                          if hFT : facts130 dT d then
                          if hT : txFacts130 tx i0 then
                          if hp : Specie.RefChainRegtestBlock9.powOkBAt 9 = true then
                          if hpT : Specie.RefChainRegtestTip.powOkB = true then
                          if hst : powDigestBytesA Specie.RefChainRegtestBlock9.st129RootA
                                     = Specie.RefChainRegtestBlock9.raw128.stateRoot then
                          if hrg : powDigestBytesA Specie.RefChainRegtestBlock9.ring129RootA
                                     = Specie.RefChainRegtestBlock9.raw128.ringRoot then
                          if hsr : powDigestBytesA Specie.RefChainRegtestTip.tipStateRootA
                                     = Specie.RefChainRegtestTip.parentRaw.stateRoot then
                          if hrr : powDigestBytesA Specie.RefChainRegtestTip.tipRingRootA
                                     = Specie.RefChainRegtestTip.parentRaw.ringRoot then
                          if hex : powDigestBytesA (Specie.RefChainRegtestBlock9.exec129A
                                     Specie.RefChainRegtestTip.tipInSlot
                                     (toA12 Specie.RefChainRegtestTip.tipInCommit))
                                     = Specie.RefChainRegtestBlock9.raw129.executionRoot then
                          if hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
                                     (registryRootS Specie.RefChainPrim.Qprod
                                       [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
                                     (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30)
                                     (toA12 ZERO))
                                     = Specie.RefChainRegtestBlock9.raw129.bridgeRoot then
                          if hrrT : powDigestBytesA (Specie.RefChainRegtestTip.tipRingNextRootA dT)
                                      = (Specie.RefChainRegtestHistory.rawAt 10).ringRoot then
                          if hsrT : powDigestBytesA (Specie.RefChainRegtestTip.tipStateNextRootA
                                      o1.slot o2.slot m.2
                                      (Specie.DigEval.commitA o1.coin)
                                      (Specie.DigEval.commitA o2.coin) m.1)
                                      = (Specie.RefChainRegtestHistory.rawAt 10).stateRoot then
                          if hexT : powDigestBytesA (Specie.RefChainRegtestTip.tipExecA m.2 i0.slot
                                      o1.slot o2.slot (toA12 m.1)
                                      (Specie.DigEval.commitA i0.coin)
                                      (Specie.DigEval.commitA o1.coin)
                                      (Specie.DigEval.commitA o2.coin))
                                      = (Specie.RefChainRegtestHistory.rawAt 10).executionRoot then
                          if hbrT : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
                                      (registryRootS Specie.RefChainPrim.Qprod
                                        [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
                                      (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30)
                                      (toA12 ZERO))
                                      = (Specie.RefChainRegtestHistory.rawAt 10).bridgeRoot then
                          if hnzT : Specie.RefChainRegtestTip.tipInCommit ≠ ZERO then
                          if hrb : ringAt129_eq_ring129B = true then
                          if hisl : i0.slot = Specie.RefChainRegtestTip.tipInSlot then
                          if hmc : Specie.RefChainPrim.Qprod.MAXCB = 2 then
                            match hT1 : Specie.Machines.PowSpec.targetOfNBits
                                Specie.RefChainRegtestBlock9.hdr129.nBits.toNat with
                            | none => IO.eprintln "  FAIL  header 9's nBits does not decode"
                            | some Tgt =>
                              if hnb : 0 ≤ Specie.RefChainRegtestBlock9.hdr129.nBits then
                              if hnbT : 0 ≤ Specie.RefChainRegtestTip.tipHdr.nBits then
                              if hdecT : Specie.Machines.PowSpec.targetOfNBits
                                   Specie.RefChainRegtestTip.tipHdr.nBits.toNat = some Tgt then
                              if hw : Specie.Machines.WorkSpec.ofGroups workGroups
                                        = Specie.Machines.WorkSpec.workFromTarget Tgt then
                              if hac : accOkB (accGroups 8) workGroups (accGroups 9) 0 0
                                         = true then
                              if hacT : accOkB (accGroups 9) workGroups (accGroups 10) 0 0
                                          = true then
                              if hggp : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainRegtestBlock9.gpBodyOf gpd) = true then
                              if hg129 : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainRegtestBlock9.body129 d) = true then
                              if hg130 : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainRegtestTip.tipBodyOf dT) = true then
                                if (← IO.getEnv "FULL_SWEEP") == some "1" then
                                  IO.eprintln "  ---- the composed run: genesis to the TIP (wall in timings.tsv) ----"
                                  IO.eprintln "        ONE evaluation of runOkB Tgt 0 8; both"
                                  IO.eprintln "        compositions are applied under it."
                                  if hfull : runOkB Tgt 0 8 = true then
                                    have _ := chained_to_129 Tgt
                                      Specie.Protocol.SupplyLedger.genesisLedger (fun _ => []) RA
                                      hfull d gpd hd hgp htx hrel hF hp hst hrg hsr hrr hex hbr
                                      hrb hnb hT1 hw hac hmc hg129 hggp
                                    IO.eprintln "  ####  chained_to_129 APPLIED — 9 BLOCKS, GENESIS TO HEIGHT 9"
                                    have _ := chained_to_tip Tgt RA hfull hs d gpd hd hgp htx hrel
                                      hF hp hst hrg hsr hrr hex hbr hrb hnb hT1 hw hac hmc
                                      c1 hcb1
                                      (by show d.txs = []; exact htx)
                                      (by show d.releases = []; exact hrel) hm129
                                      dT tx i0 o1 o2 m.1 m.2 hdT htxT hrelT hinT houtT hmatT
                                      hspendT hisl hFT hT hpT hrrT hsrT hexT hbrT hnzT hnbT
                                      hdecT hacT hamt hggp hg129 hg130
                                    IO.eprintln "  ####  chained_to_tip APPLIED"
                                    IO.eprintln "        10 BLOCKS, GENESIS TO THE TIP, with the"
                                    IO.eprintln "        ledger NAMED and SpendsAgree DISCHARGED."
                                  else IO.eprintln "  FAIL  the 8-height run does not close"
                                else IO.eprintln "  SKIP  the composed run (set FULL_SWEEP=1)"
                              else IO.eprintln "  FAIL  the production decoder's gate fails on the tip body"
                              else IO.eprintln "  FAIL  the production decoder's gate fails on the height-9 body"
                              else IO.eprintln "  FAIL  the production decoder's gate fails on the height-8 body"
                              else IO.eprintln "  FAIL  the accumulator does not close at 9"
                              else IO.eprintln "  FAIL  the accumulator does not close at 8"
                              else IO.eprintln "  FAIL  the work groups are not this target's work"
                              else IO.eprintln "  FAIL  header 10's target differs from header 9's"
                              else IO.eprintln "  FAIL  header 10's nBits is negative"
                              else IO.eprintln "  FAIL  header 9's nBits is negative"
                          else IO.eprintln "  FAIL  MAXCB is not 2"
                          else IO.eprintln "  FAIL  the input's slot is not the entering state's"
                          else IO.eprintln "  FAIL  ringAt 9 differs from ring129"
                          else IO.eprintln "  FAIL  the spent commitment IS ZERO"
                          else IO.eprintln "  FAIL  the bridge root is not header 10's"
                          else IO.eprintln "  FAIL  the op fold is not header 10's executionRoot"
                          else IO.eprintln "  FAIL  the post state root is not header 10's"
                          else IO.eprintln "  FAIL  the post ring root is not header 10's"
                          else IO.eprintln "  FAIL  the bridge root is not header 9's"
                          else IO.eprintln "  FAIL  the one-op fold is not header 9's"
                          else IO.eprintln "  FAIL  tipRingRootA is not header 9's ringRoot"
                          else IO.eprintln "  FAIL  tipStateRootA is not header 9's stateRoot"
                          else IO.eprintln "  FAIL  ring129RootA is not header 8's ringRoot"
                          else IO.eprintln "  FAIL  st129RootA is not header 8's stateRoot"
                          else IO.eprintln "  FAIL  powOkB is false"
                          else IO.eprintln "  FAIL  powOkBAt 9 is false"
                          else IO.eprintln "  FAIL  txFacts130 does not hold"
                          else IO.eprintln "  FAIL  facts130 does not hold"
                          else IO.eprintln "  FAIL  facts129 does not hold"
                          else IO.eprintln "  FAIL  the minted amount is NOT the claimed amount"
                          else IO.eprintln "  FAIL  slotsOkB is false"
                          else IO.eprintln "  FAIL  the 9 body does not mature the tip's pair"
                        | _ :: _ => IO.eprintln "  info  height 9 carries releases"
                      | _ :: _ => IO.eprintln "  info  height 9 carries transactions"
                    | _ => IO.eprintln "  info  the tip's tx is not a spend"
                  | _ :: _ => IO.eprintln "  info  the tip carries releases"
                | _ => IO.eprintln "  info  the matured list is not a singleton"
              | _ => IO.eprintln "  info  the tx does not have exactly two outputs"
            | _ => IO.eprintln "  info  the tx does not have exactly one input"
          | _ => IO.eprintln "  info  the tip does not have exactly one tx"
  | _ => IO.eprintln "  FAIL  height 1's coinbase is not a single output"
  IO.eprintln "  ==== done (genesis to the tip) ===="

end Specie.RefChainRegtestUniform

def main : IO Unit := do
  Specie.RefChainRegtestTip.tipMain
  Specie.RefChainRegtestTip.tipMainB
  Specie.RefChainRegtestBlock9.main129
  Specie.RefChainRegtestBlock9.main129b
  Specie.RefChainRegtestUniform.main129V
  Specie.RefChainRegtestUniform.main130V
  Specie.RefChainRegtestUniform.main93
EOF_DRIVER

TIER3=(
  "valid_block_129=valid_block_129 APPLIED"
  "chained_129=chained_129 APPLIED"
  "valid_block_130=valid_block_130 APPLIED"
  "chained_130=chained_130 APPLIED"
  "hinz_at_the_tip=tip_input_commit_ne_zero APPLIED"
  "completeness_130=completeness_130 APPLIED"
)
T3STEP=(
  "completeFacts130 REJECTS an expiry past 2^32-1"
  "completeFacts130 REJECTS a matured slot past 2^30"
  "completeFacts130 REJECTS a non-canonical input owner"
  "completeFacts130 REJECTS a non-canonical matured word"
  "completeFacts130 REJECTS a non-canonical signature word"
  "facts129 (the whole decidable bundle at 9)"
  "facts130 (the header/body bundle at the tip)"
  "txFacts130 (the nine facts about the ONE transaction)"
  "completeFacts130 (the facts completeness_130 assumes about the decoded tip)"
  "coinsCheckB (heights 1..129: one coinbase, its push is the exported commitment, its coin is canonical)"
  "ringAt129_eq_ring129B (the recursive ring at 9"
  "slotsOkB (slot 1 is written at height 1 and at no height 2..128)"
  "the minted amount == the amount the tip's input claims"
)
SWEEPNEEDLES=(
  "chained_to_129 APPLIED"
  "chained_to_tip APPLIED"
)
say "--- the Tier-3 needles exist in the driver ---"
NMISS=0
for e in "${TIER3[@]}"; do
  needle="${e#*=}"
  grep -qF -- "$needle" "$W/driver.lean" || { say "  NOT IN DRIVER: $needle"; NMISS=$((NMISS+1)); }
done
for d in "${T3STEP[@]}" "${SWEEPNEEDLES[@]}"; do
  needle="$(printf '%b' "$d")"
  grep -qF -- "$needle" "$W/driver.lean" || { say "  NOT IN DRIVER: $needle"; NMISS=$((NMISS+1)); }
done
[ "$NMISS" = "0" ] \
  || die "$NMISS Tier-3 needle(s) do not occur in the driver — reword the needle or the driver, not one of them"
say "  $(( ${#TIER3[@]} + ${#T3STEP[@]} + ${#SWEEPNEEDLES[@]} )) needles, all present"

SPLICE_NOMAIN=(
  formal/instances/RefChainRingTwin.lean
  formal/instances/RefChainTx.lean
)

build_splice() {
  local data="$1" out="$2" ctip="${3:-}" f first=1
  for f in "${SOURCES[@]}"; do
    [ "$f" = "$DATA" ] && f="$data"
    [ -n "$ctip" ] && [ "$f" = "formal/instances/RefChainRegtestCompleteTip.lean" ] && f="$ctip"
    if [ "$first" = 1 ]; then
      cat "$f" > "$out"
      sed -i '1i import Specie.Block.CbLeafNew\nimport Specie.Machines.AuthPathFold\nimport Specie.Machines.DigitExtraction\nimport Specie.Machines.MsgConnection\nimport Specie.Block.NativeBlock\nimport Specie.Machines.WorkSpec\nimport Specie.Machines.ChainHistory\nimport Specie.Block.AggTipJoin\nimport Specie.Block.NativeReconstructed\nimport Specie.Machines.MaturedRest\nimport Specie.Block.GatedDecode\nimport Specie.Block.ChainComplete\nimport Specie.Block.ClassComplete\nimport Specie.Block.PayloadRootBindsOfCR\nimport Specie.Block.BlockFromFieldEvents\nimport Specie.Block.HeightBindingWitness\nimport Mathlib.Data.Fintype.Card\nimport Mathlib.Data.Fintype.Pi' "$out"
      first=0
    elif printf '%s\n' "${SPLICE_NOMAIN[@]}" | grep -qxF -- "$f"; then
      strip "$f" | nomain >> "$out"
    else
      strip "$f" >> "$out"
    fi
  done
  cat "$W/driver.lean" >> "$out"
}

run_lean() {
  local out="$1" result="$2" sweep="${3:-$SWEEP}"
  ( cd "$R/formal" && FULL_SWEEP="$sweep" timeout "$LEAN_TIMEOUT" \
      lake env lean --tstack=8388608 --run "$out" ) \
    > "$result" 2>&1
  echo $? > "$result.exit"
}

build_splice "$DATA" "$TIPLEAN"
say "--- splice: $(wc -l < "$TIPLEAN") lines ---"
say "running Lean (the longest step in this lane; ~7 min to elaborate, then the EXECUTED sweep: $SWEEP)"
MAIN_T0=$(now)
run_lean "$TIPLEAN" "$W/main.out"
record main_run $(( $(now) - MAIN_T0 ))
MAIN_EXIT="$(cat "$W/main.out.exit")"
say "lean exit=$MAIN_EXIT"
grep -E '^/tmp|error:' "$W/main.out" | head -20 | tee -a "$LOG" || true
[ "$MAIN_EXIT" = "0" ] || die "the main run did not exit 0 (see $W/main.out)"
grep -q 'error' "$W/main.out" && die "the main run reported an elaboration error"
grep -n 'FAIL' "$W/main.out" | tee -a "$LOG" && die "the main run printed a FAIL line"

say "--- checking that ValidBlock still has the fields this map claims ---"
FIELDS="$(awk '/^structure ValidBlock /,/^  bridge_position :/' formal/Specie/Protocol/ValidBlock.lean \
           | grep -oE '^  [a-z_]+ :' | sed 's/^  //; s/ :$//')"
NFIELDS="$(printf '%s\n' "$FIELDS" | wc -l | tr -d ' ')"
[ "$NFIELDS" = "40" ] || die "ValidBlock has $NFIELDS fields, not the 40 this map covers — re-derive the map"
say "  40 fields, as the map expects"

APPLIED=(
  "parent_body=tip_parent_body APPLIED"
  "parent_parses=tip_parent_parses APPLIED"
  "parent_state=tip_parent_state APPLIED"
  "parent_ring=tip_parent_ring APPLIED"
  "parent_bridge=tip_parent_bridge APPLIED"
  "pow=tip_pow APPLIED"
  "parses=tip_parses APPLIED"
  "payload=tip_payload APPLIED"
  "cb_count=tip_cb_count APPLIED"
  "cb_leaves=tip_cb_leaves APPLIED"
  "matured_from_ring=tip_matured_from_ring APPLIED"
  "ring=tip_ring_step APPLIED"
  "ring_root=tip_ring_root APPLIED"
  "txs=tip_txs_of_facts APPLIED"
  "bridge=tip_bridge APPLIED"
  "bridge_root=tip_bridge_root APPLIED"
  "next_state=tip_next_state APPLIED"
  "state_root=tip_state_root APPLIED"
  "execution_root=tip_execution_root APPLIED"
  "height=height: kernel-proved"
  "cb_salt=tip_cb_salt: by construction"
  "time=time: Specie.Protocol.ValidBlock.time holds (executed)"
  "bridge_count=valid_block_130 APPLIED"
  "bridge_position=valid_block_130 APPLIED"
  "releases=the three RELEASE fields are VACUOUS"
  "release_height=the three RELEASE fields are VACUOUS"
  "release_amounts=the three RELEASE fields are VACUOUS"
)
STEPPED=(version difficulty base_fee cb_amounts cb_emission size capacity no_reuse no_double_write inserts_empty)
EXTERNAL=(chain covered prev)

say "--- the map ---"
MISSING=0
for e in "${APPLIED[@]}"; do
  f="${e%%=*}"; needle="${e#*=}"
  if grep -qF -- "$needle" "$W/main.out"; then say "  ok        $f  <-  $needle"
  else say "  MISSING   $f  <-  $needle"; MISSING=$((MISSING+1)); fi
done
for f in "${STEPPED[@]}"; do
  if grep -E "^  done  ${f}[ (]" "$W/main.out" | grep -q -- '-> true'; then say "  ok        $f  <-  executed step, -> true"
  else say "  MISSING   $f  <-  executed step reporting true"; MISSING=$((MISSING+1)); fi
done
for f in "${EXTERNAL[@]}"; do say "  EXTERNAL  $f  <-  validate_refchain_chain (chainOkB / covered_holds / prevProp)"; done
say '  NOTE: chain and prev read HEADER IDENTIFIERS, so a fixture change invalidates them even when it'
say '        touches no field this lane checks; covered reads heights only. Re-run the chain lane on ANY'
say '        fixture change.'

APPLIED129=(
  "chain=chain129_of_chainOkB APPLIED"
  "covered=covered129: kernel-proved"
  "prev=p129_prev APPLIED"
  "height=height: rfl"
  "pow=pow_of_powOkBAt APPLIED"
  "parent_state=p129_parent_state APPLIED"
  "parent_ring=p129_parent_ring APPLIED"
  "parent_bridge=p129_parent_bridge APPLIED"
  "parent_body=p129_parent_body APPLIED"
  "parent_parses=p129_parent_parses APPLIED"
  "bridge_root=bridgeRoot_at 9 APPLIED"
  "bridge=p129_bridge APPLIED"
  "payload=p129_payload APPLIED"
  "parses=p129_parses APPLIED"
  "cb_salt=p129_cb_salt APPLIED"
  "cb_count=p129_cb_count APPLIED"
  "cb_leaves=p129_cb_leaves APPLIED"
  "ring=p129_ring APPLIED"
  "ring_root=p129_ring_root APPLIED"
  "matured_from_ring=p129_matured_from_ring APPLIED"
  "state_root=p129_state_root APPLIED"
  "next_state=p129_next_state APPLIED"
  "execution_root=p129_execution_root APPLIED"
  "txs=p129_tx_fields_vacuous APPLIED"
  "bridge_count=valid_block_129 APPLIED"
  "bridge_position=valid_block_129 APPLIED"
  "releases=p129_release_fields_vacuous APPLIED"
  "release_height=p129_release_fields_vacuous APPLIED"
  "release_amounts=p129_release_fields_vacuous APPLIED"
)
STEPPED129=(version difficulty time base_fee cb_amounts cb_emission size capacity no_reuse no_double_write inserts_empty)

say "--- the map at height 9 ---"
M129=0
for e in "${APPLIED129[@]}"; do
  f="${e%%=*}"; needle="${e#*=}"
  if grep -qF -- "$needle" "$W/main.out"; then say "  ok        9/$f  <-  $needle"
  else say "  MISSING   9/$f  <-  $needle"; M129=$((M129+1)); fi
done
for f in "${STEPPED129[@]}"; do
  if grep -E "^  done  ${f}[ (]" "$W/main.out" | grep -q -- '-> true'; then say "  ok        9/$f  <-  executed step, -> true"
  else say "  MISSING   9/$f  <-  executed step reporting true"; M129=$((M129+1)); fi
done
C129=$(( ${#APPLIED129[@]} + ${#STEPPED129[@]} ))
say "--- height 9: $C129 field discharges, 0 external ---"
[ "$M129" = "0" ] || die "$M129 field(s) at height 9 have no evidence line"
[ "$C129" = "40" ] || die "the height-9 map covers $C129 entries, not 40"

say "--- the map at Tier 3: the structures and the run ---"
T3MISS=0
for e in "${TIER3[@]}"; do
  f="${e%%=*}"; needle="${e#*=}"
  if grep -qF -- "$needle" "$W/main.out"; then say "  ok        $f  <-  $needle"
  else say "  MISSING   $f  <-  $needle"; T3MISS=$((T3MISS+1)); fi
done
[ "$T3MISS" = "0" ] || die "$T3MISS Tier-3 result(s) have no evidence line in the run"

say "--- the decided bundles Tier 3 stands on ---"
for d in "${T3STEP[@]}"; do
  needle="$(printf '%b' "$d")"
  if grep -F -- "$needle" "$W/main.out" | grep -q -- '-> true'; then say "  ok        $needle"
  else say "  MISSING   $needle"; T3MISS=$((T3MISS+1)); fi
done
[ "$T3MISS" = "0" ] || die "$T3MISS Tier-3 decided input(s) did not report true"

if [ "$SWEEP" = "1" ]; then
  for needle in "${SWEEPNEEDLES[@]}"; do
    grep -qF -- "$needle" "$W/main.out" || die "the run did not compose: no '$needle' line"
    say "  ok        $needle"
  done
  say "  ****      10 BLOCKS, GENESIS TO THE TIP, ledger named and SpendsAgree DISCHARGED"
else
  say "  SKIPPED   the 8-height sweep (REFCHAIN_REGTEST_TIP_SWEEP=0): the RUN is NOT evidenced by this execution"
fi

grep -qF 'tip_entering_state_is_derived APPLIED' "$W/main.out" \
  || die "the composition did not fire: the tip's entering state is not shown to be 9's post state"
say "  ok        the tip's entering state IS the post state of height 9, and the commitment it"
say "            wrote IS the ring's own pop — not an exported constant"

DISCHARGED=$(( ${#APPLIED[@]} + ${#STEPPED[@]} ))
say "--- ${DISCHARGED} field discharges here + ${#EXTERNAL[@]} external = $(( DISCHARGED + ${#EXTERNAL[@]} )) ---"
[ "$MISSING" = "0" ] || die "$MISSING field(s) have no evidence line in the run"
[ "$(( DISCHARGED + ${#EXTERNAL[@]} ))" = "40" ] \
  || die "the map covers $(( DISCHARGED + ${#EXTERNAL[@]} )) entries, not 40"

say "--- in-run discrimination controls ---"
DISCRIM=(
  "an all-ZERO 348-byte preimage does NOT meet that target"
  "the post root \u2260 the ENTERING root"
  "the tip's op fold \u2260 the EMPTY table's ZERO"
  "ring root \u2260 state root"
  "ring root \u2260 the EMPTY depth-3 root"
  "state root \u2260 the EMPTY depth-30 root"
)
DMISS=0
for d in "${DISCRIM[@]}"; do
  needle="$(printf '%b' "$d")"
  if grep -F -- "$needle" "$W/main.out" | grep -q -- '-> true'; then say "  ok        $needle"
  else say "  MISSING   $needle"; DMISS=$((DMISS+1)); fi
done
[ "$DMISS" = "0" ] || die "$DMISS discrimination control(s) did not report true — a field's evidence may be vacuous"

grep -qF 'bridge_root: unchanged from the parent' "$W/main.out" \
  && say "  (corroboration) the bridge root did not move between headers 9 and 10"

ALLOWED_SET='propext Classical.choice Quot.sound'
say "--- axiom audit ---"
AUDITED=(formal/instances/RefChainRegtestTip.lean formal/instances/RefChainTxParse.lean
         formal/instances/RefChainRegtestBlock9.lean formal/instances/RefChainRegtestUniform.lean
         formal/instances/RefChainRegtestHistory.lean formal/instances/RefChainRegtestJoin.lean
         formal/instances/RefChainPayloadBinds.lean formal/instances/RefChainRegtestCompleteTip.lean)
THMS=""
for f in "${AUDITED[@]}"; do
  _t=$(python3 -I "$(dirname "$0")/kat_theorems.py" "$f" 2>/dev/null)
  _n=$(printf '%s\n' "$_t" | grep -c .)
  [ "$_n" -ge 1 ] || die "kat_theorems.py found no theorems in $f — the audit would be vacuous there"
  say "  $_n theorems derived from $f"
  THMS="$THMS$_t
"
done
THMS="${THMS}Specie.RefChainRegtestCompleteTip.completeness_130
Specie.RefChainRegtestCompleteTip.completeness_130_at
"
NTHMS=$(printf '%s\n' "$THMS" | grep -c .)
say "  $NTHMS theorems to audit in total"

AXLEAN="$W/axioms.lean"
build_splice "$DATA" "$AXLEAN.base"
sed '/^def main : IO Unit := do$/,$d' "$AXLEAN.base" > "$AXLEAN"
grep -q '^def main : IO Unit' "$AXLEAN" && die "a root entry point survived into the axiom splice"
printf '%s\n' "$THMS" | while IFS= read -r n; do
  [ -n "$n" ] && echo "#print axioms $n"
done >> "$AXLEAN"
NPRINT=$(grep -c '^#print axioms ' "$AXLEAN")
[ "$NPRINT" = "$NTHMS" ] || die "wrote $NPRINT axiom queries for $NTHMS theorems"

say "  running the axiom report (elaboration only, no execution)"
AX_T0=$(now)
( cd "$R/formal" && timeout "$LEAN_TIMEOUT" lake env lean --tstack=8388608 "$AXLEAN" ) \
  > "$W/axioms.out" 2>&1
AX_EXIT=$?
record axiom_report $(( $(now) - AX_T0 ))
say "  lean exit=$AX_EXIT"
[ "$AX_EXIT" = "0" ] || { sed -n '1,15p' "$W/axioms.out" | tee -a "$LOG"; die "the axiom run did not exit 0"; }
grep -qiE '^.*error' "$W/axioms.out" && { grep -m5 -iE 'error' "$W/axioms.out" | tee -a "$LOG"; die "the axiom run reported an error"; }
grep -q 'sorryAx' "$W/axioms.out" && { grep -m5 sorryAx "$W/axioms.out" | tee -a "$LOG"; die "sorryAx in the axiom report"; }

AXBAD=0
while IFS= read -r line; do
  case "$line" in
    *"depends on axioms:"*)
      got="${line#*depends on axioms: }"; got="${got#[}"; got="${got%]}"
      IFS=',' read -r -a axs <<< "$got"
      for ax in "${axs[@]}"; do
        ax="$(printf '%s' "$ax" | tr -d '[:space:]')"
        [ -z "$ax" ] && continue
        case " $ALLOWED_SET " in
          *" $ax "*) ;;
          *) say "  AXIOM OUTSIDE THE THREE: $line"; AXBAD=$((AXBAD+1)) ;;
        esac
      done ;;
  esac
done < "$W/axioms.out"
[ "$AXBAD" = "0" ] || die "$AXBAD axiom(s) outside propext / Classical.choice / Quot.sound"

AXMISS=0
printf '%s\n' "$THMS" | while IFS= read -r n; do
  [ -z "$n" ] && continue
  grep -q "'$n'" "$W/axioms.out" || { say "  the axiom report never mentions $n"; exit 7; }
done || AXMISS=1
[ "$AXMISS" = "0" ] || die "the axiom report is missing at least one theorem"
say "  ok  all $NTHMS theorems audited; no axiom outside the trusted three, no sorryAx"

corrupt() {
  python3 - "$R/formal/kat/chain_regtest_vectors.json" "$1" "$2" <<'PY'
import json, sys
src, field, dst = sys.argv[1], sys.argv[2], sys.argv[3]
v = json.load(open(src))
h = v["headers"][10]
if field == "n_nonce":
    h[field] = (h[field] + 1) % (1 << 32)
else:
    b = bytearray(bytes.fromhex(h[field]))
    b[0] ^= 0x01                      # one bit, so nothing else about the header changes
    h[field] = b.hex()
json.dump(v, open(dst, "w"))
PY
}

start_control() {
  local name="$1" field="$2"
  (
    rc=0
    _ph() { printf '%s\t%s\n' "$1" "$(( $(date +%s) - $2 ))" >> "$W/$name.phases.tsv"; }
    {
      _t=$(date +%s)
      corrupt "$field" "$W/$name.json" || rc=3
      _ph corrupt "$_t"
      if [ "$rc" = 0 ]; then
        _t=$(date +%s)
        CHAIN130_VECTORS="$W/$name.json" CHAIN130_NS="Specie.RefChainRegtestChain" \
          CHAIN130_OUT="$W/$name.lean" \
          python3 -I formal/kat/gen_chain130.py >/dev/null 2>&1 || rc=4
        _ph regen "$_t"
      fi
      if [ "$rc" = 0 ]; then
        _t=$(date +%s); build_splice "$W/$name.lean" "$W/$name.tip.lean" || rc=5; _ph splice "$_t"
      fi
      if [ "$rc" = 0 ]; then
        _t=$(date +%s); run_lean "$W/$name.tip.lean" "$W/$name.out" 0; _ph lean_run "$_t"
      fi
    } > "$W/$name.ctl.log" 2>&1
    echo "$rc" > "$W/$name.ctl.status"
  ) &
  CTL_PIDS+=("$!")
}

await_control() {
  local name="$1" field="$2" want="$3" st
  say "--- control $name: flip header 10's $field ---"
  [ -f "$W/$name.ctl.status" ] || die "control $name left no status file — it did not finish, and a control that did not run is not a control that passed"
  st="$(cat "$W/$name.ctl.status")"
  [ -s "$W/$name.ctl.log" ] && { say "  control $name launcher output:"; tail -5 "$W/$name.ctl.log" | tee -a "$LOG"; }
  case "$st" in
    3) die "control $name: could not corrupt the fixture" ;;
    4) die "control $name: the generator refused the corrupted fixture before the named Lean check ran" ;;
    5) die "control $name: could not build its corrupted splice" ;;
  esac
  local cexit
  [ -f "$W/$name.out.exit" ] || die "control $name: Lean left no exit status — run_lean never completed, so the output below is from a run that did not finish"
  cexit="$(cat "$W/$name.out.exit")"
  if [ "$cexit" != "0" ]; then
    say "  control $name output tail:"; tail -20 "$W/$name.out" | tee -a "$LOG"
    case "$cexit" in
      124) die "control $name: Lean TIMED OUT after ${LEAN_TIMEOUT}s (exit 124). Whatever the output says, this control did not run to completion and cannot show that the check reads $field" ;;
      137) die "control $name: Lean was KILLED (exit 137, almost always the OOM killer). Not a verdict about $field" ;;
      *)   die "control $name: Lean exited $cexit, but the main run requires 0 — a control is only evidence if it ran the way the real check runs" ;;
    esac
  fi
  if grep -qE '^.*error:' "$W/$name.out"; then
    say "  control $name output tail:"; tail -20 "$W/$name.out" | tee -a "$LOG"
    die "control $name: the corrupted splice did not ELABORATE (an error: line above). That is a fact about the corruption being too coarse, NOT about whether the check reads $field — refine the corruption so the splice still compiles and the check decides"
  fi
  if ! grep -qF -- "$want" "$W/$name.out"; then
    say "  control $name output tail:"; tail -20 "$W/$name.out" | tee -a "$LOG"
    die "control $name did NOT produce its FAIL line — the check does not read $field"
  fi
  local noks
  noks="$(grep -c '^  ok  ' "$W/$name.out" || true)"
  [ "${noks:-0}" -ge 1 ] || die "control $name produced its FAIL line but NO 'ok' line at all — the corruption broke the whole run, so the FAIL says nothing about $field specifically"
  say "  ok  control $name produced: $want"
  say "      (lean exit 0, no elaboration error, $noks other check(s) still ok — so the FAIL is this field's)"
}


start_mut() {
  local name="$1"
  (
    rc=0
    {
      python3 -I - "$R/formal/instances/RefChainRegtestCompleteTip.lean" "$W/$name.ctip.lean" <<'PYM' || rc=3
import sys
src = open(sys.argv[1]).read()
needle = "  | some d => decide (d.coinbase.length = 1)\n      && decide (Specie.RefChainRegtestUniform.ringPushMatchesAt"
assert src.count(needle) == 1, f"coinsCheckB's coinbase-count conjunct is not unique ({src.count(needle)})"
open(sys.argv[2], "w").write(src.replace(needle, needle.replace("length = 1", "length = 2")))
PYM
      if [ "$rc" = 0 ]; then build_splice "$DATA" "$W/$name.tip.lean" "$W/$name.ctip.lean" || rc=5; fi
      if [ "$rc" = 0 ]; then run_lean "$W/$name.tip.lean" "$W/$name.out" 0; fi
    } > "$W/$name.ctl.log" 2>&1
    echo "$rc" > "$W/$name.ctl.status"
  ) &
  CTL_PIDS+=("$!")
}

await_mut() {
  local name="$1" want="$2" st cexit noks
  say "--- control $name: coinsCheckB demands two coinbases per height ---"
  [ -f "$W/$name.ctl.status" ] || die "control $name left no status file — a control that did not run is not a control that passed"
  st="$(cat "$W/$name.ctl.status")"
  [ -s "$W/$name.ctl.log" ] && { say "  control $name launcher output:"; tail -5 "$W/$name.ctl.log" | tee -a "$LOG"; }
  case "$st" in
    3) die "control $name: the needle did not match RefChainRegtestCompleteTip.lean — the control is blind" ;;
    5) die "control $name: could not build its mutated splice" ;;
  esac
  [ -f "$W/$name.out.exit" ] || die "control $name: Lean left no exit status"
  cexit="$(cat "$W/$name.out.exit")"
  [ "$cexit" = "0" ] || { tail -20 "$W/$name.out" | tee -a "$LOG"; die "control $name: Lean exited $cexit — not a verdict about coinsCheckB"; }
  if grep -qE '^.*error:' "$W/$name.out"; then
    tail -20 "$W/$name.out" | tee -a "$LOG"
    die "control $name: the mutated splice did not ELABORATE — the mutation was not type-preserving"
  fi
  grep -qF -- "$want" "$W/$name.out" || { tail -20 "$W/$name.out" | tee -a "$LOG"; die "control $name did NOT produce its FAIL line — coinsCheckB does not read the decoded bodies"; }
  grep -qF -- "completeness_130 APPLIED" "$W/$name.out" && die "control $name: completeness_130 was APPLIED although coinsCheckB failed"
  grep -qF -- "valid_block_130 APPLIED" "$W/$name.out" || die "control $name broke valid_block_130 too — the mutation was not isolated to the completeness evidence"
  noks="$(grep -c '^  ok  ' "$W/$name.out" || true)"
  [ "${noks:-0}" -ge 1 ] || die "control $name produced its FAIL line but no 'ok' line at all"
  say "  ok  control $name produced: $want"
  say "      (lean exit 0, no elaboration error, valid_block_130 still APPLIED, completeness_130 NOT applied)"
}

if [ "$SWEEP" = "1" ]; then
  RUNLINE="10-block run to the tip EVIDENCED"
else
  RUNLINE="RUN NOT EVIDENCED (REFCHAIN_REGTEST_TIP_SWEEP=0)"
fi
ONE_CONTROL="${REFCHAIN_REGTEST_TIP_ONE_CONTROL:-}"
if [ -n "$ONE_CONTROL" ]; then
  say "=== MEASUREMENT MODE: control '$ONE_CONTROL' alone, serially. NOT a validation run. ==="
  case "$ONE_CONTROL" in
    exec)  start_control exec  execution_root ;;
    state) start_control state state_root ;;
    nonce) start_control nonce n_nonce ;;
    mutcoins) start_mut mutcoins ;;
    *) die "unknown control '$ONE_CONTROL' (exec|state|nonce|mutcoins)" ;;
  esac
  _m0=$(now); wait "${CTL_PIDS[0]}"; _mw=$(( $(now) - _m0 ))
  say "--- control '$ONE_CONTROL' wall: ${_mw}s ($((_mw / 60)) min), phases:"
  if [ -f "$W/$ONE_CONTROL.phases.tsv" ]; then
    while IFS=$'\t' read -r _p _d; do say "      $(printf '%-9s %5ss (%s min)' "$_p" "$_d" "$((_d / 60))")"; done \
      < "$W/$ONE_CONTROL.phases.tsv"
  else
    say "      NO PHASE FILE -- the control did not reach a timed phase; read $W/$ONE_CONTROL.ctl.log"
  fi
  say "VERDICT: MEASUREMENT ONLY (one control of four; the other three were not run)"
  exit 4
fi

if [ "$CONTROLS" = "1" ]; then
  CTL_T0=$(now)
  start_control exec  execution_root
  start_control state state_root
  say "--- controls wave 1 (exec, state) elaborating concurrently (pids: ${CTL_PIDS[0]} ${CTL_PIDS[1]}) ---"
  wait "${CTL_PIDS[0]}"; wait "${CTL_PIDS[1]}"
  start_control nonce n_nonce
  start_mut mutcoins
  say "--- controls wave 2 (nonce, mutcoins) elaborating concurrently (pids: ${CTL_PIDS[2]} ${CTL_PIDS[3]}) ---"
  wait "${CTL_PIDS[2]}"; wait "${CTL_PIDS[3]}"
  record controls_wall $(( $(now) - CTL_T0 ))
  [ "${#CTL_PIDS[@]}" = "4" ] || die "launched ${#CTL_PIDS[@]} controls, expected 4"
  await_control exec  execution_root "FAIL  the op fold is not header 10's executionRoot"
  await_control state state_root     "FAIL  the post-transition state root is not header 10's field"
  await_control nonce n_nonce        "FAIL  header 10's hash does not meet its own target"
  await_mut mutcoins "FAIL  coinsCheckB did not hold"
fi

if [ "$CONTROLS" = "1" ] && [ "$SWEEP" = "1" ]; then
  say "VERDICT: GREEN — REGTEST (depth 3, tip at height 10): 37 fields discharged here, 3 external,"
  say "    40 at 9, 2 ValidBlock STRUCTURES, 2 Chained steps, $RUNLINE, 4 controls fired"
else
  say "VERDICT: INCOMPLETE — REGTEST (depth 3, tip at height 10): 37 fields discharged here, 3 external, 40 at 9, 2 ValidBlock"
  say "    STRUCTURES, 2 Chained steps, $RUNLINE."
  [ "$CONTROLS" = "1" ] || say "    NO CONTROL RAN, so nothing here shows the checks read the fixture."
  [ "$SWEEP" = "1" ]    || say "    THE SWEEP WAS OFF, so the 10-block run to the tip is not evidenced."
  say "    Re-run with REFCHAIN_REGTEST_TIP_CONTROLS=1 REFCHAIN_REGTEST_TIP_SWEEP=1 before treating this as release evidence."
fi
say "evidence: $W"
