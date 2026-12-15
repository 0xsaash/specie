#!/usr/bin/env bash
# Preflight for ci/lean/validate_refchain_tip.sh: catch failures in minutes instead of hours.
#
# The tip lane is one long run whose cheap stages (theorem derivation, axiom report, completeness
# driver block, mutation control) sit behind the long evaluation. This script runs those stages alone
# against the built corpus, writing nothing into the tracked tree:
#   1 static checks: lane syntax, splice options, needle uniqueness, theorems found in audited files
#   2 build the tip splice without the completeness file or driver as an olean (cached by source hash)
#   3 elaborate the lane driver's completeness block, extracted verbatim from the lane script
#   4 run the completeness evidence on the real decoded tip, with timings
#   5 mutation control: the evidence with a mutated coinsCheckB conjunct must fail
#   6 with --axioms, the axiom report over the full splice (elaboration only), in the background
# Not covered: the long executed run itself and the header-corruption controls.
set -uo pipefail
cd "$(dirname "$0")/../.."
R=$(pwd)
PF="${PF_DIR:-/tmp/refchaintip-preflight}"; mkdir -p "$PF"
export PATH="$HOME/.elan/bin:$PATH"
LANE=ci/lean/validate_refchain_tip.sh
fail=0
ok()  { printf '  ok    %s\n' "$*"; }
bad() { printf '  FAIL  %s\n' "$*"; fail=$((fail + 1)); }
WITH_AXIOMS=0; [ "${1:-}" = "--axioms" ] && WITH_AXIOMS=1

echo "=== 1. static checks ==="
bash -n "$LANE" && ok "the lane parses" || bad "bash -n $LANE"
python3 ci/lean/check_splice_options.py >/dev/null 2>&1 && ok "splice options" || bad "check_splice_options.py"
python3 ci/lean/check_refchain_needles.py >/dev/null 2>&1 && ok "mutation needles resolve" || bad "check_refchain_needles.py"
eval "$(awk '/^AUDITED=\(/,/\)$/' "$LANE")"
for f in "${AUDITED[@]}"; do
  n=$(python3 -I ci/lean/kat_theorems.py "$f" 2>"$PF/kat.err" | grep -c .)
  if [ "$n" -ge 1 ] && [ ! -s "$PF/kat.err" ]; then ok "kat_theorems: $n theorems in $f"
  else bad "kat_theorems found $n theorems in $f $(head -c 160 "$PF/kat.err")"; fi
done
eval "$(awk '/^SOURCES=\(/,/^\)$/' "$LANE" | sed 's/"\$DATA"/formal\/instances\/RefChainChain130.lean/')"
CTIP=formal/instances/RefChainCompleteTip.lean

echo "=== 2. the tip splice without the completeness file, as an olean ==="
strip() { sed '/^import /d' "$1"; }
MAINDOC='/-- `--run` looks for `main` at the ROOT namespace -/'
nomain() { sed -e "\\|^$MAINDOC\$|d" -e '/^def main : IO Unit :=/d'; }
NOMAIN=(formal/instances/RefChainRingTwin.lean formal/instances/RefChainTx.lean)
IMPORTS=$(grep -m1 "sed -i '1i import" "$LANE" | sed "s/.*sed -i '1i //; s/' .*//")
mksplice() {
  local out="$1" ctip="$2" f first=1; : > "$out"
  for f in "${SOURCES[@]}"; do
    if [ "$f" = "$CTIP" ]; then [ -z "$ctip" ] && continue; f="$ctip"; fi
    if [ $first = 1 ]; then cat "$f" >> "$out"; first=0
    elif printf '%s\n' "${NOMAIN[@]}" | grep -qxF -- "$f"; then strip "$f" | nomain >> "$out"
    else strip "$f" >> "$out"; fi
  done
  printf '%b\n' "$IMPORTS" | cat - "$out" > "$out.tmp" && mv "$out.tmp" "$out"
}
KEY=$( { for f in "${SOURCES[@]}"; do [ "$f" = "$CTIP" ] || sha256sum "$f"; done; echo "$IMPORTS"; } | sha256sum | cut -c1-16)
BASE="$R/formal/PreflightTipBase"
if [ -f "$PF/TipBase.key" ] && [ "$(cat "$PF/TipBase.key")" = "$KEY" ] && [ -f "$PF/PreflightTipBase.olean" ]; then ok "olean cached ($KEY)"
else
  mksplice "$BASE.lean" ""
  ( cd formal && lake env lean --tstack=8388608 -o "$PF/PreflightTipBase.olean" PreflightTipBase.lean ) > "$PF/base.out" 2>&1
  rc=$?; rm -f "$BASE.lean"
  if [ $rc = 0 ]; then echo "$KEY" > "$PF/TipBase.key"; ok "built the olean ($KEY)"; else bad "the olean did not build"; tail -5 "$PF/base.out"; fi
fi
LP="$(cd formal && lake env printenv LEAN_PATH | tail -1):$PF"

echo "=== 3. the driver's completeness block, extracted verbatim, elaborated ==="
python3 -I - "$LANE" "$PF" <<'PYE' || bad "could not extract the driver block"
import sys, re
lane, pf = sys.argv[1], sys.argv[2]
src = open(lane).read()
a = src.index('                    stepV "completeFacts130 (the facts completeness_130 assumes about the decoded tip)"')
endmark = '                    else IO.eprintln "  FAIL  completeFacts130 did not hold"\n'
b = src.index(endmark, a) + len(endmark)
# the discrimination steps follow the chain and belong to the block
disc_end = src.index('(fun _ => toString (decide (¬ Specie.RefChainCompleteTip.completeFacts130 d pd tx\n                        { i0 with sig := { i0.sig with words := [2130706433] } } o1 o2 m.1 m.2)))\n', b)
b2 = src.index('\n', src.index('m.1 m.2)))', disc_end)) + 1
block = src[a:b2]
body = "\n".join(l[18:] if l.startswith(" " * 18) else l for l in block.split("\n"))
open(pf + "/block.txt", "w").write(body)
PYE
[ -s "$PF/block.txt" ] && ok "extracted $(wc -l < "$PF/block.txt") lines" || bad "empty block"
{ echo "import Specie.Block.ClassComplete"; echo "import PreflightTipBase"; strip "$CTIP"; cat <<'LEAN'

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.PowEval Specie.BridgeEval Specie.RefChainUniform in
def stepV (name : String) (act : Unit → String) : IO Unit := do
  IO.eprintln s!"  .... {name}"
  let t0 ← IO.monoNanosNow
  let r := act ()
  let t1 ← IO.monoNanosNow
  IO.eprintln s!"  done  {name}  [{(t1 - t0) / 1000000}ms]  -> {r}"

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.PowEval Specie.BridgeEval in
open Specie.DigEval (toA12 holds_toA12 Holds) in
def RA : Specie.Machines.BridgeModel.BridgeM → Release → Prop :=
  Specie.Machines.BridgeModel.ReleaseAcceptedM Specie.RefChainPrim.Qprod Specie.RefChainPrim.H (fun _ _ => True)

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.PowEval Specie.BridgeEval in
open Specie.DigEval (toA12 holds_toA12 Holds) in
open Specie.RingModel (ringPopM slotOf) in
def evidence
    (d pd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness)
    (o1 o2 : Specie.Protocol.Output) (m : Word × Nat)
    (hd : Specie.RefChainTip.tipDecoded = some d) (hpd : Specie.RefChainTip.parentDecoded = some pd)
    (htx : d.txs = [tx]) (hrel : d.releases = []) (hin : tx.inputs = [i0]) (hout : tx.outputs = [o1, o2])
    (hmat : (Specie.RefChainTip.tipBodyOf d).matured = [m]) (hsp : tx.kind = Kind.spend)
    (hisl : i0.slot = Specie.RefChainTip.tipInSlot)
    (hF : Specie.RefChainUniform.facts130 d pd) (hT : Specie.RefChainUniform.txFacts130 tx i0)
    (hp : Specie.RefChainTip.powOkB = true)
    (hps : powDigestBytesA Specie.RefChainTip.tipStateRootA = Specie.RefChainTip.parentRaw.stateRoot)
    (hpr : powDigestBytesA Specie.RefChainTip.tipRingRootA = Specie.RefChainTip.parentRaw.ringRoot)
    (hrr : powDigestBytesA (Specie.RefChainTip.tipRingNextRootA d) = (Specie.RefChainChain.rawAt 130).ringRoot)
    (hsr : powDigestBytesA (Specie.RefChainTip.tipStateNextRootA o1.slot o2.slot m.2
             (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) m.1)
           = (Specie.RefChainChain.rawAt 130).stateRoot)
    (hex : powDigestBytesA (Specie.RefChainTip.tipExecA m.2 i0.slot o1.slot o2.slot (toA12 m.1)
             (Specie.DigEval.commitA i0.coin) (Specie.DigEval.commitA o1.coin)
             (Specie.DigEval.commitA o2.coin)) = (Specie.RefChainChain.rawAt 130).executionRoot)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = (Specie.RefChainChain.rawAt 130).bridgeRoot) : IO Unit := do
LEAN
  sed 's/^/  /' "$PF/block.txt"
  cat <<'LEAN'

open Specie.Protocol Specie.Machines.LockAuth in
def main : IO Unit := do
  match hd : Specie.RefChainTip.tipDecoded with
  | none => IO.eprintln "  FAIL  the tip does not decode"
  | some d =>
    match hpd : Specie.RefChainTip.parentDecoded with
    | none => IO.eprintln "  FAIL  the parent does not decode"
    | some pd =>
      match htx : d.txs with
      | [tx] =>
        match hin : tx.inputs with
        | [i0] =>
          match hout : tx.outputs with
          | [o1, o2] =>
            match hmat : (Specie.RefChainTip.tipBodyOf d).matured with
            | [m] =>
              match hrel : d.releases with
              | [] =>
                match hsp : tx.kind with
                | Kind.spend =>
                  -- the heavy hypotheses (roots, facts130, txFacts130) are PROOFS: erased at run time
                  if hisl : i0.slot = Specie.RefChainTip.tipInSlot then
                    evidence d pd tx i0 o1 o2 m hd hpd htx hrel hin hout hmat hsp hisl sorry sorry sorry sorry sorry sorry sorry sorry sorry
                  else IO.eprintln "  FAIL  the spent slot is not the tip's"
                | _ => IO.eprintln "  FAIL  the tip's transaction is not a spend"
              | _ => IO.eprintln "  FAIL  the tip carries releases"
            | _ => IO.eprintln "  FAIL  the tip does not mature exactly one coin"
          | _ => IO.eprintln "  FAIL  the tip's transaction does not have two outputs"
        | _ => IO.eprintln "  FAIL  the tip's transaction does not have one input"
      | _ => IO.eprintln "  FAIL  the tip does not carry exactly one transaction"
LEAN
} > "$PF/Evidence.lean"
{ sed 's/^import PreflightTipBase$/import PreflightTipBase/' "$PF/Evidence.lean" ; } > /dev/null
sed -n '1,2p' "$PF/Evidence.lean" >/dev/null
python3 -I - "$CTIP" "$PF/ctip.mut.lean" <<'PYM' || bad "mutation needle did not match"
import sys
src = open(sys.argv[1]).read()
n = "  | some d => decide (d.coinbase.length = 1)\n      && decide (Specie.RefChainUniform.ringPushMatchesAt"
assert src.count(n) == 1
open(sys.argv[2], "w").write(src.replace(n, n.replace("length = 1", "length = 2")))
PYM
sed "/^import Specie.Block.ClassComplete$/,/^namespace Specie.Block.NativeReconstructed$/{}" "$PF/Evidence.lean" > /dev/null
python3 -I - "$PF/Evidence.lean" "$CTIP" "$PF/ctip.mut.lean" "$PF/EvidenceMut.lean" <<'PYM'
import sys
ev, orig, mut, out = sys.argv[1:5]
e = open(ev).read(); o = open(orig).read(); m = open(mut).read()
o_body = "\n".join(l for l in o.split("\n") if not l.startswith("import "))
m_body = "\n".join(l for l in m.split("\n") if not l.startswith("import "))
assert e.count(o_body) == 1, "the completeness file text is not verbatim in Evidence.lean"
open(out, "w").write(e.replace(o_body, m_body))
PYM
( cd formal; LEAN_PATH="$LP" timeout 1800 lean --tstack=8388608 "$PF/Evidence.lean" > "$PF/ev.elab" 2>&1; echo $? > "$PF/ev.rc" ) &
( cd formal; LEAN_PATH="$LP" timeout 1800 lean --tstack=8388608 "$PF/EvidenceMut.lean" > "$PF/evm.elab" 2>&1; echo $? > "$PF/evm.rc" ) &
wait
grep -E "error" "$PF/ev.elab" | head -5
[ "$(cat "$PF/ev.rc")" = 0 ] && ! grep -q "error" "$PF/ev.elab" && ok "the driver block elaborates (argument order, types, the if chain)" || bad "the driver block does not elaborate: $(grep -m3 error "$PF/ev.elab" | cut -c1-200)"
[ "$(cat "$PF/evm.rc")" = 0 ] && ! grep -q "error" "$PF/evm.elab" && ok "the mutated copy elaborates" || bad "the mutated copy does not elaborate"

echo "=== 4. the evidence, run on the real tip ==="
( cd formal; LEAN_PATH="$LP" timeout 3000 lean --tstack=8388608 --run "$PF/Evidence.lean" > "$PF/ev.out" 2>&1; echo $? > "$PF/ev.run.rc" ) &
( cd formal; LEAN_PATH="$LP" timeout 3000 lean --tstack=8388608 --run "$PF/EvidenceMut.lean" > "$PF/evm.out" 2>&1; echo $? > "$PF/evm.run.rc" ) &
wait
grep -E "done  |APPLIED|FAIL" "$PF/ev.out" | cut -c1-170
[ "$(cat "$PF/ev.run.rc")" = 0 ] && ok "evidence run exited 0" || bad "evidence run exit $(cat "$PF/ev.run.rc")"
grep -qF "completeness_130 APPLIED" "$PF/ev.out" && ok "completeness_130 APPLIED on the real tip" || bad "completeness_130 was not applied"
for w in "REJECTS an expiry past" "REJECTS a matured slot" "REJECTS a non-canonical input owner" "REJECTS a non-canonical matured word" "REJECTS a non-canonical signature word"; do
  grep -E "done  completeFacts130 $w.*-> true" "$PF/ev.out" >/dev/null && ok "$w -> true" || bad "$w did not report true"
done

echo "=== 5. the mutation control ==="
grep -qF "FAIL  coinsCheckB did not hold" "$PF/evm.out" && ok "mutated coinsCheckB produced its FAIL line" || bad "mutated coinsCheckB did NOT produce its FAIL line"
grep -qF "completeness_130 APPLIED" "$PF/evm.out" && bad "completeness_130 was applied although coinsCheckB failed" || ok "completeness_130 NOT applied under the mutation"

if [ "$WITH_AXIOMS" = 1 ]; then
  echo "=== 6. the axiom report (elaboration only) ==="
  mksplice "$PF/axioms.lean" "$CTIP"
  sed -i.bak '/^def main : IO Unit := do$/,$d' "$PF/axioms.lean"
  { for f in "${AUDITED[@]}"; do python3 -I ci/lean/kat_theorems.py "$f" 2>/dev/null; done
    echo Specie.RefChainCompleteTip.completeness_130; echo Specie.RefChainCompleteTip.completeness_130_at; } | grep . | sed 's/^/#print axioms /' >> "$PF/axioms.lean"
  ( cd formal && lake env lean --tstack=8388608 "$PF/axioms.lean" ) > "$PF/axioms.out" 2>&1
  [ $? = 0 ] && ! grep -qE "error|sorryAx" "$PF/axioms.out" && ok "axiom report: $(grep -c 'depends on axioms' "$PF/axioms.out") theorems, no sorryAx" || bad "axiom report failed"
  grep "depends on axioms" "$PF/axioms.out" | grep -vE "\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]" | head -3
fi
echo
[ "$fail" = 0 ] && { echo "PREFLIGHT: GREEN"; exit 0; }
echo "PREFLIGHT: RED — $fail check(s) failed"; exit 1
