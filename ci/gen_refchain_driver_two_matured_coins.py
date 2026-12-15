#!/usr/bin/env python3
"""Generate ci/lean/refchain_tip_driver_two_matured_coins.lean, the Lean driver for the
two-matured-coins variant of the reference chain, from the baseline driver by anchored edits.

The baseline driver is the heredoc in ci/lean/validate_refchain_tip.sh. In this variant block 2 pays
two coinbase outputs (so 129 of the 131 headers differ) and the tip matures two coins. The
generated driver therefore keeps every part of the baseline (heights 129 and 130, the sweep, genesis
to the tip) and runs it over the variant's modules; nothing of the prefix is evidenced by reference.
It renames every RefChain module to its variant twin, extends the matured list to [m, m2], renames
the completeness theorem and facts, and adds evidence (mainTwoMatured plus six controls in main130V)
for block 2's split and the two matured commitments. Every cut asserts its anchor counts.
Argument: optional repository root (default: the repository containing this script).
"""
import pathlib, re, sys

R = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[1]
sh = (R / "ci/lean/validate_refchain_tip.sh").read_text()
START = "cat > \"$W/driver.lean\" <<'EOF_DRIVER'\n"
i = sh.index(START) + len(START)
j = sh.index("\nEOF_DRIVER\n", i)
assert sh.count(START) == 1 and sh.count("\nEOF_DRIVER\n") == 1
d = sh[i:j] + "\n"


def one(s, old, new, label, n=1):
    assert s.count(old) == n, (label, old[:70], "expected", n, "found", s.count(old))
    return s.replace(old, new)


def rx(s, pat, rep, n, label, flags=0):
    have = len(re.findall(pat, s, flags))
    assert have == n, (label, pat[:70], "expected", n, "found", have)
    return re.sub(pat, rep, s, flags=flags)


d = one(d, "{ tx with expiry := 4294967296 } i0 o1 o2 m.1 m.2)))", "{ tx with expiry := 4294967296 } i0 o1 o2 m.1 m2.1 m.2 m2.2)))", "expiry control")
d = one(d, "Specie.RefChainCompleteTip.completeFacts130 d pd tx i0 o1 o2 m.1\n                        1073741824)))",
        "Specie.RefChainCompleteTip.completeFacts130 d pd tx i0 o1 o2 m.1 m2.1\n                        1073741824 m2.2)))", "matured slot control")
d = one(d, "(fun _ => 2130706433) m.2)))", "(fun _ => 2130706433) m2.1 m.2 m2.2)))", "matured word control")

d = rx(d, r"\| \[m\] =>", "| [m, m2] =>", 3, "matured match")
d = rx(d, r'\| _ => IO\.eprintln "  info  the tip\'s matured list is not a singleton"', '| _ => IO.eprintln "  info  the tip\'s matured list does not have exactly two entries"', 1, "info1")
d = rx(d, r'\| _ => IO\.eprintln "  info  the matured list is not a singleton"', '| _ => IO.eprintln "  info  the matured list does not have exactly two entries"', 2, "info2")
d = one(d, "matured at slot {m.2}; outputs", "matured at slots {m.2}, {m2.2}; outputs", "info line")
d = rx(d, r"tipStateNextRootA(\s+)o1\.slot o2\.slot m\.2(\s+)\(Specie\.DigEval\.commitA o1\.coin\)(\s+)\(Specie\.DigEval\.commitA o2\.coin\) m\.1",
       r"tipStateNextRootA\1o1.slot o2.slot m.2 m2.2\2(Specie.DigEval.commitA o1.coin)\3(Specie.DigEval.commitA o2.coin) m.1 m2.1", 7, "state root")
d = rx(d, r"tipExecA m\.2 i0\.slot\s+o1\.slot o2\.slot\s+\(toA12 m\.1\)", "tipExecA m.2 m2.2 i0.slot o1.slot o2.slot (toA12 m.1) (toA12 m2.1)", 7, "exec")
d = rx(d, r"tip_state_root o1\.slot o2\.slot m\.2\s+\(Specie\.DigEval\.commitA_holds \(H := Specie\.RefChainPrim\.H\) rfl o1\.coin\)\s+\(Specie\.DigEval\.commitA_holds \(H := Specie\.RefChainPrim\.H\) rfl o2\.coin\) m\.1 hsr",
       "tip_state_root o1.slot o2.slot m.2 m2.2\n                      (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o1.coin)\n                      (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o2.coin) m.1 m2.1 hsr", 1, "tip_state_root")
d = rx(d, r"tip_execution_root m\.2 i0\.slot o1\.slot o2\.slot\s+\(holds_toA12 m\.1\)", "tip_execution_root m.2 m2.2 i0.slot o1.slot o2.slot\n                    (holds_toA12 m.1) (holds_toA12 m2.1)", 1, "tip_execution_root")
d = rx(d, r"\bo1 o2 m\.1 m\.2\b", "o1 o2 m.1 m2.1 m.2 m2.2", len(re.findall(r"\bo1 o2 m\.1 m\.2\b", d)), "general")
assert not re.search(r"\bm\.1 m\.2\b", d.replace("o1 o2 m.1 m2.1 m.2 m2.2", "")), "an unconverted matured pair remains"
d = one(d, 'step "execution_root: the MD fold over the four ops"', 'step "execution_root: the MD fold over the FIVE ops (two matured, the spend\'s three)"', "exec label")
d = one(d, 'IO.eprintln "  ok    tip_opTable_fold APPLIED -- the table IS the four leaves"', 'IO.eprintln "  ok    tip_opTable_fold APPLIED -- the table IS the five leaves"', "opTable label")
d = one(d, 'step "state_root: the POST-transition depth-30 root (three occupied slots)"', 'step "state_root: the POST-transition depth-30 root (four occupied slots)"', "state label")

d = one(d, '"coinsCheckB (heights 1..129: one coinbase, its push is the exported commitment, its coin is canonical)"',
        '"coinsCheckB (heights 1..129: the coinbase count is the pushed count, TWO at block 2, each push is the exported commitment, each coin is canonical)"', "coinsCheckB label")

ANCH = "                    have _ := tip_input_commit_ne_zero tx i0 hin hisl hT.2.1 hnz\n"
NEWCTL = r'''                    stepV "completeFacts130 REJECTS a second matured slot past 2^30"
                      (fun _ => toString (decide (¬ Specie.RefChainCompleteTip.completeFacts130 d pd tx i0 o1 o2 m.1 m2.1
                        m.2 1073741824)))
                    stepV "completeFacts130 REJECTS a non-canonical second matured word"
                      (fun _ => toString (decide (¬ Specie.RefChainCompleteTip.completeFacts130 d pd tx i0 o1 o2 m.1
                        (fun _ => 2130706433) m.2 m2.2)))
                    stepV "state_root REJECTS the first matured coin written twice (the second matured coin is not the first)"
                      (fun _ => toString (decide (¬ (powDigestBytesA (Specie.RefChainTip.tipStateNextRootA o1.slot o2.slot m.2 m2.2
                        (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) m.1 m.1)
                        = (Specie.RefChainChain.rawAt 130).stateRoot))))
                    stepV "state_root REJECTS a perturbed second matured slot"
                      (fun _ => toString (decide (¬ (powDigestBytesA (Specie.RefChainTip.tipStateNextRootA o1.slot o2.slot m.2 (m2.2 + 1)
                        (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) m.1 m2.1)
                        = (Specie.RefChainChain.rawAt 130).stateRoot))))
                    stepV "execution_root REJECTS the two matured inserts in the opposite order"
                      (fun _ => toString (decide (¬ (powDigestBytesA (Specie.RefChainTip.tipExecA m2.2 m.2 i0.slot o1.slot o2.slot
                        (toA12 m2.1) (toA12 m.1) (Specie.DigEval.commitA i0.coin) (Specie.DigEval.commitA o1.coin)
                        (Specie.DigEval.commitA o2.coin)) = (Specie.RefChainChain.rawAt 130).executionRoot))))
                    stepV "execution_root REJECTS a second matured commitment replaced by ZERO"
                      (fun _ => toString (decide (¬ (powDigestBytesA (Specie.RefChainTip.tipExecA m.2 m2.2 i0.slot o1.slot o2.slot
                        (toA12 m.1) (toA12 ZERO) (Specie.DigEval.commitA i0.coin) (Specie.DigEval.commitA o1.coin)
                        (Specie.DigEval.commitA o2.coin)) = (Specie.RefChainChain.rawAt 130).executionRoot))))
'''
d = one(d, ANCH, NEWCTL + ANCH, "new controls")

NEWFN = r'''
/-- **block 2's coinbase split and the tip's two matured coins**, against the exporter's `cb2` record and the ring the chain builds. -/
def mainTwoMatured : IO Unit := do
  IO.eprintln "  ==== block 2 pays TWO coinbase outputs; the tip matures TWO coins ===="
  match decAt 2 with
  | none => IO.eprintln "  FAIL  block 2's body does not decode"
  | some d2 =>
    stepV "block 2 decodes to TWO coinbase outputs, nothing matured, no transactions"
      (fun _ => toString (decide (d2.coinbase.length = 2 ∧ d2.maturedSlots = [] ∧ d2.txs.isEmpty = true)))
    stepV "block 2's decoded outputs == the exporter's cb2 record (amounts and owners, both outputs)"
      (fun _ => toString (decide
        ((d2.coinbase.getD 0 (0, ZERO)).1 = Specie.RefChainChain130.cb2FirstAmount
          ∧ (d2.coinbase.getD 0 (0, ZERO)).2 = Specie.RefChainTip.wOf Specie.RefChainChain130.cb2FirstOwnerLimbs
          ∧ (d2.coinbase.getD 1 (0, ZERO)).1 = Specie.RefChainChain130.cb2SecondAmount
          ∧ (d2.coinbase.getD 1 (0, ZERO)).2 = Specie.RefChainTip.wOf Specie.RefChainChain130.cb2SecondOwnerLimbs)))
    stepV "the amounts split the emission: the two outputs sum to the emission of height 2 (cb_emission at block 2)"
      (fun _ => toString (decide (Specie.RefChainBlock129.cbEmissionPropAt (Specie.RefChainChain.hdrOf 2) (bodyAt 2 d2))))
    stepV "the Array-evaluated coinbase salts of block 2's two outputs (indices 0 and 1) == the exporter's"
      (fun _ => toString (decide (∀ i : Fin 12,
        ((saltAk 2 0).getD i.val 0).val = Specie.RefChainChain130.cb2FirstSaltLimbs.getD i.val 0
        ∧ ((saltAk 2 1).getD i.val 0).val = Specie.RefChainChain130.cb2SecondSaltLimbs.getD i.val 0)))
    stepV "cb_leaves at block 2: BOTH coinbase commitments are non-ZERO"
      (fun _ => toString (decide (cbLeavesPropAt 2 d2)))
    stepV "block 2's two Array-computed commitments ARE the pushed ones (ringPushMatchesAt 2)"
      (fun _ => toString (decide (ringPushMatchesAt 2 d2)))
  stepV "the ring's pushed list at block 2 is [first, second] and IS the ring entering the tip's slot 2"
    (fun _ => toString (decide (cbCommitsAt 2 = Specie.RefChainTip.tipRing 2 ∧ (cbCommitsAt 2).length = 2)))
  stepV "discrimination: the two pushed commitments differ, and their swap is NOT the exported slot 2"
    (fun _ => toString (decide ((cbCommitsAt 2).getD 0 ZERO ≠ (cbCommitsAt 2).getD 1 ZERO
      ∧ [(cbCommitsAt 2).getD 1 ZERO, (cbCommitsAt 2).getD 0 ZERO] ≠ Specie.RefChainTip.tipRing 2)))
  match Specie.RefChainTip.tipDecoded with
  | none => IO.eprintln "  FAIL  the tip does not decode"
  | some d =>
    match hm : (Specie.RefChainTip.tipBodyOf d).matured with
    | [m, m2] =>
      stepV "the tip matures TWO coins and the ring's pop at 130 is those two commitments"
        (fun _ => toString (decide (ringPopM 7 Specie.RefChainTip.tipRing Specie.RefChainTip.tipHeightI = [m.1, m2.1])))
      stepV "the tip's two matured commitments ARE block 2's two coinbase commitments, in order"
        (fun _ => toString (decide (m.1 = (cbCommitsAt 2).getD 0 ZERO ∧ m2.1 = (cbCommitsAt 2).getD 1 ZERO)))
      stepV "the tip's two matured commitments are the exporter's block-2 commitments (limbs)"
        (fun _ => toString (decide (m.1 = Specie.RefChainTip.wOf (Specie.RefChainChain130.cbCommitLimbsAt 2)
          ∧ m2.1 = Specie.RefChainTip.wOf Specie.RefChainChain130.cb2SecondCommitLimbs)))
      stepV "discrimination: the two matured SLOTS are distinct and the two matured commitments are distinct"
        (fun _ => toString (decide (m.2 ≠ m2.2 ∧ m.1 ≠ m2.1)))
    | _ => IO.eprintln "  FAIL  the tip's matured list does not have exactly two entries"
  IO.eprintln "  ==== done (the split and the two matured coins) ===="

'''
d = one(d, "def main93 : IO Unit := do\n", NEWFN + "def main93 : IO Unit := do\n", "mainTwoMatured placement")
m0 = d.index("def main : IO Unit := do\n")
d = d[:m0] + ("def main : IO Unit := do\n  Specie.RefChainTip.tipMain\n  Specie.RefChainTip.tipMainB\n  Specie.RefChainBlock129.main129\n  Specie.RefChainBlock129.main129b\n"
              "  Specie.RefChainUniform.main129V\n  Specie.RefChainUniform.main130V\n  Specie.RefChainUniform.mainTwoMatured\n  Specie.RefChainUniform.main93\n")

d = re.sub(r"\bSpecie\.RefChain(Chain130|Chain|Tip|Uniform|Block129|CompleteTip)\b", lambda m: "Specie.RefChain" + {"Chain130": "130TwoMaturedCoins", "Chain": "TwoMaturedCoins", "Tip": "TipTwoMaturedCoins", "Uniform": "UniformTwoMaturedCoins", "Block129": "Block129TwoMaturedCoins", "CompleteTip": "CompleteTipTwoMaturedCoins"}[m.group(1)], d)
d = rx(d, r"\bcompleteness_130_at\b", "completeness_130F6_at", 1, "completeness_130_at")
d = rx(d, r"\bcompleteness_130\b", "completeness_130F6", len(re.findall(r"\bcompleteness_130\b", d)), "completeness_130")
d = rx(d, r"\bcompleteFacts130\b", "completeFacts130F6", len(re.findall(r"\bcompleteFacts130\b", d)), "completeFacts130")

out = R / "ci/lean/refchain_tip_driver_two_matured_coins.lean"
out.write_text("-- GENERATED by ci/gen_refchain_driver_two_matured_coins.py from the driver in ci/lean/validate_refchain_tip.sh. Do not edit.\n" + d)
print("wrote", out, len(d.splitlines()), "lines")
