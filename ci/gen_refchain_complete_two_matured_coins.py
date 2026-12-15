#!/usr/bin/env python3
"""Generate the Lean completeness theorem and chain instance for a tip that matures two coins.

Writes formal/instances/RefChainCompleteTipTwoMaturedCoins.lean from the baseline
RefChainCompleteTip.lean by anchored edits. Block 2 pays two coinbase outputs and the tip
matures both coins. The whole baseline file is regenerated under the variant's module names.
Changes against the baseline:   * coinsCheckB / hcoins_of_check / ringAt_known: a height's ring
push is a list of     commitments (cbCommitsAt); block 2 pushes two, every other height one. The
sweep checks     count, commitment and canonicality for every output at heights 1..129.   *
t_hfree: the free-slot witness avoids five op slots (both matured, input, two outputs).   *
completeFacts130 / completeness_130: matured-coin facts range over a two-element list. Every
edit asserts its anchor count. Usage: [repo-root] (default: this repo).
"""
import pathlib, re, sys

R = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[1]
s = (R / "formal/instances/RefChainCompleteTip.lean").read_text()


def one(old, new, label, n=1):
    """Replace a literal text exactly n times, asserting the count."""
    global s
    assert s.count(old) == n, (label, old[:80], "expected", n, "found", s.count(old))
    s = s.replace(old, new)


def sub(pat, rep, n, label, flags=0):
    """Regex-substitute in the working text, asserting exactly n matches."""
    global s
    have = len(re.findall(pat, s, flags))
    assert have == n, (label, pat[:80], "expected", n, "found", have)
    s = re.sub(pat, rep, s, flags=flags)


def seg(start, end, new, label):
    """Replace the span from a unique start marker up to a unique end marker."""
    global s
    assert s.count(start) == 1 and s.count(end) == 1, (label, s.count(start), s.count(end))
    i, j = s.index(start), s.index(end)
    assert i < j, label
    s = s[:i] + new + s[j:]


one("    (hcoins : ∀ i, 1 ≤ i → i < 130 → ∃ c, Specie.Machines.MaturedRest.CanonCoin c ∧ commit H c = Specie.RefChainUniform.cbCommitAt i) :\n    ∀ n, 1 ≤ n",
    "    (hcoins : ∀ i, 1 ≤ i → i < 130 → ∀ w ∈ Specie.RefChainUniform.cbCommitsAt i, ∃ c, Specie.Machines.MaturedRest.CanonCoin c ∧ commit H c = w) :\n    ∀ n, 1 ≤ n",
    "ringAt_known hyp")
one("(Specie.RefChainUniform.ringAt (m' + 1)) ((m' + 1 : Nat) : Int) [Specie.RefChainUniform.cbCommitAt (m' + 1)] := rfl",
    "(Specie.RefChainUniform.ringAt (m' + 1)) ((m' + 1 : Nat) : Int) (Specie.RefChainUniform.cbCommitsAt (m' + 1)) := rfl", "ringAt_known def")
one("      · simp only [List.mem_singleton] at hw\n        subst hw\n        exact hcoins (m' + 1) (by omega) (by omega)\n",
    "      · exact hcoins (m' + 1) (by omega) (by omega) w hw\n", "ringAt_known pushed")

NEWCHECK = r'''/-- **the executed form of `hcoins`**: for every height 1..129 the body decodes to as many coinbase outputs as the ring pushes commitments (ONE, but TWO at block 2),
    each output's pushed commitment IS the exported one (`ringPushMatchesAt`), and each output's coin is canonical. Heights 1..128 are the sweep's own `ringPushMatchesAt`;
    this is the same comparison with the canonicality of every coin added, and height 129. -/
def coinsCheckB : Bool := (List.range 129).all (fun j =>
  match Specie.RefChainUniform.decAt (j + 1) with
  | some d => decide (d.coinbase.length = (Specie.RefChainUniform.cbCommitsAt (j + 1)).length)
      && decide (Specie.RefChainUniform.ringPushMatchesAt (j + 1) d)
      && decide (∀ k, k < d.coinbase.length → CanonOwnAmt (Specie.RefChainUniform.cbCoinK (j + 1) d k))
  | none => false)

theorem hcoins_of_check (h : coinsCheckB = true) :
    ∀ i, 1 ≤ i → i < 130 → ∀ w ∈ Specie.RefChainUniform.cbCommitsAt i, ∃ c, Specie.Machines.MaturedRest.CanonCoin c
      ∧ commit (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) c = w := by
  intro i hi1 hi2 w hw
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj := (List.all_eq_true.1 h) j (List.mem_range.2 (by omega))
  revert hj
  cases hd : Specie.RefChainUniform.decAt (j + 1) with
  | none => intro hj; simp at hj
  | some d =>
    intro hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨⟨hlen, hpush⟩, hcan⟩ := hj
    obtain ⟨k, hk, hkw⟩ := List.mem_iff_getElem.mp hw
    have hk' : k < d.coinbase.length := by omega
    obtain ⟨ho, ha0, ha1⟩ := hcan k hk'
    refine ⟨Specie.RefChainUniform.cbCoinK (j + 1) d k,
      ⟨ho, coinbaseSalt_canon ((j + 1 : Nat) : Int) k, ha0, ha1⟩, ?_⟩
    have hce := Specie.RefChainUniform.cb_commit_is_exported (j + 1) d k hk' hpush
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] at hce
    exact hce.trans hkw

'''
seg("/-- **the executed form of `hcoins`**", "/-- the zero auxiliary public data", NEWCHECK, "coinsCheckB")

NEWFREE = r'''theorem t_hfree {d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness}
    {tx : Tx Specie.Protocol.SigVerifyInst.SigWitness} {i0 : Input Specie.Protocol.SigVerifyInst.SigWitness}
    {o1 o2 : Specie.Protocol.Output} {mc mc2 : Word} {ms ms2 : Nat}
    (htxb : (Specie.RefChainTip.tipBodyOf d).txs = [tx]) (hrelb : (Specie.RefChainTip.tipBodyOf d).releases = [])
    (hmat : (Specie.RefChainTip.tipBodyOf d).matured = [(mc, ms), (mc2, ms2)])
    (hin : tx.inputs = [i0]) (hout : tx.outputs = [o1, o2]) (hspend : tx.kind = Kind.spend)
    (hislot : i0.slot = Specie.RefChainTip.tipInSlot) :
    ∀ j, ∃ i, i < 2 ^ 30 ∧ Specie.Machines.WitnessFold.liveBefore (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
      (Specie.RefChainTip.tipBodyOf d) Specie.RefChainTip.tipState j i = ZERO := by
  have hslots : ∀ a ∈ Specie.Protocol.ExecLink.opSpecs (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) (Specie.RefChainTip.tipBodyOf d),
      a.slot = ms ∨ a.slot = ms2 ∨ a.slot = i0.slot ∨ a.slot = o1.slot ∨ a.slot = o2.slot := by
    intro a ha
    simp only [Specie.Protocol.ExecLink.opSpecs, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
      hmat, hrelb, htxb] at ha
    rcases ha with (⟨m, hm, rfl⟩ | ⟨k, hk, hka⟩) | ⟨r, hr, rfl⟩
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · left; rfl
      · right; left; rfl
    · have hk0 : k = 0 := by simpa using hk
      subst hk0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hka
      simp [Specie.Protocol.ExecLink.txSpecs, hin, hout, hspend] at hka
      rcases hka with rfl | rfl | rfl
      · right; right; left; rfl
      · right; right; right; left; rfl
      · right; right; right; right; rfl
    · simp at hr
  intro j
  obtain ⟨i, hi6, hi⟩ : ∃ i, i < 6 ∧ i ≠ ms ∧ i ≠ ms2 ∧ i ≠ i0.slot ∧ i ≠ o1.slot ∧ i ≠ o2.slot := by
    by_contra hcon
    push_neg at hcon
    have h0 := hcon 0 (by norm_num); have h1 := hcon 1 (by norm_num); have h2 := hcon 2 (by norm_num)
    have h3 := hcon 3 (by norm_num); have h4 := hcon 4 (by norm_num); have h5 := hcon 5 (by norm_num)
    omega
  refine ⟨i, by omega, ?_⟩
  obtain ⟨hi1, hi2, hi3, hi4, hi5⟩ := hi
  unfold Specie.Machines.WitnessFold.liveBefore
  rw [foldl_specStep_off i _ ?_]
  · unfold Specie.RefChainTip.tipState State.write
    rw [if_neg (by rw [← hislot] at *; intro h; exact hi3 h)]
  · intro a ha
    have ha' := List.mem_of_mem_take ha
    rcases hslots a ha' with h | h | h | h | h <;> (rw [h]; omega)

'''
seg("theorem t_hfree {d : Specie.CV2.Decoded", "/-- **the executed facts `completeness_130` assumes about the decoded tip**", NEWFREE, "t_hfree")

nb = len(re.findall(r"\(mc : Word\) \(ms : Nat\)", s))
nl = len(re.findall(r"\[\(mc, ms\)\]", s))
nsn = len(re.findall(r"tipStateNextOf o1\.slot o2\.slot ms\s+\(commit Specie\.RefChainPrim\.H o1\.coin\)\s+\(commit Specie\.RefChainPrim\.H o2\.coin\) mc", s))
nsr = len(re.findall(r"tipStateNextRootA o1\.slot o2\.slot ms\s+\(Specie\.DigEval\.commitA o1\.coin\) \(Specie\.DigEval\.commitA o2\.coin\) mc", s))
nex = len(re.findall(r"tipExecA ms i0\.slot o1\.slot o2\.slot \(toA12 mc\)", s))
print("complete: binders %d lists %d statenext %d stateroot %d exec %d" % (nb, nl, nsn, nsr, nex))
sub(r"\(mc : Word\) \(ms : Nat\)", "(mc mc2 : Word) (ms ms2 : Nat)", nb, "binder")
sub(r"\[\(mc, ms\)\]", "[(mc, ms), (mc2, ms2)]", nl, "list")
sub(r"\bo1 o2 mc ms\b", "o1 o2 mc mc2 ms ms2", len(re.findall(r"\bo1 o2 mc ms\b", s)), "call")
sub(r"tipStateNextRootA o1\.slot o2\.slot ms\s+\(Specie\.DigEval\.commitA o1\.coin\) \(Specie\.DigEval\.commitA o2\.coin\) mc",
    "tipStateNextRootA o1.slot o2.slot ms ms2\n             (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) mc mc2", nsr, "stateroot")
sub(r"tipExecA ms i0\.slot o1\.slot o2\.slot \(toA12 mc\)", "tipExecA ms ms2 i0.slot o1.slot o2.slot (toA12 mc) (toA12 mc2)", nex, "exec")

one("  ∧ ms < 1073741824\n  ∧ Specie.Machines.SelCanon.CommitRows.WCanon mc\n", "  ∧ ms < 1073741824\n  ∧ ms2 < 1073741824\n  ∧ Specie.Machines.SelCanon.CommitRows.WCanon mc\n  ∧ Specie.Machines.SelCanon.CommitRows.WCanon mc2\n", "facts")
one("    (hms : ms < 1073741824) (hmcC : Specie.Machines.SelCanon.CommitRows.WCanon mc)\n", "    (hms : ms < 1073741824) (hms2 : ms2 < 1073741824)\n    (hmcC : Specie.Machines.SelCanon.CommitRows.WCanon mc) (hmcC2 : Specie.Machines.SelCanon.CommitRows.WCanon mc2)\n", "hyps")
one("    · intro m hm\n      rw [hmat] at hm\n      simp only [List.mem_singleton] at hm\n      subst hm; exact hms\n",
    "    · intro m hm\n      rw [hmat] at hm\n      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm\n      rcases hm with rfl | rfl\n      · exact hms\n      · exact hms2\n", "hB matured")
one("    · intro m hm\n      rw [hmat] at hm\n      simp only [List.mem_singleton] at hm\n      subst hm; exact hmcC\n",
    "    · intro m hm\n      rw [hmat] at hm\n      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm\n      rcases hm with rfl | rfl\n      · exact hmcC\n      · exact hmcC2\n", "BodyCanon matured")
one("""    rw [hmat] at hfr
    rw [hmat] at hm
    simp only [List.mem_singleton] at hm
    rw [hm]
    have hmem : mc ∈ ringPopM 7 (Specie.RefChainUniform.ctx130 (Specie.RefChainBlock129.body129 pd)).ring
        Specie.RefChainTip.tipHdr.height := by rw [← hfr]; simp
    exact hknown _ _ hmem""",
    """    rw [hmat] at hfr
    rw [hmat] at hm
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hmem : mc ∈ ringPopM 7 (Specie.RefChainUniform.ctx130 (Specie.RefChainBlock129.body129 pd)).ring
          Specie.RefChainTip.tipHdr.height := by rw [← hfr]; simp
      exact hknown _ _ hmem
    · have hmem : mc2 ∈ ringPopM 7 (Specie.RefChainUniform.ctx130 (Specie.RefChainBlock129.body129 pd)).ring
          Specie.RefChainTip.tipHdr.height := by rw [← hfr]; simp
      exact hknown _ _ hmem""", "hM")
one("    (hcoins : ∀ i, 1 ≤ i → i < 130 → ∃ c, Specie.Machines.MaturedRest.CanonCoin c\n      ∧ commit (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) c = Specie.RefChainUniform.cbCommitAt i)\n",
    "    (hcoins : ∀ i, 1 ≤ i → i < 130 → ∀ w ∈ Specie.RefChainUniform.cbCommitsAt i, ∃ c, Specie.Machines.MaturedRest.CanonCoin c\n      ∧ commit (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) c = w)\n", "hcoins hyp")
one("CF.1 CF.2.1 CF.2.2.1 CF.2.2.2.1 CF.2.2.2.2.1 CF.2.2.2.2.2.1 zeroAux 0 0 0 zeroAux_cw\n    CF.2.2.2.2.2.2.1 (hcoins_of_check hcc) hr130 CF.2.2.2.2.2.2.2 hbr",
    "CF.1 CF.2.1 CF.2.2.1 CF.2.2.2.1 CF.2.2.2.2.1 CF.2.2.2.2.2.1 CF.2.2.2.2.2.2.1 CF.2.2.2.2.2.2.2.1 zeroAux 0 0 0 zeroAux_cw\n    CF.2.2.2.2.2.2.2.2.1 (hcoins_of_check hcc) hr130 CF.2.2.2.2.2.2.2.2.2 hbr", "at call")

sub(r"\bSpecie\.RefChain(Chain130|Chain|Tip|Uniform|Block129|CompleteTip)\b", lambda m: "Specie.RefChain" + {"Chain130": "130TwoMaturedCoins", "Chain": "TwoMaturedCoins", "Tip": "TipTwoMaturedCoins", "Uniform": "UniformTwoMaturedCoins", "Block129": "Block129TwoMaturedCoins", "CompleteTip": "CompleteTipTwoMaturedCoins"}[m.group(1)], len(re.findall(r"\bSpecie\.RefChain(Chain130|Chain|Tip|Uniform|Block129|CompleteTip)\b", s)), "rename")
sub(r"\bcompleteness_130_at\b", "completeness_130F6_at", len(re.findall(r"\bcompleteness_130_at\b", s)), "at")
sub(r"\bcompleteness_130\b", "completeness_130F6", len(re.findall(r"\bcompleteness_130\b", s)), "completeness")
sub(r"\bcompleteFacts130\b", "completeFacts130F6", len(re.findall(r"\bcompleteFacts130\b", s)), "facts")
sub(r"\bchain_complete_130\b", "chain_complete_130F6", len(re.findall(r"\bchain_complete_130\b", s)), "chain_complete")
header = ("-- GENERATED by ci/gen_refchain_complete_two_matured_coins.py from `formal/instances/RefChainCompleteTip.lean`. two-matured-coins variant: block 2 pays TWO coinbase outputs, so the shared prefix changes from\n"
          "-- height 2 and the tip matures TWO coins. Do not edit; edit the generator. The baseline file is not modified. Every RefChain module this file names is its two-matured-coins variant twin.\n")
(R / "formal/instances/RefChainCompleteTipTwoMaturedCoins.lean").write_text(header + s)
print("wrote RefChainCompleteTipTwoMaturedCoins.lean", len(s.splitlines()), "lines")
