#!/usr/bin/env python3
"""Generate the completeness theorem for a chain whose tip is a v3 BRIDGE_REGISTER transaction.

Reads formal/instances/RefChainCompleteTip.lean and writes
formal/instances/RefChainCompleteTipRegister.lean by anchored edits. The baseline's t_hfree,
completeFacts130, completeness_130 and completeness_130_at are restated over the register tip
modules; helpers that do not mention the tip are opened from the baseline, not copied.
Differences from the spend proof: the free-slot witness avoids four op slots (matured, input,
output, register slot 0); BodyCanon.treg becomes real because the chain id is a compression
output; the block has one input, one output, no v2 and one v3 transaction. Every edit asserts
its match count, so a change to the baseline fails the script. Usage:
gen_refchain_complete_register.py [repo_root]
"""
import pathlib, re, sys

R = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[1]
src = (R / "formal/instances/RefChainCompleteTip.lean").read_text()
a = src.index("theorem t_hfree {d : Specie.CV2.Decoded")
b = src.index("-- ── the genesis body's shape, evaluated")
assert src.count("theorem t_hfree {d : Specie.CV2.Decoded") == 1
s = src[a:b].rstrip() + "\n"


def sub(pat, rep, n, label, flags=0):
    global s
    have = len(re.findall(pat, s, flags))
    assert have == n, (label, pat[:80], "expected", n, "found", have)
    s = re.sub(pat, rep, s, flags=flags)


def one(old, new, label, n=1):
    global s
    assert s.count(old) == n, (label, old[:80], "expected", n, "found", s.count(old))
    s = s.replace(old, new)


ta = s.index("theorem t_hfree")
tb = s.index("/-- **the executed facts `completeness_130` assumes about the decoded tip**")
HFREE = r'''theorem t_hfreeF3 {d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness}
    {tx : Tx Specie.Protocol.SigVerifyInst.SigWitness} {i0 : Input Specie.Protocol.SigVerifyInst.SigWitness}
    {o1 : Specie.Protocol.Output} {cid : Word} {p : RegParams} {mc : Word} {ms : Nat}
    (htxb : (Specie.RefChainTip.tipBodyOf d).txs = [tx]) (hrelb : (Specie.RefChainTip.tipBodyOf d).releases = [])
    (hmat : (Specie.RefChainTip.tipBodyOf d).matured = [(mc, ms)])
    (hin : tx.inputs = [i0]) (hout : tx.outputs = [o1]) (hreg : tx.kind = Kind.register cid p)
    (hislot : i0.slot = Specie.RefChainTip.tipInSlot) :
    ∀ j, ∃ i, i < 2 ^ 30 ∧ Specie.Machines.WitnessFold.liveBefore (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
      (Specie.RefChainTip.tipBodyOf d) Specie.RefChainTip.tipState j i = ZERO := by
  have hslots : ∀ a ∈ Specie.Protocol.ExecLink.opSpecs (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) (Specie.RefChainTip.tipBodyOf d),
      a.slot = ms ∨ a.slot = i0.slot ∨ a.slot = o1.slot ∨ a.slot = 0 := by
    intro a ha
    simp only [Specie.Protocol.ExecLink.opSpecs, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
      hmat, hrelb, htxb] at ha
    rcases ha with (⟨m, hm, rfl⟩ | ⟨k, hk, hka⟩) | ⟨r, hr, rfl⟩
    · simp only [List.mem_singleton] at hm; subst hm; left; rfl
    · have hk0 : k = 0 := by simpa using hk
      subst hk0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hka
      simp [Specie.Protocol.ExecLink.txSpecs, hin, hout, hreg] at hka
      rcases hka with rfl | rfl | rfl
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; rfl
    · simp at hr
  intro j
  obtain ⟨i, hi5, hi⟩ : ∃ i, i < 5 ∧ i ≠ ms ∧ i ≠ i0.slot ∧ i ≠ o1.slot ∧ i ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h0 := hcon 0 (by norm_num); have h1 := hcon 1 (by norm_num); have h2 := hcon 2 (by norm_num)
    have h3 := hcon 3 (by norm_num); have h4 := hcon 4 (by norm_num)
    omega
  refine ⟨i, by omega, ?_⟩
  obtain ⟨hi1, hi2, hi3, hi4⟩ := hi
  unfold Specie.Machines.WitnessFold.liveBefore
  rw [foldl_specStep_off i _ ?_]
  · unfold Specie.RefChainTip.tipState State.write
    rw [if_neg (by rw [← hislot] at *; intro h; exact hi2 h)]
  · intro a ha
    have ha' := List.mem_of_mem_take ha
    rcases hslots a ha' with h | h | h | h <;> (rw [h]; omega)

'''
s = s[:ta] + HFREE + s[tb:]

s = s.replace("Specie.RefChainTip.", "Specie.RefChainTipRegister.")
sub(r"Specie\.RefChainUniform\.(valid_block_130|facts130|txFacts130|ctx130)\b", r"Specie.RefChainUniformRegister.\1", 9 - 0, "uniform names") if False else None
n_u = len(re.findall(r"Specie\.RefChainUniform\.(valid_block_130|facts130|txFacts130|ctx130)\b", s))
assert n_u >= 8, n_u
s = re.sub(r"Specie\.RefChainUniform\.(valid_block_130|facts130|txFacts130|ctx130)\b", r"Specie.RefChainUniformRegister.\1", s)
sub(r"Specie\.RefChainChain\.rawAt 130", "Specie.RefChainRegister.rawAt 130", 8, "rawAt 130")
sub(r"Specie\.RefChainUniform\.ringAt130_eq_tipRingB", "ringAt130F3_eq_tipRingB", 2, "ringB")
sub(r"Specie\.RefChainUniform\.ringAt130_eq_tipRing\b", "ringAt130F3_eq_tipRing", 1, "ringEq")

one("(o1 o2 : Specie.Protocol.Output) (mc : Word) (ms : Nat)", "(o1 : Specie.Protocol.Output) (cid : Word) (p : RegParams) (mc : Word) (ms : Nat)", "binder", 4)
sub(r"completeFacts130 d pd tx i0 o1 o2 mc ms", "completeFacts130 d pd tx i0 o1 cid p mc ms", 2, "facts uses")
one("(hout : tx.outputs = [o1, o2])", "(hout : tx.outputs = [o1])", "hout", 2)
HREG = ("(hreg : tx.kind = Kind.register cid p)\n"
        "    (hcid : cid = Specie.DigEval.wordOfK (Specie.DigEval.chainIdFoldA Specie.RefChainPrim.Qprod p))\n"
        "    (hB : Specie.RefChainTipRegister.tipRegB cid p = true)")
one("(hspend : tx.kind = Kind.spend)", HREG, "hspend", 2)
sub(r"tipStateNextRootA o1\.slot o2\.slot ms\s+\(Specie\.DigEval\.commitA o1\.coin\) \(Specie\.DigEval\.commitA o2\.coin\) mc",
    "tipStateNextRootA o1.slot ms (Specie.DigEval.commitA o1.coin) mc", 2, "state root args")
sub(r"tipExecA ms i0\.slot o1\.slot o2\.slot \(toA12 mc\)\s+\(Specie\.DigEval\.commitA i0\.coin\) \(Specie\.DigEval\.commitA o1\.coin\)\s+\(Specie\.DigEval\.commitA o2\.coin\)",
    "tipExecA ms i0.slot o1.slot (toA12 mc)\n             (Specie.DigEval.commitA i0.coin) (Specie.DigEval.commitA o1.coin) (toA12 cid)", 2, "exec args")
BRPAT = (r"\(hbr : powDigestBytesA \(bridgeRootA Specie\.RefChainPrim\.Qprod\s+\(registryRootS Specie\.RefChainPrim\.Qprod \[\(0, Specie\.Machines\.BridgeModel\.sentinelEntry\)\] 30\)\s+"
         r"\(nullifierRootS \[\(0, Specie\.Machines\.BridgeModel\.sentinelNLeaf\)\] 30\) \(toA12 ZERO\)\)\s+= \(Specie\.RefChainRegister\.rawAt 130\)\.bridgeRoot\)")
BRREP = ("(hbr0 : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod\n"
         "             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)\n"
         "             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))\n"
         "           = (Specie.RefChainChain.rawAt 129).bridgeRoot)\n"
         "    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod\n"
         "             (registryRootS Specie.RefChainPrim.Qprod (Specie.RefChainTipRegister.tipRegOcc cid p) 30)\n"
         "             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30)\n"
         "             (Specie.RefChainTipRegister.tipBridgeDigestA (toA12 cid)))\n"
         "           = (Specie.RefChainRegister.rawAt 130).bridgeRoot)")
sub(BRPAT, lambda m: BRREP, 2, "bridge root premise")
one("[i0.coin, o1.coin, o2.coin]", "[i0.coin, o1.coin]", "coin list", 2)

one("have V := Specie.RefChainUniformRegister.valid_block_130 ReleaseAccepted d pd tx i0 o1 o2 mc ms hd hpd htx hrel hin hout hmat\n    hspend hislot F T hpow hps hpr hrr hsr hex hbr",
    "have V := Specie.RefChainUniformRegister.valid_block_130 ReleaseAccepted d pd tx i0 o1 cid p mc ms hd hpd htx hrel hin hout hmat\n    hreg hcid hB hislot F T hpow hps hpr hrr hsr hex hbr0 hbr", "V")
one("""      have hc := hcoinC o.coin (by
        rw [hout] at ho
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ho ⊢
        rcases ho with rfl | rfl <;> simp)""",
    """      have hc := hcoinC o.coin (by
        rw [hout] at ho
        simp only [List.mem_singleton] at ho
        rw [ho]; simp)""", "tout coin")
one("""        have hc := hcoinC o.coin (by
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ho' ⊢
          rcases ho' with rfl | rfl <;> simp)""",
    """        have hc := hcoinC o.coin (by
          simp only [List.mem_singleton] at ho'
          rw [ho']; simp)""", "hB coin")
one("""    · intro t ht a cid mc' hk
      rw [htxb] at ht
      simp only [List.mem_singleton] at ht
      subst ht
      rw [hspend] at hk; cases hk
    · intro t ht cid p hk
      rw [htxb] at ht
      simp only [List.mem_singleton] at ht
      subst ht
      rw [hspend] at hk; cases hk""",
    """    · intro t ht a cid' mc' hk
      rw [htxb] at ht
      simp only [List.mem_singleton] at ht
      subst ht
      rw [hreg] at hk; cases hk
    · -- `treg` is REAL for a register: the registered chain id is canonical, being `chainIdFold` (a compression output)
      intro t ht cid' p' hk
      rw [htxb] at ht
      simp only [List.mem_singleton] at ht
      subst ht
      rw [hreg] at hk
      cases hk
      rw [hcid, Specie.RefChainTipRegister.wordOfK_chainIdFoldA]
      exact Specie.RefChainTipRegister.chainIdFold_wcanon _ _""", "tlock treg")
one("have hv : tx.kind.version = 1 := by rw [hspend]; rfl", "have hv : tx.kind.version = 3 := by rw [hreg]; rfl", "hv")
one("have e2 : Specie.Protocol.totalOutputs (Specie.RefChainTipRegister.tipBodyOf d) = 2 := by", "have e2 : Specie.Protocol.totalOutputs (Specie.RefChainTipRegister.tipBodyOf d) = 1 := by", "e2")
one("have e4 : Specie.Protocol.countKind (Specie.RefChainTipRegister.tipBodyOf d) 3 = 0 := by", "have e4 : Specie.Protocol.countKind (Specie.RefChainTipRegister.tipBodyOf d) 3 = 1 := by", "e4")
one("(t_hfree (by show d.txs = [tx]; exact htx) (by show d.releases = []; exact hrel) hmat hin hout hspend hislot)",
    "(t_hfreeF3 (by show d.txs = [tx]; exact htx) (by show d.releases = []; exact hrel) hmat hin hout hreg hislot)", "t_hfree call")
one("completeness_130 ReleaseAccepted d pd tx i0 o1 o2 mc ms hd hpd htx hrel hin hout hmat hspend hislot F T hpow\n    hps hpr hrr hsr hex CF.1",
    "completeness_130 ReleaseAccepted d pd tx i0 o1 cid p mc ms hd hpd htx hrel hin hout hmat hreg hcid hB hislot F T hpow\n    hps hpr hrr hsr hex CF.1", "at call")
one("CF.2.2.2.2.2.2.2 hbr", "CF.2.2.2.2.2.2.2 hbr0 hbr", "at call tail")
sub(r"\bcompleteness_130_at\b", "completeness_130F3_at", 1, "at")
sub(r"\bcompleteness_130\b", "completeness_130F3", 4, "completeness")
sub(r"\bcompleteFacts130\b", "completeFacts130F3", 4, "facts")

header = '''import Specie.Block.ClassComplete
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000000

/-! # the tip is a v3 BRIDGE_REGISTER — the completeness theorem at height 130

GENERATED by `ci/gen_refchain_complete_register.py` from `RefChainCompleteTip.lean`; do not edit. See that generator for what a register changes. The statement is the baseline's,
over the tip (`RefChainTipRegister`, `RefChainUniformRegister`, `RefChainRegister` at 130); the tip's transaction is a 1-in/1-out v3 register whose chain id is the Array fold of its
params. `ModPremises` needs no premise a spend does not: `BodyCanon.treg` (the chain id is canonical) is the one that was vacuous at the baseline and is real here,
and it is DERIVED (from the executed `hcid` and `chainIdFold`'s compression shape), not assumed. -/

namespace Specie.RefChainCompleteTipRegister

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.Block.PowHeaderRel Specie.PermEval Specie.DigEval Specie.PowEval Specie.BridgeEval
open Specie.RingModel (RingM ringRootM ringStepM ringPopM slotOf)
open Specie.RefChainChainFixture Specie.RefChainPrim Specie.RefChainNative
open Specie.Machines.BaseDigits Specie.Machines.DigitExtraction
open Specie.RefChainCompleteTip

/-- the ring entering height 130, ring slot by slot, IS the exported tip ring (the tip's own coinbase is not in it) -/
instance : Decidable (∀ k, k < 128 → Specie.RefChainUniform.ringAt 130 k = Specie.RefChainTipRegister.tipRing k) :=
  Nat.decidableBallLT 128 _

def ringAt130F3_eq_tipRingB : Bool :=
  decide (∀ k, k < 128 → Specie.RefChainUniform.ringAt 130 k = Specie.RefChainTipRegister.tipRing k)

theorem tipRingF3_nil_off (k : Nat) (hk : ¬ k < 128) : Specie.RefChainTipRegister.tipRing k = [] := by
  have hlen : Specie.RefChain130Register.ringSlots.length = 128 := by rfl
  have hnone : Specie.RefChain130Register.ringSlots[k]? = none := List.getElem?_eq_none (by omega)
  simp [Specie.RefChainTipRegister.tipRing, hnone]

theorem ringAt130F3_eq_tipRing (h : ringAt130F3_eq_tipRingB = true) :
    Specie.RefChainUniform.ringAt 130 = Specie.RefChainTipRegister.tipRing := by
  unfold ringAt130F3_eq_tipRingB at h
  funext k
  by_cases hk : k < 128
  · exact (of_decide_eq_true h) k hk
  · rw [tipRingF3_nil_off k hk]
    refine Specie.RefChainUniform.ringAt_eq_nil 130 k (fun j _ _ he => ?_)
    have : j % 128 < 128 := by omega
    omega

'''
out = R / "formal/instances/RefChainCompleteTipRegister.lean"
out.write_text(header + s + "\nend Specie.RefChainCompleteTipRegister\n")
print("wrote", out, len((header + s).splitlines()), "lines")
