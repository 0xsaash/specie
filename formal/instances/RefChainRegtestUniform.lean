
import Specie.Machines.PowSpec
import Specie.Block.PowHeaderRel
import Specie.Protocol.ValidBlock
import Specie.Machines.CoinbaseLink
import Specie.Machines.ChainHistory
import Specie.Machines.Merkle
import Specie.Machines.FieldCollision
import Specie.Block.BodyWireDecode
import Specie.Block.DecodeGate
import Specie.Block.GatedDecode
import Specie.Block.CV2PayloadInst
import Specie.RefChainRegtestChain
import Mathlib.Tactic

/-!
Regtest fixture: a ValidBlock at every uniform height, and the Chained run over the chain.

Heights 1 to 8 of the regtest chain (ring depth 3, so 8 slots) are uniform: same difficulty bits,
same emission, an empty transaction list, one coinbase, an empty state, and a ring that fills
one slot per height. One parametric lemma (uniform_block) therefore gives all thirty-eight
ValidBlock fields at each of them. Block 9 and the tip come from their own fixtures, and the
Chained run composes all ten blocks. Chained needs no proof system, only linkage, validity,
and per-block work accounting. Genesis is the anchor, not a validated block: it is unmined
and carries no coinbase output. Names keep mainnet-era height spellings as labels.
-/

set_option maxHeartbeats 2000000

namespace Specie.RefChainRegtestUniform

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.Block.PowHeaderRel
open Specie.PermEval Specie.DigEval Specie.BridgeEval Specie.PowEval
open Specie.RingModel (RingM leafOf ringRootM ringStepM ringPopM slotOf)


/-- The body at height h, as model words. -/
def wordsAt (h : Nat) : List Word :=
  Specie.Block.BodyWireDecode.encodeBodyBytes
    (Specie.RefChainFields.bytesOf (Specie.RefChainRegtestChain.bodyBytesAt h))

/-- Height h's coinbase commitment, read from the exported data. -/
def cbCommitAt (h : Nat) : Word :=
  Specie.RefChainRegtestTip.wOf (Specie.RefChainRegtestChain.cbCommitLimbsAt h)

/-- The ring entering height h, built as the chain builds it: each height pushes into its popped slot. -/
def ringAt : Nat → RingM
  | 0 => fun _ => []
  | 1 => fun _ => []
  | h + 1 => Specie.Block.BlockComposition.ringNext 3 (ringAt h) (h : Int) [cbCommitAt h]

/-- ValidBlock.ring at every height from 1: the ring step is the defining recursion. -/
theorem ring_step_at (h : Nat) (hh : 1 ≤ h) :
    ringStepM 3 (ringAt h) ((h : Nat) : Int) [cbCommitAt h] (ringAt (h + 1)) := by
  cases h with
  | zero => exact absurd hh (by decide)
  | succ m => exact Specie.Block.BlockComposition.ringStepM_next 3 _ _ _

/-- The state entering every height from 1 to 9: empty. -/
def stEmpty : State := fun _ => ZERO

theorem stEmpty_off (k : Nat) (h : k ∉ ([] : List Nat)) : stEmpty k = ZERO := rfl

def stEmptyLeafA : Nat → Array Specie.Poseidon2.K := fun k => toA12 (stEmpty k)

theorem stEmptyLeafA_holds (k : Nat) : Holds (stEmptyLeafA k) (stEmpty k) := holds_toA12 _

def stEmptyRootA : Array Specie.Poseidon2.K := subS stEmptyLeafA [] 30 0

theorem stEmptyRoot_holds :
    Holds stEmptyRootA (Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 stEmpty) :=
  subS_holds stEmptyLeafA_holds stEmpty_off 30 0


def occAt (h : Nat) : List Nat :=
  if h ≤ 8 then (List.range h).filter (fun k => decide (k ≠ 0)) else List.range 8

def ringLeafA (h : Nat) : Nat → Array Specie.Poseidon2.K := fun k =>
  Specie.RefChainRingTwin.leafArrOf (ringAt h k)

theorem ringLeafA_holds (h k : Nat) :
    Holds (ringLeafA h k) (leafOf Specie.Poseidon2.PZ (ringAt h k)) :=
  Specie.RefChainRingTwin.leafArrOf_holds _

def ringRootAtA (h : Nat) : Array Specie.Poseidon2.K := Specie.RefChainRingTwin.subR (ringLeafA h) (occAt h) 3 0


theorem slotOf_nat (j : Nat) : slotOf 3 ((j : Nat) : Int) = j % 8 := by
  unfold slotOf RingModel.ringSlots
  omega

/-- A ring slot is empty if no earlier height maps to it. -/
theorem ringAt_eq_nil (H k : Nat) (hk : ∀ j, 1 ≤ j → j < H → j % 8 ≠ k) : ringAt H k = [] := by
  induction H with
  | zero => rfl
  | succ m ih =>
    match m with
    | 0 => rfl
    | n + 1 =>
      have hne : k ≠ slotOf 3 (((n + 1 : Nat)) : Int) := by
        rw [slotOf_nat]
        exact fun he => hk (n + 1) (by omega) (by omega) he.symm
      show (Specie.Block.BlockComposition.ringNext 3 (ringAt (n + 1)) (((n + 1 : Nat)) : Int)
              [cbCommitAt (n + 1)]) k = []
      simp only [Specie.Block.BlockComposition.ringNext, hne, if_false]
      exact ih (fun j h1 h2 => hk j h1 (by omega))

theorem ringAt_empty_off (H : Nat) (hH : H ≤ 10) (k : Nat) (hk : k ∉ occAt H) :
    leafOf Specie.Poseidon2.PZ (ringAt H k) = zlW 1 := by
  rw [ringAt_eq_nil H k ?_]
  · rfl
  intro j h1 h2 he
  unfold occAt at hk
  by_cases hle : H ≤ 8
  · rw [if_pos hle] at hk
    have hj : j % 8 = j := Nat.mod_eq_of_lt (by omega)
    rw [hj] at he
    subst he
    exact hk (List.mem_filter.mpr ⟨List.mem_range.mpr h2,
      by simp only [decide_eq_true_eq, ne_eq]; omega⟩)
  · rw [if_neg hle] at hk
    exact hk (List.mem_range.mpr (by omega))

def ringLeafA_at (H : Nat) : Nat → Array Specie.Poseidon2.K := ringLeafA H

theorem ringRootAtA_holds (H : Nat) (hH : H ≤ 10) :
    Holds (ringRootAtA H) (ringRootM 3 Specie.Poseidon2.PZ (ringAt H)) :=
  Specie.RefChainRingTwin.subR_holds (ringLeafA_holds H) (ringAt_empty_off H hH) 3 0


/-- Executed header-only and body-decidable checks at height h. -/
def uniformOkB (h : Nat) : Bool :=
  -- the body decodes, and to the uniform shape: one coinbase output, nothing matured, no txs, no releases
  (match Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H (wordsAt h) with
   | none => false
   | some d => decide (d.coinbase.length = 1) && decide (d.maturedSlots = [])
                 && d.txs.isEmpty && d.releases.isEmpty)
  && decide (Specie.Block.PowHeaderRel.digestWord (Specie.RefChainRegtestHistory.rawAt h).payloadRoot
        = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot (wordsAt h))
  && decide (powDigestBytesA stEmptyRootA = (Specie.RefChainRegtestHistory.rawAt h).stateRoot)
  && decide ((Specie.RefChainRegtestHistory.rawAt h).executionRoot = List.replicate 48 0)

instance (h : Nat) : Decidable (uniformOkB h = true) := by infer_instance


theorem descFrom_getLast (g : Nat → Header) (n : Nat) :
    (Specie.RefChainRegtestHistory.descFrom g n).getLast? = some (g 0) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      show (g (k + 1 + 1) :: Specie.RefChainRegtestHistory.descFrom g (k + 1)).getLast? = _
      rw [show Specie.RefChainRegtestHistory.descFrom g (k + 1)
            = g (k + 1) :: Specie.RefChainRegtestHistory.descFrom g k from rfl,
          List.getLast?_cons_cons]
      exact ih

/-- ValidBlock.covered at any height. -/
theorem covered_at (h : Nat) :
    ((Specie.RefChainRegtestHistory.descFrom Specie.RefChainRegtestHistory.hdrOf h).getLast?).map Header.height = some 0 := by
  rw [descFrom_getLast]
  rfl

/-- An all-zero 48-byte root field is the ZERO word. -/
theorem wordOfRoot_zero :
    Specie.Block.PowHeaderRel.wordOfRoot (List.replicate 48 0) = ZERO := by
  have h : ∀ j : Fin 12, Specie.Block.PowHeaderRel.wordOfRoot (List.replicate 48 0) j = ZERO j := by decide
  funext i
  exact h i


def decAt (h : Nat) : Option (Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :=
  Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H (wordsAt h)

/-- The structured body at height h, with nothing matured. -/
def bodyAt (h : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Body Specie.Protocol.SigVerifyInst.SigWitness :=
  Specie.RefChainRegtestTip.bodyOfDecodedMatured ((h : Nat) : Int) d [] (wordsAt h)

theorem uniform_next_state (P : Prim) (h : Nat)
    (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (htx : d.txs = []) (hrel : d.releases = []) (hmat : d.maturedSlots = []) :
    stEmpty
      = ((bodyAt h d).releases.foldl
          (fun s r => State.write s r.slot (commit P (releaseCoin P r)))
          ((bodyAt h d).matured.foldl (fun s m => State.write s m.2 m.1)
            (runState P stEmpty (bodyAt h d).txs (bodyAt h d).txs.length))) := by
  have htx' : (bodyAt h d).txs = [] := by show d.txs = []; exact htx
  have hrel' : (bodyAt h d).releases = [] := by show d.releases = []; exact hrel
  have hmat' : (bodyAt h d).matured = [] := by
    show (List.range d.maturedSlots.length).map _ = []
    rw [hmat]; rfl
  rw [htx', hrel', hmat']
  rfl

theorem uniform_matured_from_ring (h : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hmat : d.maturedSlots = []) (hpop : ringPopM 3 (ringAt h) ((h : Nat) : Int) = []) :
    (bodyAt h d).matured.map (·.1) = ringPopM 3 (ringAt h) ((h : Nat) : Int) := by
  have hmat' : (bodyAt h d).matured = [] := by
    show (List.range d.maturedSlots.length).map _ = []
    rw [hmat]; rfl
  rw [hmat', hpop]
  rfl

theorem uniform_pop_empty (h : Nat) (h1 : 1 ≤ h) (h2 : h ≤ 8) :
    ringPopM 3 (ringAt h) ((h : Nat) : Int) = [] := by
  unfold ringPopM
  rw [slotOf_nat]
  refine ringAt_eq_nil h (h % 8) (fun j hj1 hj2 he => ?_)
  have hjm : j % 8 = j := Nat.mod_eq_of_lt (by omega)
  have hhm : h % 8 = h % 8 := rfl
  rw [hjm] at he
  by_cases hh : h = 8
  · subst hh; omega
  · have : h % 8 = h := Nat.mod_eq_of_lt (by omega)
    rw [this] at he
    omega


theorem descFrom_cons (g : Nat → Header) (m : Nat) :
    Specie.RefChainRegtestHistory.descFrom g m = g m :: (Specie.RefChainRegtestHistory.descFrom g m).tail := by
  cases m <;> rfl

def ctxAt (m : Nat) (pb : Body Specie.Protocol.SigVerifyInst.SigWitness) :
    Context Specie.Protocol.SigVerifyInst.SigWitness RingM Specie.Machines.BridgeModel.BridgeM :=
  { parent := Specie.RefChainRegtestHistory.hdrOf m,
    older := (Specie.RefChainRegtestHistory.descFrom Specie.RefChainRegtestHistory.hdrOf m).tail,
    parentBody := pb,
    ring := ringAt (m + 1),
    bridge := Specie.Machines.BridgeModel.genesisBridge }

theorem ctxAt_ancestors (m : Nat) (pb : Body Specie.Protocol.SigVerifyInst.SigWitness) :
    (ctxAt m pb).parent :: (ctxAt m pb).older = Specie.RefChainRegtestHistory.descFrom Specie.RefChainRegtestHistory.hdrOf m :=
  (descFrom_cons Specie.RefChainRegtestHistory.hdrOf m).symm

/-- ValidBlock.chain at any height, from the same executed Boolean. -/
theorem chain_at (m : Nat) (hm : m ≤ 9) (h : Specie.RefChainRegtestHistory.chainOkB = true) :
    Chain Specie.Block.PowHeaderRel.headerIdOf (Specie.RefChainRegtestHistory.descFrom Specie.RefChainRegtestHistory.hdrOf m) := by
  refine Specie.RefChainRegtestHistory.chain_descFrom Specie.Block.PowHeaderRel.headerIdOf Specie.RefChainRegtestHistory.hdrOf m
    (fun i hi => Specie.RefChainRegtestHistory.linked_of_linkOkB i ?_)
  unfold Specie.RefChainRegtestHistory.chainOkB at h
  have hlen : Specie.RefChainRegtestChain.chainLen = 11 := rfl
  exact (List.all_eq_true.mp h) i (List.mem_range.mpr (by omega))

theorem height_at (m : Nat) :
    (Specie.RefChainRegtestHistory.hdrOf (m + 1)).height = (Specie.RefChainRegtestHistory.hdrOf m).height + 1 := by
  show (((m + 1 : Nat)) : Int) = ((m : Nat) : Int) + 1
  push_cast
  ring

theorem prev_at (m : Nat) (h : Specie.RefChainRegtestHistory.linkOkB m = true) :
    (Specie.RefChainRegtestHistory.hdrOf (m + 1)).prevId
      = Specie.Block.PowHeaderRel.headerIdOf (Specie.RefChainRegtestHistory.hdrOf m) :=
  (Specie.RefChainRegtestHistory.linked_of_linkOkB m h).1


theorem empty_state_root_at (i : Nat)
    (hexec : powDigestBytesA stEmptyRootA = (Specie.RefChainRegtestHistory.rawAt i).stateRoot) :
    Specie.RefChainPrim.H.treeRoot stEmpty = (Specie.RefChainRegtestHistory.hdrOf i).stateRoot := by
  have hb : Specie.Block.PowHeaderRel.rootBytes48
      (Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 stEmpty) = (Specie.RefChainRegtestHistory.rawAt i).stateRoot := by
    rw [← Specie.RefChainRingTwin.digestBytes_is_rootBytes,
        ← powDigestBytesA_eq stEmptyRoot_holds (Specie.RefChainRegtestTip.stateRoot_canon stEmpty), hexec]
  show Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 stEmpty
      = Specie.Block.PowHeaderRel.wordOfRoot (Specie.RefChainRegtestHistory.rawAt i).stateRoot
  rw [← hb, Specie.RefChainRingTwin.wordOfRoot_rootBytes48
    (Specie.RefChainRegtestTip.stateRoot_canonical stEmpty)]

theorem ring_root_at (H i : Nat) (hH : H ≤ 10)
    (hexec : powDigestBytesA (ringRootAtA H) = (Specie.RefChainRegtestHistory.rawAt i).ringRoot) :
    ringRootM 3 Specie.Poseidon2.PZ (ringAt H) = (Specie.RefChainRegtestHistory.hdrOf i).ringRoot := by
  have hb : Specie.Block.PowHeaderRel.rootBytes48
      (ringRootM 3 Specie.Poseidon2.PZ (ringAt H)) = (Specie.RefChainRegtestHistory.rawAt i).ringRoot := by
    rw [← Specie.RefChainRingTwin.digestBytes_is_rootBytes,
        ← powDigestBytesA_eq (ringRootAtA_holds H hH)
            (Specie.RefChainRegtestTip.ringRoot_canon_at 2 (ringAt H)), hexec]
  show _ = Specie.Block.PowHeaderRel.wordOfRoot (Specie.RefChainRegtestHistory.rawAt i).ringRoot
  rw [← hb, Specie.RefChainRingTwin.wordOfRoot_rootBytes48
    (Specie.RefChainRegtestTip.ringRoot_canonical_at 2 (ringAt H))]

theorem exec_root_at (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (htx : d.txs = []) (hrel : d.releases = []) (hmat : d.maturedSlots = [])
    (hz : (Specie.RefChainRegtestHistory.rawAt i).executionRoot = List.replicate 48 0) :
    (Specie.RefChainRegtestHistory.hdrOf i).executionRoot
      = (opTable Specie.RefChainPrim.H (bodyAt i d)).foldl Specie.RefChainPrim.H.P ZERO := by
  have htx' : (bodyAt i d).txs = [] := by show d.txs = []; exact htx
  have hrel' : (bodyAt i d).releases = [] := by show d.releases = []; exact hrel
  have hmat' : (bodyAt i d).matured = [] := by
    show (List.range d.maturedSlots.length).map _ = []
    rw [hmat]; rfl
  have hops : opTable Specie.RefChainPrim.H (bodyAt i d) = [] := by
    unfold opTable
    rw [htx', hrel', hmat']
    rfl
  rw [hops]
  show Specie.Block.PowHeaderRel.wordOfRoot (Specie.RefChainRegtestHistory.rawAt i).executionRoot = ZERO
  rw [hz]
  exact wordOfRoot_zero


def accOkB : List Nat → List Nat → List Nat → Nat → Nat → Bool
  | [], [], [], c, c' => decide (c = c')
  | i :: is, w :: ws, o :: os, cin, cout =>
      decide (i < Specie.Machines.WorkSpec.groupBase) && decide (w < Specie.Machines.WorkSpec.groupBase)
      && decide (o < Specie.Machines.WorkSpec.groupBase)
      && decide ((i + w + cin) / Specie.Machines.WorkSpec.groupBase ≤ 1)
      && decide (i + w + cin = o + Specie.Machines.WorkSpec.groupBase * ((i + w + cin) / Specie.Machines.WorkSpec.groupBase))
      && accOkB is ws os ((i + w + cin) / Specie.Machines.WorkSpec.groupBase) cout
  | _, _, _, _, _ => false

theorem accChain_of_accOkB : ∀ (is ws os : List Nat) (cin cout : Nat),
    accOkB is ws os cin cout = true → Specie.Machines.WorkSpec.AccChain 1 is ws os cin cout := by
  intro is
  induction is with
  | nil =>
    intro ws os cin cout h
    match ws, os with
    | [], [] =>
      have hc : cin = cout := by simpa [accOkB] using h
      subst hc
      exact Specie.Machines.WorkSpec.AccChain.nil
    | [], _ :: _ => simp [accOkB] at h
    | _ :: _, [] => simp [accOkB] at h
    | _ :: _, _ :: _ => simp [accOkB] at h
  | cons i is ih =>
    intro ws os cin cout h
    match ws, os with
    | w :: ws, o :: os =>
      simp only [accOkB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hi, hw⟩, ho⟩, hcm⟩, hsp⟩, hrest⟩ := h
      exact Specie.Machines.WorkSpec.AccChain.cons hi hw ho hcm (by omega) (ih _ _ _ _ hrest)
    | [], _ => simp [accOkB] at h
    | _ :: _, [] => simp [accOkB] at h


/-- The production group width used for cumulative-work limbs. -/
def GROUPS : Nat := 16

/-- This chain's per-block work, as limb groups. -/
def workGroups : List Nat := 65535 :: 255 :: List.replicate (GROUPS - 2) 0

/-- The cumulative work entering height m + 1. -/
def accGroups (m : Nat) : List Nat :=
  let t := m * 16777215
  (t % 65536) :: (t / 65536 % 65536) :: List.replicate (GROUPS - 2) 0

/-- The StepWork accumulator at any height, from the executed Boolean. -/
theorem acc_at (m : Nat) (h : accOkB (accGroups m) workGroups (accGroups (m + 1)) 0 0 = true) :
    Specie.Machines.WorkSpec.AccChain 1 (accGroups m) workGroups (accGroups (m + 1)) 0 0 :=
  accChain_of_accOkB _ _ _ _ _ h


theorem payload_at (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hexec : Specie.Block.PowHeaderRel.digestWord (Specie.RefChainRegtestHistory.rawAt i).payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot (wordsAt i)) :
    (Specie.RefChainRegtestHistory.hdrOf i).payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot (bodyAt i d).words := by
  show Specie.Block.PowHeaderRel.digestWord (Specie.RefChainRegtestHistory.rawAt i).payloadRoot = _
  simpa [bodyAt, Specie.RefChainRegtestTip.bodyOfDecodedMatured] using hexec

theorem parses_at (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : decAt i = some d) :
    Specie.RefChainTxParse.decodeCTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H
        (Specie.RefChainRegtestHistory.hdrOf i).rulesVersion (bodyAt i d).words
      = some ((bodyAt i d).coinbase.map (fun c => (c.amount, c.owner)),
              (bodyAt i d).matured.map (·.2), (bodyAt i d).txs, (bodyAt i d).releases) := by
  have hw : (bodyAt i d).words = wordsAt i := rfl
  rw [hw]
  unfold Specie.RefChainTxParse.decodeCTx
  rw [show Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H (wordsAt i)
        = some d from hd]
  simp only [Option.map_some, Specie.CV2.Decoded.projected, bodyAt,
             Specie.RefChainRegtestTip.bodyOfDecodedMatured, List.map_map]
  refine congrArg some (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl)))
  · exact (Specie.RefChainRegtestTip.map_range_getD d.coinbase (0, ZERO)).symm
  · exact (Specie.RefChainRegtestTip.map_range_getD d.maturedSlots 0).symm

theorem cb_count_at (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (h1 : 1 ≤ d.coinbase.length) (h2 : d.coinbase.length ≤ Specie.RefChainPrim.Qprod.MAXCB) :
    1 ≤ (bodyAt i d).coinbase.length
      ∧ (bodyAt i d).coinbase.length ≤ Specie.RefChainPrim.Qprod.MAXCB := by
  simpa [bodyAt, Specie.RefChainRegtestTip.bodyOfDecodedMatured] using And.intro h1 h2

theorem cb_salt_at (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    ∀ k, ∀ c ∈ (bodyAt i d).coinbase[k]?,
      c.salt = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).coinbaseSalt
        (Specie.RefChainRegtestHistory.hdrOf i).height k := by
  intro k c hc
  have hk : k < d.coinbase.length := by
    by_contra hno
    have hnone : (List.range d.coinbase.length)[k]? = none := by
      rw [List.getElem?_eq_none_iff, List.length_range]
      exact Nat.not_lt.mp hno
    simp [bodyAt, Specie.RefChainRegtestTip.bodyOfDecodedMatured, List.getElem?_map, hnone] at hc
  have hval : (bodyAt i d).coinbase[k]? = some
      { amount := (d.coinbase.getD k (0, ZERO)).1,
        owner := (d.coinbase.getD k (0, ZERO)).2,
        salt := Specie.RefChainPrim.H.coinbaseSalt ((i : Nat) : Int) k } := by
    simp [bodyAt, Specie.RefChainRegtestTip.bodyOfDecodedMatured, List.getElem?_map, List.getElem?_range, hk]
  rw [hval, Option.mem_def, Option.some.injEq] at hc
  subst hc
  rfl

/-- the coinbase coin at height `i`, named so the Array commitment has one subject -/
def cbCoinAt (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Coin :=
  { amount := (d.coinbase.getD 0 (0, ZERO)).1,
    owner := (d.coinbase.getD 0 (0, ZERO)).2,
    salt := Specie.RefChainPrim.H.coinbaseSalt ((i : Nat) : Int) 0 }

theorem bodyAt_coinbase_single (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hone : d.coinbase.length = 1) : (bodyAt i d).coinbase = [cbCoinAt i d] := by
  show (List.range d.coinbase.length).map _ = _
  rw [hone]
  rfl

theorem cbCoinAt_eta (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    ({ amount := (cbCoinAt i d).amount, owner := (cbCoinAt i d).owner,
       salt := Specie.RefChainPrim.H.coinbaseSalt ((i : Nat) : Int) 0 } : Coin) = cbCoinAt i d := rfl

def cbLeavesPropAt (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  powDigestBytesA (Specie.RefChainRegtestTip.cbCommitA (cbCoinAt i d).amount (cbCoinAt i d).owner ((i : Nat) : Int))
    ≠ List.replicate 48 0

instance (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Decidable (cbLeavesPropAt i d) := by unfold cbLeavesPropAt; infer_instance

theorem cb_leaves_at (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hone : d.coinbase.length = 1) (h : cbLeavesPropAt i d) :
    ∀ c ∈ (bodyAt i d).coinbase, commit Specie.RefChainPrim.H c ≠ ZERO := by
  rw [bodyAt_coinbase_single i d hone]
  intro c hc
  rw [List.mem_singleton] at hc
  subst hc
  intro hz
  apply h
  rw [powDigestBytesA_eq (Specie.RefChainRegtestBlock9.cbCommitA_holds_at _ _ ((i : Nat) : Int))
        (fun j => Specie.Machines.FieldCollision.pz_canon _ _ j), cbCoinAt_eta i d, hz]
  decide

/-! ### THE VACUOUS GROUPS AT A GENERAL HEIGHT -/

theorem tx_fields_vacuous_at (i : Nat) (Q : Params) (P : Prim)
    (SigVerify : Word → Word → Specie.Protocol.SigVerifyInst.SigWitness → Prop)
    (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) (htx : d.txs = []) :
    ∀ k : Nat, ∀ t ∈ (bodyAt i d).txs[k]?,
      ValidTx Q P SigVerify (Specie.RefChainRegtestHistory.hdrOf i).height
        (Specie.RefChainRegtestHistory.hdrOf i).baseFee stEmpty
        (runState P stEmpty (bodyAt i d).txs k) t := by
  have htx' : (bodyAt i d).txs = [] := by show d.txs = []; exact htx
  intro k t ht
  rw [htx'] at ht
  simp at ht

theorem release_fields_vacuous_at (i : Nat) (Q : Params) (B : Specie.Machines.BridgeModel.BridgeM)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) (hrel : d.releases = []) :
    (∀ r ∈ (bodyAt i d).releases, ReleaseAccepted B r)
    ∧ ((bodyAt i d).releases ≠ [] → Q.AGG_LAG < (Specie.RefChainRegtestHistory.hdrOf i).height)
    ∧ (∀ r ∈ (bodyAt i d).releases, 0 ≤ r.gross ∧ r.gross ≤ Q.A_MAX ∧ r.gross ≤ Q.MAX_RELEASE_AMOUNT ∧ r.net = r.gross - releaseFee Q (Specie.RefChainTxParse.Htx Q) (Specie.RefChainRegtestHistory.hdrOf i).height r.gross ∧ Q.FLOOR ≤ r.net) := by
  have hrel' : (bodyAt i d).releases = [] := by show d.releases = []; exact hrel
  refine ⟨?_, ?_, ?_⟩
  · intro r hr; rw [hrel'] at hr; simp at hr
  · intro h; rw [hrel'] at h; exact absurd rfl h
  · intro r hr; rw [hrel'] at hr; simp at hr


def ringPushMatchesAt (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  ∀ j : Fin 12,
    ((Specie.RefChainRegtestTip.cbCommitA (cbCoinAt i d).amount (cbCoinAt i d).owner ((i : Nat) : Int)).getD
      j.val 0).val = cbCommitAt i j

instance (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Decidable (ringPushMatchesAt i d) := by unfold ringPushMatchesAt; infer_instance

theorem cb_commit_is_exported (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (h : ringPushMatchesAt i d) : commit Specie.RefChainPrim.H (cbCoinAt i d) = cbCommitAt i := by
  funext j
  rw [← h j]
  have hH := Specie.RefChainRegtestBlock9.cbCommitA_holds_at (cbCoinAt i d).amount (cbCoinAt i d).owner
    ((i : Nat) : Int) j.val j.isLt
  rw [cbCoinAt_eta i d] at hH
  rw [hH]
  simpa only [Specie.Poseidon2.ofWord, dif_pos j.isLt, Specie.Protocol.commit, Specie.RefChainPrim.same_hash]
    using (Specie.Poseidon2.val_of_canon (Specie.Machines.FieldCollision.pz_canon _ _ j)).symm

/-- ValidBlock.ring at a uniform height, with the pushed list identified. -/
theorem ring_at (i : Nat) (hi : 1 ≤ i) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hone : d.coinbase.length = 1) (hpush : ringPushMatchesAt i d) :
    ringStepM 3 (ringAt i) ((i : Nat) : Int)
      ((bodyAt i d).coinbase.map (fun c => commit Specie.RefChainPrim.H c)) (ringAt (i + 1)) := by
  have h : (bodyAt i d).coinbase.map (fun c => commit Specie.RefChainPrim.H c) = [cbCommitAt i] := by
    rw [bodyAt_coinbase_single i d hone, List.map_cons, List.map_nil,
        cb_commit_is_exported i d hpush]
  rw [h]
  exact ring_step_at i hi

/-! ### THE UNIFORM BLOCK — THIRTY-EIGHT FIELDS AT ONE PARAMETERISED HEIGHT

Everything decidable, as ONE bundle, so the theorem's signature carries only that bundle and the facts
that cost seconds: the two ring roots and the per-height proof of work. The block is at `m + 1` and its
parent at `m`, which keeps `Nat` subtraction and the height-1 edge case out of the statement. -/

def uniformFacts (m : Nat) (d pd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  (d.coinbase.length = 1 ∧ d.maturedSlots = [])
  ∧ (1 ≤ d.coinbase.length ∧ d.coinbase.length ≤ Specie.RefChainPrim.Qprod.MAXCB)
  ∧ cbLeavesPropAt (m + 1) d
  ∧ ringPushMatchesAt (m + 1) d
  ∧ Specie.RefChainRegtestBlock9.versionPropAt (Specie.RefChainRegtestHistory.hdrOf (m + 1))
  ∧ Specie.RefChainRegtestBlock9.difficultyPropAt (Specie.RefChainRegtestHistory.hdrOf (m + 1))
      (Specie.RefChainRegtestHistory.hdrOf m) (Specie.RefChainRegtestHistory.descFrom Specie.RefChainRegtestHistory.hdrOf m)
  ∧ Specie.RefChainRegtestBlock9.timePropAt (Specie.RefChainRegtestHistory.hdrOf (m + 1))
      (Specie.RefChainRegtestHistory.descFrom Specie.RefChainRegtestHistory.hdrOf m)
  ∧ Specie.RefChainRegtestBlock9.baseFeePropAt (Specie.RefChainRegtestHistory.hdrOf (m + 1))
      (Specie.RefChainRegtestHistory.hdrOf m) (bodyAt m pd)
  ∧ Specie.RefChainRegtestBlock9.cbAmountsPropAt (bodyAt (m + 1) d)
  ∧ Specie.RefChainRegtestBlock9.cbEmissionPropAt (Specie.RefChainRegtestHistory.hdrOf (m + 1)) (bodyAt (m + 1) d)
  ∧ Specie.RefChainRegtestBlock9.sizePropAt (bodyAt (m + 1) d)
  ∧ Specie.RefChainRegtestBlock9.capacityPropAt (bodyAt (m + 1) d)
  ∧ Specie.RefChainRegtestBlock9.noReusePropAt (bodyAt (m + 1) d)
  ∧ Specie.RefChainRegtestBlock9.noDoubleWritePropAt (bodyAt (m + 1) d)
  ∧ Specie.RefChainRegtestBlock9.insertsEmptyPropAt stEmpty (bodyAt (m + 1) d)
  ∧ Specie.Block.PowHeaderRel.digestWord (Specie.RefChainRegtestHistory.rawAt (m + 1)).payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot (wordsAt (m + 1))
  ∧ Specie.Block.PowHeaderRel.digestWord (Specie.RefChainRegtestHistory.rawAt m).payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot (wordsAt m)
  ∧ (Specie.RefChainRegtestHistory.rawAt (m + 1)).executionRoot = List.replicate 48 0
  ∧ powDigestBytesA stEmptyRootA = (Specie.RefChainRegtestHistory.rawAt m).stateRoot
  ∧ powDigestBytesA stEmptyRootA = (Specie.RefChainRegtestHistory.rawAt (m + 1)).stateRoot
  ∧ (Specie.RefChainRegtestHistory.rawAt m).bridgeRoot = (Specie.RefChainRegtestHistory.rawAt (m + 1)).bridgeRoot
  ∧ Specie.RefChainRegtestHistory.linkOkB m = true
  ∧ Specie.RefChainRegtestHistory.chainOkB = true

instance (m : Nat) (d pd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Decidable (uniformFacts m d pd) := by unfold uniformFacts; infer_instance

def uniformEmpty (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  d.txs = [] ∧ d.releases = []

/-- A uniform block is valid: all thirty-eight fields at any height from 1 to 8. -/
theorem uniform_block (m : Nat) (hm : m ≤ 7)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (d pd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : decAt (m + 1) = some d) (hpd : decAt m = some pd)
    (hE : uniformEmpty d) (F : uniformFacts m d pd)
    (hpow : Specie.RefChainRegtestBlock9.powOkBAt (m + 1) = true)
    (hr1 : powDigestBytesA (ringRootAtA (m + 1)) = (Specie.RefChainRegtestHistory.rawAt m).ringRoot)
    (hr2 : powDigestBytesA (ringRootAtA (m + 2)) = (Specie.RefChainRegtestHistory.rawAt (m + 1)).ringRoot)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = (Specie.RefChainRegtestHistory.rawAt (m + 1)).bridgeRoot) :
    ValidBlock Specie.RefChainPrim.Qprod (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
      (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
      Specie.Block.PowHeaderRel.headerIdOf
      (Specie.RefChainTxParse.decodeCTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H)
      Specie.Block.PowHeaderRel.powValidOfModel
      (ringPopM 3) (ringStepM 3) (ringRootM 3 Specie.Poseidon2.PZ)
      (Specie.Machines.BridgeModel.BridgeStepM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      ReleaseAccepted
      (ctxAt m (bodyAt m pd)) stEmpty (Specie.RefChainRegtestHistory.hdrOf (m + 1)) (bodyAt (m + 1) d)
      stEmpty (ringAt (m + 2)) Specie.Machines.BridgeModel.genesisBridge := by
  obtain ⟨htx, hrel⟩ := hE
  obtain ⟨⟨hone, hmat⟩, ⟨hc1, hc2⟩, hleaf, hpush, hver, hdiff, htime, hbf, hcba, hcbe, hsz, hcap,
          hnr, hndw, hie, hpay1, hpay0, hez, hst0, hst1, hbsame, hlink, hchain⟩ := F
  have htxb : (bodyAt (m + 1) d).txs = [] := by show d.txs = []; exact htx
  have hrelb : (bodyAt (m + 1) d).releases = [] := by show d.releases = []; exact hrel
  refine
    { chain := ?_, covered := ?_, parent_body := ?_, parent_parses := ?_, parent_state := ?_,
      parent_ring := ?_, parent_bridge := ?_, height := ?_, prev := ?_, version := hver,
      pow := ?_, difficulty := ?_, time := ?_, base_fee := hbf, parses := ?_, payload := ?_,
      size := hsz, capacity := hcap, cb_count := ?_, cb_amounts := hcba, cb_emission := hcbe,
      cb_salt := ?_, cb_leaves := ?_, matured_from_ring := ?_, ring := ?_, ring_root := ?_,
      txs := ?_, no_reuse := hnr, no_double_write := hndw, inserts_empty := hie,
      releases := ?_, release_height := ?_, release_amounts := ?_, bridge := ?_, bridge_root := ?_,
      next_state := ?_, state_root := ?_, execution_root := ?_, bridge_count := by
        apply le_trans (bridgeOpCount_le_lengths _)
        simp only [htxb, hrelb, List.length_cons, List.length_nil] <;> decide,
      bridge_position := bridgeTxSuffix_of_last _ ?_ }
  · show Chain Specie.Block.PowHeaderRel.headerIdOf
      ((ctxAt m (bodyAt m pd)).parent :: (ctxAt m (bodyAt m pd)).older)
    rw [ctxAt_ancestors]
    exact chain_at m (by omega) hchain
  · show (((ctxAt m (bodyAt m pd)).parent :: (ctxAt m (bodyAt m pd)).older).getLast?).map
      Header.height = some 0
    rw [ctxAt_ancestors]
    exact covered_at m
  · exact payload_at m pd hpay0
  · exact parses_at m pd hpd
  · exact empty_state_root_at m hst0
  · exact ring_root_at (m + 1) m (by omega) hr1
  · show Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod Specie.RefChainPrim.H
        Specie.Machines.BridgeModel.genesisBridge
      = Specie.Block.PowHeaderRel.wordOfRoot (Specie.RefChainRegtestHistory.rawAt m).bridgeRoot
    rw [hbsame, ← Specie.RefChainRegtestBlock9.bridgeRoot_at Specie.RefChainPrim.Qprod (m + 1) hbr]
    rfl
  · exact height_at m
  · exact prev_at m hlink
  · exact Specie.RefChainRegtestBlock9.pow_of_powOkBAt (m + 1) hpow
  · rw [ctxAt_ancestors]; exact hdiff
  · rw [ctxAt_ancestors]; exact htime
  · exact parses_at (m + 1) d hd
  · exact payload_at (m + 1) d hpay1
  · exact cb_count_at (m + 1) d hc1 hc2
  · exact cb_salt_at (m + 1) d
  · exact cb_leaves_at (m + 1) d hone hleaf
  · exact uniform_matured_from_ring (m + 1) d hmat (uniform_pop_empty (m + 1) (by omega) (by omega))
  · exact ring_at (m + 1) (by omega) d hone hpush
  · exact (ring_root_at (m + 2) (m + 1) (by omega) hr2).symm
  · exact tx_fields_vacuous_at (m + 1) Specie.RefChainPrim.Qprod _ _ d htx
  · exact (release_fields_vacuous_at (m + 1) Specie.RefChainPrim.Qprod
      Specie.Machines.BridgeModel.genesisBridge ReleaseAccepted d hrel).1
  · exact (release_fields_vacuous_at (m + 1) Specie.RefChainPrim.Qprod
      Specie.Machines.BridgeModel.genesisBridge ReleaseAccepted d hrel).2.1
  · exact (release_fields_vacuous_at (m + 1) Specie.RefChainPrim.Qprod
      Specie.Machines.BridgeModel.genesisBridge ReleaseAccepted d hrel).2.2
  · rw [htxb, hrelb]
    exact Specie.RefChainRingTwin.genesis_bridgeStep_is_the_identity Specie.RefChainPrim.Qprod
  · exact Specie.RefChainRegtestBlock9.bridgeRoot_at Specie.RefChainPrim.Qprod (m + 1) hbr
  · exact uniform_next_state _ (m + 1) d htx hrel hmat
  · exact (empty_state_root_at (m + 1) hst1).symm
  · exact exec_root_at (m + 1) d htx hrel hmat hez
  · intro k t hk _
    have htxb' : (bodyAt (m + 1) d).txs = [] := by show d.txs = []; exact htx
    rw [htxb'] at hk; simp at hk

noncomputable abbrev decG : Nat → List Word → Option (List (Int × Word) × List Nat × List (Specie.Protocol.Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release) :=
  Specie.Block.DecodeGate.decodeCheckedWire (Specie.RefChainTxParse.decodeCTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H)


theorem chained_one (m : Nat) (hm : m ≤ 7) (Tgt : Nat)
    (sc : Specie.Protocol.SupplyLedger.StateCoins) (coins : Specie.Block.BlockComposition.RingCoins)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (d pd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : decAt (m + 1) = some d) (hpd : decAt m = some pd)
    (hE : uniformEmpty d) (F : uniformFacts m d pd)
    (hpow : Specie.RefChainRegtestBlock9.powOkBAt (m + 1) = true)
    (hr1 : powDigestBytesA (ringRootAtA (m + 1)) = (Specie.RefChainRegtestHistory.rawAt m).ringRoot)
    (hr2 : powDigestBytesA (ringRootAtA (m + 2)) = (Specie.RefChainRegtestHistory.rawAt (m + 1)).ringRoot)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = (Specie.RefChainRegtestHistory.rawAt (m + 1)).bridgeRoot)
    (hnb : 0 ≤ (Specie.RefChainRegtestHistory.hdrOf (m + 1)).nBits)
    (hdec : Specie.Machines.PowSpec.targetOfNBits (Specie.RefChainRegtestHistory.hdrOf (m + 1)).nBits.toNat = some Tgt)
    (hwork : Specie.Machines.WorkSpec.ofGroups workGroups = Specie.Machines.WorkSpec.workFromTarget Tgt)
    (hacc : accOkB (accGroups m) workGroups (accGroups (m + 1)) 0 0 = true)
    (hmaxcb : Specie.RefChainPrim.Qprod.MAXCB = 2)
    (hgb : Specie.Block.GatedDecode.bodyGateB (bodyAt (m + 1) d) = true) (hgp : Specie.Block.GatedDecode.bodyGateB (bodyAt m pd) = true) :
    Specie.Protocol.ChainHistory.Chained 3 Specie.RefChainPrim.Qprod
      (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
      (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
      Specie.Block.PowHeaderRel.headerIdOf
      decG
      Specie.Block.PowHeaderRel.powValidOfModel
      (ringRootM 3 Specie.Poseidon2.PZ)
      (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      ReleaseAccepted
      (Specie.RefChainRegtestHistory.hdrOf m) stEmpty (ringAt (m + 1)) Specie.Machines.BridgeModel.genesisBridge
      sc coins (accGroups m)
      (Specie.RefChainRegtestHistory.hdrOf (m + 1)) stEmpty (ringAt (m + 2)) Specie.Machines.BridgeModel.genesisBridge
      (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) sc (bodyAt (m + 1) d)
        (Specie.Protocol.SupplyBlock.mpsOf coins
          (slotOf 3 (Specie.RefChainRegtestHistory.hdrOf (m + 1)).height) (bodyAt (m + 1) d).matured))
      (Specie.Block.BlockComposition.coinsNext 3 coins (Specie.RefChainRegtestHistory.hdrOf (m + 1)).height
        (bodyAt (m + 1) d).coinbase)
      (accGroups (m + 1))
      [(Specie.RefChainRegtestHistory.hdrOf (m + 1), bodyAt (m + 1) d, Tgt)] := by
  obtain ⟨htx, hrel⟩ := hE
  have htxb : (bodyAt (m + 1) d).txs = [] := by show d.txs = []; exact htx
  have hrelb : (bodyAt (m + 1) d).releases = [] := by show d.releases = []; exact hrel
  refine Specie.Protocol.ChainHistory.Chained.step rfl rfl rfl
    (Specie.Protocol.ValidBlock.toCheckedB
      (uniform_block m hm ReleaseAccepted d pd hd hpd ⟨htx, hrel⟩ F hpow hr1 hr2 hbr) hgb hgp)
    hmaxcb ?_ ?_ ?_ ⟨hnb, hdec, hwork, accChain_of_accOkB _ _ _ _ _ hacc⟩
    (Specie.Protocol.ChainHistory.Chained.nil _ _ _ _ _ _ _)
  · intro k tx htk; rw [htxb] at htk; simp at htk
  · intro r hr; rw [hrelb] at hr; simp at hr
  · intro k tx htk; rw [htxb] at htk; simp at htk


theorem eq_nil_of_isEmpty {α : Type} {l : List α} (h : l.isEmpty = true) : l = [] := by
  cases l with
  | nil => rfl
  | cons a t => simp [List.isEmpty] at h

def uniformEmptyB (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Bool :=
  d.txs.isEmpty && d.releases.isEmpty

theorem uniformEmpty_of_B (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (h : uniformEmptyB d = true) : uniformEmpty d := by
  unfold uniformEmptyB at h
  simp only [Bool.and_eq_true] at h
  exact ⟨eq_nil_of_isEmpty h.1, eq_nil_of_isEmpty h.2⟩

/-- The empty body, making the recorded block list a total function of height. -/
def emptyBody : Body Specie.Protocol.SigVerifyInst.SigWitness := ⟨[], [], [], [], []⟩

def bodyAtD (i : Nat) : Body Specie.Protocol.SigVerifyInst.SigWitness :=
  match decAt i with
  | some d => bodyAt i d
  | none => emptyBody

theorem bodyAtD_eq (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : decAt i = some d) : bodyAtD i = bodyAt i d := by
  unfold bodyAtD
  rw [hd]

/-- The blocks a run from height m of length k records, earliest first. -/
def blocksFrom (Tgt : Nat) : Nat → Nat → List (Header × Body Specie.Protocol.SigVerifyInst.SigWitness × Nat)
  | _, 0 => []
  | m, k + 1 => (Specie.RefChainRegtestHistory.hdrOf (m + 1), bodyAtD (m + 1), Tgt) :: blocksFrom Tgt (m + 1) k

def ringRootOkB (H i : Nat) : Bool :=
  decide (powDigestBytesA (ringRootAtA H) = (Specie.RefChainRegtestHistory.rawAt i).ringRoot)

def bridgeRootOkB (i : Nat) : Bool :=
  decide (powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
            (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
            (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
          = (Specie.RefChainRegtestHistory.rawAt i).bridgeRoot)

def stepOkB (Tgt : Nat) (m : Nat) : Bool :=
  (match decAt (m + 1), decAt m with
   | some d, some pd =>
       uniformEmptyB d && decide (uniformFacts m d pd)
   | _, _ => false)
  && Specie.RefChainRegtestBlock9.powOkBAt (m + 1)
  && ringRootOkB (m + 1) m
  && ringRootOkB (m + 2) (m + 1)
  && bridgeRootOkB (m + 1)
  && decide (0 ≤ (Specie.RefChainRegtestHistory.hdrOf (m + 1)).nBits)
  && decide (Specie.Machines.PowSpec.targetOfNBits (Specie.RefChainRegtestHistory.hdrOf (m + 1)).nBits.toNat = some Tgt)
  && decide (Specie.Machines.WorkSpec.ofGroups workGroups = Specie.Machines.WorkSpec.workFromTarget Tgt)
  && accOkB (accGroups m) workGroups (accGroups (m + 1)) 0 0
  && decide (Specie.RefChainPrim.Qprod.MAXCB = 2)
  && Specie.Block.GatedDecode.bodyGateB (bodyAtD m)
  && Specie.Block.GatedDecode.bodyGateB (bodyAtD (m + 1))

/-- The whole run's executed witness: every step from m for k heights. -/
def runOkB (Tgt : Nat) (m k : Nat) : Bool := (List.range k).all (fun j => stepOkB Tgt (m + j))


theorem chained_step_of_B (Tgt m : Nat) (hm : m ≤ 7) (h : stepOkB Tgt m = true)
    (sc : Specie.Protocol.SupplyLedger.StateCoins) (coins : Specie.Block.BlockComposition.RingCoins)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop) :
    Specie.Protocol.ChainHistory.Chained 3 Specie.RefChainPrim.Qprod
      (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
      (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
      Specie.Block.PowHeaderRel.headerIdOf
      decG
      Specie.Block.PowHeaderRel.powValidOfModel
      (ringRootM 3 Specie.Poseidon2.PZ)
      (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      ReleaseAccepted
      (Specie.RefChainRegtestHistory.hdrOf m) stEmpty (ringAt (m + 1)) Specie.Machines.BridgeModel.genesisBridge
      sc coins (accGroups m)
      (Specie.RefChainRegtestHistory.hdrOf (m + 1)) stEmpty (ringAt (m + 2)) Specie.Machines.BridgeModel.genesisBridge
      (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) sc (bodyAtD (m + 1))
        (Specie.Protocol.SupplyBlock.mpsOf coins
          (slotOf 3 (Specie.RefChainRegtestHistory.hdrOf (m + 1)).height) (bodyAtD (m + 1)).matured))
      (Specie.Block.BlockComposition.coinsNext 3 coins (Specie.RefChainRegtestHistory.hdrOf (m + 1)).height
        (bodyAtD (m + 1)).coinbase)
      (accGroups (m + 1))
      [(Specie.RefChainRegtestHistory.hdrOf (m + 1), bodyAtD (m + 1), Tgt)] := by
  unfold stepOkB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdec0, hpw⟩, hr1⟩, hr2⟩, hbrb⟩, hnb⟩, hdt⟩, hwk⟩, hac⟩, hmc⟩, hgpar⟩, hgbod⟩ := h
  cases hA : decAt (m + 1) with
  | none => rw [hA] at hdec0; exact absurd hdec0 (by simp)
  | some d =>
    cases hB : decAt m with
    | none => rw [hA, hB] at hdec0; exact absurd hdec0 (by simp)
    | some pd =>
      rw [hA, hB] at hdec0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdec0
      rw [bodyAtD_eq (m + 1) d hA] at hgbod ⊢
      rw [bodyAtD_eq m pd hB] at hgpar
      exact chained_one m hm Tgt sc coins ReleaseAccepted d pd hA hB
        (uniformEmpty_of_B d hdec0.1) hdec0.2 hpw
        (of_decide_eq_true hr1) (of_decide_eq_true hr2) (of_decide_eq_true hbrb)
        hnb hdt hwk hac hmc hgbod hgpar

theorem chained_run (Tgt : Nat) : ∀ (k m N : Nat), m + k = N → N ≤ 8 → runOkB Tgt m k = true →
    ∀ (sc : Specie.Protocol.SupplyLedger.StateCoins) (coins : Specie.Block.BlockComposition.RingCoins)
      (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop),
    ∃ sc₂ coins₂,
      Specie.Protocol.ChainHistory.Chained 3 Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
        (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
        Specie.Block.PowHeaderRel.headerIdOf
        decG
        Specie.Block.PowHeaderRel.powValidOfModel
        (ringRootM 3 Specie.Poseidon2.PZ)
        (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
          (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
        ReleaseAccepted
        (Specie.RefChainRegtestHistory.hdrOf m) stEmpty (ringAt (m + 1)) Specie.Machines.BridgeModel.genesisBridge
        sc coins (accGroups m)
        (Specie.RefChainRegtestHistory.hdrOf N) stEmpty (ringAt (N + 1))
        Specie.Machines.BridgeModel.genesisBridge sc₂ coins₂ (accGroups N)
        (blocksFrom Tgt m k) := by
  intro k
  induction k with
  | zero =>
    intro m N hN _ _ sc coins RA
    have : N = m := by omega
    subst this
    exact ⟨sc, coins, Specie.Protocol.ChainHistory.Chained.nil _ _ _ _ _ _ _⟩
  | succ n ih =>
    intro m N hN hle hrun sc coins RA
    have hstep : stepOkB Tgt m = true := by
      unfold runOkB at hrun
      have := (List.all_eq_true.mp hrun) 0 (List.mem_range.mpr (by omega))
      simpa using this
    have hrest : runOkB Tgt (m + 1) n = true := by
      unfold runOkB at hrun ⊢
      refine List.all_eq_true.mpr (fun j hj => ?_)
      have hj' : j < n := List.mem_range.mp hj
      have h2 := (List.all_eq_true.mp hrun) (j + 1) (List.mem_range.mpr (by omega))
      have hidx : m + (j + 1) = m + 1 + j := by omega
      rw [hidx] at h2
      exact h2
    obtain ⟨sc₂, coins₂, tail⟩ := ih (m + 1) N (by omega) hle hrest
      (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) sc (bodyAtD (m + 1))
        (Specie.Protocol.SupplyBlock.mpsOf coins
          (slotOf 3 (Specie.RefChainRegtestHistory.hdrOf (m + 1)).height) (bodyAtD (m + 1)).matured))
      (Specie.Block.BlockComposition.coinsNext 3 coins (Specie.RefChainRegtestHistory.hdrOf (m + 1)).height
        (bodyAtD (m + 1)).coinbase) RA
    refine ⟨sc₂, coins₂, ?_⟩
    have head := chained_step_of_B Tgt m (by omega) hstep sc coins RA
    have glued := Specie.Protocol.ChainHistory.chained_append 3 head tail
    show Specie.Protocol.ChainHistory.Chained 3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (blocksFrom Tgt m (n + 1))
    show Specie.Protocol.ChainHistory.Chained 3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ([(Specie.RefChainRegtestHistory.hdrOf (m + 1), bodyAtD (m + 1), Tgt)] ++ blocksFrom Tgt (m + 1) n)
    exact glued


theorem tipRing_nil_off (k : Nat) (hk : ¬ k < 8) : Specie.RefChainRegtestTip.tipRing k = [] := by
  have hlen : Specie.RefChainRegtestChain.ringSlots.length = 8 := by rfl
  have hnone : Specie.RefChainRegtestChain.ringSlots[k]? = none :=
    List.getElem?_eq_none (by omega)
  simp [Specie.RefChainRegtestTip.tipRing, hnone]

instance : Decidable (∀ k, k < 8 → ringAt 10 k = Specie.RefChainRegtestTip.tipRing k) :=
  Nat.decidableBallLT 8 _

def ringAt130_eq_tipRingB : Bool :=
  decide (∀ k, k < 8 → ringAt 10 k = Specie.RefChainRegtestTip.tipRing k)

theorem ringAt130_eq_tipRing (h : ringAt130_eq_tipRingB = true) :
    ringAt 10 = Specie.RefChainRegtestTip.tipRing := by
  unfold ringAt130_eq_tipRingB at h
  funext k
  by_cases hk : k < 8
  · exact (of_decide_eq_true h) k hk
  · rw [tipRing_nil_off k hk]
    refine ringAt_eq_nil 10 k (fun j _ _ he => ?_)
    have : j % 8 < 8 := by omega
    omega

instance : Decidable (∀ k, k < 8 → ringAt 9 k = Specie.RefChainRegtestBlock9.ring129 k) :=
  Nat.decidableBallLT 8 _

def ringAt129_eq_ring129B : Bool :=
  decide (∀ k, k < 8 → ringAt 9 k = Specie.RefChainRegtestBlock9.ring129 k)

theorem ringAt129_eq_ring129 (h : ringAt129_eq_ring129B = true) :
    ringAt 9 = Specie.RefChainRegtestBlock9.ring129 := by
  unfold ringAt129_eq_ring129B at h
  funext k
  by_cases hk : k < 8
  · exact (of_decide_eq_true h) k hk
  · have h1 : Specie.RefChainRegtestBlock9.ring129 k = Specie.RefChainRegtestTip.tipRing k := by
      have : k ≠ 1 := by omega
      simp [Specie.RefChainRegtestBlock9.ring129, this]
    rw [h1, tipRing_nil_off k hk]
    refine ringAt_eq_nil 9 k (fun j _ _ he => ?_)
    have : j % 8 < 8 := by omega
    omega


def ctx129 (pb : Body Specie.Protocol.SigVerifyInst.SigWitness) :
    Context Specie.Protocol.SigVerifyInst.SigWitness RingM Specie.Machines.BridgeModel.BridgeM :=
  { parent := Specie.RefChainRegtestHistory.hdrOf 8,
    older := (Specie.RefChainRegtestHistory.descFrom Specie.RefChainRegtestHistory.hdrOf 8).tail,
    parentBody := pb,
    ring := Specie.RefChainRegtestBlock9.ring129,
    bridge := Specie.Machines.BridgeModel.genesisBridge }

theorem ctx129_ancestors (pb : Body Specie.Protocol.SigVerifyInst.SigWitness) :
    (ctx129 pb).parent :: (ctx129 pb).older
      = Specie.RefChainRegtestHistory.descFrom Specie.RefChainRegtestHistory.hdrOf 8 :=
  (descFrom_cons Specie.RefChainRegtestHistory.hdrOf 8).symm

def facts129 (d gpd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  (d.coinbase.length = 1
    ∧ 1 ≤ d.coinbase.length ∧ d.coinbase.length ≤ Specie.RefChainPrim.Qprod.MAXCB)
  ∧ Specie.RefChainRegtestBlock9.cbLeavesProp129 d
  ∧ Specie.RefChainRegtestBlock9.ringPushMatchesProp d
  ∧ Specie.RefChainRegtestBlock9.ringSlotSingletonProp
  ∧ Specie.RefChainRegtestBlock9.maturedIsTipProp d
  ∧ d.maturedSlots.length
      = (ringPopM 3 Specie.RefChainRegtestBlock9.ring129 Specie.RefChainRegtestBlock9.h9).length
  ∧ Specie.RefChainRegtestBlock9.versionPropAt Specie.RefChainRegtestBlock9.hdr129
  ∧ Specie.RefChainRegtestBlock9.difficultyPropAt Specie.RefChainRegtestBlock9.hdr129 Specie.RefChainRegtestBlock9.hdr128
      (Specie.RefChainRegtestHistory.descFrom Specie.RefChainRegtestHistory.hdrOf 8)
  ∧ Specie.RefChainRegtestBlock9.timePropAt Specie.RefChainRegtestBlock9.hdr129
      (Specie.RefChainRegtestHistory.descFrom Specie.RefChainRegtestHistory.hdrOf 8)
  ∧ Specie.RefChainRegtestBlock9.baseFeePropAt Specie.RefChainRegtestBlock9.hdr129 Specie.RefChainRegtestBlock9.hdr128
      (Specie.RefChainRegtestBlock9.gpBodyOf gpd)
  ∧ Specie.RefChainRegtestBlock9.cbAmountsPropAt (Specie.RefChainRegtestBlock9.body129 d)
  ∧ Specie.RefChainRegtestBlock9.cbEmissionPropAt Specie.RefChainRegtestBlock9.hdr129
      (Specie.RefChainRegtestBlock9.body129 d)
  ∧ Specie.RefChainRegtestBlock9.sizePropAt (Specie.RefChainRegtestBlock9.body129 d)
  ∧ Specie.RefChainRegtestBlock9.capacityPropAt (Specie.RefChainRegtestBlock9.body129 d)
  ∧ Specie.RefChainRegtestBlock9.noReusePropAt (Specie.RefChainRegtestBlock9.body129 d)
  ∧ Specie.RefChainRegtestBlock9.noDoubleWritePropAt (Specie.RefChainRegtestBlock9.body129 d)
  ∧ Specie.RefChainRegtestBlock9.insertsEmptyPropAt stEmpty (Specie.RefChainRegtestBlock9.body129 d)
  ∧ Specie.Block.PowHeaderRel.digestWord Specie.RefChainRegtestBlock9.raw128.payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot Specie.RefChainRegtestBlock9.gpWords
  ∧ Specie.Block.PowHeaderRel.digestWord Specie.RefChainRegtestTip.parentRaw.payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot Specie.RefChainRegtestTip.parentWords
  ∧ Specie.RefChainRegtestBlock9.raw128.bridgeRoot = Specie.RefChainRegtestBlock9.raw129.bridgeRoot
  ∧ Specie.RefChainRegtestHistory.linkOkB 8 = true
  ∧ Specie.RefChainRegtestHistory.chainOkB = true

instance (d gpd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Decidable (facts129 d gpd) := by unfold facts129; infer_instance

theorem valid_block_129
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (d gpd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : Specie.RefChainRegtestTip.parentDecoded = some d)
    (hgp : Specie.RefChainRegtestBlock9.gpDecoded = some gpd)
    (htx : d.txs = []) (hrel : d.releases = [])
    (F : facts129 d gpd)
    (hpow : Specie.RefChainRegtestBlock9.powOkBAt 9 = true)
    (hst : powDigestBytesA Specie.RefChainRegtestBlock9.st129RootA
             = Specie.RefChainRegtestBlock9.raw128.stateRoot)
    (hrg : powDigestBytesA Specie.RefChainRegtestBlock9.ring129RootA
             = Specie.RefChainRegtestBlock9.raw128.ringRoot)
    (hsr : powDigestBytesA Specie.RefChainRegtestTip.tipStateRootA = Specie.RefChainRegtestTip.parentRaw.stateRoot)
    (hrr : powDigestBytesA Specie.RefChainRegtestTip.tipRingRootA = Specie.RefChainRegtestTip.parentRaw.ringRoot)
    (hex : powDigestBytesA (Specie.RefChainRegtestBlock9.exec129A Specie.RefChainRegtestTip.tipInSlot
             (toA12 Specie.RefChainRegtestTip.tipInCommit)) = Specie.RefChainRegtestBlock9.raw129.executionRoot)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = Specie.RefChainRegtestBlock9.raw129.bridgeRoot) :
    ValidBlock Specie.RefChainPrim.Qprod (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
      (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
      Specie.Block.PowHeaderRel.headerIdOf
      (Specie.RefChainTxParse.decodeCTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H)
      Specie.Block.PowHeaderRel.powValidOfModel
      (ringPopM 3) (ringStepM 3) (ringRootM 3 Specie.Poseidon2.PZ)
      (Specie.Machines.BridgeModel.BridgeStepM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      ReleaseAccepted
      (ctx129 (Specie.RefChainRegtestBlock9.gpBodyOf gpd)) stEmpty
      Specie.RefChainRegtestBlock9.hdr129 (Specie.RefChainRegtestBlock9.body129 d)
      Specie.RefChainRegtestTip.tipState Specie.RefChainRegtestTip.tipRing Specie.Machines.BridgeModel.genesisBridge := by
  obtain ⟨⟨hone, hc1, hc2⟩, hleaf, hpush, hsing, hmat, hlen, hver, hdiff, htime, hbf,
          hcba, hcbe, hsz, hcap, hnr, hndw, hie, hgppay, hpay, hbsame, hlink, hchain⟩ := F
  have htxb : (Specie.RefChainRegtestBlock9.body129 d).txs = [] := by show d.txs = []; exact htx
  have hrelb : (Specie.RefChainRegtestBlock9.body129 d).releases = [] := by show d.releases = []; exact hrel
  refine
    { chain := ?_, covered := ?_, parent_body := ?_, parent_parses := ?_, parent_state := ?_,
      parent_ring := ?_, parent_bridge := ?_, height := ?_, prev := ?_, version := hver,
      pow := ?_, difficulty := ?_, time := ?_, base_fee := hbf, parses := ?_, payload := ?_,
      size := hsz, capacity := hcap, cb_count := ?_, cb_amounts := hcba, cb_emission := hcbe,
      cb_salt := ?_, cb_leaves := ?_, matured_from_ring := ?_, ring := ?_, ring_root := ?_,
      txs := ?_, no_reuse := hnr, no_double_write := hndw, inserts_empty := hie,
      releases := ?_, release_height := ?_, release_amounts := ?_, bridge := ?_, bridge_root := ?_,
      next_state := ?_, state_root := ?_, execution_root := ?_, bridge_count := by
        apply le_trans (bridgeOpCount_le_lengths _)
        simp only [htxb, hrelb, List.length_cons, List.length_nil] <;> decide,
      bridge_position := bridgeTxSuffix_of_last _ ?_ }
  · show Chain Specie.Block.PowHeaderRel.headerIdOf
      ((ctx129 (Specie.RefChainRegtestBlock9.gpBodyOf gpd)).parent
        :: (ctx129 (Specie.RefChainRegtestBlock9.gpBodyOf gpd)).older)
    rw [ctx129_ancestors]
    exact chain_at 8 (by omega) hchain
  · show ((((ctx129 (Specie.RefChainRegtestBlock9.gpBodyOf gpd)).parent
        :: (ctx129 (Specie.RefChainRegtestBlock9.gpBodyOf gpd)).older)).getLast?).map Header.height = some 0
    rw [ctx129_ancestors]
    exact covered_at 8
  · exact Specie.RefChainRegtestBlock9.p129_parent_body gpd hgppay
  · exact Specie.RefChainRegtestBlock9.p129_parent_parses gpd hgp
  · exact Specie.RefChainRegtestBlock9.p129_parent_state hst
  · exact Specie.RefChainRegtestBlock9.p129_parent_ring hrg
  · exact Specie.RefChainRegtestBlock9.p129_parent_bridge Specie.RefChainPrim.Qprod hbsame hbr
  · exact height_at 8
  · exact Specie.RefChainRegtestBlock9.p129_prev hlink
  · exact Specie.RefChainRegtestBlock9.pow_of_powOkBAt 9 hpow
  · rw [ctx129_ancestors]; exact hdiff
  · rw [ctx129_ancestors]; exact htime
  · exact Specie.RefChainRegtestBlock9.p129_parses d hd
  · exact Specie.RefChainRegtestBlock9.p129_payload d hpay
  · exact Specie.RefChainRegtestBlock9.p129_cb_count d hc1 hc2
  · exact Specie.RefChainRegtestBlock9.p129_cb_salt d
  · exact Specie.RefChainRegtestBlock9.p129_cb_leaves d hone hleaf
  · exact Specie.RefChainRegtestBlock9.p129_matured_from_ring d hlen
  · exact Specie.RefChainRegtestBlock9.p129_ring d hone hpush hsing
  · exact Specie.RefChainRegtestBlock9.p129_ring_root hrr
  · exact Specie.RefChainRegtestBlock9.p129_tx_fields_vacuous Specie.RefChainPrim.Qprod _ d htx
  · exact (Specie.RefChainRegtestBlock9.p129_release_fields_vacuous Specie.RefChainPrim.Qprod
      Specie.Machines.BridgeModel.genesisBridge ReleaseAccepted d hrel).1
  · exact (Specie.RefChainRegtestBlock9.p129_release_fields_vacuous Specie.RefChainPrim.Qprod
      Specie.Machines.BridgeModel.genesisBridge ReleaseAccepted d hrel).2.1
  · exact (Specie.RefChainRegtestBlock9.p129_release_fields_vacuous Specie.RefChainPrim.Qprod
      Specie.Machines.BridgeModel.genesisBridge ReleaseAccepted d hrel).2.2
  · rw [htxb, hrelb]
    exact Specie.RefChainRegtestBlock9.p129_bridge Specie.RefChainPrim.Qprod
  · exact Specie.RefChainRegtestBlock9.bridgeRoot_at Specie.RefChainPrim.Qprod 9 hbr
  · exact Specie.RefChainRegtestBlock9.p129_next_state d htx hrel hmat
  · exact Specie.RefChainRegtestBlock9.p129_state_root hsr
  · exact (Specie.RefChainRegtestBlock9.p129_execution_root Specie.RefChainRegtestTip.tipInSlot
      (holds_toA12 Specie.RefChainRegtestTip.tipInCommit) hex).trans
      (Specie.RefChainRegtestBlock9.p129_opTable_fold d htx hrel hmat).symm
  · intro k t hk _
    rw [htxb] at hk; simp at hk

theorem chained_129 (Tgt : Nat)
    (sc : Specie.Protocol.SupplyLedger.StateCoins) (coins : Specie.Block.BlockComposition.RingCoins)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (d gpd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : Specie.RefChainRegtestTip.parentDecoded = some d)
    (hgp : Specie.RefChainRegtestBlock9.gpDecoded = some gpd)
    (htx : d.txs = []) (hrel : d.releases = [])
    (F : facts129 d gpd)
    (hpow : Specie.RefChainRegtestBlock9.powOkBAt 9 = true)
    (hst : powDigestBytesA Specie.RefChainRegtestBlock9.st129RootA
             = Specie.RefChainRegtestBlock9.raw128.stateRoot)
    (hrg : powDigestBytesA Specie.RefChainRegtestBlock9.ring129RootA
             = Specie.RefChainRegtestBlock9.raw128.ringRoot)
    (hsr : powDigestBytesA Specie.RefChainRegtestTip.tipStateRootA = Specie.RefChainRegtestTip.parentRaw.stateRoot)
    (hrr : powDigestBytesA Specie.RefChainRegtestTip.tipRingRootA = Specie.RefChainRegtestTip.parentRaw.ringRoot)
    (hex : powDigestBytesA (Specie.RefChainRegtestBlock9.exec129A Specie.RefChainRegtestTip.tipInSlot
             (toA12 Specie.RefChainRegtestTip.tipInCommit)) = Specie.RefChainRegtestBlock9.raw129.executionRoot)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = Specie.RefChainRegtestBlock9.raw129.bridgeRoot)
    (hrb : ringAt129_eq_ring129B = true)
    (hnb : 0 ≤ Specie.RefChainRegtestBlock9.hdr129.nBits)
    (hdec : Specie.Machines.PowSpec.targetOfNBits Specie.RefChainRegtestBlock9.hdr129.nBits.toNat = some Tgt)
    (hwork : Specie.Machines.WorkSpec.ofGroups workGroups = Specie.Machines.WorkSpec.workFromTarget Tgt)
    (hacc : accOkB (accGroups 8) workGroups (accGroups 9) 0 0 = true)
    (hmaxcb : Specie.RefChainPrim.Qprod.MAXCB = 2)
    (hg129 : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainRegtestBlock9.body129 d) = true)
    (hggp : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainRegtestBlock9.gpBodyOf gpd) = true) :
    Specie.Protocol.ChainHistory.Chained 3 Specie.RefChainPrim.Qprod
      (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
      (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
      Specie.Block.PowHeaderRel.headerIdOf
      decG
      Specie.Block.PowHeaderRel.powValidOfModel
      (ringRootM 3 Specie.Poseidon2.PZ)
      (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      ReleaseAccepted
      (Specie.RefChainRegtestHistory.hdrOf 8) stEmpty (ringAt 9) Specie.Machines.BridgeModel.genesisBridge
      sc coins (accGroups 8)
      (Specie.RefChainRegtestHistory.hdrOf 9) Specie.RefChainRegtestTip.tipState Specie.RefChainRegtestTip.tipRing
      Specie.Machines.BridgeModel.genesisBridge
      (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) sc
        (Specie.RefChainRegtestBlock9.body129 d)
        (Specie.Protocol.SupplyBlock.mpsOf coins
          (slotOf 3 Specie.RefChainRegtestBlock9.hdr129.height) (Specie.RefChainRegtestBlock9.body129 d).matured))
      (Specie.Block.BlockComposition.coinsNext 3 coins Specie.RefChainRegtestBlock9.hdr129.height
        (Specie.RefChainRegtestBlock9.body129 d).coinbase)
      (accGroups 9)
      [(Specie.RefChainRegtestHistory.hdrOf 9, Specie.RefChainRegtestBlock9.body129 d, Tgt)] := by
  have htxb : (Specie.RefChainRegtestBlock9.body129 d).txs = [] := by show d.txs = []; exact htx
  have hrelb : (Specie.RefChainRegtestBlock9.body129 d).releases = [] := by show d.releases = []; exact hrel
  refine Specie.Protocol.ChainHistory.Chained.step rfl
    (ringAt129_eq_ring129 hrb).symm rfl
    (Specie.Protocol.ValidBlock.toCheckedB
      (valid_block_129 ReleaseAccepted d gpd hd hgp htx hrel F hpow hst hrg hsr hrr hex hbr) hg129 hggp)
    hmaxcb ?_ ?_ ?_ ⟨hnb, hdec, hwork, accChain_of_accOkB _ _ _ _ _ hacc⟩
    (Specie.Protocol.ChainHistory.Chained.nil _ _ _ _ _ _ _)
  · intro k tx htk; rw [htxb] at htk; simp at htk
  · intro r hr; rw [hrelb] at hr; simp at hr
  · intro k tx htk; rw [htxb] at htk; simp at htk

theorem chained_to_129 (Tgt : Nat)
    (sc : Specie.Protocol.SupplyLedger.StateCoins) (coins : Specie.Block.BlockComposition.RingCoins)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (hrun : runOkB Tgt 0 8 = true)
    (d gpd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : Specie.RefChainRegtestTip.parentDecoded = some d)
    (hgp : Specie.RefChainRegtestBlock9.gpDecoded = some gpd)
    (htx : d.txs = []) (hrel : d.releases = [])
    (F : facts129 d gpd)
    (hpow : Specie.RefChainRegtestBlock9.powOkBAt 9 = true)
    (hst : powDigestBytesA Specie.RefChainRegtestBlock9.st129RootA
             = Specie.RefChainRegtestBlock9.raw128.stateRoot)
    (hrg : powDigestBytesA Specie.RefChainRegtestBlock9.ring129RootA
             = Specie.RefChainRegtestBlock9.raw128.ringRoot)
    (hsr : powDigestBytesA Specie.RefChainRegtestTip.tipStateRootA = Specie.RefChainRegtestTip.parentRaw.stateRoot)
    (hrr : powDigestBytesA Specie.RefChainRegtestTip.tipRingRootA = Specie.RefChainRegtestTip.parentRaw.ringRoot)
    (hex : powDigestBytesA (Specie.RefChainRegtestBlock9.exec129A Specie.RefChainRegtestTip.tipInSlot
             (toA12 Specie.RefChainRegtestTip.tipInCommit)) = Specie.RefChainRegtestBlock9.raw129.executionRoot)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = Specie.RefChainRegtestBlock9.raw129.bridgeRoot)
    (hrb : ringAt129_eq_ring129B = true)
    (hnb : 0 ≤ Specie.RefChainRegtestBlock9.hdr129.nBits)
    (hdec : Specie.Machines.PowSpec.targetOfNBits Specie.RefChainRegtestBlock9.hdr129.nBits.toNat = some Tgt)
    (hwork : Specie.Machines.WorkSpec.ofGroups workGroups = Specie.Machines.WorkSpec.workFromTarget Tgt)
    (hacc : accOkB (accGroups 8) workGroups (accGroups 9) 0 0 = true)
    (hmaxcb : Specie.RefChainPrim.Qprod.MAXCB = 2)
    (hg129 : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainRegtestBlock9.body129 d) = true)
    (hggp : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainRegtestBlock9.gpBodyOf gpd) = true) :
    ∃ sc₂ coins₂,
      Specie.Protocol.ChainHistory.Chained 3 Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
        (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
        Specie.Block.PowHeaderRel.headerIdOf
        decG
        Specie.Block.PowHeaderRel.powValidOfModel
        (ringRootM 3 Specie.Poseidon2.PZ)
        (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
          (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
        ReleaseAccepted
        (Specie.RefChainRegtestHistory.hdrOf 0) stEmpty (ringAt 1) Specie.Machines.BridgeModel.genesisBridge
        sc coins (accGroups 0)
        (Specie.RefChainRegtestHistory.hdrOf 9) Specie.RefChainRegtestTip.tipState Specie.RefChainRegtestTip.tipRing
        Specie.Machines.BridgeModel.genesisBridge sc₂ coins₂ (accGroups 9)
        (blocksFrom Tgt 0 8
          ++ [(Specie.RefChainRegtestHistory.hdrOf 9, Specie.RefChainRegtestBlock9.body129 d, Tgt)]) := by
  obtain ⟨sc₁, coins₁, run⟩ := chained_run Tgt 8 0 8 (by omega) (by omega) hrun sc coins
    ReleaseAccepted
  exact ⟨_, _, Specie.Protocol.ChainHistory.chained_append 3 run
    (chained_129 Tgt sc₁ coins₁ ReleaseAccepted d gpd hd hgp htx hrel F hpow hst hrg hsr hrr hex
      hbr hrb hnb hdec hwork hacc hmaxcb hg129 hggp)⟩


def ctx130 (pb : Body Specie.Protocol.SigVerifyInst.SigWitness) :
    Context Specie.Protocol.SigVerifyInst.SigWitness RingM Specie.Machines.BridgeModel.BridgeM :=
  { parent := Specie.RefChainRegtestHistory.hdrOf 9,
    older := (Specie.RefChainRegtestHistory.descFrom Specie.RefChainRegtestHistory.hdrOf 9).tail,
    parentBody := pb,
    ring := Specie.RefChainRegtestTip.tipRing,
    bridge := Specie.Machines.BridgeModel.genesisBridge }

theorem ctx130_ancestors (pb : Body Specie.Protocol.SigVerifyInst.SigWitness) :
    (ctx130 pb).parent :: (ctx130 pb).older
      = Specie.RefChainRegtestHistory.descFrom Specie.RefChainRegtestHistory.hdrOf 9 :=
  (descFrom_cons Specie.RefChainRegtestHistory.hdrOf 9).symm

def facts130 (d pd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  (d.coinbase.length = 1
    ∧ 1 ≤ d.coinbase.length ∧ d.coinbase.length ≤ Specie.RefChainPrim.Qprod.MAXCB)
  ∧ Specie.RefChainRegtestTip.cbLeavesProp d
  ∧ d.maturedSlots.length = (ringPopM 3 Specie.RefChainRegtestTip.tipRing Specie.RefChainRegtestTip.tipHeightI).length
  ∧ Specie.RefChainRegtestBlock9.versionPropAt Specie.RefChainRegtestTip.tipHdr
  ∧ Specie.RefChainRegtestBlock9.difficultyPropAt Specie.RefChainRegtestTip.tipHdr Specie.RefChainRegtestTip.parentHdr
      (Specie.RefChainRegtestHistory.descFrom Specie.RefChainRegtestHistory.hdrOf 9)
  ∧ Specie.RefChainRegtestBlock9.timePropAt Specie.RefChainRegtestTip.tipHdr
      (Specie.RefChainRegtestHistory.descFrom Specie.RefChainRegtestHistory.hdrOf 9)
  ∧ Specie.RefChainRegtestBlock9.baseFeePropAt Specie.RefChainRegtestTip.tipHdr Specie.RefChainRegtestTip.parentHdr
      (Specie.RefChainRegtestBlock9.body129 pd)
  ∧ Specie.RefChainRegtestBlock9.cbAmountsPropAt (Specie.RefChainRegtestTip.tipBodyOf d)
  ∧ Specie.RefChainRegtestBlock9.cbEmissionPropAt Specie.RefChainRegtestTip.tipHdr (Specie.RefChainRegtestTip.tipBodyOf d)
  ∧ Specie.RefChainRegtestBlock9.sizePropAt (Specie.RefChainRegtestTip.tipBodyOf d)
  ∧ Specie.RefChainRegtestBlock9.capacityPropAt (Specie.RefChainRegtestTip.tipBodyOf d)
  ∧ Specie.RefChainRegtestBlock9.noReusePropAt (Specie.RefChainRegtestTip.tipBodyOf d)
  ∧ Specie.RefChainRegtestBlock9.noDoubleWritePropAt (Specie.RefChainRegtestTip.tipBodyOf d)
  ∧ Specie.RefChainRegtestBlock9.insertsEmptyPropAt Specie.RefChainRegtestTip.tipState (Specie.RefChainRegtestTip.tipBodyOf d)
  ∧ Specie.Block.PowHeaderRel.digestWord (Specie.RefChainRegtestHistory.rawAt 10).payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot Specie.RefChainRegtestTip.tipWords
  ∧ Specie.Block.PowHeaderRel.digestWord Specie.RefChainRegtestTip.parentRaw.payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot Specie.RefChainRegtestTip.parentWords
  ∧ (Specie.RefChainRegtestHistory.rawAt 9).bridgeRoot = (Specie.RefChainRegtestHistory.rawAt 10).bridgeRoot
  ∧ Specie.RefChainRegtestHistory.linkOkB 9 = true
  ∧ Specie.RefChainRegtestHistory.chainOkB = true

instance (d pd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Decidable (facts130 d pd) := by unfold facts130; infer_instance

def txFacts130 (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  Specie.RefChainRegtestTip.txArithProp tx
  ∧ Specie.RefChainRegtestTip.txCommitProp tx
  ∧ Specie.RefChainRegtestTip.witCanonProp i0.sig
  ∧ Specie.RefChainRegtestTip.txWordsProp tx i0.sig
  ∧ Specie.RefChainRegtestTip.tipDigitsProp i0.sig
  ∧ (0 ≤ i0.sig.leafIndex ∧ i0.sig.leafIndex < 2 ^ 16)
  ∧ Specie.RefChainRegtestTip.tipRootIsOwnerProp i0.sig
  ∧ Specie.RefChainRegtestTip.tipOwnerIsRootProp i0.coin
  ∧ Specie.RefChainRegtestTip.ownerRootCanonProp

instance (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness) : Decidable (txFacts130 tx i0) := by
  unfold txFacts130; infer_instance

theorem valid_block_130
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (d pd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness)
    (o1 o2 : Specie.Protocol.Output) (mc : Word) (ms : Nat)
    (hd : Specie.RefChainRegtestTip.tipDecoded = some d)
    (hpd : Specie.RefChainRegtestTip.parentDecoded = some pd)
    (htx : d.txs = [tx]) (hrel : d.releases = [])
    (hin : tx.inputs = [i0]) (hout : tx.outputs = [o1, o2])
    (hmat : (Specie.RefChainRegtestTip.tipBodyOf d).matured = [(mc, ms)])
    (hspend : tx.kind = Kind.spend) (hislot : i0.slot = Specie.RefChainRegtestTip.tipInSlot)
    (F : facts130 d pd) (T : txFacts130 tx i0)
    (hpow : Specie.RefChainRegtestTip.powOkB = true)
    (hps : powDigestBytesA Specie.RefChainRegtestTip.tipStateRootA = Specie.RefChainRegtestTip.parentRaw.stateRoot)
    (hpr : powDigestBytesA Specie.RefChainRegtestTip.tipRingRootA = Specie.RefChainRegtestTip.parentRaw.ringRoot)
    (hrr : powDigestBytesA (Specie.RefChainRegtestTip.tipRingNextRootA d)
             = (Specie.RefChainRegtestHistory.rawAt 10).ringRoot)
    (hsr : powDigestBytesA (Specie.RefChainRegtestTip.tipStateNextRootA o1.slot o2.slot ms
             (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) mc)
           = (Specie.RefChainRegtestHistory.rawAt 10).stateRoot)
    (hex : powDigestBytesA (Specie.RefChainRegtestTip.tipExecA ms i0.slot o1.slot o2.slot (toA12 mc)
             (Specie.DigEval.commitA i0.coin) (Specie.DigEval.commitA o1.coin)
             (Specie.DigEval.commitA o2.coin)) = (Specie.RefChainRegtestHistory.rawAt 10).executionRoot)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = (Specie.RefChainRegtestHistory.rawAt 10).bridgeRoot) :
    ValidBlock Specie.RefChainPrim.Qprod (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
      (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
      Specie.Block.PowHeaderRel.headerIdOf
      (Specie.RefChainTxParse.decodeCTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H)
      Specie.Block.PowHeaderRel.powValidOfModel
      (ringPopM 3) (ringStepM 3) (ringRootM 3 Specie.Poseidon2.PZ)
      (Specie.Machines.BridgeModel.BridgeStepM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      ReleaseAccepted
      (ctx130 (Specie.RefChainRegtestBlock9.body129 pd)) Specie.RefChainRegtestTip.tipState
      Specie.RefChainRegtestTip.tipHdr (Specie.RefChainRegtestTip.tipBodyOf d)
      (Specie.RefChainRegtestTip.tipStateNextOf o1.slot o2.slot ms
        (commit Specie.RefChainPrim.H o1.coin) (commit Specie.RefChainPrim.H o2.coin) mc)
      (Specie.RefChainRegtestTip.tipRingNext d) Specie.Machines.BridgeModel.genesisBridge := by
  obtain ⟨⟨hone, hc1, hc2⟩, hleaf, hlen, hver, hdiff, htime, hbf, hcba, hcbe, hsz, hcap,
          hnr, hndw, hie, hpay, hppay, hbsame, hlink, hchain⟩ := F
  obtain ⟨harith, hcommit, hcanon, hwords, hdigits, hidx, hroot, howner, hcan⟩ := T
  have hrelb : (Specie.RefChainRegtestTip.tipBodyOf d).releases = [] := by show d.releases = []; exact hrel
  have htxb : (Specie.RefChainRegtestTip.tipBodyOf d).txs = [tx] := by show d.txs = [tx]; exact htx
  refine
    { chain := ?_, covered := ?_, parent_body := ?_, parent_parses := ?_, parent_state := ?_,
      parent_ring := ?_, parent_bridge := ?_, height := ?_, prev := ?_, version := hver,
      pow := ?_, difficulty := ?_, time := ?_, base_fee := hbf, parses := ?_, payload := ?_,
      size := hsz, capacity := hcap, cb_count := ?_, cb_amounts := hcba, cb_emission := hcbe,
      cb_salt := ?_, cb_leaves := ?_, matured_from_ring := ?_, ring := ?_, ring_root := ?_,
      txs := ?_, no_reuse := hnr, no_double_write := hndw, inserts_empty := hie,
      releases := ?_, release_height := ?_, release_amounts := ?_, bridge := ?_, bridge_root := ?_,
      next_state := ?_, state_root := ?_, execution_root := ?_, bridge_count := by
        apply le_trans (bridgeOpCount_le_lengths _)
        simp only [htxb, hrelb, List.length_cons, List.length_nil] <;> decide,
      bridge_position := bridgeTxSuffix_of_last _ ?_ }
  · show Chain Specie.Block.PowHeaderRel.headerIdOf
      ((ctx130 (Specie.RefChainRegtestBlock9.body129 pd)).parent
        :: (ctx130 (Specie.RefChainRegtestBlock9.body129 pd)).older)
    rw [ctx130_ancestors]
    exact chain_at 9 (by omega) hchain
  · show ((((ctx130 (Specie.RefChainRegtestBlock9.body129 pd)).parent
        :: (ctx130 (Specie.RefChainRegtestBlock9.body129 pd)).older)).getLast?).map Header.height = some 0
    rw [ctx130_ancestors]
    exact covered_at 9
  · exact Specie.RefChainRegtestTip.tip_parent_body pd
      (ringPopM 3 Specie.RefChainRegtestBlock9.ring129 Specie.RefChainRegtestBlock9.h9) hppay
  · exact Specie.RefChainRegtestTip.tip_parent_parses pd
      (ringPopM 3 Specie.RefChainRegtestBlock9.ring129 Specie.RefChainRegtestBlock9.h9) hpd
  · exact Specie.RefChainRegtestTip.tip_parent_state hps
  · exact (Specie.RefChainRegtestTip.tip_parent_ring hpr).symm
  · exact Specie.RefChainRegtestTip.tip_parent_bridge Specie.RefChainPrim.Qprod hbsame hbr
  · exact height_at 9
  · exact prev_at 9 hlink
  · exact Specie.RefChainRegtestTip.tip_pow_of_powOkB hpow
  · rw [ctx130_ancestors]; exact hdiff
  · rw [ctx130_ancestors]; exact htime
  · exact Specie.RefChainRegtestTip.tip_parses d hd
  · exact Specie.RefChainRegtestTip.tip_payload d hpay
  · exact Specie.RefChainRegtestTip.tip_cb_count d hc1 hc2
  · exact Specie.RefChainRegtestTip.tip_cb_salt d
  · exact Specie.RefChainRegtestTip.tip_cb_leaves d hone hleaf
  · exact Specie.RefChainRegtestTip.tip_matured_from_ring d hlen
  · exact Specie.RefChainRegtestTip.tip_ring_step d hone
  · exact Specie.RefChainRegtestTip.tip_ring_root d hrr
  · exact Specie.RefChainRegtestTip.tip_txs_of_facts d tx i0
      htx hin hspend harith hcommit hcanon hwords hdigits hidx hroot howner hcan
  · exact (Specie.RefChainRegtestTip.tip_release_fields_vacuous ReleaseAccepted
      Specie.Machines.BridgeModel.genesisBridge d hrel).1
  · exact (Specie.RefChainRegtestTip.tip_release_fields_vacuous ReleaseAccepted
      Specie.Machines.BridgeModel.genesisBridge d hrel).2.1
  · exact (Specie.RefChainRegtestTip.tip_release_fields_vacuous ReleaseAccepted
      Specie.Machines.BridgeModel.genesisBridge d hrel).2.2
  · rw [htxb, hrelb]
    exact Specie.RefChainRegtestTip.tip_bridge Specie.RefChainPrim.Qprod tx hspend
  · exact Specie.RefChainRegtestTip.tip_bridge_root Specie.RefChainPrim.Qprod hbr
  · exact Specie.RefChainRegtestTip.tip_next_state d tx i0 o1 o2 mc ms htx hrel hmat hin hislot hout
  · exact Specie.RefChainRegtestTip.tip_state_root o1.slot o2.slot ms
      (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o1.coin)
      (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o2.coin) mc hsr
  · exact (Specie.RefChainRegtestTip.tip_execution_root ms i0.slot o1.slot o2.slot (holds_toA12 mc)
      (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl i0.coin)
      (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o1.coin)
      (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o2.coin) hex).trans
      (Specie.RefChainRegtestTip.tip_opTable_fold d tx i0 o1 o2 mc ms htx hrel hmat hin hout hspend).symm
  · intro k t hk hv
    rw [htxb] at hk
    cases k with
    | zero =>
      simp at hk
      subst hk
      exact absurd (by simp [hspend, Kind.version]) hv
    | succ k => simp at hk


theorem tip_input_commit_ne_zero (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness) (hin : tx.inputs = [i0])
    (hislot : i0.slot = Specie.RefChainRegtestTip.tipInSlot)
    (hcommit : Specie.RefChainRegtestTip.txCommitProp tx)
    (hnz : Specie.RefChainRegtestTip.tipInCommit ≠ ZERO) :
    commit (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) i0.coin ≠ ZERO := by
  show commit Specie.RefChainPrim.H i0.coin ≠ ZERO
  have hmem : i0 ∈ tx.inputs := by rw [hin]; exact List.mem_singleton_self i0
  have h := Specie.RefChainRegtestTip.tip_inputs_exist tx hcommit i0 hmem
  rw [hislot] at h
  have hw : Specie.RefChainRegtestTip.tipState Specie.RefChainRegtestTip.tipInSlot = Specie.RefChainRegtestTip.tipInCommit := by
    simp [Specie.RefChainRegtestTip.tipState, State.write]
  rw [hw] at h
  rw [← h]
  exact hnz

theorem chained_130 (Tgt : Nat)
    (sc : Specie.Protocol.SupplyLedger.StateCoins) (coins : Specie.Block.BlockComposition.RingCoins)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (d pd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness)
    (o1 o2 : Specie.Protocol.Output) (mc : Word) (ms : Nat)
    (hd : Specie.RefChainRegtestTip.tipDecoded = some d)
    (hpd : Specie.RefChainRegtestTip.parentDecoded = some pd)
    (htx : d.txs = [tx]) (hrel : d.releases = [])
    (hin : tx.inputs = [i0]) (hout : tx.outputs = [o1, o2])
    (hmat : (Specie.RefChainRegtestTip.tipBodyOf d).matured = [(mc, ms)])
    (hspend : tx.kind = Kind.spend) (hislot : i0.slot = Specie.RefChainRegtestTip.tipInSlot)
    (F : facts130 d pd) (T : txFacts130 tx i0)
    (hpow : Specie.RefChainRegtestTip.powOkB = true)
    (hps : powDigestBytesA Specie.RefChainRegtestTip.tipStateRootA = Specie.RefChainRegtestTip.parentRaw.stateRoot)
    (hpr : powDigestBytesA Specie.RefChainRegtestTip.tipRingRootA = Specie.RefChainRegtestTip.parentRaw.ringRoot)
    (hrr : powDigestBytesA (Specie.RefChainRegtestTip.tipRingNextRootA d)
             = (Specie.RefChainRegtestHistory.rawAt 10).ringRoot)
    (hsr : powDigestBytesA (Specie.RefChainRegtestTip.tipStateNextRootA o1.slot o2.slot ms
             (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) mc)
           = (Specie.RefChainRegtestHistory.rawAt 10).stateRoot)
    (hex : powDigestBytesA (Specie.RefChainRegtestTip.tipExecA ms i0.slot o1.slot o2.slot (toA12 mc)
             (Specie.DigEval.commitA i0.coin) (Specie.DigEval.commitA o1.coin)
             (Specie.DigEval.commitA o2.coin)) = (Specie.RefChainRegtestHistory.rawAt 10).executionRoot)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = (Specie.RefChainRegtestHistory.rawAt 10).bridgeRoot)
    (hnz : Specie.RefChainRegtestTip.tipInCommit ≠ ZERO)
    (hsa : ∀ k : Nat, ∀ t ∈ (Specie.RefChainRegtestTip.tipBodyOf d).txs[k]?,
      Specie.Protocol.SupplyLedger.SpendsAgree (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
        (Specie.Protocol.SupplyLedger.runLedger sc (Specie.RefChainRegtestTip.tipBodyOf d).txs k) t)
    (hnb : 0 ≤ Specie.RefChainRegtestTip.tipHdr.nBits)
    (hdec : Specie.Machines.PowSpec.targetOfNBits Specie.RefChainRegtestTip.tipHdr.nBits.toNat = some Tgt)
    (hwork : Specie.Machines.WorkSpec.ofGroups workGroups = Specie.Machines.WorkSpec.workFromTarget Tgt)
    (hacc : accOkB (accGroups 9) workGroups (accGroups 10) 0 0 = true)
    (hmaxcb : Specie.RefChainPrim.Qprod.MAXCB = 2)
    (hg130 : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainRegtestTip.tipBodyOf d) = true)
    (hgpar : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainRegtestBlock9.body129 pd) = true) :
    Specie.Protocol.ChainHistory.Chained 3 Specie.RefChainPrim.Qprod
      (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
      (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
      Specie.Block.PowHeaderRel.headerIdOf
      decG
      Specie.Block.PowHeaderRel.powValidOfModel
      (ringRootM 3 Specie.Poseidon2.PZ)
      (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      ReleaseAccepted
      (Specie.RefChainRegtestHistory.hdrOf 9) Specie.RefChainRegtestTip.tipState Specie.RefChainRegtestTip.tipRing
      Specie.Machines.BridgeModel.genesisBridge sc coins (accGroups 9)
      (Specie.RefChainRegtestHistory.hdrOf 10)
      (Specie.RefChainRegtestTip.tipStateNextOf o1.slot o2.slot ms
        (commit Specie.RefChainPrim.H o1.coin) (commit Specie.RefChainPrim.H o2.coin) mc)
      (Specie.RefChainRegtestTip.tipRingNext d) Specie.Machines.BridgeModel.genesisBridge
      (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) sc
        (Specie.RefChainRegtestTip.tipBodyOf d)
        (Specie.Protocol.SupplyBlock.mpsOf coins
          (slotOf 3 Specie.RefChainRegtestTip.tipHdr.height) (Specie.RefChainRegtestTip.tipBodyOf d).matured))
      (Specie.Block.BlockComposition.coinsNext 3 coins Specie.RefChainRegtestTip.tipHdr.height
        (Specie.RefChainRegtestTip.tipBodyOf d).coinbase)
      (accGroups 10)
      [(Specie.RefChainRegtestHistory.hdrOf 10, Specie.RefChainRegtestTip.tipBodyOf d, Tgt)] := by
  have hrelb : (Specie.RefChainRegtestTip.tipBodyOf d).releases = [] := by show d.releases = []; exact hrel
  have htxb : (Specie.RefChainRegtestTip.tipBodyOf d).txs = [tx] := by show d.txs = [tx]; exact htx
  refine Specie.Protocol.ChainHistory.Chained.step rfl rfl rfl
    (Specie.Protocol.ValidBlock.toCheckedB
      (valid_block_130 ReleaseAccepted d pd tx i0 o1 o2 mc ms hd hpd htx hrel hin hout hmat
        hspend hislot F T hpow hps hpr hrr hsr hex hbr) hg130 hgpar)
    hmaxcb ?_ ?_ hsa ⟨hnb, hdec, hwork, accChain_of_accOkB _ _ _ _ _ hacc⟩
    (Specie.Protocol.ChainHistory.Chained.nil _ _ _ _ _ _ _)
  ·
    intro k t htk i hi
    rw [htxb] at htk
    have ht : t = tx := by
      rcases k with _ | k
      · rw [Option.mem_def, List.getElem?_cons_zero, Option.some.injEq] at htk
        exact htk.symm
      · rw [Option.mem_def] at htk
        simp at htk
    rw [ht] at hi
    have hii : i = i0 := by rw [hin] at hi; simpa using hi
    rw [hii]
    exact tip_input_commit_ne_zero tx i0 hin hislot T.2.1 hnz
  · intro r hr; rw [hrelb] at hr; simp at hr

/-- **`SpendsAgree` over an EMPTY ledger, which is NOT the obligation the run leaves.** Written so
    `chained_130` can be exercised end to end while the run's outgoing ledger is still existentially
    bound. At the tip the real ledger HAS an entry at the spent slot — the coin height 1 mined and 9
    matured — so this is a weaker premise than the composition needs, and saying so is the point. -/
theorem spendsAgree_empty_ledger (txs : List (Tx Specie.Protocol.SigVerifyInst.SigWitness))
    (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) (hone : txs = [tx]) :
    ∀ k : Nat, ∀ t ∈ txs[k]?,
      Specie.Protocol.SupplyLedger.SpendsAgree (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
        (Specie.Protocol.SupplyLedger.runLedger Specie.Protocol.SupplyLedger.genesisLedger txs k) t := by
  subst hone
  intro k t ht
  cases k with
  | zero =>
    intro i _ c hc _
    exact absurd hc (by simp [Specie.Protocol.SupplyLedger.genesisLedger, Specie.Protocol.SupplyLedger.runLedger])
  | succ n =>
    rw [Option.mem_def] at ht
    simp at ht



def ledgerRun : Nat → Nat →
    Specie.Protocol.SupplyLedger.StateCoins × Specie.Block.BlockComposition.RingCoins →
    Specie.Protocol.SupplyLedger.StateCoins × Specie.Block.BlockComposition.RingCoins
  | _, 0, p => p
  | m, k + 1, p =>
      ledgerRun (m + 1) k
        (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) p.1 (bodyAtD (m + 1))
           (Specie.Protocol.SupplyBlock.mpsOf p.2
             (slotOf 3 (Specie.RefChainRegtestHistory.hdrOf (m + 1)).height) (bodyAtD (m + 1)).matured),
         Specie.Block.BlockComposition.coinsNext 3 p.2 (Specie.RefChainRegtestHistory.hdrOf (m + 1)).height
           (bodyAtD (m + 1)).coinbase)

theorem ledgerRun_succ (m k : Nat)
    (p : Specie.Protocol.SupplyLedger.StateCoins × Specie.Block.BlockComposition.RingCoins) :
    ledgerRun m (k + 1) p
      = ledgerRun (m + 1) k
        (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) p.1 (bodyAtD (m + 1))
           (Specie.Protocol.SupplyBlock.mpsOf p.2
             (slotOf 3 (Specie.RefChainRegtestHistory.hdrOf (m + 1)).height) (bodyAtD (m + 1)).matured),
         Specie.Block.BlockComposition.coinsNext 3 p.2 (Specie.RefChainRegtestHistory.hdrOf (m + 1)).height
           (bodyAtD (m + 1)).coinbase) := rfl

theorem chained_run_L (Tgt : Nat) : ∀ (k m N : Nat), m + k = N → N ≤ 8 → runOkB Tgt m k = true →
    ∀ (sc : Specie.Protocol.SupplyLedger.StateCoins) (coins : Specie.Block.BlockComposition.RingCoins)
      (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop),
      Specie.Protocol.ChainHistory.Chained 3 Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
        (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
        Specie.Block.PowHeaderRel.headerIdOf
        decG
        Specie.Block.PowHeaderRel.powValidOfModel
        (ringRootM 3 Specie.Poseidon2.PZ)
        (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
          (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
        ReleaseAccepted
        (Specie.RefChainRegtestHistory.hdrOf m) stEmpty (ringAt (m + 1)) Specie.Machines.BridgeModel.genesisBridge
        sc coins (accGroups m)
        (Specie.RefChainRegtestHistory.hdrOf N) stEmpty (ringAt (N + 1))
        Specie.Machines.BridgeModel.genesisBridge
        (ledgerRun m k (sc, coins)).1 (ledgerRun m k (sc, coins)).2 (accGroups N)
        (blocksFrom Tgt m k) := by
  intro k
  induction k with
  | zero =>
    intro m N hN _ _ sc coins RA
    have : N = m := by omega
    subst this
    exact Specie.Protocol.ChainHistory.Chained.nil _ _ _ _ _ _ _
  | succ n ih =>
    intro m N hN hle hrun sc coins RA
    have hstep : stepOkB Tgt m = true := by
      unfold runOkB at hrun
      have := (List.all_eq_true.mp hrun) 0 (List.mem_range.mpr (by omega))
      simpa using this
    have hrest : runOkB Tgt (m + 1) n = true := by
      unfold runOkB at hrun ⊢
      refine List.all_eq_true.mpr (fun j hj => ?_)
      have hj' : j < n := List.mem_range.mp hj
      have h2 := (List.all_eq_true.mp hrun) (j + 1) (List.mem_range.mpr (by omega))
      have hidx : m + (j + 1) = m + 1 + j := by omega
      rw [hidx] at h2
      exact h2
    have head := chained_step_of_B Tgt m (by omega) hstep sc coins RA
    have tail := ih (m + 1) N (by omega) hle hrest
      (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) sc (bodyAtD (m + 1))
        (Specie.Protocol.SupplyBlock.mpsOf coins
          (slotOf 3 (Specie.RefChainRegtestHistory.hdrOf (m + 1)).height) (bodyAtD (m + 1)).matured))
      (Specie.Block.BlockComposition.coinsNext 3 coins (Specie.RefChainRegtestHistory.hdrOf (m + 1)).height
        (bodyAtD (m + 1)).coinbase) RA
    have glued := Specie.Protocol.ChainHistory.chained_append 3 head tail
    show Specie.Protocol.ChainHistory.Chained 3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (blocksFrom Tgt m (n + 1))
    show Specie.Protocol.ChainHistory.Chained 3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ([(Specie.RefChainRegtestHistory.hdrOf (m + 1), bodyAtD (m + 1), Tgt)] ++ blocksFrom Tgt (m + 1) n)
    exact glued


theorem uniform_body_empty (Tgt m : Nat) (h : stepOkB Tgt m = true) :
    (bodyAtD (m + 1)).txs = [] ∧ (bodyAtD (m + 1)).releases = []
      ∧ (bodyAtD (m + 1)).matured = [] := by
  unfold stepOkB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdec0, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  cases hA : decAt (m + 1) with
  | none => rw [hA] at hdec0; exact absurd hdec0 (by simp)
  | some d =>
    cases hB : decAt m with
    | none => rw [hA, hB] at hdec0; exact absurd hdec0 (by simp)
    | some pd =>
      rw [hA, hB] at hdec0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdec0
      obtain ⟨hE, F⟩ := hdec0
      obtain ⟨htx, hrel⟩ := uniformEmpty_of_B d hE
      have hms : d.maturedSlots = [] := F.1.2
      rw [bodyAtD_eq (m + 1) d hA]
      refine ⟨htx, hrel, ?_⟩
      simp [bodyAt, Specie.RefChainRegtestTip.bodyOfDecodedMatured, hms]

theorem ledgerRun_fst (Tgt : Nat) : ∀ (k m : Nat), runOkB Tgt m k = true →
    ∀ p, (ledgerRun m k p).1 = p.1 := by
  intro k
  induction k with
  | zero => intro m _ p; rfl
  | succ n ih =>
    intro m hrun p
    have hstep : stepOkB Tgt m = true := by
      unfold runOkB at hrun
      have := (List.all_eq_true.mp hrun) 0 (List.mem_range.mpr (by omega))
      simpa using this
    have hrest : runOkB Tgt (m + 1) n = true := by
      unfold runOkB at hrun ⊢
      refine List.all_eq_true.mpr (fun j hj => ?_)
      have hj' : j < n := List.mem_range.mp hj
      have h2 := (List.all_eq_true.mp hrun) (j + 1) (List.mem_range.mpr (by omega))
      have hidx : m + (j + 1) = m + 1 + j := by omega
      rw [hidx] at h2
      exact h2
    obtain ⟨htx, hrel, hmat⟩ := uniform_body_empty Tgt m hstep
    have hmps : Specie.Protocol.SupplyBlock.mpsOf p.2
        (slotOf 3 (Specie.RefChainRegtestHistory.hdrOf (m + 1)).height) (bodyAtD (m + 1)).matured
          = ([] : List (Coin × Nat)) := by
      unfold Specie.Protocol.SupplyBlock.mpsOf Specie.Protocol.SupplyLedger.maturedPairs
      rw [hmat]
      simp
    rw [ledgerRun_succ, ih (m + 1) hrest, hmps]
    unfold Specie.Protocol.SupplyLedger.nextLedger
    rw [hrel, htx]
    rfl


instance : Decidable
    (∀ i, i < 9 → 2 ≤ i → slotOf 3 (Specie.RefChainRegtestHistory.hdrOf i).height ≠ 1) :=
  Nat.decidableBallLT 9 _

def slotsOkB : Bool :=
  decide (slotOf 3 (Specie.RefChainRegtestHistory.hdrOf 1).height = 1)
  && decide (slotOf 3 Specie.RefChainRegtestBlock9.hdr129.height = 1)
  && decide (∀ i, i < 9 → 2 ≤ i → slotOf 3 (Specie.RefChainRegtestHistory.hdrOf i).height ≠ 1)

theorem ledgerRun_snd_off (j : Nat) : ∀ (k m : Nat),
    (∀ i, m + 1 ≤ i → i ≤ m + k → slotOf 3 (Specie.RefChainRegtestHistory.hdrOf i).height ≠ j) →
    ∀ p, (ledgerRun m k p).2 j = p.2 j := by
  intro k
  induction k with
  | zero => intro m _ p; rfl
  | succ n ih =>
    intro m hne p
    rw [ledgerRun_succ, ih (m + 1) (fun i h1 h2 => hne i (by omega) (by omega))]
    show (Specie.Block.BlockComposition.coinsNext 3 p.2 (Specie.RefChainRegtestHistory.hdrOf (m + 1)).height
      (bodyAtD (m + 1)).coinbase) j = p.2 j
    unfold Specie.Block.BlockComposition.coinsNext
    exact if_neg (fun hj => hne (m + 1) (by omega) (by omega) hj.symm)


def L1 : Specie.Protocol.SupplyLedger.StateCoins × Specie.Block.BlockComposition.RingCoins :=
  (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
     Specie.Protocol.SupplyLedger.genesisLedger (bodyAtD 1)
     (Specie.Protocol.SupplyBlock.mpsOf (fun _ => [])
       (slotOf 3 (Specie.RefChainRegtestHistory.hdrOf 1).height) (bodyAtD 1).matured),
   Specie.Block.BlockComposition.coinsNext 3 (fun _ => []) (Specie.RefChainRegtestHistory.hdrOf 1).height
     (bodyAtD 1).coinbase)

def L128 : Specie.Protocol.SupplyLedger.StateCoins × Specie.Block.BlockComposition.RingCoins := ledgerRun 1 7 L1

theorem L128_eq :
    ledgerRun 0 8 (Specie.Protocol.SupplyLedger.genesisLedger, fun _ => []) = L128 := rfl

theorem L128_fst (Tgt : Nat) (hrun : runOkB Tgt 0 8 = true) :
    L128.1 = Specie.Protocol.SupplyLedger.genesisLedger := by
  rw [← L128_eq]
  exact ledgerRun_fst Tgt 8 0 hrun _

theorem L128_snd_one (hs : slotsOkB = true) : L128.2 1 = (bodyAtD 1).coinbase := by
  have h1 : slotOf 3 (Specie.RefChainRegtestHistory.hdrOf 1).height = 1 := by
    unfold slotsOkB at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs.1.1
  have hoff : ∀ i, i < 9 → 2 ≤ i → slotOf 3 (Specie.RefChainRegtestHistory.hdrOf i).height ≠ 1 := by
    unfold slotsOkB at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs.2
  show (ledgerRun 1 7 L1).2 1 = _
  rw [ledgerRun_snd_off 1 7 1 (fun i hi1 hi2 => hoff i (by omega) (by omega)) L1]
  show (Specie.Block.BlockComposition.coinsNext 3 (fun _ => ([] : List Coin))
    (Specie.RefChainRegtestHistory.hdrOf 1).height (bodyAtD 1).coinbase) 1 = _
  unfold Specie.Block.BlockComposition.coinsNext
  exact if_pos h1.symm


def L129 (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Specie.Protocol.SupplyLedger.StateCoins × Specie.Block.BlockComposition.RingCoins :=
  (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) L128.1
     (Specie.RefChainRegtestBlock9.body129 d)
     (Specie.Protocol.SupplyBlock.mpsOf L128.2
       (slotOf 3 Specie.RefChainRegtestBlock9.hdr129.height) (Specie.RefChainRegtestBlock9.body129 d).matured),
   Specie.Block.BlockComposition.coinsNext 3 L128.2 Specie.RefChainRegtestBlock9.hdr129.height
     (Specie.RefChainRegtestBlock9.body129 d).coinbase)

theorem L129_fst (Tgt : Nat) (hrun : runOkB Tgt 0 8 = true) (hs : slotsOkB = true)
    (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) (c1 : Coin)
    (hcb1 : (bodyAtD 1).coinbase = [c1])
    (htx : (Specie.RefChainRegtestBlock9.body129 d).txs = [])
    (hrel : (Specie.RefChainRegtestBlock9.body129 d).releases = [])
    (hmat : (Specie.RefChainRegtestBlock9.body129 d).matured
              = [(Specie.RefChainRegtestTip.tipInCommit, Specie.RefChainRegtestTip.tipInSlot)]) :
    (L129 d).1
      = Specie.Protocol.SupplyLedger.writeL Specie.Protocol.SupplyLedger.genesisLedger Specie.RefChainRegtestTip.tipInSlot c1 := by
  have h129 : slotOf 3 Specie.RefChainRegtestBlock9.hdr129.height = 1 := by
    unfold slotsOkB at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs.1.2
  unfold L129
  show Specie.Protocol.SupplyLedger.nextLedger _ L128.1 _ _ = _
  rw [L128_fst Tgt hrun]
  unfold Specie.Protocol.SupplyLedger.nextLedger
  rw [hrel, htx]
  have hmps : Specie.Protocol.SupplyBlock.mpsOf L128.2
      (slotOf 3 Specie.RefChainRegtestBlock9.hdr129.height) (Specie.RefChainRegtestBlock9.body129 d).matured
        = [(c1, Specie.RefChainRegtestTip.tipInSlot)] := by
    unfold Specie.Protocol.SupplyBlock.mpsOf Specie.Protocol.SupplyLedger.maturedPairs
    rw [hmat, h129, L128_snd_one hs, hcb1]
    rfl
  rw [hmps]
  rfl

/-- **`SpendsAgree` AT THE TIP, DISCHARGED.** One integer comparison: the amount the chain minted at
    height 1 against the amount the tip's transaction claims for the coin it spends. -/
theorem tip_spendsAgree (dT : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness) (c1 : Coin) (sc : Specie.Protocol.SupplyLedger.StateCoins)
    (hsc : sc = Specie.Protocol.SupplyLedger.writeL Specie.Protocol.SupplyLedger.genesisLedger Specie.RefChainRegtestTip.tipInSlot c1)
    (htxb : (Specie.RefChainRegtestTip.tipBodyOf dT).txs = [tx]) (hin : tx.inputs = [i0])
    (hislot : i0.slot = Specie.RefChainRegtestTip.tipInSlot)
    (hamt : c1.amount = i0.coin.amount) :
    ∀ k : Nat, ∀ t ∈ (Specie.RefChainRegtestTip.tipBodyOf dT).txs[k]?,
      Specie.Protocol.SupplyLedger.SpendsAgree (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
        (Specie.Protocol.SupplyLedger.runLedger sc (Specie.RefChainRegtestTip.tipBodyOf dT).txs k) t := by
  intro k t ht
  rw [htxb] at ht
  cases k with
  | zero =>
    rw [Option.mem_def, List.getElem?_cons_zero, Option.some.injEq] at ht
    intro i hi c hc _
    rw [← ht, hin] at hi
    have hii : i = i0 := by simpa using hi
    have hslot : i.slot = Specie.RefChainRegtestTip.tipInSlot := by rw [hii]; exact hislot
    have hred : Specie.Protocol.SupplyLedger.runLedger sc (Specie.RefChainRegtestTip.tipBodyOf dT).txs 0 = sc := rfl
    rw [hred, hsc, hslot] at hc
    have hcc : c1 = c := by simpa [Specie.Protocol.SupplyLedger.writeL] using hc
    rw [← hcc, hii]
    exact hamt
  | succ n =>
    rw [Option.mem_def] at ht
    simp at ht

/-! ### GENESIS TO THE TIP

The three pieces joined: the 8-height uniform run with its ledger named, the maturation block at 9,
and the tip. `chained_append` twice. Nothing here is existential and nothing is assumed — `hsa` at the tip
comes from `tip_spendsAgree` over the ledger `L129_fst` computes. -/

theorem chained_to_tip (Tgt : Nat)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (hrun : runOkB Tgt 0 8 = true) (hs : slotsOkB = true)
    (d gpd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : Specie.RefChainRegtestTip.parentDecoded = some d)
    (hgp : Specie.RefChainRegtestBlock9.gpDecoded = some gpd)
    (htx : d.txs = []) (hrel : d.releases = [])
    (F : facts129 d gpd)
    (hpow : Specie.RefChainRegtestBlock9.powOkBAt 9 = true)
    (hst : powDigestBytesA Specie.RefChainRegtestBlock9.st129RootA
             = Specie.RefChainRegtestBlock9.raw128.stateRoot)
    (hrg : powDigestBytesA Specie.RefChainRegtestBlock9.ring129RootA
             = Specie.RefChainRegtestBlock9.raw128.ringRoot)
    (hsr : powDigestBytesA Specie.RefChainRegtestTip.tipStateRootA = Specie.RefChainRegtestTip.parentRaw.stateRoot)
    (hrr : powDigestBytesA Specie.RefChainRegtestTip.tipRingRootA = Specie.RefChainRegtestTip.parentRaw.ringRoot)
    (hex : powDigestBytesA (Specie.RefChainRegtestBlock9.exec129A Specie.RefChainRegtestTip.tipInSlot
             (toA12 Specie.RefChainRegtestTip.tipInCommit)) = Specie.RefChainRegtestBlock9.raw129.executionRoot)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = Specie.RefChainRegtestBlock9.raw129.bridgeRoot)
    (hrb : ringAt129_eq_ring129B = true)
    (hnb : 0 ≤ Specie.RefChainRegtestBlock9.hdr129.nBits)
    (hdec : Specie.Machines.PowSpec.targetOfNBits Specie.RefChainRegtestBlock9.hdr129.nBits.toNat = some Tgt)
    (hwork : Specie.Machines.WorkSpec.ofGroups workGroups = Specie.Machines.WorkSpec.workFromTarget Tgt)
    (hacc : accOkB (accGroups 8) workGroups (accGroups 9) 0 0 = true)
    (hmaxcb : Specie.RefChainPrim.Qprod.MAXCB = 2)
    (c1 : Coin) (hcb1 : (bodyAtD 1).coinbase = [c1])
    (htx129 : (Specie.RefChainRegtestBlock9.body129 d).txs = [])
    (hrel129 : (Specie.RefChainRegtestBlock9.body129 d).releases = [])
    (hmat129 : (Specie.RefChainRegtestBlock9.body129 d).matured
                 = [(Specie.RefChainRegtestTip.tipInCommit, Specie.RefChainRegtestTip.tipInSlot)])
    (dT : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness)
    (o1 o2 : Specie.Protocol.Output) (mc : Word) (ms : Nat)
    (hdT : Specie.RefChainRegtestTip.tipDecoded = some dT)
    (htxT : dT.txs = [tx]) (hrelT : dT.releases = [])
    (hinT : tx.inputs = [i0]) (houtT : tx.outputs = [o1, o2])
    (hmatT : (Specie.RefChainRegtestTip.tipBodyOf dT).matured = [(mc, ms)])
    (hspendT : tx.kind = Kind.spend) (hislotT : i0.slot = Specie.RefChainRegtestTip.tipInSlot)
    (FT : facts130 dT d) (TT : txFacts130 tx i0)
    (hpowT : Specie.RefChainRegtestTip.powOkB = true)
    (hrrT : powDigestBytesA (Specie.RefChainRegtestTip.tipRingNextRootA dT)
              = (Specie.RefChainRegtestHistory.rawAt 10).ringRoot)
    (hsrT : powDigestBytesA (Specie.RefChainRegtestTip.tipStateNextRootA o1.slot o2.slot ms
              (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) mc)
            = (Specie.RefChainRegtestHistory.rawAt 10).stateRoot)
    (hexT : powDigestBytesA (Specie.RefChainRegtestTip.tipExecA ms i0.slot o1.slot o2.slot (toA12 mc)
              (Specie.DigEval.commitA i0.coin) (Specie.DigEval.commitA o1.coin)
              (Specie.DigEval.commitA o2.coin)) = (Specie.RefChainRegtestHistory.rawAt 10).executionRoot)
    (hbrT : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
              (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
              (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
            = (Specie.RefChainRegtestHistory.rawAt 10).bridgeRoot)
    (hnzT : Specie.RefChainRegtestTip.tipInCommit ≠ ZERO)
    (hnbT : 0 ≤ Specie.RefChainRegtestTip.tipHdr.nBits)
    (hdecT : Specie.Machines.PowSpec.targetOfNBits Specie.RefChainRegtestTip.tipHdr.nBits.toNat = some Tgt)
    (haccT : accOkB (accGroups 9) workGroups (accGroups 10) 0 0 = true)
    (hamt : c1.amount = i0.coin.amount)
    (hggp : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainRegtestBlock9.gpBodyOf gpd) = true)
    (hg129 : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainRegtestBlock9.body129 d) = true)
    (hg130 : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainRegtestTip.tipBodyOf dT) = true) :
    Specie.Protocol.ChainHistory.Chained 3 Specie.RefChainPrim.Qprod
      (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
      (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
      Specie.Block.PowHeaderRel.headerIdOf
      decG
      Specie.Block.PowHeaderRel.powValidOfModel
      (ringRootM 3 Specie.Poseidon2.PZ)
      (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      ReleaseAccepted
      (Specie.RefChainRegtestHistory.hdrOf 0) stEmpty (ringAt 1) Specie.Machines.BridgeModel.genesisBridge
      Specie.Protocol.SupplyLedger.genesisLedger (fun _ => []) (accGroups 0)
      (Specie.RefChainRegtestHistory.hdrOf 10)
      (Specie.RefChainRegtestTip.tipStateNextOf o1.slot o2.slot ms
        (commit Specie.RefChainPrim.H o1.coin) (commit Specie.RefChainPrim.H o2.coin) mc)
      (Specie.RefChainRegtestTip.tipRingNext dT) Specie.Machines.BridgeModel.genesisBridge
      (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) (L129 d).1
        (Specie.RefChainRegtestTip.tipBodyOf dT)
        (Specie.Protocol.SupplyBlock.mpsOf (L129 d).2
          (slotOf 3 Specie.RefChainRegtestTip.tipHdr.height) (Specie.RefChainRegtestTip.tipBodyOf dT).matured))
      (Specie.Block.BlockComposition.coinsNext 3 (L129 d).2 Specie.RefChainRegtestTip.tipHdr.height
        (Specie.RefChainRegtestTip.tipBodyOf dT).coinbase)
      (accGroups 10)
      ((blocksFrom Tgt 0 8
          ++ [(Specie.RefChainRegtestHistory.hdrOf 9, Specie.RefChainRegtestBlock9.body129 d, Tgt)])
        ++ [(Specie.RefChainRegtestHistory.hdrOf 10, Specie.RefChainRegtestTip.tipBodyOf dT, Tgt)]) := by
  have run := chained_run_L Tgt 8 0 8 (by omega) (by omega) hrun
    Specie.Protocol.SupplyLedger.genesisLedger (fun _ => []) ReleaseAccepted
  rw [L128_eq] at run
  have step129 := chained_129 Tgt L128.1 L128.2 ReleaseAccepted d gpd hd hgp htx hrel F hpow
    hst hrg hsr hrr hex hbr hrb hnb hdec hwork hacc hmaxcb hg129 hggp
  have hL : (L129 d).1
      = Specie.Protocol.SupplyLedger.writeL Specie.Protocol.SupplyLedger.genesisLedger Specie.RefChainRegtestTip.tipInSlot c1 :=
    L129_fst Tgt hrun hs d c1 hcb1 htx129 hrel129 hmat129
  have hsa := tip_spendsAgree dT tx i0 c1 (L129 d).1 hL
    (by show dT.txs = [tx]; exact htxT) hinT hislotT hamt
  have step130 := chained_130 Tgt (L129 d).1 (L129 d).2 ReleaseAccepted dT d tx i0 o1 o2 mc ms
    hdT hd htxT hrelT hinT houtT hmatT hspendT hislotT FT TT hpowT hsr hrr hrrT hsrT hexT hbrT
    hnzT hsa hnbT hdecT hwork haccT hmaxcb hg130 hg129
  exact Specie.Protocol.ChainHistory.chained_append 3
    (Specie.Protocol.ChainHistory.chained_append 3 run step129) step130

end Specie.RefChainRegtestUniform
