import Specie.Machines.PowSpec
import Specie.Block.PowHeaderRel
import Specie.Protocol.ValidBlock
import Specie.RefChainRegtestChain
import Mathlib.Tactic

/-!
Regtest fixture: the authenticated header chain, ValidBlock.chain and ValidBlock.covered.

Builds the chain of regtest headers from genesis to the tip as an indexed family, so a header's
height is its index by construction. Blake3 header identity is a total computable function,
so the whole hash chain is one decidable fact, supplied by an executed Boolean (chainOkB)
instead of one kernel Blake3 proof per header, which would be far too slow.
The executed route evaluates the fact rather than proving it in the kernel, like the Poseidon2
root comparisons elsewhere; each per-link bridge lemma is kernel-proved so the Boolean cannot
drift from the statement it discharges. Names keep their mainnet-era height spelling as labels.
-/

set_option maxRecDepth 4000000
set_option linter.unusedVariables false

namespace Specie.RefChainRegtestHistory

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.Block.PowHeaderRel


instance decLinked (f : Header → Word) (a b : Header) : Decidable (Linked f a b) := by
  unfold Linked; infer_instance

instance decChain (f : Header → Word) : ∀ l : List Header, Decidable (Chain f l)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | _ :: b :: rest =>
      have : Decidable (Chain f (b :: rest)) := decChain f (b :: rest)
      by unfold Chain; infer_instance


/-- The all-empty raw header, used only as an out-of-range fallback; it is not well-formed. -/
def rawZero : Specie.Machines.PowSpec.RawHeader :=
  { nVersion := 0, hashPrev := [], payloadRoot := [],
    nTime := 0, nBits := 0, nNonce := 0,
    stateRoot := [], rulesVersion := 0, extraNonce := 0,
    ringRoot := [], executionRoot := [], bridgeRoot := [], baseFee := 0 }

def rawAt (i : Nat) : Specie.Machines.PowSpec.RawHeader := Specie.RefChainRegtestChain.rawList.getD i rawZero

/-- The model header at height i, decoded from the exported raw header. -/
def hdrOf (i : Nat) : Header := modelOfRaw (rawAt i) (i : Int)

/-- A header's height is its index, by construction. -/
theorem height_hdrOf (i : Nat) : (hdrOf i).height = (i : Int) := rfl

/-- Headers from index n down to 0, newest first: the direction Chain reads. -/
def descFrom (g : Nat → Header) : Nat → List Header
  | 0 => [g 0]
  | n + 1 => g (n + 1) :: descFrom g n

theorem descFrom_head (g : Nat → Header) (n : Nat) :
    descFrom g n = g n :: (descFrom g n).tail := by
  cases n <;> rfl

/-- The chain property of a descending run follows from its individual links. -/
theorem chain_descFrom (f : Header → Word) (g : Nat → Header) (n : Nat)
    (h : ∀ i, i < n → Linked f (g (i + 1)) (g i)) : Chain f (descFrom g n) := by
  induction n with
  | zero => trivial
  | succ m ih =>
      rw [descFrom, descFrom_head g m]
      refine ⟨?_, ?_⟩
      · exact h m (Nat.lt_succ_self m)
      · rw [← descFrom_head g m]
        exact ih (fun i hi => h i (Nat.lt_succ_of_lt hi))

/-- All headers, genesis first. -/
def lowestFirst : List Header := (List.range Specie.RefChainRegtestChain.chainLen).map hdrOf

/-- All headers, tip first. -/
def newestFirst : List Header := descFrom hdrOf (Specie.RefChainRegtestChain.chainLen - 1)

/-- The tip header. -/
def tipHdr : Header := hdrOf (Specie.RefChainRegtestChain.chainLen - 1)

/-- The tip's context: its parent down to genesis, newest first, excluding the tip. -/
def ancestors : List Header := descFrom hdrOf (Specie.RefChainRegtestChain.chainLen - 2)


/-- ValidBlock.chain: consecutive ancestors are linked by header identity. -/
def chainProp : Prop := Chain headerIdOf ancestors

/-- ValidBlock.covered: the supplied history reaches genesis. -/
def coveredProp : Prop := (ancestors.getLast?).map Header.height = some 0

theorem covered_holds : coveredProp := rfl

/-- The hash chain including the tip. -/
def fullChainProp : Prop := Chain headerIdOf newestFirst

instance : Decidable chainProp := by unfold chainProp; infer_instance
instance : Decidable coveredProp := by unfold coveredProp; infer_instance
instance : Decidable fullChainProp := by unfold fullChainProp; infer_instance

/-- The tip's parent header. -/
def parentHdr : Header := hdrOf (Specie.RefChainRegtestChain.chainLen - 2)

/-- ValidBlock.prev at the tip: its parent link equals the parent's header id. -/
def prevProp : Prop := tipHdr.prevId = headerIdOf parentHdr

instance : Decidable prevProp := by unfold prevProp; infer_instance


def idAgreesAt (i : Nat) : Prop :=
  Specie.Machines.PowSpec.powDigestBytes (headerIdOf (hdrOf i)) = Specie.RefChainRegtestChain.idBytes.getD i []

instance (i : Nat) : Decidable (idAgreesAt i) := by unfold idAgreesAt; infer_instance

def idsAgree : Prop := ∀ i, i < Specie.RefChainRegtestChain.chainLen → idAgreesAt i

instance : Decidable idsAgree := by
  unfold idsAgree
  exact Nat.decidableBallLT _ _


theorem headerIdOf_eval (h : Specie.Machines.PowSpec.RawHeader) (W : Specie.Machines.PowSpec.HeaderWF h)
    (C : Specie.Machines.PowSpec.RootsCanonical h) {a : Array Specie.Poseidon2.K}
    (ha : Specie.PowEval.powDigestA h = some a) (ht : Int) :
    headerIdOf (modelOfRaw h ht)
      = digestWord (Specie.Machines.Blake3.blake3Chunk
          (Specie.Machines.PowSpec.beBytes4 Specie.Machines.PowSpec.DOM_POW_OUTER
            ++ Specie.Machines.PowSpec.leBytes4 Specie.Machines.PowSpec.PREFIX_LEN
            ++ Specie.Machines.PowSpec.serializePrefix h
            ++ Specie.PowEval.powDigestBytesA a)) := by
  obtain ⟨d, hd⟩ := Specie.Machines.PowSpec.powDigest_isSome C
  have hp : Specie.Machines.PowSpec.powPreimage h
      = some (Specie.Machines.PowSpec.beBytes4 Specie.Machines.PowSpec.DOM_POW_OUTER
          ++ Specie.Machines.PowSpec.leBytes4 Specie.Machines.PowSpec.PREFIX_LEN
          ++ Specie.Machines.PowSpec.serializePrefix h
          ++ Specie.Machines.PowSpec.powDigestBytes d) := by
    unfold Specie.Machines.PowSpec.powPreimage; rw [hd]; rfl
  unfold headerIdOf
  rw [rawOf_modelOfRaw h W ht, hp,
      ← Specie.PowEval.powDigestBytesA_eq_model h ha hd]


theorem linked_of_bytes (i : Nat)
    (Wc : Specie.Machines.PowSpec.HeaderWF (rawAt i)) (Cc : Specie.Machines.PowSpec.RootsCanonical (rawAt i))
    {a : Array Specie.Poseidon2.K} (ha : Specie.PowEval.powDigestA (rawAt i) = some a)
    (hb : (rawAt (i + 1)).hashPrev
      = Specie.Machines.Blake3.blake3Chunk
          (Specie.Machines.PowSpec.beBytes4 Specie.Machines.PowSpec.DOM_POW_OUTER
            ++ Specie.Machines.PowSpec.leBytes4 Specie.Machines.PowSpec.PREFIX_LEN
            ++ Specie.Machines.PowSpec.serializePrefix (rawAt i)
            ++ Specie.PowEval.powDigestBytesA a)) :
    Linked headerIdOf (hdrOf (i + 1)) (hdrOf i) := by
  refine ⟨?_, ?_⟩
  ·
    show digestWord (rawAt (i + 1)).hashPrev
        = headerIdOf (modelOfRaw (rawAt i) ((i : Nat) : Int))
    rw [headerIdOf_eval (rawAt i) Wc Cc ha ((i : Nat) : Int), hb]
  ·
    show (((i + 1 : Nat) : Int)) = ((i : Nat) : Int) + 1
    push_cast
    ring


/-- Cheap executed witness for the link from height i+1 down to height i. -/
def linkOkB (i : Nat) : Bool :=
  Specie.Machines.PowSpec.headerWFB (rawAt i) && Specie.Machines.PowSpec.rootsCanonicalB (rawAt i) &&
    (match Specie.PowEval.powDigestA (rawAt i) with
     | none => false
     | some a =>
        decide ((rawAt (i + 1)).hashPrev
          = Specie.Machines.Blake3.blake3Chunk
              (Specie.Machines.PowSpec.beBytes4 Specie.Machines.PowSpec.DOM_POW_OUTER
                ++ Specie.Machines.PowSpec.leBytes4 Specie.Machines.PowSpec.PREFIX_LEN
                ++ Specie.Machines.PowSpec.serializePrefix (rawAt i)
                ++ Specie.PowEval.powDigestBytesA a)))

/-- The executed link witness implies the real Linked relation (kernel-proved). -/
theorem linked_of_linkOkB (i : Nat) (h : linkOkB i = true) :
    Linked headerIdOf (hdrOf (i + 1)) (hdrOf i) := by
  unfold linkOkB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hw, hc⟩, hrest⟩ := h
  cases hA : Specie.PowEval.powDigestA (rawAt i) with
  | none => rw [hA] at hrest; exact absurd hrest (by simp)
  | some a =>
      rw [hA] at hrest
      exact linked_of_bytes i (Specie.Machines.PowSpec.headerWFB_iff.mp hw)
        (Specie.Machines.PowSpec.rootsCanonicalB_iff.mp hc) hA (of_decide_eq_true hrest)

/-- Executed witness for all ancestor links; the tip's own link is prevProp. -/
def chainOkB : Bool := (List.range (Specie.RefChainRegtestChain.chainLen - 2)).all linkOkB

/-- ValidBlock.chain at the tip, from one executed Boolean. -/
theorem chain_of_chainOkB (h : chainOkB = true) : chainProp := by
  refine chain_descFrom headerIdOf hdrOf _ (fun i hi => linked_of_linkOkB i ?_)
  unfold chainOkB at h
  exact (List.all_eq_true.mp h) i (List.mem_range.mpr hi)


def prevBytesAgreeAt (i : Nat) : Prop :=
  (rawAt (i + 1)).hashPrev = Specie.RefChainRegtestChain.idBytes.getD i []

instance (i : Nat) : Decidable (prevBytesAgreeAt i) := by unfold prevBytesAgreeAt; infer_instance

def prevBytesAgree : Prop := ∀ i, i < Specie.RefChainRegtestChain.chainLen - 1 → prevBytesAgreeAt i

instance : Decidable prevBytesAgree := by unfold prevBytesAgree; exact Nat.decidableBallLT _ _


theorem len_lowest : lowestFirst.length = Specie.RefChainRegtestChain.chainLen := by
  simp [lowestFirst]

theorem len_descFrom (g : Nat → Header) (n : Nat) : (descFrom g n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ m ih => rw [descFrom, List.length_cons, ih]

theorem len_newest : newestFirst.length = Specie.RefChainRegtestChain.chainLen := by
  rw [newestFirst, len_descFrom]; rfl

theorem len_ancestors : ancestors.length = Specie.RefChainRegtestChain.chainLen - 1 := by
  rw [ancestors, len_descFrom]; rfl

end Specie.RefChainRegtestHistory
