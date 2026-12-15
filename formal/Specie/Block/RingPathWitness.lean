import Specie.Machines.MerklePath
import Specie.Block.BlockComposition

/-!
Derives the coinbase ring path witness from the ring model (completeness direction).
`RingWelds` is an existential over siblings and bits. When the parent ring, the block's ring and
the header root are all given by the ring model (a map, its Merkle root, one write at the slot
`height mod 128`), the path is constructed from the map's own subtrees, and the slot weld follows.
Because the siblings are a function of the map, the integer no-collision exclusions hold directly.
This does not prove away collision resistance: in the soundness direction the siblings are
prover-supplied, so those exclusions remain assumptions there. This is a second producer of the
same structure beside the normalization route, for when no path is supplied.
-/

set_option linter.unusedVariables false

namespace Specie.Block.RingPathWitness

open Specie.Trace Specie.Machines.LockAuth Specie.Protocol
open Specie.Machines.MerklePath

/-- The ring slot casts back to `height % 128` and lies below 2^7. -/
theorem slot_facts (ht : Int) :
    ((RingModel.slotOf 7 ht : Nat) : Int) = ht % 128 ∧ RingModel.slotOf 7 ht < 2 ^ 7 := by
  have hmod0 : 0 ≤ ht % 128 := Int.emod_nonneg _ (by norm_num)
  have hmodlt : ht % 128 < 128 := Int.emod_lt_of_pos _ (by norm_num)
  have hcast : ((RingModel.slotOf 7 ht : Nat) : Int) = ht % 128 := by
    unfold RingModel.slotOf; exact Int.toNat_of_nonneg hmod0
  refine ⟨hcast, ?_⟩
  have hlt : ((RingModel.slotOf 7 ht : Nat) : Int) < 128 := by rw [hcast]; exact hmodlt
  have h128 : (2:Nat) ^ 7 = 128 := by norm_num
  omega

/-- The parent's ring with the pushed list written at the block's slot. -/
def pushAt (ring : RingModel.RingM) (ht : Int) (pushed : List Word) : RingModel.RingM :=
  fun n => if n = RingModel.slotOf 7 ht then pushed else ring n

/-- The ring model's roots, pop and push determine a `RingWelds` witness. -/
theorem ringWelds_of_model
    (t : Trace) (P : Word → Word → Word) (hdr : Header) (parentRingRoot : Word)
    (ring ring' : RingModel.RingM) (pushed : List Word)
    (hpar : parentRingRoot = RingModel.ringRootM 7 P ring)
    (hold : Specie.Machines.CoinbaseLink.leafOld t P = RingModel.leafOf P (RingModel.ringPopM 7 ring hdr.height))
    (hnew : Specie.Machines.CoinbaseLink.leafNew t P = RingModel.leafOf P pushed)
    (hpush : ring' = pushAt ring hdr.height pushed)
    (hring : hdr.ringRoot = RingModel.ringRootM 7 P ring') :
    Specie.Block.BlockComposition.RingWelds t P hdr parentRingRoot ring ring' := by
  obtain ⟨hcast, hi⟩ := slot_facts hdr.height
  set i := RingModel.slotOf 7 hdr.height with hidef
  obtain ⟨h1, h2, h3, h4⟩ :=
    path_witness P (fun k => RingModel.leafOf P (ring k)) 7 i (Specie.Machines.CoinbaseLink.leafNew t P) hi
  have hnewMap : (fun k => RingModel.leafOf P (ring' k))
      = (fun n => if n = i then Specie.Machines.CoinbaseLink.leafNew t P else RingModel.leafOf P (ring n)) := by
    funext n
    simp only [hpush, pushAt, apply_ite (RingModel.leafOf P), hnew]
    try rfl
  have holdMap : Specie.Machines.CoinbaseLink.leafOld t P = RingModel.leafOf P (ring i) := by
    rw [hold]; rfl
  refine ⟨⟨sibsOf P (fun k => RingModel.leafOf P (ring k)) i, bitsOf i,
           fun l _ => bitsOf_01 i l, ?_, ?_, ?_, ?_, ?_⟩⟩
  ·
    rw [idx_bitsOf i 7 hi]; exact hcast
  · rw [holdMap, hpar, RingModel.ringRootM]; exact h1
  · rw [hring, RingModel.ringRootM, hnewMap]; exact h2
  · rw [holdMap]; exact h3
  · rw [hnewMap]; exact h4

/-- The model hypotheses are satisfiable for any parent ring and header. -/
theorem model_hypotheses_satisfiable (P : Word → Word → Word) (hdr0 : Header)
    (ring : RingModel.RingM) (pushed : List Word) :
    ∃ (hdr : Header) (ring' : RingModel.RingM) (parentRingRoot : Word),
        hdr.height = hdr0.height
      ∧ parentRingRoot = RingModel.ringRootM 7 P ring
      ∧ ring' = pushAt ring hdr.height pushed
      ∧ hdr.ringRoot = RingModel.ringRootM 7 P ring' := by
  refine ⟨{ hdr0 with ringRoot := RingModel.ringRootM 7 P (pushAt ring hdr0.height pushed) },
          pushAt ring hdr0.height pushed, RingModel.ringRootM 7 P ring, rfl, rfl, rfl, rfl⟩

end Specie.Block.RingPathWitness
