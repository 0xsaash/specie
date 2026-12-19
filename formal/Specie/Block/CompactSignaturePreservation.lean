import Specie.Block.CompactBlockWitness
import Specie.Block.CompactSignatureSupport

/-!
Splits the compact AIR's retained assertions into block assertions and signature assertions,
and shows the signature assertions depend only on the copied signature suffix. Their values
are therefore the same on the original signature witness and on the reconstructed wide matrix,
on every row and whether or not the arithmetic constraints hold. As a result, packing a block
into a satisfying compact matrix needs the block assertions on the wide matrix and the
signature assertions only on their original witness.
-/

namespace Specie.Block.CompactSignaturePreservation

open Specie.Poseidon2 CompactSoundness CompactRetainedProgram CompactSignatureSupport

/-- Every block-component assertion root evaluates to zero. -/
def BlockAssertions (e : Inputs) : Prop := ∀ i : Fin 2640, nodeValue e (root i.val) = 0

/-- Every signature-component assertion root evaluates to zero. -/
def SignatureAssertions (e : Inputs) : Prop := ∀ i : Fin 2640, nodeValue e (root (2640+i.val)) = 0

theorem check_signature_iff (e : Inputs) : checkRange e 2640 2640 = true ↔ SignatureAssertions e :=
  checkRange_iff (by decide) root_bound

/-- The retained program holds exactly when both assertion groups hold. -/
theorem retained_iff (e : Inputs) : RetainedSat e ↔ BlockAssertions e ∧ SignatureAssertions e := by
  constructor
  · intro h
    have zero k (hk : k < air.roots.size) := asserted_eq_zero h hk rfl (root_bound k hk)
    constructor
    · exact fun i => zero _ (by change i.val < 5280; omega)
    · exact fun i => zero _ (by change 2640+i.val < 5280; omega)
  · rintro ⟨blk,sig⟩
    apply retained_of_assertions root_bound
    intro k hk
    by_cases first : k < 2640
    · exact blk ⟨k,first⟩
    · change k < 5280 at hk
      simpa [show 2640+(k-2640) = k by omega] using sig ⟨k-2640,by omega⟩

def signatureStart (wide : Bool) : Nat := if wide then 6203 else 3759

private theorem signature_read (wide : Bool) (r : Nat → K) (j : Nat) (hj : 3759 ≤ j) :
    (if wide then CompactWide.read r else r) j = r (signatureStart wide + (j-3759)) := by
  cases wide with
  | false => simp [signatureStart,Nat.add_sub_of_le hj]
  | true =>
    simp only [ite_true,signatureStart,CompactWide.read]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_left hj]

/-- A signature assertion has the same value before and after copying the signature suffix. -/
theorem value_of_copy {a b : Matrix T} {left right : Bool} (fixed : Matrix T) (pi : Nat → K)
    (copy : ∀ n j, j < 2515 → a n (signatureStart left+j) = b n (signatureStart right+j)) (n : Fin T) (i : Fin 2640) :
    nodeValue (rowInputs left a fixed pi n) (root (2640+i.val)) =
    nodeValue (rowInputs right b fixed pi n) (root (2640+i.val)) := by
  apply signature_value _ i
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl⟩
  intro o j hj upper
  let m := if o then CompactWide.nextRow n else n
  change (if left then CompactWide.read (a m) else a m) j.val =
    (if right then CompactWide.read (b m) else b m) j.val
  rw [signature_read left _ _ hj,signature_read right _ _ hj]
  exact copy m _ (by omega)

open Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Machines.LayoutJoint
open Specie.Gen.WitnessBool CompactBlockWitness

/-- Pack a block from block assertions on the wide matrix and signature assertions on their witness. -/
theorem pack_from_parts (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (segs groups : Nat) (extra : Matrix T)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (room : segs*h ≤ T) :
    let fixed := fun (n : Fin T) (j : Nat) => (ppAll segs h groups n.val j : K)
    let pi := fun j => (pub j : K)
    let w := wideWitness H b h pl ld sel rest wired pub gross segs groups extra
    (∀ n, BlockAssertions (rowInputs true w fixed pi n)) →
    (∀ n, SignatureAssertions (rowInputs true extra fixed pi n)) →
    ∃ compact : Matrix T,
      (∀ n, CompactSchedule.FullGates (compact n) (fixed n) (fixed (CompactWide.nextRow n)) pi) ∧
      CompactSat compact fixed pi ∧ CompactWide.matrix compact fixed pi = w := by
  intro fixed pi w block signature
  apply pack_from_builder H b h pl ld sel rest wired pub gross segs groups extra hs hcb hh fits room
  intro n
  refine (retained_iff _).2 ⟨block n,?_⟩
  intro i
  exact (value_of_copy (left := true) (right := true) fixed pi
    (fun m j _ => CompactBlockWitness.signature H b h pl ld sel rest wired pub gross segs groups extra m j) n i).trans (signature n i)

end Specie.Block.CompactSignaturePreservation
