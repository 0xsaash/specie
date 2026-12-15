import Specie.Block.CompactPacking

/-!
Builds a wide block witness whose scheduled scalars come from the body builder, with all twenty
permutation windows computed on the resulting K=32 inputs. It proves that this witness
determines the full prefix of the signed witness, recovers each release's wire amount from its
two gross limbs, and discharges every permutation and scalar premise of wide-to-compact packing.
-/
namespace Specie.Block.CompactBlockWitness

open Specie.Poseidon2 Specie.Protocol
open Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Machines.LayoutJoint
open Specie.Gen.WitnessBool CompactLane3Witness CompactLane3Operands
open CompactSoundness CompactPacking

private def inputs (legacy extra : Nat → K) (gross : UInt64) (j : Nat) : K :=
  if j < 1753 then legacy j else
  if j = 1756 then (gross.toNat % 65536 : Nat) else
  if j = 1757 then (gross.toNat / 65536 % 65536 : Nat) else
  CompactWide.read extra j

def wideWitness (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (segs groups : Nat) (extra : Matrix T) : Matrix T :=
  let fixed := ppAll segs h groups
  let trace := wideTrace H b h pl ld sel rest wired fixed pub T
  fun n => CompactWide.row
    (inputs (scalarRow trace n.val) (extra n) (grossAt (releaseStart H b) gross (n.val/h)))
    (fun j => (fixed n.val j : K)) (fun j => (pub j : K))

section
variable {T : Nat} (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (segs groups : Nat) (extra : Matrix T)

local notation "w" => wideWitness H b h pl ld sel rest wired pub gross segs groups extra
local notation "amount" => grossAt (releaseStart H b) gross

theorem scalar_from_builder (n : Fin T) (j : Nat) (hj : j < 1753) :
    w n (wideColumn j) = ((wideTrace H b h pl ld sel rest wired (ppAll segs h groups) pub T).main n.val (wideColumn j) : K) := by
  unfold wideWitness
  rw [CompactWide.scalar _ _ _ _ (by omega)]
  simp [inputs,scalarRow,hj,show j < 1903 by omega]

/-- Every added scalar other than the two gross limbs keeps its supplied wide value. -/
theorem extra_scalar (n : Fin T) (j : Nat) (lo : 1753 ≤ j) (hi : j < 1903)
    (other : j ≠ 1756 ∧ j ≠ 1757) : w n (wideColumn j) = extra n (wideColumn j) := by
  unfold wideWitness
  rw [CompactWide.scalar _ _ _ _ hi]
  simp [inputs,CompactWide.read,hi,show ¬j < 1753 by omega,other.1,other.2]

theorem signature (n : Fin T) (j : Nat) : w n (6203+j) = extra n (6203+j) := by
  unfold wideWitness
  rw [CompactWide.suffix]
  unfold inputs
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  unfold CompactWide.read
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
  simp

/-- A wide block with scheduled scalars and wired windows determines the signed-witness prefix. -/
theorem prefix_of_block (block : Matrix T)
    (keep : ∀ r j, j < 6203 → extra r j = block r j)
    (schedule : ∀ n j, ScheduleScalar j → block n (wideColumn j) = laneScalars
      (scalarRow (wideTrace H b h pl ld sel rest wired (ppAll segs h groups) pub T) n.val)
      (amount (n.val/h)) j)
    (perms : ∀ (n : Fin T) s, Specie.Gen.GenPermRaw.RawPermBlock (block n) (CompactWide.position s)
      (CompactWide.input (block n) (fun j => (ppAll segs h groups n.val j : K)) (fun j => (pub j : K)) s))
    (n : Fin T) (j : Nat) (hj : j < 6203) : w n j = block n j := by
  unfold wideWitness
  apply CompactWide.block_prefix _ _ _ _ _ (perms n) _ hj
  intro i hi
  by_cases scheduled : ScheduleScalar i
  · rw [schedule n i scheduled]
    rcases scheduled with old | rfl | rfl
    · simp [inputs,laneScalars,old]
    · rfl
    · rfl
  · have old : ¬ i < 1753 := fun h => scheduled (Or.inl h)
    have lo : i ≠ 1756 := fun h => scheduled (Or.inr (Or.inl h))
    have high : i ≠ 1757 := fun h => scheduled (Or.inr (Or.inr h))
    simp only [inputs,ite_eq_right old,ite_eq_right lo,ite_eq_right high,CompactWide.read,ite_eq_left hi]
    apply (keep n _ _).symm
    exact (by decide +kernel : ∀ k : Fin 1903, wideColumn k.val < 6203) ⟨i,hi⟩

theorem gross_limbs (n : Fin T) :
    w n 6056 = ((amount (n.val/h)).toNat % 65536 : Nat) ∧
    w n 6057 = ((amount (n.val/h)).toNat / 65536 % 65536 : Nat) := by
  change w n (wideColumn 1756) = _ ∧ w n (wideColumn 1757) = _
  unfold wideWitness
  rw [CompactWide.scalar _ _ _ 1756 (by decide),CompactWide.scalar _ _ _ 1757 (by decide)]
  constructor <;> rfl

/-- The two gross limbs recover the full wire release amount on every row of its segment. -/
theorem release_amount (n : Fin T) (i : Fin b.releases.length)
    (segment : n.val/h = releaseStart H b + i.val) (bound : (gross i).toNat < 2^32) :
    (w n 6056).val + 65536 * (w n 6057).val = (gross i).toNat := by
  obtain ⟨lo,hi⟩ := gross_limbs H b h pl ld sel rest wired pub gross segs groups extra n
  rw [segment,grossAt_release] at lo hi
  rw [lo,hi]
  simp only [ZMod.val_natCast]
  change ((gross i).toNat % 65536) % 2130706433 +
    65536 * (((gross i).toNat / 65536 % 65536) % 2130706433) = _
  omega

theorem off_release (n : Fin T)
    (off : n.val/h < releaseStart H b ∨ releaseStart H b + b.releases.length ≤ n.val/h) :
    w n 6056 = 0 ∧ w n 6057 = 0 := by
  have eq := gross_limbs H b h pl ld sel rest wired pub gross segs groups extra n
  simpa [grossAt_outside _ _ _ off] using eq

/-- All permutation and scalar premises of wide-to-compact packing hold for this witness. -/
theorem pack_from_builder (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (room : segs*h ≤ T) :
    let fixed := fun (n : Fin T) (j : Nat) => (ppAll segs h groups n.val j : K)
    let pi := fun j => (pub j : K)
    (∀ n, RetainedSat (rowInputs true w fixed pi n)) →
    ∃ compact : Matrix T,
      (∀ n, CompactSchedule.FullGates (compact n) (fixed n) (fixed (CompactWide.nextRow n)) pi) ∧
      CompactSat compact fixed pi ∧ CompactWide.matrix compact fixed pi = w := by
  intro fixed pi retained
  apply pack_of_wide H b h pl ld sel rest wired pub gross hs hcb hh fits groups T room w
  · exact ⟨fun n s => CompactWide.blocks _ _ _ s,retained⟩
  · intro n j hj
    unfold wideWitness
    have small : j < 1903 := by unfold ScheduleScalar at hj; omega
    rw [CompactWide.scalar _ _ _ _ small]
    rcases hj with hj | rfl | rfl
    · simp [inputs,laneScalars,hj]
    · rfl
    · rfl

end
end Specie.Block.CompactBlockWitness
