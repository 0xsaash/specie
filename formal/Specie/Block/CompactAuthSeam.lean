import Specie.Block.CompactTrace
import Specie.Machines.SigState
import Specie.Block.CompactProjection
import Specie.Block.CompactSignatureSupport

namespace Specie.Block.CompactAuthSeam
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
open Specie.Block.CompactSoundness Specie.Block.CompactRetainedProgram
open Specie.Poseidon2 Specie.Trace Specie.Machines.SigState Specie.Machines.LiftCore

private inductive Kind where
  | replay | seedO | seedM | weldO | weldM | holdO | holdM | advO | advM

private def slot (k : Kind) (i : Nat) : Nat := match k with
  | .replay => 1238+i | .seedO => 1142+4*i | .seedM => 1190+4*i
  | .advO => 1143+4*i | .advM => 1191+4*i | .holdO => 1144+4*i | .holdM => 1192+4*i
  | .weldO => 1145+4*i | .weldM => 1193+4*i

private def pattern (k : Kind) (i : Nat) : Pattern :=
  let l := fun j => Pattern.op (.main false j)
  let n := fun j => Pattern.op (.main true j)
  let d := (l 376).mul (l 373)
  let hold := fun base => (Pattern.op .transition).mul (((Pattern.op (.lit 1)).sub d).mul ((n (base+i)).sub (l (base+i))))
  let weld := fun base pi => (Pattern.op .last).mul ((l (base+i)).sub (.op (.pub (pi+i))))
  match k with
  | .replay => d.mul ((l (230+i)).sub (l (508+i)))
  | .seedO => (Pattern.op .first).mul (l (218+i)) | .seedM => (Pattern.op .first).mul (l (242+i))
  | .weldO => weld 218 54 | .weldM => weld 242 78 | .holdO => hold 218 | .holdM => hold 242
  | .advO => .op (.consumer 9 i) | .advM => .op (.consumer 10 i)

set_option maxHeartbeats 3000000 in
private theorem positions (k : Kind) : ∀ i : Fin 12, (pattern k i).atRoot (slot k i) = true := by
  cases k <;> decide +kernel

private def activeBit : Pattern :=
  let a := Pattern.op (.main false 373)
  a.mul (a.sub (.op (.lit 1)))
private theorem activeBit_position : activeBit.atRoot 10 = true := by decide +kernel

private def equation {A : Type} [Ring A] (k : Kind) (i : Nat)
    (l n pub : Nat → A) (first last trans : A) : A :=
  let d := l 2956 * l 2953
  match k with
  | .replay => d * (l (1520+i) - l (3948+i))
  | .seedO => first * l (1293+i) | .seedM => first * l (1532+i)
  | .weldO => last * (l (1293+i) - pub (54+i)) | .weldM => last * (l (1532+i) - pub (78+i))
  | .holdO => trans * ((1-d) * (n (1293+i) - l (1293+i)))
  | .holdM => trans * ((1-d) * (n (1532+i) - l (1532+i)))
  | .advO => trans * (d * (n (1293+i) - l (1496+i)))
  | .advM => trans * (d * (n (1532+i) - l (1735+i)))

private def gate (k : Kind) (i : Nat) : Gate := fun l n _ _ p f z t => equation k i l n p f z t

open CompactLane3Witness (wideColumn) in
private theorem wordColumns : ∀ i : Fin 12,
    wideColumn (218+i) = 1293+i ∧ wideColumn (242+i) = 1532+i ∧
    wideColumn (230+i) = 1520+i ∧ wideColumn (508+i) = 3948+i := by decide

variable {T : Nat} {w fixed : Matrix T} {pi : Nat → K}

private abbrev BlockRoots (w fixed : Matrix T) (pi : Nat → K) :=
  ∀ r (j : Fin 2640), nodeValue (rowInputs true w fixed pi r) (root j.val) = 0

private theorem slot_in_block (k : Kind) : ∀ i : Fin 12, slot k i < 2640 := by
  cases k <;> decide +kernel

private theorem field_zero (s : BlockRoots w fixed pi) (r : Fin T) (k : Kind) (i : Fin 12) :
    equation k i (w r) (w (CompactWide.nextRow r)) pi
      (if r.val = 0 then 1 else 0) (if r.val+1 = T then 1 else 0) (if r.val+1 < T then 1 else 0) = 0 := by
  have h := (Pattern.value (Bool.and_eq_true_iff.mp (positions k i)).2 _).symm.trans (s r ⟨_,slot_in_block k i⟩)
  obtain ⟨c1,c2,c3,c4⟩ := wordColumns i
  have bounds : 218+i.val < 1903 ∧ 242+i.val < 1903 ∧ 230+i.val < 1903 ∧ 508+i.val < 1903 := by omega
  obtain ⟨b1,b2,b3,b4⟩ := bounds
  have limb : i.val < 24 := by omega
  have small : ∀ j : Nat, j < 1903 → j < 2548 := by omega
  have c5 : CompactLane3Witness.wideColumn 376 = 2956 := by decide
  have c6 : CompactLane3Witness.wideColumn 373 = 2953 := by decide
  have ow : CompactConsumers.wideBase (CompactConsumers.producer .owner) = 1305 := rfl
  have mw : CompactConsumers.wideBase (CompactConsumers.producer .message) = 1544 := rfl
  have ownerFamily : consumerFamily 9 = .owner := rfl
  have messageFamily : consumerFamily 10 = .message := rfl
  cases k <;> simpa (config := {decide := true}) [equation,pattern,Pattern.eval,evalOp,rowInputs,
    CompactWide.read,ownerFamily,messageFamily,CompactConsumers.eval,b1,b2,b3,b4,small _ b1,small _ b2,
    small _ b3,small _ b4,c1,c2,c3,c4,c5,c6,limb,ow,mw,← Nat.add_assoc] using h

private theorem active_bool (s : BlockRoots w fixed pi) (r : Fin T) :
    w r 2953 = 0 ∨ w r 2953 = 1 := by
  have h := (Pattern.value (Bool.and_eq_true_iff.mp activeBit_position).2 _).symm.trans (s r ⟨10,by decide⟩)
  have c : CompactLane3Witness.wideColumn 373 = 2953 := by decide
  have eq : w r 2953 * (w r 2953 - 1) = 0 := by
    simpa (config := {decide := true}) [activeBit,Pattern.eval,evalOp,rowInputs,CompactWide.read,c] using h
  let : Fact (Nat.Prime Specie.Poseidon2.p) := ⟨Specie.Machines.MsgLane.koala_prime⟩
  simpa only [mul_eq_zero,sub_eq_zero] using eq

private theorem sat_mod (s : BlockRoots w fixed pi) (k : Kind) (i : Fin 12) :
    Specie.Lift.SatModP (CompactLedger.trace w fixed pi) (gate k i) := by
  intro r hr
  let n : Fin T := ⟨r, hr⟩
  apply Int.emod_eq_zero_of_dvd
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ Specie.Poseidon2.p).mp
  have same := CompactLedger.main_cast w fixed pi n
  have succ := CompactLedger.main_cast w fixed pi (CompactWide.nextRow n)
  change ∀ j, (((CompactLedger.trace w fixed pi).main r j : Int) : K) = w n j at same
  change ∀ j, (((CompactLedger.trace w fixed pi).main (Specie.Trace.nextRow T r) j : Int) : K) = w (CompactWide.nextRow n) j at succ
  have pub (j : Nat) : (((CompactLedger.trace w fixed pi).pub_ j : Int) : K) = pi j := by simp [CompactLedger.trace]
  change ((equation k i ((CompactLedger.trace w fixed pi).main r)
    ((CompactLedger.trace w fixed pi).main (Specie.Trace.nextRow T r)) (CompactLedger.trace w fixed pi).pub_
    (first r) (last T r) (Specie.Trace.trans T r) : Int) : K) = 0
  have field := field_zero s n k i
  cases k <;> simpa only [equation,Int.cast_mul,Int.cast_sub,Int.cast_one,Specie.Trace.first,Specie.Trace.last,Specie.Trace.trans,
    Int.cast_ite,Int.cast_zero,same,succ,pub] using field

private theorem gate_lift (t : Trace) (C : CanonCells t) (r i : Nat) (k : Kind)
    (active : t.main r 2953 = 0 ∨ t.main r 2953 = 1) :
    Liftable (equation k i (t.main r) (t.main (nextRow t.T r)) t.pub_ (first r) (last t.T r) (trans t.T r)) := by
  have bit {x : Int} (b : x = 0 ∨ x = 1) : Liftable x :=
    bounded_liftable x (by omega)
  have main (r j : Nat) : Liftable (t.main r j) := bounded_liftable _ (by have := C.main r j; omega)
  have difference {a b : Int} (x : 0 ≤ a ∧ a < 2130706433) (y : 0 ≤ b ∧ b < 2130706433) :
      Liftable (a-b) := bounded_liftable _ (by omega)
  have enabled := mul_liftable C.prime (main r 2956) (bit active)
  have disabled : Liftable (1-t.main r 2956 * t.main r 2953) := by
    apply bounded_liftable
    have bound := C.main r 2956
    rcases active with a|a
    · simp [a]
    · simp [a]; omega
  have mm (a j b c : Nat) := difference (C.main a j) (C.main b c)
  have mp (j c : Nat) := difference (C.main r j) (C.pub c)
  have tr := bit (trans_01 t.T r)
  have f := bit (first_01 r)
  have z := bit (last_01 t.T r)
  cases k with
  | replay => exact mul_liftable C.prime enabled (mm _ _ _ _)
  | seedO | seedM => exact mul_liftable C.prime f (main _ _)
  | weldO | weldM => exact mul_liftable C.prime z (mp _ _)
  | holdO | holdM => exact mul_liftable C.prime tr (mul_liftable C.prime disabled (mm _ _ _ _))
  | advO | advM => exact mul_liftable C.prime tr (mul_liftable C.prime enabled (mm _ _ _ _))

private theorem sat_gate (s : BlockRoots w fixed pi) (k : Kind) (i : Fin 12) :
    Sat (CompactLedger.trace w fixed pi) (gate k i) := by
  intro r hr
  let t := CompactLedger.trace w fixed pi
  let n : Fin T := ⟨r,hr⟩
  have C := CompactLedger.canonical w fixed pi
  have active : t.main r 2953 = 0 ∨ t.main r 2953 = 1 := by
    have cast := CompactLedger.main_cast w fixed pi n 2953
    have range := C.main r 2953
    rcases active_bool s n with z|o
    · left
      exact bounded_liftable _ (by dsimp [t]; omega) (Int.emod_eq_zero_of_dvd
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ Specie.Poseidon2.p).mp (cast.trans z)))
    · right
      have zero : ((t.main r 2953 - 1 : Int) : K) = 0 := by
        rw [Int.cast_sub,Int.cast_one]; exact sub_eq_zero.mpr (cast.trans o)
      apply sub_eq_zero.mp
      exact bounded_liftable _ (by dsimp [t]; omega) (Int.emod_eq_zero_of_dvd
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ Specie.Poseidon2.p).mp zero))
  exact gate_lift t C r i k active (sat_mod s k i r hr)

theorem blkSat_of_block (s : ∀ r (j : Fin 2640), nodeValue (rowInputs true w fixed pi r) (root j.val) = 0) : BlkSat (CompactLedger.trace w fixed pi) := by
  have all (k : Kind) : SatAll (CompactLedger.trace w fixed pi)
      ((List.finRange 12).map (fun (i : Fin 12) => gate k i)) := by
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    exact sat_gate s k i
  exact ⟨all .replay, all .seedO, all .seedM, all .weldO, all .weldM,
    all .holdO, all .holdM, all .advO, all .advM⟩

theorem blkSat (s : WideSat w fixed pi) : BlkSat (CompactLedger.trace w fixed pi) := by
  apply blkSat_of_block
  intro r j
  have bound : j.val < air.roots.size := by change j.val < 5280; omega
  exact asserted_eq_zero (s.retained r) bound rfl (CompactSignatureSupport.root_bound _ bound)

end Specie.Block.CompactAuthSeam
