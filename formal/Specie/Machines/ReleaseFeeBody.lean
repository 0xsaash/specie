import Specie.Machines.ReleaseBody
import Specie.Machines.ReleaseFeeRanges

/-!
Connects the AIR's release-fee running sums to the fees of the block body's wire releases.
Each matched operation word's two amount lanes reconstruct the release's wire gross exactly.
Through the execution-root binding, any gross-dependent per-segment charge sums to the same
charge over the body's releases, for any number of releases and repeated gross amounts. At the
final row, both running sums plus the last release fee equal the total fee on the wire releases,
provided the segment charges match individually.
-/

namespace Specie.Machines.ReleaseFeeBody

open Specie.Trace Specie.Protocol Specie.Machines.LockAuth Specie.AuthModP
open Specie.Machines.ReleaseFeeSum Specie.Machines.ReleaseBody
open Specie.Machines.StateSeq Specie.Machines.DigestStructural Specie.Machines.ReleaseCount

variable {Sig : Type} {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}
  {P : Word → Word → Word}

/-- The two amount lanes of a matched operation word reconstruct its wire gross exactly. -/
theorem gross_of_word (r : Nat) (sp : ExecLink.OpSpec)
    (matchWord : Specie.Machines.OpDigest.opWord t r = ExecLink.specWord sp) :
    gross t r = (sp.gross : Int) := by
  have lane4 := congrFun matchWord (4 : Fin 12)
  have lane5 := congrFun matchWord (5 : Fin 12)
  simp [Specie.Machines.OpDigest.opWord, ExecLink.specWord, w] at lane4 lane5
  unfold gross
  rw [lane4, lane5]
  exact_mod_cast Nat.mod_add_div sp.gross 65536

private def chargeOf (charge : Nat → Int) (s : ExecLink.OpSpec) :=
  if s.op = 4 then charge s.gross else 0

private theorem wire_sum (H : Prim) (b : Body Sig) (charge : Nat → Int) :
    ((ExecLink.opSpecs H b).map (chargeOf charge)).sum =
      (b.releases.map (fun r => charge r.gross.toNat)).sum := by
  let preOps := ExecLink.opSpecs H { b with releases := [] }
  have split : ExecLink.opSpecs H b = preOps ++ b.releases.map (fun r =>
      (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf,
        commit H (releaseCoin H r), r.gross.toNat⟩ : ExecLink.OpSpec)) := by
    simp [preOps, ExecLink.opSpecs]
  have preZero : (preOps.map (chargeOf charge)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    simp [chargeOf, opSpecs_op_ne_four H { b with releases := [] } rfl a ha]
  simp [split, preZero, List.map_map, Function.comp_def, chargeOf]

/-- Sums one value per segment; padding and intermediate hash rows do not contribute. -/
def segmentSum (value : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => segmentSum value n + value n

/-- A gross-dependent segment charge, summed, equals that charge over the body's wire releases. -/
theorem sum_of_body (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b)
    (hncl : ¬ ExecLink.LeafCollision t P H b) (charge : Nat → Int) (value : Nat → Int)
    (rowValue : ∀ j, (j+1)*h ≤ segs*h →
      value j = if t.main (j*h+1) 4375 = 1 then charge (gross t (j*h+1)).toNat else 0) :
    segmentSum value segs = (b.releases.map (fun r => charge r.gross.toNat)).sum := by
  let ops := ExecLink.opSpecs H b
  have prefixSum : ∀ n, n ≤ segs → segmentSum value n =
      ((ops.take (opSegs t h n).length).map (chargeOf charge)).sum := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have room := Nat.mul_le_mul_right h hj
      have hr := Specie.Machines.TxWindows.row1_lt M j room
      rw [segmentSum, ih (by omega), rowValue j room, opSegs_length_succ]
      by_cases gate : Specie.Machines.OpDigest.opGate t (j*h+1) = 0
      · have off : Specie.Machines.BridgeOpFold.bdGate t (j*h+1) = 0 := by
          by_contra active
          obtain ⟨_, _, _, on, _⟩ := Specie.Machines.BridgeShape.bdGate_row M _ hr active
          exact on gate
        simp [gate, srel_zero_of_bdGate M M.layout j room off]
      · obtain ⟨hi, wordEq, _⟩ := spec_at_segment M H hP b hlink hncl j room gate
        have ix : (opSegs t h j).length < ops.length := hi
        have flag := spec_op_release M j room gate _ wordEq
        have amount := gross_of_word _ _ wordEq
        simp only [if_neg gate, List.take_add_one, List.getElem?_eq_getElem ix,
          List.map_append, List.sum_append, amount, Int.toNat_natCast]
        by_cases hit : ops[(opSegs t h j).length].op = 4
        · simp [chargeOf, hit, flag.mp hit, ops]
        · have flagOff : t.main (j*h+1) 4375 ≠ 1 := fun eq => hit (flag.mpr eq)
          simp [chargeOf, hit, flagOff, ops]
  have len := (ExecLink.op_components H hP b hlink hncl).1
  rw [opRows_real M, opRows_eq_opSegs M segs le_rfl, List.length_map] at len
  simpa [len, ops, wire_sum] using prefixSum segs le_rfl

/-- The prior-fee sum changes only on the last row of each real segment. -/
theorem priorFees_segments (M : ModPremises t segs h E P) :
    ∀ n, n ≤ segs → priorFees t (n*h) = segmentSum (fun j => fee t (j*h+(h-1))) n := by
  intro n
  induction n with
  | zero => intro _; simp [priorFees, segmentSum]
  | succ n ih =>
    intro hn
    have hh := M.h19
    have modRow (i : Nat) (hi : i < h) : (n*h+i)%h = i := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    have unchanged : ∀ i, i < h → priorFees t (n*h+i) = priorFees t (n*h) := by
      intro i
      induction i with
      | zero => simp
      | succ i earlier =>
        intro hi
        have off : t.pp (n*h+i) 3 = 0 := by
          rw [M.layout.smlast, if_neg]; intro both
          rw [modRow i (by omega)] at both
          omega
        simpa [← Nat.add_assoc, priorFees, off] using earlier (by omega)
    have room := Nat.mul_le_mul_right h hn
    rw [Nat.succ_mul] at room
    have on : t.pp (n*h+(h-1)) 3 = 1 := by
      rw [M.layout.smlast, if_pos ⟨by omega, modRow _ (by omega)⟩]
    rw [show (n+1)*h = (n*h+(h-1))+1 by rw [Nat.succ_mul]; omega,
        priorFees, on, one_mul, unchanged _ (by omega), ih (by omega), segmentSum]

/-- At the final row, both running sums plus the last fee equal the fee on the wire releases. -/
theorem fee_total_of_body (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b)
    (hncl : ¬ ExecLink.LeafCollision t P H b) (charge : Nat → Int)
    (localFee : ∀ j, (j+1)*h ≤ segs*h →
      fee t (j*h+(h-1)) = if t.main (j*h+1) 4375 = 1 then charge (gross t (j*h+1)).toNat else 0) :
    let r := segs*h-1
    (t.main r 6060 + t.main r 6058) + 65536 * (t.main r 6061 + t.main r 6059) =
      (b.releases.map (fun rel => charge rel.gross.toNat)).sum := by
  dsimp only
  have pos := M.hpos
  have pad := M.hpad
  have exactG := ReleaseFeeRanges.accumulator_exact (canon M) (bools M) M.layout
    M.release_fee_range_gates (segs_le_class M)
  rw [total_at_segment_end t exactG _ (by omega) (M.layout.smlast_last_real pos),
    show segs*h-1+1 = segs*h by omega, priorFees_segments M segs le_rfl]
  exact sum_of_body M H hP b hlink hncl charge _ localFee

end Specie.Machines.ReleaseFeeBody
