import Specie.Block.AcbRows1
import Specie.Machines.ReleaseAmountsAtBlock
import Specie.Machines.AccumulatorRanges

namespace Specie.Block.ReleaseFeeTotals

open Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf
open Specie.Protocol Specie.Machines Specie.Machines.ColBuilder Specie.Machines.ReleaseAmountsAtBlock
open Specie.Block.TxExact Specie.Block.AcbRows1

private theorem fee_sum {Sig : Type} (b : Body Sig) (ss : List ExecLink.OpSpec) (segs : Nat)
    (len : b.releases.length ≤ ss.length) (fit : ss.length ≤ segs) (f : Nat → Int) (zero : f 0 = 0) :
    runSum (fun j => f (feeNat b ss j)) 0 segs =
      (b.releases.map (fun a => f (a.gross-a.net).toNat)).sum := by
  let pre := ss.length - b.releases.length
  let W := fun j => f (feeNat b ss j)
  have size : pre + b.releases.length = ss.length := by dsimp [pre]; omega
  have before : runSum W 0 pre = 0 := by
    apply runSum_all_zero
    intro i hi
    change f (if pre ≤ 0+i ∧ 0+i < ss.length then _ else 0) = 0
    rw [if_neg (by omega),zero]
  have after : runSum W ss.length (segs-ss.length) = 0 := by
    apply runSum_all_zero
    intro i _
    simp [W,feeNat,zero]
  have middle := runSum_list (fun a : Release => f (a.gross-a.net).toNat) W b.releases pre (by
    intro j hj
    have e : b.releases[j]? = some b.releases[j] := List.getElem?_eq_getElem hj
    refine ⟨_,e,?_⟩
    have within : pre+j < ss.length := by omega
    change f (if pre ≤ pre+j ∧ pre+j < ss.length then _ else _) = _
    simp [within,pre,e,W])
  change runSum W 0 segs = _
  calc
    _ = runSum W 0 ss.length + runSum W ss.length (segs-ss.length) := by
      simpa only [Nat.zero_add,Nat.add_sub_cancel' fit] using runSum_add W 0 ss.length (segs-ss.length)
    _ = runSum W 0 pre + runSum W pre b.releases.length := by
      rw [after,add_zero,← size,runSum_add,Nat.zero_add]
    _ = _ := by rw [before,zero_add,middle]

theorem totals {Sig : Type} (H : Prim) (b : Body Sig) (segs h n : Nat)
    (s : SelData) (W : Nat → Nat → Specie.Poseidon2.St) (pub : Row) (hh : 2 ≤ h)
    (hs : 2 ≤ segs) (fit : (segSpecsOf H b).length ≤ segs)
    (gb : s.pRELG_BITS = releaseGrossBits (segSpecsOf H b) h)
    (fb : s.pRELFB = releaseFeeBits b (segSpecsOf H b) h)
    (feeBound : ∀ a ∈ b.releases, 0 ≤ a.gross-a.net ∧ a.gross-a.net < 4294967296) :
    let fr := frOf (witOf s) W
    let pp := LayoutJoint.ppAll segs h n
    let r := (segs-1)*h+(h-1)
    let low := c6060 fr pp pub r + c6058 fr pp pub r
    let high := c6061 fr pp pub r + c6059 fr pp pub r
    0 ≤ low ∧ low ≤ 65535*(b.releases.length : Int) ∧
      low + 65536*high = (b.releases.map (fun a => a.gross-a.net)).sum := by
  let ss := segSpecsOf H b
  let fr := frOf (witOf s) W
  let pp := LayoutJoint.ppAll segs h n
  let lo := fun v : Nat => ((v%65536 : Nat):Int)
  let hi := fun v : Nat => ((v/65536%65536 : Nat):Int)
  have positive : 0 < segs*h := Nat.mul_pos (by omega) (by omega)
  have cells := row_limbs b ss s W pp pub segs h (LayoutJoint.layout_ppAll segs h n hh) positive fit gb fb
  have len : b.releases.length ≤ ss.length := by
    simp [ss,segSpecsOf,ExecLink.opSpecs]; omega
  have low := acc_last segs h n hh (c6060 fr pp pub) (c6058 fr pp pub) (fun j => lo (feeNat b ss j))
    rfl (fun _ => rfl) (fun j _ => by
      have q := (cells (j*h+(h-1))).2.2.1
      rwa [SlotBits.seg_div h j (h-1) (by omega)] at q) (segs-1) (by omega)
  have high := acc_last segs h n hh (c6061 fr pp pub) (c6059 fr pp pub) (fun j => hi (feeNat b ss j))
    rfl (fun _ => rfl) (fun j _ => by
      have q := (cells (j*h+(h-1))).2.2.2
      rwa [SlotBits.seg_div h j (h-1) (by omega)] at q) (segs-1) (by omega)
  rw [show segs-1+1=segs by omega,fee_sum b ss segs len fit lo rfl] at low
  rw [show segs-1+1=segs by omega,fee_sum b ss segs len fit hi rfl] at high
  dsimp only
  rw [low,high]
  have sums (ls : List Release) (bounds : ∀ a ∈ ls, 0 ≤ a.gross-a.net ∧ a.gross-a.net < 4294967296) :
      0 ≤ (ls.map (fun a => lo (a.gross-a.net).toNat)).sum ∧
      (ls.map (fun a => lo (a.gross-a.net).toNat)).sum ≤ 65535*(ls.length : Int) ∧
      (ls.map (fun a => lo (a.gross-a.net).toNat)).sum + 65536*(ls.map (fun a => hi (a.gross-a.net).toNat)).sum =
        (ls.map (fun a => a.gross-a.net)).sum := by
    induction ls with
    | nil => simp
    | cons a xs ih =>
      have bound := bounds a (List.mem_cons_self ..)
      obtain ⟨z,l,e⟩ := ih (fun x mem => bounds x (List.mem_cons_of_mem _ mem))
      have join : lo (a.gross-a.net).toNat + 65536*hi (a.gross-a.net).toNat = a.gross-a.net := by
        dsimp [lo,hi]; omega
      have lb : 0 ≤ lo (a.gross-a.net).toNat ∧ lo (a.gross-a.net).toNat ≤ 65535 := by dsimp [lo]; omega
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
      exact ⟨by linarith,by linarith,by linarith⟩
  exact sums _ feeBound

end Specie.Block.ReleaseFeeTotals
