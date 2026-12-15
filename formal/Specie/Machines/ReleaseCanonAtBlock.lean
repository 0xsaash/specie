import Specie.Machines.ReleaseAmountsAtBlock
import Specie.Machines.AccumulatorRanges

namespace Specie.Machines.ReleaseCanonAtBlock

open Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf
open Specie.Protocol Specie.Machines.ColBuilder Specie.Machines.ReleaseAmountsAtBlock

private theorem acc_range (segs h n r : Nat) (hh : 2 ≤ h) (bound : segs ≤ 8191)
    (a x : Nat → Int) (zero : a 0 = 0)
    (step : ∀ i, a (i+1) = LayoutJoint.ppAll segs h n i 3 * (a i + x i) +
      (1-LayoutJoint.ppAll segs h n i 3)*a i)
    (limb : ∀ i, 0 ≤ x i ∧ x i < 65536) : 0 ≤ a r ∧ a r < 2130706433 := by
  let t := ConstructProbe.traceOfFree (r+1) (fun _ _ => 0) (LayoutJoint.ppAll segs h n) (fun _ => 0)
  have L := LayoutJoint.layout_ppAll segs h n hh
  have K := AccumulatorRanges.acc_core (t := t) L 65535 (by decide) a x
    (fun i _ => ⟨(limb i).1,by have := (limb i).2; omega⟩) (fun _ => zero)
    (fun i _ one _ _ => by change LayoutJoint.ppAll segs h n i 3 = 1 at one; simp [step i,one])
    (fun i _ off _ _ => by
      change LayoutJoint.ppAll segs h n i 3 ≠ 1 at off
      rw [L.smlast] at off
      have z : LayoutJoint.ppAll segs h n i 3 = 0 := by rw [L.smlast]; split_ifs at * <;> simp_all
      simp [step i,z]) r (by change r < r+1; omega)
  exact ⟨K.1,by omega⟩

theorem range {Sig : Type} (H : Prim) (b : Body Sig) (segs h n : Nat)
    (s : SelData) (W : Nat → Nat → Specie.Poseidon2.St) (pub : Row)
    (hh : 2 ≤ h) (positive : 0 < segs*h) (bound : segs ≤ 8191)
    (fit : (segSpecsOf H b).length ≤ segs)
    (gb : s.pRELG_BITS = releaseGrossBits (segSpecsOf H b) h)
    (fb : s.pRELFB = releaseFeeBits b (segSpecsOf H b) h) :
    ∀ c ∈ [6056,6057,6058,6059,6060,6061], ∀ r,
      let val := col c (frOf (witOf s) W) (LayoutJoint.ppAll segs h n) pub r
      0 ≤ val ∧ val < 2130706433 := by
  let fr := frOf (witOf s) W
  let pp := LayoutJoint.ppAll segs h n
  have cells := row_limbs b (segSpecsOf H b) s W pp pub segs h (LayoutJoint.layout_ppAll segs h n hh) positive fit gb fb
  have limb (x : Nat) : 0 ≤ ((x%65536 : Nat):Int) ∧ ((x%65536 : Nat):Int) < 65536 := by omega
  have low (i : Nat) : 0 ≤ c6058 fr pp pub i ∧ c6058 fr pp pub i < 65536 := by rw [(cells i).2.2.1]; exact limb _
  have high (i : Nat) : 0 ≤ c6059 fr pp pub i ∧ c6059 fr pp pub i < 65536 := by rw [(cells i).2.2.2]; exact limb _
  intro c mem r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · change 0 ≤ c6056 fr pp pub r ∧ c6056 fr pp pub r < _
    rw [(cells r).1] <;> omega
  · change 0 ≤ c6057 fr pp pub r ∧ c6057 fr pp pub r < _
    rw [(cells r).2.1] <;> omega
  · change 0 ≤ c6058 fr pp pub r ∧ c6058 fr pp pub r < _
    have := low r; omega
  · change 0 ≤ c6059 fr pp pub r ∧ c6059 fr pp pub r < _
    have := high r; omega
  · exact acc_range segs h n r hh bound (c6060 fr pp pub) (c6058 fr pp pub) rfl (fun _=>rfl) low
  · exact acc_range segs h n r hh bound (c6061 fr pp pub) (c6059 fr pp pub) rfl (fun _=>rfl) high

end Specie.Machines.ReleaseCanonAtBlock
