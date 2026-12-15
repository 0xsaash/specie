import Specie.Machines.ReleaseLimbWitness
import Specie.Machines.ReleaseGrossWitness
import Specie.Machines.SecFee
import Specie.Machines.ReleaseBody

/-!
Connects the release amounts the block witness loads to the placed bridge releases. At every
segment index, padding included, the loaded gross and fee are both zero or both come from the
same placed release (fee = gross - net). Every active row then reads the four 16-bit limbs of its
segment's amounts, and all four are zero in the padded suffix.
-/

namespace Specie.Machines.ReleaseAmountsAtBlock

open Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf
open Specie.Machines.ColBuilder Specie.Protocol Specie.Protocol.ExecLink

variable {Sig : Type}

private def wireSpec (H : Prim) (b : Body Sig) (r : Release) : OpSpec :=
  ⟨4,b.txs.length,r.slot,H.P (commit H (releaseCoin H r)) r.nf,commit H (releaseCoin H r),r.gross.toNat⟩

private def beforeReleases (H : Prim) (b : Body Sig) := segSpecsOf H { b with releases := [] }

private theorem shape (H : Prim) (b : Body Sig) :
    segSpecsOf H b = beforeReleases H b ++ b.releases.map (wireSpec H b) := by
  simp [beforeReleases, segSpecsOf, opSpecs, wireSpec, List.append_assoc]

private theorem prefix_off (H : Prim) (b : Body Sig) (a : OpSpec) (mem : a ∈ beforeReleases H b) : a.op ≠ 4 := by
  change a ∈ _ ++ _ at mem
  rcases List.mem_append.mp mem with left | right
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp left
    exact (by decide : (1:Nat) ≠ 4)
  · exact ReleaseBody.opSpecs_op_ne_four H { b with releases := [] } rfl _ right

/-- The gross amount of segment `j` if it is a release (op 4), otherwise zero. -/
def grossNat (ss : List OpSpec) (j : Nat) := match ss[j]? with
  | some a => if a.op = 4 then a.gross else 0
  | none => 0

/-- The release fee (gross - net) of segment `j` if it lies in the release suffix, otherwise zero. -/
def feeNat (b : Body Sig) (ss : List OpSpec) (j : Nat) :=
  if ss.length-b.releases.length ≤ j ∧ j < ss.length then
    ((b.releases[j-(ss.length-b.releases.length)]?).map (fun r => (r.gross-r.net).toNat)).getD 0
  else 0

/-- At every segment index the loaded gross and fee are both zero or from the same placed release. -/
theorem amounts (H : Prim) (b : Body Sig) (j : Nat) :
    let ss := segSpecsOf H b
    (ss[j]?.map (·.op) ≠ some 4 ∧ grossNat ss j = 0 ∧ feeNat b ss j = 0) ∨
    (∃ r ∈ b.releases, ss[j]?.map (·.op) = some 4 ∧
      grossNat ss j = r.gross.toNat ∧ feeNat b ss j = (r.gross-r.net).toNat) := by
  dsimp only
  rw [shape]
  let pre := beforeReleases H b
  change _ ∨ ∃ r ∈ b.releases, _ ∧ _ ∧ _
  by_cases earlier : j < pre.length
  · let a := pre[j]
    have h : (beforeReleases H b ++ b.releases.map (wireSpec H b))[j]? = some a := by
      rw [List.getElem?_append_left earlier]; exact List.getElem?_eq_getElem earlier
    have off := prefix_off H b a (List.getElem_mem earlier)
    left
    simp [grossNat, feeNat, h, off, List.length_append, pre] at earlier ⊢
    omega
  · have h := List.getElem?_append_right (l₁ := pre) (l₂ := b.releases.map (wireSpec H b)) (Nat.le_of_not_gt earlier)
    dsimp only [pre] at h earlier
    rw [List.getElem?_map] at h
    cases hr : b.releases[j-(beforeReleases H b).length]? with
    | none =>
      left
      have outside := List.getElem?_eq_none_iff.mp hr
      simp [grossNat, feeNat, h, hr, List.length_append]
    | some r =>
      right
      obtain ⟨inRange, entry⟩ := List.getElem?_eq_some_iff.mp hr
      refine ⟨r, List.mem_of_getElem? hr, ?_⟩
      simp [grossNat, feeNat, h, hr, entry, wireSpec, List.length_append, show (beforeReleases H b).length ≤ j by omega,
        show j < (beforeReleases H b).length+b.releases.length by omega]

private theorem grossBits_start (ss : List OpSpec) (h j k : Nat) (hh : 0 < h) :
    releaseGrossBits ss h (j*h) k = (grossNat ss j).testBit k := by
  unfold releaseGrossBits grossNat
  simp only [Nat.mul_mod_left, if_true, Nat.mul_div_left j hh]
  cases loc : ss[j]? with
  | none => simp
  | some a => by_cases op : a.op = 4 <;> simp [op]

private theorem feeBits_start (b : Body Sig) (ss : List OpSpec) (h j k : Nat) (hh : 0 < h) :
    releaseFeeBits b ss h (j*h) k = (feeNat b ss j).testBit k := by
  unfold releaseFeeBits feeNat
  simp only [Nat.mul_mod_left, Nat.mul_div_left j hh, true_and]
  split_ifs
  · cases b.releases[j-(ss.length-b.releases.length)]? <;> simp
  · simp

private theorem read_limb (fr : Nat → Row) (r base v off : Nat)
    (bound : off+16 ≤ 32)
    (bits : ∀ i, i < 32 → fr r (base+i) = if v.testBit i then 1 else 0) :
    ReleaseLimbWitness.read16 fr r (base+off) = (((v/2^off)%65536 : Nat):Int) := by
  rw [← ReleaseLimbWitness.window]
  apply ReleaseHintArithmetic.digits_congr
  intro i hi; rw [Nat.add_assoc]; exact bits _ (by omega)

/-- Start-row loading is the same for all four 16-bit limbs. -/
theorem load (b : Body Sig) (ss : List OpSpec) (s : SelData) (W : Nat → Nat → Specie.Poseidon2.St)
    (pp : Nat → Row) (pub : Row) (h j : Nat) (hh : 0 < h) (on : pp (j*h) 0 = 1)
    (gprof : s.pRELG_BITS = releaseGrossBits ss h) (fprof : s.pRELFB = releaseFeeBits b ss h) :
    let fr := frOf (witOf s) W
    let g := grossNat ss j
    let f := feeNat b ss j
    c6056 fr pp pub (j*h) = ((g%65536 : Nat):Int) ∧ c6057 fr pp pub (j*h) = ((g/65536%65536 : Nat):Int) ∧
    c6058 fr pp pub (j*h) = ((f%65536 : Nat):Int) ∧ c6059 fr pp pub (j*h) = ((f/65536%65536 : Nat):Int) := by
  let fr := frOf (witOf s) W
  have gb (i : Nat) (hi : i < 32) : fr (j*h) (6062+i) = if (grossNat ss j).testBit i then 1 else 0 := by
    rw [show fr (j*h) (6062+i) = _ from ReleaseLimbWitness.gross_bit s W _ i hi, gprof, grossBits_start _ _ _ _ hh]
  have fb (i : Nat) (hi : i < 32) : fr (j*h) (6127+i) = if (feeNat b ss j).testBit i then 1 else 0 := by
    rw [show fr (j*h) (6127+i) = _ from ReleaseLimbWitness.fee_bit s W _ i hi, fprof, feeBits_start _ _ _ _ _ hh]
  obtain ⟨gl,gh,fl,fh⟩ := ReleaseLimbWitness.load4 fr pp pub (j*h) on
  dsimp only
  refine ⟨gl.trans ?_, gh.trans ?_, fl.trans ?_, fh.trans ?_⟩
  · simpa using read_limb fr (j*h) 6062 (grossNat ss j) 0 (by decide) gb
  · exact read_limb fr (j*h) 6062 (grossNat ss j) 16 (by decide) gb
  · simpa using read_limb fr (j*h) 6127 (feeNat b ss j) 0 (by decide) fb
  · exact read_limb fr (j*h) 6127 (feeNat b ss j) 16 (by decide) fb

private theorem value_across (x : Nat → Int) (val : Nat → Int) (segs h : Nat) (pp : Nat → Row)
    (L : Specie.Layout.Layout segs h pp) (positive : 0 < segs*h)
    (load : ∀ j, j < segs → pp (j*h) 0 = 1 → x (j*h) = val j)
    (clear : ∀ r, pp r 3 = 1 → pp (r+1) 0 = 0 → x (r+1) = 0)
    (hold : ∀ r, pp (r+1) 0 = 0 → pp r 3 = 0 → x (r+1) = x r)
    (empty : ∀ j, segs ≤ j → val j = 0) (r : Nat) : x r = val (r/h) := by
  have hh := L.two_le
  by_cases inside : r < segs*h
  · have jlt : r/h < segs := (Nat.div_lt_iff_lt_mul (by omega)).2 inside
    have pos := Nat.mul_lt_mul_of_pos_right jlt (by omega : 0 < h)
    have start : pp (r/h*h) 0 = 1 := by rw [L.sc0, if_pos ⟨pos, by simp⟩]
    have eq := ReleaseGrossWitness.segment_eq (j := r/h) L hold (r%h) (Nat.mod_lt _ (by omega))
    rw [show r/h*h+r%h = r by simpa [Nat.mul_comm] using Nat.div_add_mod r h] at eq
    exact eq.trans (load _ jlt start)
  · rw [empty _ ((Nat.le_div_iff_mul_le (by omega)).2 (by omega))]
    exact ReleaseGrossWitness.padding_zero L positive clear hold r (by omega)

/-- Every active row reads its segment's four amount limbs; all are zero in the padded suffix. -/
theorem row_limbs (b : Body Sig) (ss : List OpSpec) (s : SelData) (W : Nat → Nat → Specie.Poseidon2.St)
    (pp : Nat → Row) (pub : Row) (segs h : Nat) (L : Specie.Layout.Layout segs h pp)
    (positive : 0 < segs*h) (fit : ss.length ≤ segs)
    (gprof : s.pRELG_BITS = releaseGrossBits ss h) (fprof : s.pRELFB = releaseFeeBits b ss h) (r : Nat) :
    let fr := frOf (witOf s) W
    let g := grossNat ss (r/h)
    let f := feeNat b ss (r/h)
    c6056 fr pp pub r = ((g%65536 : Nat):Int) ∧ c6057 fr pp pub r = ((g/65536%65536 : Nat):Int) ∧
    c6058 fr pp pub r = ((f%65536 : Nat):Int) ∧ c6059 fr pp pub r = ((f/65536%65536 : Nat):Int) := by
  let fr := frOf (witOf s) W
  have hh := L.two_le
  have ini := fun j (on : pp (j*h) 0 = 1) => load b ss s W pp pub h j (by omega) on gprof fprof
  have empty (j : Nat) (hj : segs ≤ j) : grossNat ss j = 0 ∧ feeNat b ss j = 0 := by
    have miss : ss[j]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    simp [grossNat, feeNat, miss, show ¬ j < ss.length by omega]
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · apply value_across (c6056 fr pp pub) (fun j => (((grossNat ss j)%65536 : Nat):Int)) segs h pp L positive
    · exact fun j _ on => (ini j on).1
    · exact clear_c6056 (free := fr) (pub := pub)
    · intro k nl ne; simp [c6056, nl, ne]
    · intro j hj; simp [(empty j hj).1]
  · apply value_across (c6057 fr pp pub) (fun j => (((grossNat ss j/65536)%65536 : Nat):Int)) segs h pp L positive
    · exact fun j _ on => (ini j on).2.1
    · exact clear_c6057 (free := fr) (pub := pub)
    · intro k nl ne; simp [c6057, nl, ne]
    · intro j hj; simp [(empty j hj).1]
  · apply value_across (c6058 fr pp pub) (fun j => (((feeNat b ss j)%65536 : Nat):Int)) segs h pp L positive
    · exact fun j _ on => (ini j on).2.2.1
    · exact clear_c6058 (free := fr) (pub := pub)
    · intro k nl ne; simp [c6058, nl, ne]
    · intro j hj; simp [(empty j hj).2]
  · apply value_across (c6059 fr pp pub) (fun j => (((feeNat b ss j/65536)%65536 : Nat):Int)) segs h pp L positive
    · exact fun j _ on => (ini j on).2.2.2
    · exact clear_c6059 (free := fr) (pub := pub)
    · intro k nl ne; simp [c6059, nl, ne]
    · intro j hj; simp [(empty j hj).2]

end Specie.Machines.ReleaseAmountsAtBlock
