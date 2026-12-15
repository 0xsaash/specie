import Specie.Block.OwnWeld

/-!
The message-digest weld on the constructed trace.

The weld constrains, on the last row, the MSGD columns to equal the public message digest.
MSGD is built like OWD: on row 0 of every active delete (the same gate as the ownership weld)
it takes the message fold permutation's output P(MSGD, MSG) and holds its value otherwise.
So MSGD is the fold of the record's MSG lanes over the deletes' row 0, in segment order;
msgLeaves names that list. The main theorem is weld_msg.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.MsgWeld

open Specie.Machines.LockAuth Specie.Machines.BdWeld Specie.Block.OwnWeld Specie.Trace Specie.Machines.OpDigest Specie.Machines.ConstructProbe
open Specie.Machines.ColBuilder (col)

/-- The MSG words on the deletes' row 0, in segment order. -/
def msgLeaves (dm : Nat → Nat → Int) (ss : List Specie.Protocol.ExecLink.OpSpec) (h : Nat) : List Word :=
  (List.range ss.length).flatMap (fun j => if isDel ss[j]? = true then [fun k : Fin 12 => dm (j * h) k.val] else [])

theorem mw_rec (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12) :
    col (1532 + i) fr pp pub (r + 1) = owG fr pp r * fr r (1735 + i) + (1 - owG fr pp r) * col (1532 + i) fr pp pub r := by
  interval_cases i <;> simp [owG, Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c1532, Specie.Machines.ColBuilder.c1533, Specie.Machines.ColBuilder.c1534, Specie.Machines.ColBuilder.c1535, Specie.Machines.ColBuilder.c1536, Specie.Machines.ColBuilder.c1537, Specie.Machines.ColBuilder.c1538, Specie.Machines.ColBuilder.c1539, Specie.Machines.ColBuilder.c1540, Specie.Machines.ColBuilder.c1541, Specie.Machines.ColBuilder.c1542, Specie.Machines.ColBuilder.c1543, Specie.Machines.ColBuilder.c2956]

theorem mw_zero (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (i : Nat) (hi : i < 12) :
    col (1532 + i) fr pp pub 0 = 0 := by
  interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c1532, Specie.Machines.ColBuilder.c1533, Specie.Machines.ColBuilder.c1534, Specie.Machines.ColBuilder.c1535, Specie.Machines.ColBuilder.c1536, Specie.Machines.ColBuilder.c1537, Specie.Machines.ColBuilder.c1538, Specie.Machines.ColBuilder.c1539, Specie.Machines.ColBuilder.c1540, Specie.Machines.ColBuilder.c1541, Specie.Machines.ColBuilder.c1542, Specie.Machines.ColBuilder.c1543]

theorem col_unb_mw (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r c : Nat)
    (hc : (1735 ≤ c ∧ c < 1747) ∨ (1520 ≤ c ∧ c < 1532)) : col c fr pp pub r = fr r c := by
  refine Specie.Machines.HbOf.col_unbuilt fr pp pub r c (by omega) ?_
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (interval_cases c <;> decide +kernel)

/-- MSGD of the constructed trace is the fold of its gated message words. -/
theorem mw_foldl (T : Nat) (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (FM : ∀ r, r < T → word (traceOfFree T fr pp pub) r 1735
      = Specie.Poseidon2.PZ (word (traceOfFree T fr pp pub) r 1532) (word (traceOfFree T fr pp pub) r 1520))
    (hG : ∀ r, owG fr pp r = 0 ∨ owG fr pp r = 1) :
    ∀ r, r < T → word (traceOfFree T fr pp pub) r 1532
      = (gl (owG fr pp) (fun r => word (traceOfFree T fr pp pub) r 1520) r).foldl Specie.Poseidon2.PZ ZERO := by
  intro r
  induction r with
  | zero =>
    intro _
    funext i
    simp only [gl, List.foldl_nil, ZERO]
    show (traceOfFree T fr pp pub).main 0 (1532 + i.val) = 0
    rw [Specie.Machines.DigestSpend.main_col]; exact mw_zero fr pp pub i.val i.isLt
  | succ r ih =>
    intro hT
    have ihr := ih (by omega)
    have hrT : r < T := by omega
    have hstep : ∀ i : Fin 12, (traceOfFree T fr pp pub).main (r + 1) (1532 + i.val) =
        owG fr pp r * (traceOfFree T fr pp pub).main r (1735 + i.val)
          + (1 - owG fr pp r) * (traceOfFree T fr pp pub).main r (1532 + i.val) := by
      intro i
      rw [Specie.Machines.DigestSpend.main_col, Specie.Machines.DigestSpend.main_col, Specie.Machines.DigestSpend.main_col, mw_rec fr pp pub r i.val i.isLt,
        col_unb_mw fr pp pub r (1735 + i.val) (Or.inl ⟨by omega, by omega⟩)]
    simp only [gl]
    rcases hG r with h0 | h1
    · simp only [h0, if_true, List.append_nil]
      rw [← ihr]
      funext i
      show (traceOfFree T fr pp pub).main (r + 1) (1532 + i.val) = (traceOfFree T fr pp pub).main r (1532 + i.val)
      rw [hstep i, h0]; simp
    · have hne : owG fr pp r ≠ 0 := by rw [h1]; exact one_ne_zero
      simp only [hne, if_false, Specie.Machines.LockAuth.foldl_append_single]
      rw [← ihr, ← FM r hrT]
      funext i
      show (traceOfFree T fr pp pub).main (r + 1) (1532 + i.val) = (traceOfFree T fr pp pub).main r (1735 + i.val)
      rw [hstep i, h1]; simp

open Specie.Machines.DigestSpend Specie.Machines.WitnessInput Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Gen.PubOfBlock

section constructed

variable {Sig : Type} {H : Specie.Protocol.Prim} {b : Specie.Protocol.Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- The record's MSG lanes are what columns c1520..c1531 read. -/
theorem msg_cell (T segs h n : Nat) (s : SelData) (wired : Nat → Nat → Specie.Poseidon2.St) (pub : Specie.Machines.ColBuilder.Row)
    (r k : Nat) (hk : k < 12) :
    (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (1520 + k) = s.dMSG r k := by
  rw [Specie.Machines.DigestSpend.main_col, col_unb_mw _ _ _ _ _ (Or.inr ⟨by omega, by omega⟩),
    Specie.Machines.DigestRows.frOf_free _ _ _ _ (by unfold Specie.Machines.BitsAtWitness.permGuards; omega)]
  interval_cases k <;> rfl

/-- On the last row MSGD is the fold of the record's message words on the deletes' row 0. -/
theorem weld_msg (F : RecFacts H b T segs h n s wired pub rest) (hT : segs * h < T) (hL : (segSpecsOf H b).length ≤ segs)
    (FM : ∀ r, r < T → word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r 1735
      = Specie.Poseidon2.PZ (word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r 1532)
          (word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r 1520))
    (hpub : ∀ i : Fin 12, pub (78 + i.val) = lb ((msgLeaves s.dMSG (segSpecsOf H b) h).foldl Specie.Poseidon2.PZ ZERO) i.val)
    (i : Nat) (hi : i < 12) :
    Specie.Lift.SatModP (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      (fun l n lp np pub_ FIRST LAST TRANS => LAST * ((l (1532 + i)) - (pub_ (78 + i)))) := by
  intro r hr
  show (Specie.Trace.last T r * ((traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (1532 + i)
    - pub (78 + i))) % 2130706433 = 0
  by_cases hlast : r + 1 = T
  · have hh := F.hh
    have hrT : r < T := by omega
    have hG : ∀ r, owG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) r = 0 ∨
        owG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) r = 1 := by
      intro r; rw [owG_val F r]; split_ifs <;> simp
    have hD := mw_foldl T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub FM hG r hrT
    have hz : ∀ r', (¬ ∃ j, j < (segSpecsOf H b).length ∧ r' = j * h + 0) →
        owG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) r' = 0 := by
      intro r' hn
      rw [owG_val F r']
      have : ¬ (r' < segs * h ∧ r' % h = 0 ∧ isDel (segSpecsOf H b)[r' / h]? = true) := by
        rintro ⟨h1, h2, h3⟩
        apply hn
        cases hq : (segSpecsOf H b)[r' / h]? with
        | none => rw [hq] at h3; simp [isDel] at h3
        | some a =>
          refine ⟨r' / h, (List.getElem?_eq_some_iff.1 hq).1, ?_⟩
          have := Nat.div_add_mod r' h
          rw [h2] at this; rw [Nat.mul_comm]; omega
      simp [this]
    have hgl := gl_segments_o (owG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n))
      (fun r => word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r 1520) h
      (segSpecsOf H b).length r 0 (by omega) (by have := Nat.mul_le_mul_right h hL; omega) hz
    have hfm : (List.range (segSpecsOf H b).length).flatMap
        (fun j => if owG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (j * h + 0) = 0 then []
          else [word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (j * h + 0) 1520])
        = msgLeaves s.dMSG (segSpecsOf H b) h := by
      unfold msgLeaves
      apply List.flatMap_congr
      intro j hjm
      have hj := List.mem_range.1 hjm
      have hjs : j < segs := by omega
      have ha : (segSpecsOf H b)[j]? = some (segSpecsOf H b)[j] := List.getElem?_eq_getElem hj
      have hv := owG_val F (j * h + 0)
      have hlt : j * h + 0 < segs * h := by
        have : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hjs
        rw [Nat.add_mul] at this; omega
      have hd : (j * h + 0) / h = j := Specie.Machines.SlotBits.seg_div h j 0 (by omega)
      have hm : (j * h + 0) % h = 0 := by rw [Nat.mul_comm, Nat.add_zero]; exact Nat.mul_mod_right h j
      rw [hd] at hv
      by_cases hop : isDel (segSpecsOf H b)[j]? = true
      · have hb1 : owG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (j * h + 0) = 1 := by
          rw [hv, if_pos ⟨hlt, hm, hop⟩]
        simp only [hb1, hop, one_ne_zero, if_false, if_true]
        congr 1
        funext k
        rcases k with ⟨k, hk⟩
        show (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main (j * h + 0) (1520 + k) = s.dMSG (j * h) k
        rw [msg_cell T segs h n s wired pub _ k hk]; rfl
      · have hb0 : owG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (j * h + 0) = 0 := by
          rw [hv, if_neg (fun hh' => hop hh'.2.2)]
        simp only [hb0, hop, if_true, if_false]; simp
    rw [hfm] at hgl
    have hv : (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (1532 + i) = pub (78 + i) := by
      show word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r 1532 ⟨i, hi⟩ = _
      rw [hD, hgl, hpub ⟨i, hi⟩]
      simp [lb, hi]
    have hl : Specie.Trace.last T r = 1 := by simp [Specie.Trace.last, hlast]
    rw [hv, hl]; simp
  · have hl : Specie.Trace.last T r = 0 := by simp [Specie.Trace.last, hlast]
    rw [hl]; simp

end constructed

end Specie.Block.MsgWeld
