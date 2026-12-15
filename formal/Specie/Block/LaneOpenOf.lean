import Specie.Block.LaneAssemble
import Specie.Gen.MsgLaneNO
import Specie.Machines.ExpandLiftRaw
import Specie.Machines.CanonicalLayout
import Specie.Machines.LaneSat
import Specie.Machines.LayoutJoint
import Specie.Machines.HbOf

/-!
Derives the 12 open lane gates (LaneOpen) from a weld equality.
The weld says MACC = TXMSG at every LCMP row of a lane segment. It follows from the fold-step
lemmas over the lane gates without the open ones, plus the digest-fidelity statement
TXMSG(s+18) = tx_message(DIGACC(s+2)). The open gates are never assumed.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.LaneOpenOf

open Specie.Trace Specie.Machines.LockAuth Specie.Extracted.MsgLane Specie.Machines.MsgLane

/-- A weld gate SLO*LCMP*(a-b) holds when the columns agree on every LCMP row of a lane segment. -/
theorem weld_gate (t : Trace) (a b : Nat) (g : Gate)
    (hg : ∀ l n lp np pub F L Tr, g l n lp np pub F L Tr = ((l 3458) * (lp 35)) * ((l a) - (l b)))
    (hS : ∀ r, r < t.T → t.main r 3458 = 0 ∨ t.main r 3458 = 1) (hP : ∀ r, r < t.T → t.pp r 35 = 0 ∨ t.pp r 35 = 1)
    (hw : ∀ r, r < t.T → t.main r 3458 = 1 → t.pp r 35 = 1 → t.main r a = t.main r b) : SatMod t g := by
  intro r hr
  rw [hg]
  rcases hS r hr with h0 | h1
  · rw [h0]; simp
  · rcases hP r hr with p0 | p1
    · rw [p0]; simp
    · rw [h1, p1, hw r hr h1 p1]; simp

theorem laneOpen_of_weld (t : Trace)
    (hS : ∀ r, r < t.T → t.main r 3458 = 0 ∨ t.main r 3458 = 1) (hP : ∀ r, r < t.T → t.pp r 35 = 0 ∨ t.pp r 35 = 1)
    (hw : ∀ r, r < t.T → t.main r 3458 = 1 → t.pp r 35 = 1 → word t r 3721 = word t r 3948) :
    Specie.Block.LaneAssemble.LaneOpen t := by
  have key : ∀ i : Nat, i < 12 → ∀ r, r < t.T → t.main r 3458 = 1 → t.pp r 35 = 1 → t.main r (3721 + i) = t.main r (3948 + i) := by
    intro i hi r hr h1 p1
    have := congrFun (hw r hr h1 p1) ⟨i, hi⟩
    simpa [word] using this
  refine ⟨?_⟩
  intro g hg
  simp only [Specie.Block.LaneAssemble.openProdDiff, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact weld_gate t 3721 3948 _ (fun _ _ _ _ _ _ _ _ => rfl) hS hP (key 0 (by norm_num))
  · exact weld_gate t 3722 3949 _ (fun _ _ _ _ _ _ _ _ => rfl) hS hP (key 1 (by norm_num))
  · exact weld_gate t 3723 3950 _ (fun _ _ _ _ _ _ _ _ => rfl) hS hP (key 2 (by norm_num))
  · exact weld_gate t 3724 3951 _ (fun _ _ _ _ _ _ _ _ => rfl) hS hP (key 3 (by norm_num))
  · exact weld_gate t 3725 3952 _ (fun _ _ _ _ _ _ _ _ => rfl) hS hP (key 4 (by norm_num))
  · exact weld_gate t 3726 3953 _ (fun _ _ _ _ _ _ _ _ => rfl) hS hP (key 5 (by norm_num))
  · exact weld_gate t 3727 3954 _ (fun _ _ _ _ _ _ _ _ => rfl) hS hP (key 6 (by norm_num))
  · exact weld_gate t 3728 3955 _ (fun _ _ _ _ _ _ _ _ => rfl) hS hP (key 7 (by norm_num))
  · exact weld_gate t 3729 3956 _ (fun _ _ _ _ _ _ _ _ => rfl) hS hP (key 8 (by norm_num))
  · exact weld_gate t 3730 3957 _ (fun _ _ _ _ _ _ _ _ => rfl) hS hP (key 9 (by norm_num))
  · exact weld_gate t 3731 3958 _ (fun _ _ _ _ _ _ _ _ => rfl) hS hP (key 10 (by norm_num))
  · exact weld_gate t 3732 3959 _ (fun _ _ _ _ _ _ _ _ => rfl) hS hP (key 11 (by norm_num))

variable {t : Trace} {segs h : Nat} {E : Word → Lanes} {P : Word → Word → Word}

/-- At an LCMP row of a lane segment the register and TXMSG are both tx_message(DIGACC). -/
theorem weld_row (L : Specie.Layout.Layout segs h t.pp) (Ex : ExpandFaithful t E) (Mf : MFoldFaithful t P)
    (hs : SatAll t Specie.Gen.MsgLaneNO.laneGatesNO) (h19 : 19 ≤ h) (hT : segs * h ≤ t.T) (hpad : segs * h < t.T)
    (hconst : ∀ r, (r + 1) % h ≠ 0 → t.main (r + 1) 3458 = t.main r 3458)
    (hmsg : ∀ s, s % h = 0 → s + h ≤ segs * h → t.main (s + 2) 3458 = 1 →
      word t (s + 18) 3948 = txMessage E P (word t (s + 2) 2989))
    (r : Nat) (hr : r < t.T) (hslo : t.main r 3458 = 1) (hl : t.pp r 35 = 1) :
    word t r 3721 = word t r 3948 := by
  rw [L.lcmp] at hl
  have hc : r < segs * h ∧ r % h = 18 := by
    by_contra hc; simp [hc] at hl
  obtain ⟨hlt, hm⟩ := hc
  have hdm := Nat.div_add_mod r h
  have hq : r / h < segs := (Nat.div_lt_iff_lt_mul (by omega)).2 hlt
  have hsr : r = h * (r / h) + 18 := by omega
  have hsh : (h * (r / h)) % h = 0 := Nat.mul_mod_right h _
  have hreal : h * (r / h) + h ≤ segs * h := by
    have := Nat.mul_le_mul_left h (show r / h + 1 ≤ segs from hq)
    rw [Nat.mul_succ] at this
    rw [Nat.mul_comm segs h]; exact this
  generalize h * (r / h) = s at hsr hsh hreal
  have hmod : ∀ j, j < h → (s + j) % h = j := by
    intro j hj; rw [Nat.add_mod, hsh, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
  have hslo' : ∀ j, j ≤ 16 → t.main (s + 2 + j) 3458 = 1 := by
    have back : ∀ k, k ≤ 16 → t.main (s + 18 - k) 3458 = 1 := by
      intro k
      induction k with
      | zero => intro _; rw [← hsr]; exact hslo
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have hne : (s + 18 - (k + 1) + 1) % h ≠ 0 := by
          rw [show s + 18 - (k + 1) + 1 = s + (18 - k) by omega, hmod (18 - k) (by omega)]; omega
        rw [← hconst _ hne, show s + 18 - (k + 1) + 1 = s + 18 - k by omega]; exact h1
    intro j hj
    have := back (16 - j) (by omega)
    rwa [show s + 18 - (16 - j) = s + 2 + j by omega] at this
  have hlexp : t.pp (s + 2) 33 = 1 := by rw [L.lexp]; simp [hmod 2 (by omega)]; omega
  have hlfold : ∀ j, j < 16 → t.pp (s + 2 + j) 34 = 1 := by
    intro j hj; rw [L.lfold]; rw [show s + 2 + j = s + (2 + j) by omega]; simp [hmod (2 + j) (by omega)]; omega
  obtain ⟨hm16, _⟩ := Specie.Gen.MsgLaneNO.lane_steps Ex Mf hs (s + 2) (by omega) hslo' hlexp hlfold 16 le_rfl
  rw [hsr, show s + 18 = s + 2 + 16 by omega, hm16, ← show s + 2 + 16 = s + 18 by omega, hmsg s hsh hreal (hslo' 0 (by omega))]
  rfl

open Specie.Machines.ConstructProbe in
/-- LaneOpen holds for the constructed trace, given the digest-fidelity statement. -/
theorem laneOpen_construct (T h segs n : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hS : ∀ r, fr r 3458 = 0 ∨ fr r 3458 = 1) (hD : ∀ r, fr r 2954 = 0 ∨ fr r 2954 = 1)
    (X : Specie.Machines.LaneSat.LaneX (Specie.Machines.LayoutJoint.ppAll segs h n))
    (RD : Specie.Block.LaneTxmsg.TxRunData h segs fr (Specie.Machines.LayoutJoint.ppAll segs h n))
    (hR : ∀ r j, j < 16 → Specie.Block.LaneRange.B (fr r (3650 + j)))
    (hinv : ∀ r, fr r 5421 = Specie.Machines.LaneInv.mwinvOf (Specie.Machines.LaneInv.Sbits fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r))
    (hh : 20 ≤ h) (hconst : ∀ r, (r + 1) % h ≠ 0 → fr (r + 1) 3458 = fr r 3458) (hlive : ∀ r, fr r 3458 = 1 → r < segs * h)
    (hpad : segs * h < T)
    (hcanon : ∀ r c, 0 ≤ (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c ∧ (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c < 2130706433)
    (Ex : ExpandFaithful (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Machines.ExpandLiftRaw.EZ)
    (Mf : MFoldFaithful (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Poseidon2.PZ)
    (hmsg : ∀ s, s % h = 0 → s + h ≤ segs * h → fr (s + 2) 3458 = 1 →
      word (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (s + 18) 3948
        = txMessage Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ (word (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (s + 2) 2989)) :
    Specie.Block.LaneAssemble.LaneOpen (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub) := by
  set t := traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub with ht
  have m3458 : ∀ r, t.main r 3458 = fr r 3458 := fun r =>
    Specie.Machines.HbOf.col_unbuilt fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r 3458 (by omega) (by decide +kernel)
  have L := Specie.Machines.LayoutJoint.layout_ppAll segs h n (by omega)
  have MNO := Specie.Block.LaneAssemble.laneModNO_of T h segs fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub hS hD X RD hR hinv n rfl hh hconst hlive
  have LC : Specie.Machines.MsgLaneLift.LaneCanon t :=
    ⟨hcanon, fun r c hc => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · exact X.b0 r
        · exact X.b33 r
        · exact X.b34 r
        · show Specie.Machines.LayoutJoint.ppAll segs h n r 35 = 0 ∨ Specie.Machines.LayoutJoint.ppAll segs h n r 35 = 1
          rw [L.lcmp]; split_ifs <;> simp,
      fun r _ => by
        show Specie.Machines.ColBuilder.col 2962 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ _ = 1
        exact Specie.Machines.LaneSat.c2962_01 fr _ pub hD X.b3 r,
      fun r _ => X.b0 r⟩
  have hs := (Specie.Machines.MsgLaneLift.lane_liftNO Specie.Machines.MsgLane.koala_prime LC MNO).1
  refine laneOpen_of_weld t (fun r _ => by rw [m3458]; exact hS r) (fun r _ => ?_) (fun r hr h1 p1 => ?_)
  · show Specie.Machines.LayoutJoint.ppAll segs h n r 35 = 0 ∨ Specie.Machines.LayoutJoint.ppAll segs h n r 35 = 1
    rw [L.lcmp]; split_ifs <;> simp
  · exact weld_row L Ex Mf hs (by omega) (le_of_lt hpad) hpad (fun r hr => by rw [m3458, m3458]; exact hconst r hr)
      (fun s hs hr h1 => hmsg s hs hr (by rwa [m3458] at h1)) r hr h1 p1

end Specie.Block.LaneOpenOf
