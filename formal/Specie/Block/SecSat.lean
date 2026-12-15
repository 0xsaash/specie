import Specie.Block.TxCountsRows
import Specie.Block.AmountSat
import Specie.Machines.GateLedger
import Specie.Block.CapSat
import Specie.Block.SecAlg
import Specie.Block.SecCols

/-!
Bounds on the security-fee division accumulators at the end of a transaction.
The accumulators c538 and c539 sum the low and high 16-bit limbs of a transaction's input amounts.
At a transaction's end window both sums are non-negative and at most 32 * 65535, because a
transaction has at most 32 inputs and each limb is below 2^16. The division's remainder, carry
and limb bits are built from (c538, c539, era), so these bounds are all the division gates need;
the exact sums are not required. The final theorem shows the three division gates hold on the
constructed trace.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.SecSat

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Block.AmountSat Specie.Machines.DigestSpend

/-- A run accumulator adding at most 65535 per delete stays within 0 and 65535 times the delete count. -/
theorem acc_bound (d W : Nat → Int) (hd : ∀ q, d q = 0 ∨ d q = 1) (hW : ∀ q, 0 ≤ W q ∧ W q ≤ 65535 * d q) :
    ∀ q, 0 ≤ accSeq d W q ∧ accSeq d W q ≤ 65535 * accSeq d d q ∧ 0 ≤ accSeq d d q := by
  intro q
  induction q with
  | zero =>
    have h1 := hW 0
    rcases hd 0 with h | h <;> simp only [accSeq] <;> rw [h] at h1 ⊢ <;> omega
  | succ q ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have hw := hW (q + 1)
    simp only [accSeq]
    rcases hd (q + 1) with h1 | h1 <;> rcases hd q with h2 | h2 <;> rw [h1] at hw ⊢ <;> rw [h2] <;> omega

theorem dS_cases (ss : List OpSpec) (j : Nat) : dS ss j = 0 ∨ (dS ss j = 1 ∧ ∃ a, ss[j]? = some a ∧ a.op = 0) := by
  unfold dS
  cases ha : ss[j]? with
  | none => left; rfl
  | some a =>
    by_cases h0 : a.op = 0
    · right; exact ⟨by simp [h0], a, rfl, h0⟩
    · left; simp [h0]

theorem dS_01 (ss : List OpSpec) (j : Nat) : dS ss j = 0 ∨ dS ss j = 1 := by
  rcases dS_cases ss j with h | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- The input amount limbs at a delete segment's first row are below 2^16. -/
theorem del_limbs (F : RecFacts H b T segs h n s wired pub rest)
    (hR : List.Forall₂ AmtR (commitCoins H b) (segSpecsOf H b))
    (hmatR : ∀ (j : Nat) (a : OpSpec), (segSpecsOf H b)[j]? = some a → a.op = 2 →
      0 ≤ rest (j * h) 0 ∧ rest (j * h) 0 < 65536 ∧ 0 ≤ rest (j * h) 1 ∧ rest (j * h) 1 < 65536)
    (j : Nat) (a : OpSpec) (ha : (segSpecsOf H b)[j]? = some a) (h0 : a.op = 0) :
    (0 ≤ frOf (witOf s) wired (j * h) 0 ∧ frOf (witOf s) wired (j * h) 0 < 65536)
      ∧ (0 ≤ frOf (witOf s) wired (j * h) 1 ∧ frOf (witOf s) wired (j * h) 1 < 65536) := by
  have := ino_amount_lanes F hR hmatR j (fun a' ha' h5 => by rw [ha] at ha'; cases ha'; omega)
  rw [Specie.Machines.CommitAtWitness.frOf_ino _ _ _ 0 (by omega) (by omega), Specie.Machines.CommitAtWitness.frOf_ino _ _ _ 1 (by omega) (by omega)]
  exact this

theorem rec538 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.c538 fr pp pub (r + 1) = Specie.Machines.ColBuilder.c538 fr pp pub r + pp (r + 1) 0 * fr (r + 1) 2954 * fr (r + 1) 0
      - (pp (r + 1) 0 * Specie.Machines.ColBuilder.c2962 fr pp pub (r + 1)) * Specie.Machines.ColBuilder.c538 fr pp pub r := rfl

theorem rec539 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.c539 fr pp pub (r + 1) = Specie.Machines.ColBuilder.c539 fr pp pub r + pp (r + 1) 0 * fr (r + 1) 2954 * fr (r + 1) 1
      - (pp (r + 1) 0 * Specie.Machines.ColBuilder.c2962 fr pp pub (r + 1)) * Specie.Machines.ColBuilder.c539 fr pp pub r := rfl

/-- The limb sums at a transaction's end window lie within [0, 65535 * 32]. -/
theorem iamt_window (F : RecFacts H b T segs h n s wired pub rest)
    (hR : List.Forall₂ AmtR (commitCoins H b) (segSpecsOf H b))
    (hmatR : ∀ (j : Nat) (a : OpSpec), (segSpecsOf H b)[j]? = some a → a.op = 2 →
      0 ≤ rest (j * h) 0 ∧ rest (j * h) 0 < 65536 ∧ 0 ≤ rest (j * h) 1 ∧ rest (j * h) 1 < 65536)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hbound : ∀ tx ∈ b.txs, tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h) (r : Nat) (hr : frOf (witOf s) wired r 2963 = 1) :
    (0 ≤ Specie.Machines.ColBuilder.c538 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
      ∧ Specie.Machines.ColBuilder.c538 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≤ 65535 * 32)
    ∧ (0 ≤ Specie.Machines.ColBuilder.c539 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
      ∧ Specie.Machines.ColBuilder.c539 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≤ 65535 * 32) := by
  have hh := F.hh
  have h2 : 2 ≤ h := by omega
  have hdiv : ∀ j, j * h / h = j := fun j => Nat.mul_div_cancel j (by omega)
  obtain ⟨q, hqr, hqlen, hqs, hlnt⟩ := window_seg F hstx r hr
  obtain ⟨i, tx, htx, hst, -⟩ := lnt_state H b hsh q hlnt
  have hrun := accSeq_runL (segSpecsOf H b) q hqlen
  have hn32 := hbound tx (List.mem_of_getElem? htx)
  have hcnt : accSeq (dS (segSpecsOf H b)) (dS (segSpecsOf H b)) q ≤ 32 := by
    rw [hrun.1, hst]; simp only []; omega
  have hseq : ∀ rr, rr < segs * h → frOf (witOf s) wired rr 2954 = dS (segSpecsOf H b) (rr / h) := fun rr _ => d_row F rr
  have hW : ∀ l, (l = 0 ∨ l = 1) → ∀ j, 0 ≤ dS (segSpecsOf H b) j * frOf (witOf s) wired (j * h) l
      ∧ dS (segSpecsOf H b) j * frOf (witOf s) wired (j * h) l ≤ 65535 * dS (segSpecsOf H b) j := by
    intro l hl j
    rcases dS_cases (segSpecsOf H b) j with hz | ⟨h1, a, ha, h0⟩
    · rw [hz]; simp
    · have := del_limbs F hR hmatR j a ha h0
      rw [h1]
      rcases hl with rfl | rfl
      · omega
      · omega
  have key : ∀ (l : Nat) (hl : l = 0 ∨ l = 1) (C : Nat → Int)
      (hC0 : C 0 = frOf (witOf s) wired 0 2954 * frOf (witOf s) wired 0 l)
      (hC : ∀ rr, C (rr + 1) = C rr * (1 - Specie.Machines.LayoutJoint.ppAll segs h n (rr + 1) 0 * Specie.Machines.ColBuilder.c2962 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1))
        + Specie.Machines.LayoutJoint.ppAll segs h n (rr + 1) 0 * (frOf (witOf s) wired (rr + 1) 2954 * frOf (witOf s) wired (rr + 1) l)),
      0 ≤ C (q * h + (h - 1)) ∧ C (q * h + (h - 1)) ≤ 65535 * 32 := by
    intro l hl C hC0 hC
    have hacc := acc_seg (frOf (witOf s) wired) pub segs h n h2 C (fun rr => frOf (witOf s) wired rr 2954 * frOf (witOf s) wired rr l) (dS (segSpecsOf H b)) hC0 hC hseq q hqs
    have e1 : accSeq (dS (segSpecsOf H b)) (fun j => frOf (witOf s) wired (j * h) 2954 * frOf (witOf s) wired (j * h) l) q
        = accSeq (dS (segSpecsOf H b)) (fun j => dS (segSpecsOf H b) j * frOf (witOf s) wired (j * h) l) q :=
      accSeq_congr _ _ _ q (fun j _ => by rw [d_row F, hdiv])
    have hb := acc_bound (dS (segSpecsOf H b)) (fun j => dS (segSpecsOf H b) j * frOf (witOf s) wired (j * h) l) (dS_01 _) (hW l hl) q
    rw [hacc.1, e1]
    obtain ⟨b1, b2, b3⟩ := hb
    constructor
    · exact b1
    · omega
  subst hqr
  constructor
  · exact key 0 (Or.inl rfl) _ rfl (fun rr => by rw [rec538]; ring)
  · exact key 1 (Or.inr rfl) _ rfl (fun rr => by rw [rec539]; ring)

open Specie.Machines.ColBuilder (col)

export Specie.Block.SecCols (col538 col539 col5864 col5865 bits14 bits15)

theorem at2963 (F : RecFacts H b T segs h n s wired pub rest) (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h) (r : Nat) :
    frOf (witOf s) wired r 2963 = 0 ∨ frOf (witOf s) wired r 2963 = 1 := by
  rw [at_2963]
  show s.dSTXEW r = 0 ∨ s.dSTXEW r = 1
  rw [hstx]; unfold stxewAt; split_ifs <;> simp

/-- The three security-fee division gates are satisfied on the constructed trace. -/
theorem sec_sat (F : RecFacts H b T segs h n s wired pub rest)
    (hR : List.Forall₂ AmtR (commitCoins H b) (segSpecsOf H b))
    (hmatR : ∀ (j : Nat) (a : OpSpec), (segSpecsOf H b)[j]? = some a → a.op = 2 →
      0 ≤ rest (j * h) 0 ∧ rest (j * h) 0 < 65536 ∧ 0 ≤ rest (j * h) 1 ∧ rest (j * h) 1 < 65536)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hbound : ∀ tx ∈ b.txs, tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h)
    (ht : Int) (hht : 0 ≤ ht) (hpub : pub 118 = ht % 65536 ∧ pub 119 = ht / 65536) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      [Specie.Extracted.Emission.ogc3, Specie.Extracted.Emission.ogc4, Specie.Extracted.SecDiv.ogc2] :=
  Specie.Block.SecAlg.sec_gates_sat _ _ _ ht hht (by omega) (at2963 F hstx) (fun r hr => iamt_window F hR hmatR hsh hbound hstx r hr)

end Specie.Block.SecSat
