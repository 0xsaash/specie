import Specie.Block.TxLatch
import Specie.Machines.GateLedger

/-!
Expiry gates on the constructed block trace.

Shows that the three ExpiryFull gates (ogc4, ogc5, ogc6) hold on the constructed trace. They check
that at the start of a transaction its expiry is at least the block height, as a two-limb borrow
comparison with 16-bit range bits. The comparison witnesses are defined by the trace builder:
the borrows are c4156 and c4157, and the difference bits are c4124.. and c4140... The expiry limbs
are W0F[4..5] (w0fOf), and ValidTx.expiry gives height <= expiry, so the borrows vanish and the
bits reconstruct the limb differences.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.ExpirySat

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Block.TxLatch Specie.Machines.DigestSpend

theorem exp_lo_0 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4124 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2975 - pub 118 + 65536 * Specie.Machines.ColBuilder.c4156 fr pp pub r) / 1) % 2) := rfl

theorem exp_hi_0 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4140 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2976 - pub 119 - Specie.Machines.ColBuilder.c4156 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c4157 fr pp pub r) / 1) % 2) := rfl

theorem exp_lo_1 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4125 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2975 - pub 118 + 65536 * Specie.Machines.ColBuilder.c4156 fr pp pub r) / 2) % 2) := rfl

theorem exp_hi_1 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4141 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2976 - pub 119 - Specie.Machines.ColBuilder.c4156 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c4157 fr pp pub r) / 2) % 2) := rfl

theorem exp_lo_2 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4126 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2975 - pub 118 + 65536 * Specie.Machines.ColBuilder.c4156 fr pp pub r) / 4) % 2) := rfl

theorem exp_hi_2 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4142 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2976 - pub 119 - Specie.Machines.ColBuilder.c4156 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c4157 fr pp pub r) / 4) % 2) := rfl

theorem exp_lo_3 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4127 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2975 - pub 118 + 65536 * Specie.Machines.ColBuilder.c4156 fr pp pub r) / 8) % 2) := rfl

theorem exp_hi_3 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4143 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2976 - pub 119 - Specie.Machines.ColBuilder.c4156 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c4157 fr pp pub r) / 8) % 2) := rfl

theorem exp_lo_4 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4128 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2975 - pub 118 + 65536 * Specie.Machines.ColBuilder.c4156 fr pp pub r) / 16) % 2) := rfl

theorem exp_hi_4 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4144 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2976 - pub 119 - Specie.Machines.ColBuilder.c4156 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c4157 fr pp pub r) / 16) % 2) := rfl

theorem exp_lo_5 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4129 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2975 - pub 118 + 65536 * Specie.Machines.ColBuilder.c4156 fr pp pub r) / 32) % 2) := rfl

theorem exp_hi_5 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4145 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2976 - pub 119 - Specie.Machines.ColBuilder.c4156 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c4157 fr pp pub r) / 32) % 2) := rfl

theorem exp_lo_6 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4130 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2975 - pub 118 + 65536 * Specie.Machines.ColBuilder.c4156 fr pp pub r) / 64) % 2) := rfl

theorem exp_hi_6 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4146 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2976 - pub 119 - Specie.Machines.ColBuilder.c4156 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c4157 fr pp pub r) / 64) % 2) := rfl

theorem exp_lo_7 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4131 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2975 - pub 118 + 65536 * Specie.Machines.ColBuilder.c4156 fr pp pub r) / 128) % 2) := rfl

theorem exp_hi_7 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4147 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2976 - pub 119 - Specie.Machines.ColBuilder.c4156 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c4157 fr pp pub r) / 128) % 2) := rfl

theorem exp_lo_8 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4132 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2975 - pub 118 + 65536 * Specie.Machines.ColBuilder.c4156 fr pp pub r) / 256) % 2) := rfl

theorem exp_hi_8 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4148 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2976 - pub 119 - Specie.Machines.ColBuilder.c4156 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c4157 fr pp pub r) / 256) % 2) := rfl

theorem exp_lo_9 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4133 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2975 - pub 118 + 65536 * Specie.Machines.ColBuilder.c4156 fr pp pub r) / 512) % 2) := rfl

theorem exp_hi_9 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4149 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2976 - pub 119 - Specie.Machines.ColBuilder.c4156 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c4157 fr pp pub r) / 512) % 2) := rfl

theorem exp_lo_10 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4134 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2975 - pub 118 + 65536 * Specie.Machines.ColBuilder.c4156 fr pp pub r) / 1024) % 2) := rfl

theorem exp_hi_10 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4150 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2976 - pub 119 - Specie.Machines.ColBuilder.c4156 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c4157 fr pp pub r) / 1024) % 2) := rfl

theorem exp_lo_11 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4135 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2975 - pub 118 + 65536 * Specie.Machines.ColBuilder.c4156 fr pp pub r) / 2048) % 2) := rfl

theorem exp_hi_11 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4151 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2976 - pub 119 - Specie.Machines.ColBuilder.c4156 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c4157 fr pp pub r) / 2048) % 2) := rfl

theorem exp_lo_12 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4136 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2975 - pub 118 + 65536 * Specie.Machines.ColBuilder.c4156 fr pp pub r) / 4096) % 2) := rfl

theorem exp_hi_12 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4152 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2976 - pub 119 - Specie.Machines.ColBuilder.c4156 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c4157 fr pp pub r) / 4096) % 2) := rfl

theorem exp_lo_13 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4137 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2975 - pub 118 + 65536 * Specie.Machines.ColBuilder.c4156 fr pp pub r) / 8192) % 2) := rfl

theorem exp_hi_13 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4153 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2976 - pub 119 - Specie.Machines.ColBuilder.c4156 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c4157 fr pp pub r) / 8192) % 2) := rfl

theorem exp_lo_14 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4138 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2975 - pub 118 + 65536 * Specie.Machines.ColBuilder.c4156 fr pp pub r) / 16384) % 2) := rfl

theorem exp_hi_14 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4154 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2976 - pub 119 - Specie.Machines.ColBuilder.c4156 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c4157 fr pp pub r) / 16384) % 2) := rfl

theorem exp_lo_15 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4139 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2975 - pub 118 + 65536 * Specie.Machines.ColBuilder.c4156 fr pp pub r) / 32768) % 2) := rfl

theorem exp_hi_15 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4155 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r * (((fr r 2976 - pub 119 - Specie.Machines.ColBuilder.c4156 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c4157 fr pp pub r) / 32768) % 2) := rfl


theorem col_unb2975 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2975 fr pp pub r = fr r 2975 := Specie.Machines.HbOf.col_unbuilt _ _ _ _ _ (by omega) (by decide +kernel)
theorem col_unb2976 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2976 fr pp pub r = fr r 2976 := Specie.Machines.HbOf.col_unbuilt _ _ _ _ _ (by omega) (by decide +kernel)

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- c3444 is a bit, and when it is 1 the row is row 1 of a first-delete segment. -/
theorem c3444_cases (F : RecFacts H b T segs h n s wired pub rest) (r : Nat) :
    Specie.Machines.ColBuilder.c3444 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨
      (Specie.Machines.ColBuilder.c3444 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1 ∧ ∃ q, r = q * h + 1 ∧ q < segs ∧ firstDelAt (segSpecsOf H b) q = true) := by
  have hh := F.hh
  have hv := c3444_val (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) pub segs h n (by omega) (dS (segSpecsOf H b)) (fun rr _ => d_row F rr) r
  by_cases hc : r % h = 1 ∧ r < segs * h
  · rw [if_pos hc] at hv
    have hR : dS (segSpecsOf H b) (r / h) * (1 - (if r / h = 0 then 0 else dS (segSpecsOf H b) (r / h - 1))) = Rseg (segSpecsOf H b) (r / h) := rfl
    rw [hR, Rseg_firstDel] at hv
    by_cases hf : firstDelAt (segSpecsOf H b) (r / h) = true
    · right
      refine ⟨by rw [hv, if_pos hf], r / h, ?_, ?_, hf⟩
      · have := Nat.div_add_mod r h; rw [hc.1] at this; rw [Nat.mul_comm]; omega
      · by_contra hn
        have : segs * h ≤ (r / h) * h := Nat.mul_le_mul_right h (by omega)
        have := Nat.div_mul_le_self r h
        omega
    · left; rw [hv, if_neg hf]
  · left; rw [hv, if_neg hc]

/-- At a first-delete row, the W0 lanes hold the head of a real transaction. -/
theorem w0_at_firstdel (F : RecFacts H b T segs h n s wired pub rest) (hw0 : s.dW0F = w0fOf b (segSpecsOf H b) h)
    (q : Nat) (hq : firstDelAt (segSpecsOf H b) q = true) :
    ∃ (i : Nat) (tx : Tx Sig), b.txs[i]? = some tx ∧ ∀ k, k < 6 → (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (q * h + 1) (2971 + k) = w0Lane tx k := by
  have hh := F.hh
  have hq0 := hq
  unfold firstDelAt at hq
  cases ha : (segSpecsOf H b)[q]? with
  | none => rw [ha] at hq; simp at hq
  | some a =>
    rw [ha] at hq
    have hop : a.op = 0 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1
    have hmem : a ∈ segSpecsOf H b := List.mem_of_getElem? ha
    rw [segSpecs_eq] at hmem
    simp only [List.mem_append] at hmem
    obtain ⟨j, hj, hj2⟩ : ∃ j, j < b.txs.length ∧ a ∈ blk H b j := by
      rcases hmem with (hc | hf) | hr
      · exfalso; exact cbmat_nodel H b a hc hop
      · simp only [List.mem_flatMap, List.mem_range] at hf
        obtain ⟨j, hj, hj2⟩ := hf
        exact ⟨j, hj, hj2⟩
      · simp only [List.mem_map] at hr
        obtain ⟨r, -, rfl⟩ := hr
        simp at hop
    have hti : a.txi = j + 1 := blk_txi H b j a hj2
    obtain ⟨tx, htx⟩ : ∃ tx : Tx Sig, b.txs[j]? = some tx := ⟨b.txs[j], List.getElem?_eq_getElem hj⟩
    refine ⟨j, tx, htx, fun k hk => ?_⟩
    have hmod : (q * h + 1) % h = 1 := by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
    have hdv : (q * h + 1) / h = q := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
    rw [frOf_w0f _ _ _ _ hk]
    show s.dW0F (q * h + 1) k = w0Lane tx k
    rw [hw0]
    unfold w0fOf
    simp only [hmod, hdv, true_and]
    rw [if_pos hq0, ha]
    simp only []
    rw [show a.txi - 1 = j by omega, htx]

theorem col3444 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 3444 fr pp pub r = Specie.Machines.ColBuilder.c3444 fr pp pub r := rfl
theorem col4156 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4156 fr pp pub r = Specie.Machines.ColBuilder.c4156 fr pp pub r := rfl
theorem col4157 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4157 fr pp pub r = Specie.Machines.ColBuilder.c4157 fr pp pub r := rfl

/-- The three ExpiryFull gates (ogc4, ogc5, ogc6) are satisfied on the constructed trace. -/
theorem expiry_sat (F : RecFacts H b T segs h n s wired pub rest) (hw0 : s.dW0F = w0fOf b (segSpecsOf H b) h)
    (ht : Int) (hht : 0 ≤ ht) (hpub : pub 118 = ht % 65536 ∧ pub 119 = ht / 65536)
    (hexp : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ht ≤ tx.expiry ∧ tx.expiry ≤ 4294967295) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Machines.GateLedger.residual_expiry := by
  have hh := F.hh
  intro g hg
  simp only [Specie.Machines.GateLedger.residual_expiry, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · intro r hr
    have mc : ∀ c, (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c = Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r := fun c => rfl
    have hP : (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).pub_ = pub := rfl
    simp only [Specie.Extracted.ExpiryFull.ogc4, mc, hP]
    rw [col3444, col4156, col4157, col_unb2976]; rw [exp_hi_0, exp_hi_1, exp_hi_2, exp_hi_3, exp_hi_4, exp_hi_5, exp_hi_6, exp_hi_7, exp_hi_8, exp_hi_9, exp_hi_10, exp_hi_11, exp_hi_12, exp_hi_13, exp_hi_14, exp_hi_15]
    rcases c3444_cases F r with hc | ⟨hc, q, hqr, hqs, hfd⟩
    · simp [col3444, hc]
    · obtain ⟨i, tx, htx, hl⟩ := w0_at_firstdel F hw0 q hfd
      obtain ⟨hlo, hhi⟩ : (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 2975 = tx.expiry % 65536 ∧ (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 2976 = tx.expiry / 65536 := by
        subst hqr
        have a1 := hl 4 (by omega)
        have a2 := hl 5 (by omega)
        simp only [w0Lane] at a1 a2
        exact ⟨a1, a2⟩
      obtain ⟨hge, hle⟩ := hexp i tx htx
      have hht' := hpub
      simp only [Specie.Machines.ColBuilder.c4156, Specie.Machines.ColBuilder.c4157, col3444, hc] at *
      split_ifs <;> omega

  · intro r hr
    have mc : ∀ c, (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c = Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r := fun c => rfl
    have hP : (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).pub_ = pub := rfl
    simp only [Specie.Extracted.ExpiryFull.ogc5, mc, hP]
    rw [col3444, col4156, col_unb2975]; rw [exp_lo_0, exp_lo_1, exp_lo_2, exp_lo_3, exp_lo_4, exp_lo_5, exp_lo_6, exp_lo_7, exp_lo_8, exp_lo_9, exp_lo_10, exp_lo_11, exp_lo_12, exp_lo_13, exp_lo_14, exp_lo_15]
    rcases c3444_cases F r with hc | ⟨hc, q, hqr, hqs, hfd⟩
    · simp [col3444, hc]
    · obtain ⟨i, tx, htx, hl⟩ := w0_at_firstdel F hw0 q hfd
      obtain ⟨hlo, hhi⟩ : (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 2975 = tx.expiry % 65536 ∧ (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 2976 = tx.expiry / 65536 := by
        subst hqr
        have a1 := hl 4 (by omega)
        have a2 := hl 5 (by omega)
        simp only [w0Lane] at a1 a2
        exact ⟨a1, a2⟩
      obtain ⟨hge, hle⟩ := hexp i tx htx
      have hht' := hpub
      simp only [Specie.Machines.ColBuilder.c4156, Specie.Machines.ColBuilder.c4157, col3444, hc] at *
      split_ifs <;> omega

  · intro r hr
    have mc : ∀ c, (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c = Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r := fun c => rfl
    simp only [Specie.Extracted.ExpiryFull.ogc6, mc]
    rw [col3444, col4157]
    rcases c3444_cases F r with hc | ⟨hc, q, hqr, hqs, hfd⟩
    · rw [hc]; simp
    · obtain ⟨i, tx, htx, hl⟩ := w0_at_firstdel F hw0 q hfd
      obtain ⟨hlo, hhi⟩ : (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 2975 = tx.expiry % 65536 ∧ (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 2976 = tx.expiry / 65536 := by
        subst hqr
        have a1 := hl 4 (by omega)
        have a2 := hl 5 (by omega)
        simp only [w0Lane] at a1 a2
        exact ⟨a1, a2⟩
      obtain ⟨hge, hle⟩ := hexp i tx htx
      simp only [Specie.Machines.ColBuilder.c4156, Specie.Machines.ColBuilder.c4157, hc]
      split_ifs <;> omega

end Specie.Block.ExpirySat
