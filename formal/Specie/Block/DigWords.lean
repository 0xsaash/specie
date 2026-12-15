
import Specie.Block.BridgeWeldRows
import Specie.Machines.ColBuilder
import Specie.Block.DelSum
import Specie.Block.DerivRest
import Specie.Block.DigSeed
import Specie.Machines.DigestMR
import Specie.Machines.FieldCollision
import Specie.Block.FloorRows
import Specie.Machines.Hm3443
import Specie.Machines.LockAuth
import Specie.Machines.V1Authorization

/-!
The transaction digest fold on the constructed trace, shown to equal the protocol's `dig`.

Twelve sections build up the argument: the fold-event rows (`SDIGFOLD`, `c3443`), the accumulator
`DIGACC` as a fold of event words, the step between consecutive segments, per-segment facts and
fold flags of a transaction's block, the row-1 words (commit leaf or change word), the host rows of
lock / register tails, the reset and no-reset windows, and finally that the accumulator after each
position is the MD fold of the transaction's signed words from the seed. The end results are
`dig_spend`, `dig_lock` and `dig_reg`, one per transaction kind.
-/



set_option maxHeartbeats 4000000

namespace Specie.Block.DigWords.EventRows

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxLatch Specie.Block.TxExact

variable {fr : Nat → Specie.Machines.ColBuilder.Row} {pub : Specie.Machines.ColBuilder.Row}
variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- `OPENED` (`c2961`) latches at the end of a delete segment and never falls. -/
theorem opened_one (F : RecFacts H b T segs h n s wired pub rest) (q' : Nat) (hq' : q' < segs)
    (hd : dS (segSpecsOf H b) q' = 1) :
    ∀ r, (q' + 1) * h ≤ r → Specie.Machines.ColBuilder.c2961 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1 := by
  have hh := F.hh
  have p3 : ∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 3 = 0 ∨ Specie.Machines.LayoutJoint.ppAll segs h n r 3 = 1 := fun r => by
    rw [Specie.Machines.EnvOf.pp_3]; split_ifs <;> simp
  have e3 : Specie.Machines.LayoutJoint.ppAll segs h n (q' * h + (h - 1)) 3 = 1 := Specie.Block.TxCounts.pp3_last segs h n (by omega) q' hq'
  have hx : (q' + 1) * h = (q' * h + (h - 1)) + 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
  have base : Specie.Machines.ColBuilder.c2961 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((q' + 1) * h) = 1 := by
    rw [hx]
    simp only [Specie.Machines.ColBuilder.c2961]
    have hdel : frOf (witOf s) wired (q' * h + (h - 1)) 2954 = 1 := by
      have := d_row F (q' * h + (h - 1))
      rw [this, Specie.Machines.SlotBits.seg_div h q' (h - 1) (by omega)]; exact hd
    rw [e3, hdel]; ring
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => exact base
  | succ r hr ih =>
    simp only [Specie.Machines.ColBuilder.c2961]
    rw [ih]
    rcases p3 r with a | a <;> rw [a] <;> ring

/-- The host term and `c2959` on a segment's row 1. -/
theorem row1_flags (F : RecFacts H b T segs h n s wired pub rest) (hp : opPreds (otOf (segSpecsOf H b) h) s)
    (hpl : PlaceRec (segSpecsOf H b) h s) (q : Nat) (hq : q < segs) :
    Specie.Machines.ColBuilder.c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 1) = 0
    ∧ Specie.Machines.ColBuilder.c2959 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 1) = ovS (segSpecsOf H b) q := by
  have hh := F.hh
  refine ⟨?_, ?_⟩
  · simp only [Specie.Machines.ColBuilder.c4379, Specie.Machines.EnvOf.pp_40, Specie.Machines.EnvOf.pp_41, Specie.Machines.EnvOf.pp_42]
    have hmod : (q * h + 1) % h = 1 := by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  · rw [Specie.Block.FloorRows.c2959_const F hp hpl (q * h + 1) (q * h) (by rw [Specie.Machines.SlotBits.seg_div h q 1 (by omega), Nat.mul_div_cancel q (by omega)])]
    exact Specie.Block.FloorRows.c2959_first F q hq

/-- The fold flag on a segment's row 1: a delete, or an output once a delete has opened the block. -/
theorem c3443_row1 (F : RecFacts H b T segs h n s wired pub rest) (hp : opPreds (otOf (segSpecsOf H b) h) s)
    (hpl : PlaceRec (segSpecsOf H b) h s) (q : Nat) (hq : q < segs) :
    Specie.Machines.ColBuilder.c3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 1)
      = dS (segSpecsOf H b) q + ovS (segSpecsOf H b) q * Specie.Machines.ColBuilder.c2961 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 1) := by
  have hh := F.hh
  have hmod : (q * h + 1) % h = 1 := by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hlt : q * h + 1 < segs * h := by
    have : (q + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hq
    rw [Nat.succ_mul] at this; omega
  have p1 : Specie.Machines.LayoutJoint.ppAll segs h n (q * h + 1) 1 = 1 := by rw [Specie.Machines.EnvOf.pp_1, if_pos ⟨hlt, hmod⟩]
  have c4 : Specie.Machines.ColBuilder.c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 1) = 0 := by
    simp only [Specie.Machines.ColBuilder.c4379, Specie.Machines.EnvOf.pp_40, Specie.Machines.EnvOf.pp_41, Specie.Machines.EnvOf.pp_42]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  have c59 : Specie.Machines.ColBuilder.c2959 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 1) = ovS (segSpecsOf H b) q := by
    rw [Specie.Block.FloorRows.c2959_const F hp hpl (q * h + 1) (q * h) (by rw [Specie.Machines.SlotBits.seg_div h q 1 (by omega), Nat.mul_div_cancel q (by omega)])]
    exact Specie.Block.FloorRows.c2959_first F q hq
  have dd := d_row F (q * h + 1)
  rw [Specie.Machines.SlotBits.seg_div h q 1 (by omega)] at dd
  show Specie.Machines.LayoutJoint.ppAll segs h n (q * h + 1) 1 * _ + _ = _
  try simp only [Specie.Machines.ColBuilder.c3443] at *
  rw [p1, c4, c59, dd]; ring

/-- Row 0 and rows `5 .. h - 1` of a segment never fold. -/
theorem c3443_off (hh5 : 5 ≤ h) (q x : Nat) (hx : x < h) (hx0 : x = 0 ∨ 5 ≤ x) (hq : q < segs) :
    Specie.Machines.ColBuilder.c3443 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + x) = 0 := by
  have hmod : (q * h + x) % h = x := by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hx
  have p1 : Specie.Machines.LayoutJoint.ppAll segs h n (q * h + x) 1 = 0 := by
    rw [Specie.Machines.EnvOf.pp_1, if_neg]; rintro ⟨-, h1⟩; omega
  simp only [Specie.Machines.ColBuilder.c3443, Specie.Machines.ColBuilder.c4379, Specie.Machines.EnvOf.pp_40, Specie.Machines.EnvOf.pp_41, Specie.Machines.EnvOf.pp_42]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp [p1]

/-- On rows 2 to 4 of a segment the fold flag is the host term. -/
theorem c3443_host (hh5 : 5 ≤ h) (q x : Nat) (hx : 2 ≤ x ∧ x ≤ 4) (hq : q < segs) :
    Specie.Machines.ColBuilder.c3443 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + x)
      = fr (q * h + x) 5422 * ((if x = 2 then 1 else 0) + (if x = 2 then 0 else 1) * (1 - fr (q * h + x) 4380)) := by
  have hmod : (q * h + x) % h = x := by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hlt : q * h + x < segs * h := by
    have : (q + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hq
    rw [Nat.succ_mul] at this; omega
  have p1 : Specie.Machines.LayoutJoint.ppAll segs h n (q * h + x) 1 = 0 := by
    rw [Specie.Machines.EnvOf.pp_1, if_neg]; rintro ⟨-, h1⟩; omega
  simp only [Specie.Machines.ColBuilder.c3443, Specie.Machines.ColBuilder.c4379, Specie.Machines.EnvOf.pp_40, Specie.Machines.EnvOf.pp_41, Specie.Machines.EnvOf.pp_42, p1, hmod]
  rcases hx with ⟨h2, h4⟩
  interval_cases x <;> simp [hlt, hh5]

end Specie.Block.DigWords.EventRows



set_option maxHeartbeats 4000000

namespace Specie.Block.DigWords.Accumulator

open Specie.Machines.ColBuilder Specie.Machines.LockAuth

variable (fr pp : Nat → Row) (pub : Row)

/-- Limb `i` of `DIGACC` one row on: the perm output limb on a fold row, else the held value. -/
theorem acc_next (r i : Nat) (hi : i < 12) :
    col (2989 + i) fr pp pub (r + 1) = c3443 fr pp pub r * fr r (3192 + i) + (1 - c3443 fr pp pub r) * col (2989 + i) fr pp pub r := by
  interval_cases i <;> rfl

theorem acc_hold (r1 : Nat) : ∀ k, (∀ r, r1 ≤ r → r < r1 + k → c3443 fr pp pub r = 0) → ∀ i, i < 12 →
    col (2989 + i) fr pp pub (r1 + k) = col (2989 + i) fr pp pub r1 := by
  intro k
  induction k with
  | zero => intro _ i _; rfl
  | succ k ih =>
    intro h i hi
    rw [← Nat.add_assoc, acc_next fr pp pub _ i hi, h (r1 + k) (by omega) (by omega), ih (fun r h1 h2 => h r h1 (by omega)) i hi]
    ring

/-- Limb `i` of `DIGIN`: the seed lanes on the reset row, the accumulator elsewhere. -/
theorem digin_off (r i : Nat) (hi : i < 12) (h0 : c3444 fr pp pub r = 0) :
    col (2977 + i) fr pp pub r = col (2989 + i) fr pp pub r := by
  interval_cases i <;> simp [col, c2977, c2978, c2979, c2980, c2981, c2982, c2983, c2984, c2985, c2986, c2987, c2988, h0] <;> rfl

/-- The digest-fold word `CPERM` lane by lane: commit leaf, change word or host witness. -/
theorem c3431_lane (r i : Nat) (hi : i < 12) :
    col (3431 + i) fr pp pub r
      = (c3443 fr pp pub r - c4379 fr pp pub r) * ((1 - c3445 fr pp pub r) * fr r (263 + i) + c3445 fr pp pub r * fr r (3407 + i))
        + c4379 fr pp pub r * fr r (3431 + i) := by
  interval_cases i <;> rfl

/-- The latched owner lanes: the row-0 owner, held from the row after it. -/
theorem owner_latch (r k : Nat) (hk : k < 12) :
    col (3446 + k) fr pp pub (r + 1) = pp r 0 * col (12 + k) fr pp pub r + (1 - pp r 0) * col (3446 + k) fr pp pub r := by
  interval_cases k
  · show col 3446 fr pp pub (r + 1) = pp r 0 * col 12 fr pp pub r + (1 - pp r 0) * col 3446 fr pp pub r
    simp only [col_3446, col_12, c3446]; ring
  · show col 3447 fr pp pub (r + 1) = pp r 0 * col 13 fr pp pub r + (1 - pp r 0) * col 3447 fr pp pub r
    simp only [col_3447, col_13, c3447]; ring
  · show col 3448 fr pp pub (r + 1) = pp r 0 * col 14 fr pp pub r + (1 - pp r 0) * col 3448 fr pp pub r
    simp only [col_3448, col_14, c3448]; ring
  · show col 3449 fr pp pub (r + 1) = pp r 0 * col 15 fr pp pub r + (1 - pp r 0) * col 3449 fr pp pub r
    simp only [col_3449, col_15, c3449]; ring
  · show col 3450 fr pp pub (r + 1) = pp r 0 * col 16 fr pp pub r + (1 - pp r 0) * col 3450 fr pp pub r
    simp only [col_3450, col_16, c3450]; ring
  · show col 3451 fr pp pub (r + 1) = pp r 0 * col 17 fr pp pub r + (1 - pp r 0) * col 3451 fr pp pub r
    simp only [col_3451, col_17, c3451]; ring
  · show col 3452 fr pp pub (r + 1) = pp r 0 * col 18 fr pp pub r + (1 - pp r 0) * col 3452 fr pp pub r
    simp only [col_3452, col_18, c3452]; ring
  · show col 3453 fr pp pub (r + 1) = pp r 0 * col 19 fr pp pub r + (1 - pp r 0) * col 3453 fr pp pub r
    simp only [col_3453, col_19, c3453]; ring
  · show col 3454 fr pp pub (r + 1) = pp r 0 * col 20 fr pp pub r + (1 - pp r 0) * col 3454 fr pp pub r
    simp only [col_3454, col_20, c3454]; ring
  · show col 3455 fr pp pub (r + 1) = pp r 0 * col 21 fr pp pub r + (1 - pp r 0) * col 3455 fr pp pub r
    simp only [col_3455, col_21, c3455]; ring
  · show col 3456 fr pp pub (r + 1) = pp r 0 * col 22 fr pp pub r + (1 - pp r 0) * col 3456 fr pp pub r
    simp only [col_3456, col_22, c3456]; ring
  · show col 3457 fr pp pub (r + 1) = pp r 0 * col 23 fr pp pub r + (1 - pp r 0) * col 3457 fr pp pub r
    simp only [col_3457, col_23, c3457]; ring

/-- The row-`r` window of a column block as a word. -/
def wd (r c : Nat) : Word := fun i => col (c + i.val) fr pp pub r

/-- Folds the event word in iff the event flag is 1. -/
def ap (e : Int) (w A : Word) : Word := if e = 1 then Specie.Poseidon2.PZ A w else A

variable {fr pp pub}

/-- One row of the accumulator, given the `dig` perm's faithfulness. -/
theorem acc_row {Tb : Nat} (hdig : ∀ r, r < Tb → (fun i : Fin 12 => fr r (3192 + i.val)) = Specie.Poseidon2.PZ (wd fr pp pub r 2977) (wd fr pp pub r 3431))
    (r : Nat) (hr : r < Tb) (he : c3443 fr pp pub r = 0 ∨ c3443 fr pp pub r = 1) (h0 : c3444 fr pp pub r = 0) :
    wd fr pp pub (r + 1) 2989 = ap (c3443 fr pp pub r) (wd fr pp pub r 3431) (wd fr pp pub r 2989) := by
  funext i
  have hi := i.isLt
  have a := acc_next fr pp pub r i.val hi
  have d := digin_off fr pp pub r i.val hi h0
  have hp := congrFun (hdig r hr) i
  have hwd : wd fr pp pub r 2977 = wd fr pp pub r 2989 := by funext j; exact digin_off fr pp pub r j.val j.isLt h0
  show col (2989 + i.val) fr pp pub (r + 1) = _
  rw [a]
  have hp' : fr r (3192 + i.val) = (Specie.Poseidon2.PZ (wd fr pp pub r 2989) (wd fr pp pub r 3431)) i := by
    have := hp; rw [hwd] at this
    exact this
  unfold ap
  rcases he with h1 | h1
  · rw [h1]; simp [wd]
  · rw [h1, hp']; simp [wd]

end Specie.Block.DigWords.Accumulator



set_option maxHeartbeats 4000000

namespace Specie.Block.DigWords.SegmentStep

open Specie.Block.DigWords.Accumulator Specie.Machines.ColBuilder

variable {fr pp : Nat → Row} {pub : Row}

theorem seg_step {segs h n Tb : Nat} (hpp : pp = Specie.Machines.LayoutJoint.ppAll segs h n) (hh5 : 5 ≤ h)
    (hdig : ∀ r, r < Tb → (fun i : Fin 12 => fr r (3192 + i.val)) = Specie.Poseidon2.PZ (wd fr pp pub r 2977) (wd fr pp pub r 3431))
    (q : Nat) (hq : q + 1 < segs) (hTb : (q + 1) * h + 2 ≤ Tb) (e1 e2 e3 e4 : Int)
    (h2 : c3443 fr pp pub (q * h + 2) = e2) (h3 : c3443 fr pp pub (q * h + 3) = e3) (h4 : c3443 fr pp pub (q * h + 4) = e4)
    (h1 : c3443 fr pp pub ((q + 1) * h + 1) = e1)
    (b1 : e1 = 0 ∨ e1 = 1) (b2 : e2 = 0 ∨ e2 = 1) (b3 : e3 = 0 ∨ e3 = 1) (b4 : e4 = 0 ∨ e4 = 1)
    (nr : ∀ r, q * h + 2 ≤ r → r ≤ (q + 1) * h + 1 → c3444 fr pp pub r = 0) :
    wd fr pp pub ((q + 1) * h + 2) 2989
      = ap e1 (wd fr pp pub ((q + 1) * h + 1) 3431) (ap e4 (wd fr pp pub (q * h + 4) 3431)
          (ap e3 (wd fr pp pub (q * h + 3) 3431) (ap e2 (wd fr pp pub (q * h + 2) 3431) (wd fr pp pub (q * h + 2) 2989)))) := by
  subst hpp
  have hqs : q < segs := by omega
  have hnext : (q + 1) * h = q * h + h := by rw [Nat.succ_mul]
  have R2 := acc_row hdig (q * h + 2) (by rw [Nat.succ_mul] at hTb; omega) (by rw [h2]; exact b2) (nr _ (le_refl _) (by omega))
  have R3 := acc_row hdig (q * h + 3) (by rw [Nat.succ_mul] at hTb; omega) (by rw [h3]; exact b3) (nr _ (by omega) (by omega))
  have R4 := acc_row hdig (q * h + 4) (by rw [Nat.succ_mul] at hTb; omega) (by rw [h4]; exact b4) (nr _ (by omega) (by omega))
  rw [h2] at R2; rw [h3] at R3; rw [h4] at R4
  have hold : wd fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((q + 1) * h + 1) 2989 = wd fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 5) 2989 := by
    funext i
    have := acc_hold fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 5) (h - 4) (fun r hr1 hr2 => by
      have hx : r = q * h + (r - q * h) := by omega
      by_cases hz : r < (q + 1) * h
      · rw [hx]; exact Specie.Block.DigWords.EventRows.c3443_off hh5 q (r - q * h) (by omega) (Or.inr (by omega)) hqs
      · have hr : r = (q + 1) * h := by omega
        rw [hr, show (q + 1) * h = (q + 1) * h + 0 from rfl]
        exact Specie.Block.DigWords.EventRows.c3443_off hh5 (q + 1) 0 (by omega) (Or.inl rfl) hq) i.val i.isLt
    show col (2989 + i.val) _ _ _ ((q + 1) * h + 1) = col (2989 + i.val) _ _ _ (q * h + 5)
    rw [show (q + 1) * h + 1 = q * h + 5 + (h - 4) by omega]
    exact this
  have R5 := acc_row hdig ((q + 1) * h + 1) (by omega) (by rw [h1]; exact b1) (nr _ (by omega) (le_refl _))
  rw [h1] at R5
  rw [show (q + 1) * h + 1 + 1 = (q + 1) * h + 2 by omega] at R5
  rw [R5, hold]
  rw [show q * h + 5 = q * h + 4 + 1 by omega, R4, show q * h + 4 = q * h + 3 + 1 by omega, R3, show q * h + 3 = q * h + 2 + 1 by omega, R2]

end Specie.Block.DigWords.SegmentStep



set_option maxHeartbeats 4000000

namespace Specie.Block.DigWords.SegmentFacts

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxLatch Specie.Block.TxExact Specie.Block.AcbRows3

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- The op at each position of transaction `i`'s block. -/
theorem seg_spec (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (t : Nat) (ht : t < (blk H b i).length) :
    ∃ x : OpSpec, (segSpecsOf H b)[startOf H b i + t]? = some x ∧ x.txi = i + 1
      ∧ (t < tx.inputs.length → x.op = 0)
      ∧ (tx.inputs.length ≤ t → t < tx.inputs.length + tx.outputs.length → x.op = 1)
      ∧ (tx.inputs.length + tx.outputs.length ≤ t → x.op = 3 ∨ x.op = 5) := by
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  have hsp : (segSpecsOf H b)[startOf H b i + t]? = (blk H b i)[t]? := spec_at_block H b i t hi ht
  obtain ⟨x, hx⟩ : ∃ x, (blk H b i)[t]? = some x := ⟨_, List.getElem?_eq_getElem ht⟩
  refine ⟨x, by rw [hsp, hx], blk_txi H b i x (List.mem_of_getElem? hx), ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨y, hy, h1, -⟩ := Specie.Block.DerivRest.FirstDeleteCount.blk_ops (H := H) (b := b) i tx htx t ht
    rw [hx] at hy; cases hy; exact h1 h0
  · intro h1 h2
    have hpart := blk_parts H b i tx htx
    rw [hpart] at hx
    have : t = tx.inputs.length + (t - tx.inputs.length) := by omega
    rw [this, get_outs' _ _ _ tx.inputs.length (t - tx.inputs.length) (by simp) (by simpa using (by omega : t - tx.inputs.length < tx.outputs.length))] at hx
    simp only [List.getElem?_map] at hx
    cases ho : tx.outputs[t - tx.inputs.length]? with
    | none => simp [ho] at hx
    | some o => simp [ho] at hx; rw [← hx]
  · intro h1
    have hpart := blk_parts H b i tx htx
    rcases hk : tx.kind with _ | ⟨a, o, mc⟩ | ⟨cid, p⟩
    · have hlen : (blk H b i).length = tx.inputs.length + tx.outputs.length := by rw [hpart, hk]; simp
      omega
    · rw [hpart, hk] at hx
      have hlen : t = tx.inputs.length + tx.outputs.length + (t - tx.inputs.length - tx.outputs.length) := by omega
      rw [hlen, get_tail _ _ _ (tx.inputs.length + tx.outputs.length) (t - tx.inputs.length - tx.outputs.length) (by simp)] at hx
      by_cases hk0 : t - tx.inputs.length - tx.outputs.length = 0
      · rw [hk0] at hx; simp at hx; left; rw [← hx]
      · rw [List.getElem?_eq_none (by simp; omega)] at hx; exact absurd hx (by simp)
    · rw [hpart, hk] at hx
      have hlen : t = tx.inputs.length + tx.outputs.length + (t - tx.inputs.length - tx.outputs.length) := by omega
      rw [hlen, get_tail _ _ _ (tx.inputs.length + tx.outputs.length) (t - tx.inputs.length - tx.outputs.length) (by simp)] at hx
      by_cases hk0 : t - tx.inputs.length - tx.outputs.length = 0
      · rw [hk0] at hx; simp at hx; right; rw [← hx]
      · rw [List.getElem?_eq_none (by simp; omega)] at hx; exact absurd hx (by simp)

/-- What follows a transaction's block: nothing, the next transaction's first input, or a release. -/
theorem after_block (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length) (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) :
    (segSpecsOf H b)[startOf H b i + (blk H b i).length]? = none
    ∨ ∃ y : OpSpec, (segSpecsOf H b)[startOf H b i + (blk H b i).length]? = some y ∧ (y.op = 0 ∨ y.op = 4) := by
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  rw [← startOf_succ]
  by_cases hn : i + 1 < b.txs.length
  · obtain ⟨tx', htx'⟩ : ∃ tx', b.txs[i + 1]? = some tx' := ⟨b.txs[i + 1], List.getElem?_eq_getElem hn⟩
    obtain ⟨h1, h2⟩ := hsh tx' (List.mem_of_getElem? htx')
    have hlen : 0 < (blk H b (i + 1)).length := by rw [blk_parts H b (i + 1) tx' htx']; simp; omega
    obtain ⟨x, hx, -, h0, -, -⟩ := seg_spec (H := H) (b := b) (i + 1) tx' htx' 0 hlen
    right; refine ⟨x, ?_, Or.inl (h0 (by omega))⟩
    simpa using hx
  · have hlast : i + 1 = b.txs.length := by omega
    rw [segSpecs_eq]
    have hge : (cbmat H b ++ (List.range b.txs.length).flatMap (blk H b)).length ≤ startOf H b (i + 1) := by
      unfold startOf; rw [hlast]
    rw [List.getElem?_append_right hge]
    cases hr : (List.map (fun r => (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : OpSpec)) b.releases)[startOf H b (i + 1) - (cbmat H b ++ (List.range b.txs.length).flatMap (blk H b)).length]? with
    | none => left; rfl
    | some y =>
      right
      refine ⟨y, rfl, Or.inr ?_⟩
      have hm := List.mem_of_getElem? hr
      simp only [List.mem_map] at hm
      obtain ⟨r, -, rfl⟩ := hm
      rfl

end Specie.Block.DigWords.SegmentFacts



set_option maxHeartbeats 4000000

namespace Specie.Block.DigWords.FoldFlags

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxLatch Specie.Block.TxExact Specie.Block.AcbRows3
open Specie.Block.DigWords.EventRows Specie.Block.DigWords.SegmentFacts

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

theorem pos_lt_segs (F : RecFacts H b T segs h n s wired pub rest) (i t : Nat) (hi : i < b.txs.length) (ht : t < (blk H b i).length) :
    startOf H b i + t < segs := by
  have h1 := F.hL
  have h2 : startOf H b i + t < (segSpecsOf H b).length := by
    have := spec_at_block H b i t hi ht
    exact (List.getElem?_eq_some_iff.1 (by rw [show startOf H b i + t = (cbmat H b ++ (List.range i).flatMap (blk H b)).length + t from rfl, this]; exact List.getElem?_eq_getElem ht)).1
  omega

/-- The row-1 fold flag of position `t`. -/
theorem fold_row1 (F : RecFacts H b T segs h n s wired pub rest) (hpl : PlaceRec (segSpecsOf H b) h s)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length) (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx)
    (t : Nat) (ht : t < (blk H b i).length) :
    Specie.Machines.ColBuilder.c3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((startOf H b i + t) * h + 1)
      = if t < tx.inputs.length + tx.outputs.length then 1 else 0 := by
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  have hq := pos_lt_segs F i t hi ht
  obtain ⟨x, hx, hxt, h0, h1, h3⟩ := seg_spec (H := H) (b := b) i tx htx t ht
  rw [c3443_row1 F F.hp hpl _ hq]
  have hd : dS (segSpecsOf H b) (startOf H b i + t) = if x.op = 0 then 1 else 0 := by unfold dS; rw [hx]
  have ho : ovS (segSpecsOf H b) (startOf H b i + t) = if x.op = 1 ∧ 1 ≤ x.txi then 1 else 0 := by unfold ovS; rw [hx]
  rw [hd, ho]
  obtain ⟨h1', h2'⟩ := hsh tx (List.mem_of_getElem? htx)
  have hlen0 : 0 < (blk H b i).length := by rw [blk_parts H b i tx htx]; simp; omega
  by_cases hin : t < tx.inputs.length
  · rw [h0 hin]; simp [show t < tx.inputs.length + tx.outputs.length by omega]
  · by_cases hout : t < tx.inputs.length + tx.outputs.length
    · have hop := h1 (by omega) hout
      have hq0 : startOf H b i < segs := by have := pos_lt_segs F i 0 hi hlen0; simpa using this
      have hd0 : dS (segSpecsOf H b) (startOf H b i) = 1 := by
        obtain ⟨y, hy, -, hy0, -, -⟩ := seg_spec (H := H) (b := b) i tx htx 0 hlen0
        simp only [Nat.add_zero] at hy
        unfold dS; simp [hy, hy0 (by omega)]
      have hopen := opened_one F (startOf H b i) hq0 hd0 ((startOf H b i + t) * h + 1) (by
          have : (startOf H b i + 1) * h ≤ (startOf H b i + t) * h := Nat.mul_le_mul_right h (by omega)
          exact Nat.le_trans this (Nat.le_succ _))
      rw [hopen, hop]; simp [hxt, hout]
    · have hop := h3 (by omega)
      rcases hop with e | e <;> simp [e, hout]

/-- `HASNEXT` at a block position: the next position is an output of the same transaction. -/
theorem hasnext_row1 (F : RecFacts H b T segs h n s wired pub rest) (hpl : PlaceRec (segSpecsOf H b) h s)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length) (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx)
    (t : Nat) (hout : tx.inputs.length ≤ t) (ht : t < tx.inputs.length + tx.outputs.length) :
    frOf (witOf s) wired ((startOf H b i + t) * h + 1) 2966 = if t + 1 < tx.inputs.length + tx.outputs.length then 1 else 0 := by
  have hh := F.hh
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  obtain ⟨h1', h2'⟩ := hsh tx (List.mem_of_getElem? htx)
  have hblk : tx.inputs.length + tx.outputs.length ≤ (blk H b i).length := by rw [blk_parts H b i tx htx]; simp
  rw [Specie.Machines.WitnessOf.at_2966]
  show s.dHASNEXT _ = _
  rw [hpl.hasnext]
  have hdv : ((startOf H b i + t) * h + 1) / h = startOf H b i + t := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
  simp only [hasNextAt, hdv]
  have hnext : (startOf H b i + t + 1) = startOf H b i + (t + 1) := by omega
  rw [hnext]
  by_cases hlt : t + 1 < tx.inputs.length + tx.outputs.length
  · obtain ⟨y, hy, hyt, -, hy1, -⟩ := seg_spec (H := H) (b := b) i tx htx (t + 1) (by omega)
    rw [hy]
    have := hy1 (by omega) hlt
    simp [this, hyt, hlt]
  · rw [if_neg hlt]
    by_cases hb : t + 1 < (blk H b i).length
    · obtain ⟨y, hy, hyt, -, -, hy3⟩ := seg_spec (H := H) (b := b) i tx htx (t + 1) hb
      rw [hy]
      have := hy3 (by omega)
      rcases this with e | e <;> simp [e]
    · have hb' : t + 1 = (blk H b i).length := by omega
      have e : startOf H b i + (t + 1) = startOf H b i + (blk H b i).length := by rw [hb']
      rw [e]
      rcases after_block hsh i tx htx with hn | ⟨y, hy, hy0⟩
      · rw [hn]; simp
      · rw [hy]; rcases hy0 with e0 | e0 <;> simp [e0]

end Specie.Block.DigWords.FoldFlags



set_option maxHeartbeats 4000000

namespace Specie.Block.DigWords.SegmentWord

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxLatch Specie.Block.TxExact Specie.Block.AcbRows3
open Specie.Block.DigWords.EventRows Specie.Block.DigWords.SegmentFacts Specie.Block.DigWords.FoldFlags Specie.Block.DigWords.Accumulator

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

theorem c3445_row1 (F : RecFacts H b T segs h n s wired pub rest) (hpl : PlaceRec (segSpecsOf H b) h s)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length) (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx)
    (t : Nat) (ht : t < tx.inputs.length + tx.outputs.length) :
    Specie.Machines.ColBuilder.c3445 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((startOf H b i + t) * h + 1)
      = if t + 1 = tx.inputs.length + tx.outputs.length then 1 else 0 := by
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  have hblk : tx.inputs.length + tx.outputs.length ≤ (blk H b i).length := by rw [blk_parts H b i tx htx]; simp
  have hq := pos_lt_segs F i t hi (by omega)
  obtain ⟨h1', h2'⟩ := hsh tx (List.mem_of_getElem? htx)
  obtain ⟨x, hx, hxt, h0, h1, h3⟩ := seg_spec (H := H) (b := b) i tx htx t (by omega)
  obtain ⟨c4, c59⟩ := row1_flags F F.hp hpl (startOf H b i + t) hq
  have ho : ovS (segSpecsOf H b) (startOf H b i + t) = if x.op = 1 ∧ 1 ≤ x.txi then 1 else 0 := by unfold ovS; rw [hx]
  have f1 := fold_row1 F hpl hsh i tx htx t (by omega)
  simp only [Specie.Machines.ColBuilder.c3445] at *
  rw [c4, c59, ho]
  rw [if_pos ht] at f1
  by_cases hin : t < tx.inputs.length
  · rw [h0 hin]; rw [f1]; simp; omega
  · have hop := h1 (by omega) ht
    have hn := hasnext_row1 F hpl hsh i tx htx t (by omega) ht
    rw [f1, hop, hn]
    by_cases hl : t + 1 < tx.inputs.length + tx.outputs.length
    · simp [hl, hxt]; omega
    · simp [hl, hxt]; omega

theorem start_ge_cb (i : Nat) : b.coinbase.length ≤ startOf H b i := by
  unfold startOf; simp [cbmat, List.length_append]

open Specie.Gen.PubOfBlock (lb) in
/-- The commit leaf on row 1 of an input or output position is the commitment of that coin. -/
theorem leaf_pos (F : RecFacts H b T segs h n s wired pub rest) (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (t : Nat) (ht : t < tx.inputs.length + tx.outputs.length) :
    ∃ c : Coin, (t < tx.inputs.length → tx.inputs[t]?.map (·.coin) = some c)
      ∧ (tx.inputs.length ≤ t → tx.outputs[t - tx.inputs.length]?.map (·.coin) = some c)
      ∧ (fun k : Fin 12 => frOf (witOf s) wired ((startOf H b i + t) * h + 1) (263 + k.val)) = commit H c := by
  have hh := F.hh
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  obtain ⟨h1', h2'⟩ := hsh tx (List.mem_of_getElem? htx)
  have hblk : tx.inputs.length + tx.outputs.length ≤ (blk H b i).length := by rw [blk_parts H b i tx htx]; simp
  have hq := pos_lt_segs F i t hi (by omega)
  obtain ⟨x, hx, hxt, h0, h1, h3⟩ := seg_spec (H := H) (b := b) i tx htx t (by omega)
  have hcoin := coin_at_block H b i t hi (by rw [blkC_len H b i]; omega)
  have hge := start_ge_cb (H := H) (b := b) i
  have hj1 : 1 ≤ startOf H b i + t := by have := F.h1; omega
  by_cases hin : t < tx.inputs.length
  · obtain ⟨inp, hinp⟩ : ∃ inp, tx.inputs[t]? = some inp := ⟨_, List.getElem?_eq_getElem hin⟩
    have hbc : (blkC b i)[t]? = some (some (amountWord inp.coin.amount, inp.coin.owner, inp.coin.salt)) := by
      unfold blkC; rw [htx]; simp only []
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simpa using hin)]
      simp [hinp]
    have hc : (commitCoins H b)[startOf H b i + t]? = some (some (amountWord inp.coin.amount, inp.coin.owner, inp.coin.salt)) := by
      unfold startOf; rw [hcoin, hbc]
    refine ⟨inp.coin, fun _ => by simp [hinp], fun hh' => by omega, ?_⟩
    funext k
    have := Specie.Machines.DigestSpend.right_spend F (startOf H b i + t) hj1 hq (by omega) x hx (by have := h0 hin; omega) _ _ _ hc
      (Specie.Machines.DigestMR.amountWord_hz inp.coin.amount) k.val k.isLt
    simp only [Specie.Gen.PubOfBlock.lb, k.isLt, dif_pos] at this
    rw [this]; show _ = (H.P (H.P _ _) _) k; simp only [F.hHP]
  · have hout : t - tx.inputs.length < tx.outputs.length := by omega
    obtain ⟨o, ho⟩ : ∃ o, tx.outputs[t - tx.inputs.length]? = some o := ⟨_, List.getElem?_eq_getElem hout⟩
    have hbc : (blkC b i)[t]? = some (some (amountWord o.coin.amount, o.coin.owner, o.coin.salt)) := by
      unfold blkC; rw [htx]; simp only []
      have : t = tx.inputs.length + (t - tx.inputs.length) := by omega
      rw [this, get_outs' _ _ _ tx.inputs.length (t - tx.inputs.length) (by simp) (by simpa using hout)]
      simp [ho]
    have hc : (commitCoins H b)[startOf H b i + t]? = some (some (amountWord o.coin.amount, o.coin.owner, o.coin.salt)) := by
      unfold startOf; rw [hcoin, hbc]
    refine ⟨o.coin, fun h' => by omega, fun _ => by simp [ho], ?_⟩
    funext k
    have := Specie.Machines.DigestSpend.right_spend F (startOf H b i + t) hj1 hq (by omega) x hx (by have := h1 (by omega) ht; omega) _ _ _ hc
      (Specie.Machines.DigestMR.amountWord_hz o.coin.amount) k.val k.isLt
    simp only [Specie.Gen.PubOfBlock.lb, k.isLt, dif_pos] at this
    rw [this]; show _ = (H.P (H.P _ _) _) k; simp only [F.hHP]

end Specie.Block.DigWords.SegmentWord



set_option maxHeartbeats 4000000

namespace Specie.Block.DigWords.ChangeWord

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxLatch Specie.Block.TxExact Specie.Block.AcbRows3
open Specie.Block.DigWords.EventRows Specie.Block.DigWords.SegmentFacts Specie.Block.DigWords.FoldFlags Specie.Block.DigWords.SegmentWord Specie.Block.DigWords.Accumulator

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

theorem unb3407 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r k : Nat) (hk : k < 12) :
    Specie.Machines.ColBuilder.col (3407 + k) fr pp pub r = fr r (3407 + k) :=
  Specie.Machines.HbOf.col_unbuilt fr pp pub r (3407 + k) (by omega) (by interval_cases k <;> decide +kernel)

theorem wlimb_of (W : Specie.Machines.LockAuth.Word) (k : Fin 12) : wlimb W k.val = W k := by
  simp [wlimb, k.isLt]

open Specie.Block.BridgeWeldRows in
/-- On row 1 of a transaction's last output segment, `c3407..` is `h2(h2(lastOutTag, owner), salt)`. -/
theorem cw_last (F : RecFacts H b T segs h n s wired pub rest) (hpl : PlaceRec (segSpecsOf H b) h s)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length) (hT : segs * h < T)
    (hcw : Specie.V1.CwPermFaithful (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Poseidon2.PZ)
    (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (o : Output) (ho : tx.outputs[tx.outputs.length - 1]? = some o) :
    (fun k : Fin 12 => frOf (witOf s) wired ((startOf H b i + (tx.inputs.length + tx.outputs.length - 1)) * h + 1) (3407 + k.val))
      = Specie.Poseidon2.PZ (Specie.Poseidon2.PZ Specie.Machines.LockAuth.lastOutW o.coin.owner) o.coin.salt := by
  have hh := F.hh
  obtain ⟨h1', h2'⟩ := hsh tx (List.mem_of_getElem? htx)
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  obtain ⟨t, ht⟩ : ∃ t, t = tx.inputs.length + tx.outputs.length - 1 := ⟨_, rfl⟩
  rw [← ht]
  have htl : t < tx.inputs.length + tx.outputs.length := by omega
  have hblk : tx.inputs.length + tx.outputs.length ≤ (blk H b i).length := by rw [blk_parts H b i tx htx]; simp
  have hq := pos_lt_segs F i t hi (by omega)
  obtain ⟨q, hqd⟩ : ∃ q, q = startOf H b i + t := ⟨_, rfl⟩
  rw [← hqd] at hq ⊢
  obtain ⟨x, hx, hxt, h0, h1, h3⟩ := seg_spec (H := H) (b := b) i tx htx t (by omega)
  rw [← hqd] at hx
  have hxop : x.op = 1 := h1 (by omega) htl
  have hge := start_ge_cb (H := H) (b := b) i
  have hqcb : b.coinbase.length ≤ q := by omega
  have hnt : t - tx.inputs.length = tx.outputs.length - 1 := by omega
  have hbc : (blkC b i)[t]? = some (some (amountWord o.coin.amount, o.coin.owner, o.coin.salt)) := by
    unfold blkC; rw [htx]; simp only []
    have : t = tx.inputs.length + (t - tx.inputs.length) := by omega
    rw [this, get_outs' _ _ _ tx.inputs.length (t - tx.inputs.length) (by simp) (by rw [hnt]; simpa using (by omega : tx.outputs.length - 1 < tx.outputs.length)), hnt]
    simp [ho]
  have hcoin := coin_at_block H b i t hi (by rw [blkC_len H b i]; omega)
  have hc : (commitCoins H b)[q]? = some (some (amountWord o.coin.amount, o.coin.owner, o.coin.salt)) := by
    rw [hqd]; unfold startOf; rw [hcoin, hbc]
  have hdv0 : q * h / h = q := Nat.mul_div_cancel q (by omega)
  have hmd0 : q * h % h = 0 := Nat.mul_mod_left q h
  have hdv1 : (q * h + 1) / h = q := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
  have hmd1 : (q * h + 1) % h = 1 := by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have e0 : ∀ k : Fin 12, frOf (witOf s) wired (q * h) (12 + k.val) = o.coin.owner k := by
    intro k
    rw [Specie.Machines.CommitAtWitness.frOf_ino _ _ _ (12 + k.val) (by omega) (Or.inr (Or.inr (by omega))), F.hI (q * h) (12 + k.val) (by omega)]
    simp [inoOf, hdv0, hmd0, hc, wlimb_of]
    intro h24; have := k.isLt; omega
  have e1 : ∀ k : Fin 12, frOf (witOf s) wired (q * h + 1) (12 + k.val) = o.coin.salt k := by
    intro k
    rw [Specie.Machines.CommitAtWitness.frOf_ino _ _ _ (12 + k.val) (by omega) (Or.inr (Or.inr (by omega))), F.hI (q * h + 1) (12 + k.val) (by omega)]
    simp [inoOf, hdv1, hmd1, hc, wlimb_of]
    intro h24; have := k.isLt; omega
  have hlt : q * h + 1 < segs * h := by
    have : (q + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hq
    rw [Nat.succ_mul] at this; omega
  have hp0 : (Specie.Machines.LayoutJoint.ppAll segs h n) (q * h) 0 = 1 := by rw [Specie.Machines.EnvOf.pp_0, if_pos]; exact ⟨by omega, hmd0⟩
  have hp1 : (Specie.Machines.LayoutJoint.ppAll segs h n) (q * h) 1 = 0 := by rw [Specie.Machines.EnvOf.pp_1, if_neg]; omega
  have hp2 : (Specie.Machines.LayoutJoint.ppAll segs h n) (q * h) 2 = 0 := by rw [Specie.Machines.EnvOf.pp_2, if_neg]; omega
  have rp0 : (Specie.Machines.LayoutJoint.ppAll segs h n) (q * h + 1) 0 = 0 := by rw [Specie.Machines.EnvOf.pp_0, if_neg]; omega
  have rp1 : (Specie.Machines.LayoutJoint.ppAll segs h n) (q * h + 1) 1 = 1 := by rw [Specie.Machines.EnvOf.pp_1, if_pos]; exact ⟨hlt, hmd1⟩
  have rp2 : (Specie.Machines.LayoutJoint.ppAll segs h n) (q * h + 1) 2 = 0 := by rw [Specie.Machines.EnvOf.pp_2, if_neg]; omega
  have rp6 : (Specie.Machines.LayoutJoint.ppAll segs h n) (q * h + 1) 6 = 0 := by
    rw [Specie.Machines.EnvOf.pp_6, if_neg]
    have : h ≤ q * h := Nat.le_mul_of_pos_left h (by have := F.h1; omega)
    omega
  have f8 : frOf (witOf s) wired (q * h + 1) 4608 = 0 := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag08]
    show (if s.pSCB2 (q * h + 1) then (1 : Int) else 0) = 0
    rw [F.hscb]; simp [hdv1]; intro hq1; subst hq1; have := F.h1; omega
  have f6 : frOf (witOf s) wired (q * h + 1) 4376 = 0 := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag76]
    obtain ⟨-, -, -, -, hG, -, -⟩ := F.hp
    show (if s.pSREGW (q * h + 1) then (1 : Int) else 0) = 0
    rw [hG]; have := Specie.Machines.DigestSpend.ot_seg (H := H) (b := b) (h := h) q 1 (by omega) x hx
    simp [this, hxop]
  have own : ∀ k : Fin 12, Specie.Machines.ColBuilder.col (3446 + k.val) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 1) = o.coin.owner k := by
    intro k
    rw [owner_latch _ _ _ (q * h) k.val k.isLt, hp0, c12x _ _ _ (q * h) k.val k.isLt hp0 hp1 hp2, e0 k]; ring
  have slt : ∀ k : Fin 12, Specie.Machines.ColBuilder.col (12 + k.val) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 1) = o.coin.salt k := by
    intro k
    rw [col_hi_row1' _ _ _ (q * h + 1) k.val k.isLt rp0 rp1 rp2, rp6, f8, f6, e1 k]; ring
  have hr : q * h + 1 < T := by omega
  have tag := hcw.tag (q * h + 1) hr
  have outer := hcw.outer (q * h + 1) hr
  have w3446 : Specie.Machines.LockAuth.word (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (q * h + 1) 3446 = o.coin.owner := by
    funext k; exact own k
  have w12 : Specie.Machines.LockAuth.word (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (q * h + 1) 12 = o.coin.salt := by
    funext k; exact slt k
  rw [w3446] at tag
  rw [tag, w12] at outer
  funext k
  have := congrFun outer k
  simp only [Specie.Machines.LockAuth.word] at this
  rw [← this]
  exact (unb3407 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 1) k.val k.isLt).symm

end Specie.Block.DigWords.ChangeWord



set_option maxHeartbeats 4000000

namespace Specie.Block.DigWords.HostRows

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxLatch Specie.Block.TxExact Specie.Block.AcbRows3
open Specie.Block.DigWords.EventRows Specie.Block.DigWords.SegmentFacts Specie.Block.DigWords.FoldFlags Specie.Block.DigWords.SegmentWord Specie.Block.DigWords.Accumulator

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- `HOSTW` at a row of segment `q`: the next segment is a lock or register tail. -/
theorem hostw_row (hpl : PlaceRec (segSpecsOf H b) h s) (hh : 0 < h) (q x : Nat) (hx : x < h) :
    frOf (witOf s) wired (q * h + x) 5422
      = (match (segSpecsOf H b)[q + 1]? with | some y => (if y.op = 3 ∨ y.op = 5 then 1 else 0) | none => 0) := by
  rw [Specie.Machines.WitnessOf.at_5422]
  show (if s.pHOSTW _ then (1 : Int) else 0) = _
  rw [hpl.host]
  have hd : (q * h + x) / h = q := Specie.Machines.SlotBits.seg_div h q x hx
  have hd' : (q + 1) * h / h = q + 1 := Nat.mul_div_cancel _ hh
  unfold hostAt otOf
  rw [hd, hd']
  cases hy : (segSpecsOf H b)[q + 1]? with
  | none => simp [hy]
  | some y => simp [hy]

/-- The tx-version flag `SRGTX` at any row of a transaction's segment. -/
theorem srg_row (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3)) (hh : 0 < h) (q x : Nat) (hx : x < h)
    (y : OpSpec) (hy : (segSpecsOf H b)[q]? = some y) (hy4 : y.op ≠ 4) (i : Nat) (tx : Tx Sig) (hyt : y.txi = i + 1) (htx : b.txs[i]? = some tx) :
    frOf (witOf s) wired (q * h + x) 4380 = if tx.kind.version = 3 then 1 else 0 := by
  have hdv : (q * h + x) / h = q := Specie.Machines.SlotBits.seg_div h q x hx
  have hver : txVersionOf (segSpecsOf H b) h b (q * h + x) = some tx.kind.version := by
    unfold txVersionOf
    rw [hdv, hy]
    simp only [hyt, Nat.add_sub_cancel, htx]
    rw [if_pos ⟨by omega, hy4⟩]
    simp
  show (if s.pSRGTX _ then (1 : Int) else 0) = _
  rw [hS3]; simp [hver]

/-- The tail segment right after a transaction's last output: its spec and recorded tuple. -/
theorem tail_info (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length) (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx)
    (hlen : tx.inputs.length + tx.outputs.length < (blk H b i).length) :
    ∃ y : OpSpec, (segSpecsOf H b)[startOf H b i + (tx.inputs.length + tx.outputs.length - 1) + 1]? = some y ∧ y.txi = i + 1 ∧ (y.op = 3 ∨ y.op = 5)
      ∧ (∀ a cidO mc, tx.kind = .lock a cidO mc →
          (commitCoins H b)[startOf H b i + (tx.inputs.length + tx.outputs.length - 1) + 1]? = some (some (amountWord a, mc, cidO.chainId)))
      ∧ (∀ cid p, tx.kind = .register cid p →
          (commitCoins H b)[startOf H b i + (tx.inputs.length + tx.outputs.length - 1) + 1]? = some (some (cid, cid, Specie.Machines.LockAuth.ZERO))) := by
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  obtain ⟨h1', h2'⟩ := hsh tx (List.mem_of_getElem? htx)
  have e : startOf H b i + (tx.inputs.length + tx.outputs.length - 1) + 1 = startOf H b i + (tx.inputs.length + tx.outputs.length) := by omega
  rw [e]
  obtain ⟨y, hy, hyt, -, -, hy3⟩ := seg_spec (H := H) (b := b) i tx htx (tx.inputs.length + tx.outputs.length) hlen
  have hcoin := coin_at_block H b i (tx.inputs.length + tx.outputs.length) hi (by rw [blkC_len H b i]; exact hlen)
  refine ⟨y, hy, hyt, hy3 le_rfl, ?_, ?_⟩
  · intro a cidO mc hk
    have hbc : (blkC b i)[tx.inputs.length + tx.outputs.length]? = some (some (amountWord a, mc, cidO.chainId)) := by
      unfold blkC; rw [htx]; simp only []; rw [hk]; simp only []
      rw [get_tail0 _ _ _ (tx.inputs.length + tx.outputs.length) (by simp)]; simp
    unfold startOf; rw [hcoin, hbc]
  · intro cid p hk
    have hbc : (blkC b i)[tx.inputs.length + tx.outputs.length]? = some (some (cid, cid, Specie.Machines.LockAuth.ZERO)) := by
      unfold blkC; rw [htx]; simp only []; rw [hk]; simp only []
      rw [get_tail0 _ _ _ (tx.inputs.length + tx.outputs.length) (by simp)]; simp
    unfold startOf; rw [hcoin, hbc]

end Specie.Block.DigWords.HostRows


set_option maxRecDepth 100000

set_option maxHeartbeats 4000000

namespace Specie.Block.DigWords.HostRowsEval

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxLatch Specie.Block.TxExact Specie.Block.AcbRows3
open Specie.Block.DigWords.EventRows Specie.Block.DigWords.SegmentFacts Specie.Block.DigWords.FoldFlags Specie.Block.DigWords.SegmentWord Specie.Block.DigWords.Accumulator Specie.Block.DigWords.HostRows

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- `c4379` on rows 2..4 of a segment is `HOSTW` times the row selector. -/
theorem c4379_host {fr : Nat → Specie.Machines.ColBuilder.Row} (hh5 : 5 ≤ h) (q x : Nat) (hx : 2 ≤ x ∧ x ≤ 4) (hq : q < segs) :
    Specie.Machines.ColBuilder.c4379 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + x)
      = fr (q * h + x) 5422 * ((if x = 2 then 1 else 0) + (if x = 2 then 0 else 1) * (1 - fr (q * h + x) 4380)) := by
  have hmod : (q * h + x) % h = x := by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hlt : q * h + x < segs * h := by
    have : (q + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hq
    rw [Nat.succ_mul] at this; omega
  simp only [Specie.Machines.ColBuilder.c4379, Specie.Machines.EnvOf.pp_40, Specie.Machines.EnvOf.pp_41, Specie.Machines.EnvOf.pp_42, hmod]
  rcases hx with ⟨h2, h4⟩
  interval_cases x <;> simp [hlt, hh5]

/-- The CPERM word on a host row whose event fires is the `lkwOf` lane. -/
theorem host_lane (hcp : s.dCPERM = lkwOf h (inoOf H b h rest)) (q x : Nat) (hx : 2 ≤ x ∧ x ≤ 4) (hh5 : 5 ≤ h) (hq : q < segs)
    (hev : Specie.Machines.ColBuilder.c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + x) = 1) (i : Nat) (hi : i < 12) :
    Specie.Machines.ColBuilder.col (3431 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + x)
      = lkwOf h (inoOf H b h rest) (q * h + x) i := by
  have hp1 : (Specie.Machines.LayoutJoint.ppAll segs h n) (q * h + x) 1 = 0 := by
    have hmod : (q * h + x) % h = x := by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
    rw [Specie.Machines.EnvOf.pp_1, if_neg]; rintro ⟨-, h1⟩; omega
  rw [Specie.Block.BridgeWeldRows.cperm_slf _ _ _ _ i hi hp1, hev, Specie.Block.BridgeWeldRows.frOf_cperm _ _ _ _ hi, one_mul, ← hcp]
  rfl

/-- Host rows of the last output segment fire on `HOSTW * selector`; `SRGTX` marks register. -/
theorem host_flags (F : RecFacts H b T segs h n s wired pub rest) (hpl : PlaceRec (segSpecsOf H b) h s)
    (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3))
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (x : Nat) (hx : 2 ≤ x ∧ x ≤ 4) :
    let q := startOf H b i + (tx.inputs.length + tx.outputs.length - 1)
    Specie.Machines.ColBuilder.c3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + x)
        = Specie.Machines.ColBuilder.c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + x)
      ∧ Specie.Machines.ColBuilder.c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + x)
        = (match (segSpecsOf H b)[q + 1]? with | some y => (if y.op = 3 ∨ y.op = 5 then 1 else 0) | none => 0)
          * ((if x = 2 then 1 else 0) + (if x = 2 then 0 else 1) * (1 - (if tx.kind.version = 3 then 1 else 0))) := by
  intro q
  have hh := F.hh
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  obtain ⟨h1', h2'⟩ := hsh tx (List.mem_of_getElem? htx)
  have hlen : tx.inputs.length + tx.outputs.length - 1 < (blk H b i).length := by rw [blk_parts H b i tx htx]; simp; omega
  have hq : q < segs := pos_lt_segs F i _ hi hlen
  obtain ⟨y1, hy1, hyt1, -, hout, -⟩ := seg_spec (H := H) (b := b) i tx htx (tx.inputs.length + tx.outputs.length - 1) hlen
  have hop1 : y1.op = 1 := hout (by omega) (by omega)
  have f4380 := srg_row (wired := wired) hS3 (by omega) q x (by omega) y1 hy1 (by omega) i tx hyt1 htx
  have f5422 := hostw_row (wired := wired) hpl (by omega) q x (by omega)
  have e1 := c4379_host (fr := frOf (witOf s) wired) (pub := pub) (n := n) (h := h) (segs := segs) (by omega) q x hx hq
  have e2 := Specie.Block.DigWords.EventRows.c3443_host (fr := frOf (witOf s) wired) (pub := pub) (n := n) (h := h) (segs := segs) (by omega) q x hx hq
  refine ⟨by rw [e1, e2], ?_⟩
  rw [e1, f4380]
  exact congrArg (· * _) f5422

/-- The host rows read the tail coin tuple: row 2 owner, row 3 salt, row 4 amount word. -/
theorem lk_rows (hh : 5 ≤ h) (q : Nat) {aw ow sl : Specie.Machines.LockAuth.Word}
    (hc : (commitCoins H b)[q + 1]? = some (some (aw, ow, sl))) (k : Nat) (hk : k < 12) :
    lkwOf h (inoOf H b h rest) (q * h + 2) k = wlimb ow k
    ∧ lkwOf h (inoOf H b h rest) (q * h + 3) k = wlimb sl k
    ∧ lkwOf h (inoOf H b h rest) (q * h + 4) k = wlimb aw k := by
  have hm : ∀ x, x < h → (q * h + x) % h = x := fun x hx => by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hx
  have hd : ∀ x, x < h → (q * h + x) / h = q := fun x hx => Specie.Machines.SlotBits.seg_div h q x hx
  have hq0 : (q + 1) * h % h = 0 := Nat.mul_mod_left _ _
  have hq1 : ((q + 1) * h + 1) % h = 1 := by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hqd0 : (q + 1) * h / h = q + 1 := Nat.mul_div_cancel _ (by omega)
  have hqd1 : ((q + 1) * h + 1) / h = q + 1 := by
    have := Specie.Machines.SlotBits.seg_div h (q + 1) 1 (by omega); simpa using this
  have hl : k < 12 := hk
  refine ⟨?_, ?_, ?_⟩
  · unfold lkwOf; rw [hm 2 (by omega), hd 2 (by omega), if_pos rfl]
    unfold inoOf; rw [hqd0, hc, hq0]; simp [wlimb, hl, show ¬ (12 + k < 12) by omega, show 12 + k < 24 by omega]
  · unfold lkwOf; rw [hm 3 (by omega), hd 3 (by omega), if_neg (by omega), if_pos rfl]
    unfold inoOf; rw [hqd1, hc, hq1]; simp [wlimb, hl, show ¬ (12 + k < 12) by omega, show 12 + k < 24 by omega, show (1:Nat) ≠ 0 from by omega]
  · unfold lkwOf; rw [hm 4 (by omega), hd 4 (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    unfold inoOf; rw [hqd0, hc, hq0]; simp [wlimb, hl]

/-- A lock transaction fires all three host rows, folding mint, chain id and amount word. -/
theorem host_lock (F : RecFacts H b T segs h n s wired pub rest) (hpl : PlaceRec (segSpecsOf H b) h s)
    (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3))
    (hcp : s.dCPERM = lkwOf h (inoOf H b h rest))
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (a : Int) (cidO : MintOpening) (mc : Specie.Machines.LockAuth.Word) (hk : tx.kind = .lock a cidO mc) :
    let q := startOf H b i + (tx.inputs.length + tx.outputs.length - 1)
    (∀ x, 2 ≤ x → x ≤ 4 → Specie.Machines.ColBuilder.c3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + x) = 1)
    ∧ wd (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 2) 3431 = mc
    ∧ wd (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 3) 3431 = cidO.chainId
    ∧ wd (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 4) 3431 = amountWord a := by
  intro q
  have hh := F.hh
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  obtain ⟨h1', h2'⟩ := hsh tx (List.mem_of_getElem? htx)
  have hlen : tx.inputs.length + tx.outputs.length < (blk H b i).length := by rw [blk_parts H b i tx htx, hk]; simp
  have hlen' : tx.inputs.length + tx.outputs.length - 1 < (blk H b i).length := by omega
  have hq : q < segs := pos_lt_segs F i _ hi hlen'
  obtain ⟨y, hy, hyt, hy35, hlock, hreg⟩ := tail_info (H := H) (b := b) hsh i tx htx hlen
  have hc := hlock a cidO mc hk
  have ev : ∀ x, 2 ≤ x → x ≤ 4 → Specie.Machines.ColBuilder.c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + x) = 1
      ∧ Specie.Machines.ColBuilder.c3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + x) = 1 := by
    intro x hx2 hx4
    obtain ⟨e1, e2⟩ := host_flags F hpl hS3 hsh i tx htx x ⟨hx2, hx4⟩
    simp only [q] at e1 e2 ⊢
    rw [hy] at e2
    have hv : tx.kind.version = 2 := by rw [hk]; rfl
    have hp : (y.op = 3 ∨ y.op = 5) := hy35
    simp only [hp, if_true, hv, show (2:Nat) ≠ 3 by omega, if_false] at e2
    have e2' : Specie.Machines.ColBuilder.c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((startOf H b i + (tx.inputs.length + tx.outputs.length - 1)) * h + x) = 1 := by
      rw [e2]; by_cases hx : x = 2 <;> simp [hx]
    exact ⟨e2', by rw [e1]; exact e2'⟩
  refine ⟨fun x h2 h4 => (ev x h2 h4).2, ?_, ?_, ?_⟩
  · funext k
    show Specie.Machines.ColBuilder.col (3431 + k.val) _ _ _ _ = _
    rw [host_lane hcp q 2 ⟨le_refl _, by omega⟩ (by omega) hq (ev 2 le_rfl (by omega)).1 k.val k.isLt, (lk_rows (rest := rest) (by omega) q hc k.val k.isLt).1]
    simp [wlimb, k.isLt]
  · funext k
    show Specie.Machines.ColBuilder.col (3431 + k.val) _ _ _ _ = _
    rw [host_lane hcp q 3 ⟨by omega, by omega⟩ (by omega) hq (ev 3 (by omega) (by omega)).1 k.val k.isLt, (lk_rows (rest := rest) (by omega) q hc k.val k.isLt).2.1]
    simp [wlimb, k.isLt]
  · funext k
    show Specie.Machines.ColBuilder.col (3431 + k.val) _ _ _ _ = _
    rw [host_lane hcp q 4 ⟨by omega, by omega⟩ (by omega) hq (ev 4 (by omega) (by omega)).1 k.val k.isLt, (lk_rows (rest := rest) (by omega) q hc k.val k.isLt).2.2]
    simp [wlimb, k.isLt]

/-- A register transaction fires only row 2, folding the chain id. -/
theorem host_reg (F : RecFacts H b T segs h n s wired pub rest) (hpl : PlaceRec (segSpecsOf H b) h s)
    (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3))
    (hcp : s.dCPERM = lkwOf h (inoOf H b h rest))
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (cid : Specie.Machines.LockAuth.Word) (p : RegParams) (hk : tx.kind = .register cid p) :
    let q := startOf H b i + (tx.inputs.length + tx.outputs.length - 1)
    Specie.Machines.ColBuilder.c3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 2) = 1
    ∧ Specie.Machines.ColBuilder.c3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 3) = 0
    ∧ Specie.Machines.ColBuilder.c3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 4) = 0
    ∧ wd (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 2) 3431 = cid := by
  intro q
  have hh := F.hh
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  obtain ⟨h1', h2'⟩ := hsh tx (List.mem_of_getElem? htx)
  have hlen : tx.inputs.length + tx.outputs.length < (blk H b i).length := by rw [blk_parts H b i tx htx, hk]; simp
  obtain ⟨y, hy, hyt, hy35, hlock, hreg⟩ := tail_info (H := H) (b := b) hsh i tx htx hlen
  have hc := hreg cid p hk
  have hlen' : tx.inputs.length + tx.outputs.length - 1 < (blk H b i).length := by omega
  have hq : q < segs := pos_lt_segs F i _ hi hlen'
  have ev : ∀ x, 2 ≤ x → x ≤ 4 → Specie.Machines.ColBuilder.c3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + x) = (if x = 2 then 1 else 0)
      ∧ Specie.Machines.ColBuilder.c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + x) = (if x = 2 then 1 else 0) := by
    intro x hx2 hx4
    obtain ⟨e1, e2⟩ := host_flags F hpl hS3 hsh i tx htx x ⟨hx2, hx4⟩
    simp only [q] at e1 e2 ⊢
    rw [hy] at e2
    have hv : tx.kind.version = 3 := by rw [hk]; rfl
    have hp : (y.op = 3 ∨ y.op = 5) := hy35
    simp only [hp, if_true, hv] at e2
    have e2' : Specie.Machines.ColBuilder.c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((startOf H b i + (tx.inputs.length + tx.outputs.length - 1)) * h + x) = (if x = 2 then 1 else 0) := by
      rw [e2]; by_cases hx : x = 2 <;> simp [hx]
    exact ⟨by rw [e1]; exact e2', e2'⟩
  refine ⟨(ev 2 le_rfl (by omega)).1.trans (by simp), (ev 3 (by omega) (by omega)).1.trans (by simp), (ev 4 (by omega) (by omega)).1.trans (by simp), ?_⟩
  funext k
  show Specie.Machines.ColBuilder.col (3431 + k.val) _ _ _ _ = _
  rw [host_lane hcp q 2 ⟨le_refl _, by omega⟩ (by omega) hq (by rw [(ev 2 le_rfl (by omega)).2]; simp) k.val k.isLt, (lk_rows (rest := rest) (by omega) q hc k.val k.isLt).1]
  simp [wlimb, k.isLt]

/-- A spend transaction fires no host row. -/
theorem host_spend (F : RecFacts H b T segs h n s wired pub rest) (hpl : PlaceRec (segSpecsOf H b) h s)
    (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3))
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (hk : tx.kind = .spend) (x : Nat) (hx : 2 ≤ x ∧ x ≤ 4) :
    let q := startOf H b i + (tx.inputs.length + tx.outputs.length - 1)
    Specie.Machines.ColBuilder.c3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + x) = 0 := by
  intro q
  obtain ⟨e1, e2⟩ := host_flags F hpl hS3 hsh i tx htx x hx
  simp only [q] at e1 e2 ⊢
  obtain ⟨h1', h2'⟩ := hsh tx (List.mem_of_getElem? htx)
  have hlen : (blk H b i).length = tx.inputs.length + tx.outputs.length := by rw [blk_parts H b i tx htx, hk]; simp
  have hab := after_block (H := H) hsh i tx htx
  rw [hlen] at hab
  have e3 : startOf H b i + (tx.inputs.length + tx.outputs.length - 1) + 1 = startOf H b i + (tx.inputs.length + tx.outputs.length) := by omega
  rw [e3] at e2
  rw [e1, e2]
  rcases hab with hn | ⟨y, hy, hy04⟩
  · rw [hn]; simp
  · rw [hy]; rcases hy04 with h0 | h4
    · simp [h0]
    · simp [h4]

end Specie.Block.DigWords.HostRowsEval



set_option maxHeartbeats 4000000

namespace Specie.Block.DigWords.TxFold

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxLatch Specie.Block.TxExact Specie.Block.AcbRows3
open Specie.Block.DigWords.EventRows Specie.Block.DigWords.SegmentFacts Specie.Block.DigWords.FoldFlags Specie.Block.DigWords.SegmentWord Specie.Block.DigWords.Accumulator Specie.Block.DigWords.HostRows Specie.Block.DigWords.HostRowsEval Specie.Block.DigWords.SegmentStep

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- The segment before a transaction's first position is not a delete. -/
theorem prev_nodel (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length) (hcb : 1 ≤ b.coinbase.length)
    (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) :
    1 ≤ startOf H b i ∧ ∃ y : OpSpec, (segSpecsOf H b)[startOf H b i - 1]? = some y ∧ y.op ≠ 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hl : 1 ≤ (cbmat H b).length := by simp [cbmat]; omega
    have e : startOf H b 0 = (cbmat H b).length := by unfold startOf; simp
    rw [e]
    refine ⟨hl, ?_⟩
    obtain ⟨y, hy⟩ : ∃ y, (cbmat H b)[(cbmat H b).length - 1]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    refine ⟨y, ?_, cbmat_nodel H b y (List.mem_of_getElem? hy)⟩
    rw [segSpecs_eq, List.append_assoc, List.getElem?_append_left (by omega)]
    exact hy
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hk : k < b.txs.length := by have := (List.getElem?_eq_some_iff.1 htx).1; omega
    obtain ⟨txk, htxk⟩ : ∃ t, b.txs[k]? = some t := ⟨_, List.getElem?_eq_getElem hk⟩
    obtain ⟨h1, h2⟩ := hsh txk (List.mem_of_getElem? htxk)
    have hpar := blk_parts H b k txk htxk
    have hlen : (blk H b k).length = txk.inputs.length + txk.outputs.length ∨ (blk H b k).length = txk.inputs.length + txk.outputs.length + 1 := by
      rw [hpar]; cases txk.kind <;> simp <;> omega
    have hl : 1 ≤ (blk H b k).length := by omega
    rw [startOf_succ]
    refine ⟨by omega, ?_⟩
    obtain ⟨x, hx, -, -, hout, htail⟩ := seg_spec (H := H) (b := b) k txk htxk ((blk H b k).length - 1) (by omega)
    refine ⟨x, ?_, ?_⟩
    · rw [show startOf H b k + (blk H b k).length - 1 = startOf H b k + ((blk H b k).length - 1) by omega]; exact hx
    · by_cases hc : (blk H b k).length - 1 < txk.inputs.length + txk.outputs.length
      · have := hout (by omega) hc; omega
      · have := htail (by omega); omega

/-- A transaction's first position is a first-delete segment. -/
theorem first_del (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length) (hcb : 1 ≤ b.coinbase.length)
    (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) :
    firstDelAt (segSpecsOf H b) (startOf H b i) = true ∧ ∃ sp : OpSpec, (segSpecsOf H b)[startOf H b i]? = some sp ∧ sp.op = 0 ∧ sp.txi = i + 1 := by
  obtain ⟨hs1, y, hy, hy0⟩ := prev_nodel hsh hcb i tx htx
  obtain ⟨h1, h2⟩ := hsh tx (List.mem_of_getElem? htx)
  have hlen : 0 < (blk H b i).length := by rw [blk_parts H b i tx htx]; simp; omega
  obtain ⟨x, hx, hxt, h0, -, -⟩ := seg_spec (H := H) (b := b) i tx htx 0 hlen
  have hop : x.op = 0 := h0 (by omega)
  rw [Nat.add_zero] at hx
  refine ⟨?_, x, hx, hop, hxt⟩
  obtain ⟨p, hp⟩ : ∃ p, startOf H b i = p + 1 := ⟨startOf H b i - 1, (Nat.sub_add_cancel hs1).symm⟩
  rw [hp] at hx hy ⊢
  unfold firstDelAt
  rw [hx]
  simp only [Nat.add_sub_cancel] at hy
  simp [hop, hy, hy0]

end Specie.Block.DigWords.TxFold



set_option maxHeartbeats 4000000

namespace Specie.Block.DigWords.RowOneAndNoReset

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxLatch Specie.Block.TxExact Specie.Block.AcbRows3
open Specie.Block.DigWords.EventRows Specie.Block.DigWords.SegmentFacts Specie.Block.DigWords.FoldFlags Specie.Block.DigWords.SegmentWord Specie.Block.DigWords.Accumulator Specie.Block.DigWords.HostRows Specie.Block.DigWords.HostRowsEval Specie.Block.DigWords.SegmentStep Specie.Block.DigWords.TxFold

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- Digest-fold word on row 1 of position `t`: the commit leaf, or the change word on the last output. -/
theorem word_row1_val (F : RecFacts H b T segs h n s wired pub rest) (hpl : PlaceRec (segSpecsOf H b) h s)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (t : Nat) (ht : t < tx.inputs.length + tx.outputs.length) :
    wd (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((startOf H b i + t) * h + 1) 3431
      = if t + 1 = tx.inputs.length + tx.outputs.length
        then (fun k : Fin 12 => frOf (witOf s) wired ((startOf H b i + t) * h + 1) (3407 + k.val))
        else (fun k : Fin 12 => frOf (witOf s) wired ((startOf H b i + t) * h + 1) (263 + k.val)) := by
  have hh := F.hh
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  have hblk : tx.inputs.length + tx.outputs.length ≤ (blk H b i).length := by rw [blk_parts H b i tx htx]; simp
  have hq := pos_lt_segs F i t hi (by omega)
  have f := fold_row1 F hpl hsh i tx htx t (by omega)
  have g := c3445_row1 F hpl hsh i tx htx t ht
  have c4 := (row1_flags F F.hp hpl (startOf H b i + t) hq).1
  rw [if_pos ht] at f
  funext k
  show Specie.Machines.ColBuilder.col (3431 + k.val) _ _ _ _ = _
  rw [c3431_lane _ _ _ _ k.val k.isLt, f, c4, g]
  by_cases hl : t + 1 = tx.inputs.length + tx.outputs.length
  · simp [hl]
  · simp [hl]

/-- The change word of the last output, in the protocol's terms. -/
theorem word_row1 (F : RecFacts H b T segs h n s wired pub rest) (hpl : PlaceRec (segSpecsOf H b) h s)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length) (hT : segs * h < T)
    (hcw : Specie.V1.CwPermFaithful (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Poseidon2.PZ)
    (Q : Params) (hlot : lastOutTag Q = Specie.Machines.LockAuth.lastOutW)
    (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (t : Nat) (ht : t < tx.inputs.length + tx.outputs.length) :
    (signedWords Q H tx)[t]? = some (wd (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((startOf H b i + t) * h + 1) 3431) := by
  have hh := F.hh
  obtain ⟨h1', h2'⟩ := hsh tx (List.mem_of_getElem? htx)
  rw [word_row1_val F hpl hsh i tx htx t ht]
  obtain ⟨c, hcin, hcout, hleaf⟩ := leaf_pos F hsh i tx htx t ht
  unfold signedWords
  have hA : (tx.inputs.map (fun i => commit H i.coin)).length = tx.inputs.length := by simp
  have hB : (tx.outputs.dropLast.map (fun o => commit H o.coin)).length = tx.outputs.length - 1 := by simp
  simp only [List.append_assoc]
  by_cases hin : t < tx.inputs.length
  · have hc := hcin hin
    obtain ⟨inp, hinp⟩ : ∃ inp, tx.inputs[t]? = some inp := ⟨_, List.getElem?_eq_getElem hin⟩
    rw [hinp] at hc
    simp only [Option.map_some, Option.some.injEq] at hc
    rw [if_neg (by omega), hleaf, ← hc]
    rw [List.getElem?_append_left (by rw [hA]; exact hin)]
    simp [hinp]
  · have hc := hcout (by omega)
    have hj : t - tx.inputs.length < tx.outputs.length := by omega
    obtain ⟨o, ho⟩ : ∃ o, tx.outputs[t - tx.inputs.length]? = some o := ⟨_, List.getElem?_eq_getElem hj⟩
    rw [ho] at hc
    simp only [Option.map_some, Option.some.injEq] at hc
    rw [List.getElem?_append_right (by rw [hA]; omega), hA]
    by_cases hl : t + 1 = tx.inputs.length + tx.outputs.length
    · rw [if_pos hl]
      have hlast : tx.outputs[tx.outputs.length - 1]? = some o := by
        have : t - tx.inputs.length = tx.outputs.length - 1 := by omega
        rw [← this]; exact ho
      have hcl := Specie.Block.DigWords.ChangeWord.cw_last F hpl hsh hT hcw i tx htx o hlast
      have e : startOf H b i + (tx.inputs.length + tx.outputs.length - 1) = startOf H b i + t := by omega
      rw [e] at hcl
      rw [hcl]
      have hg : tx.outputs.getLast? = some o := by rw [List.getLast?_eq_getElem?]; exact hlast
      rw [List.getElem?_append_right (by rw [hB]; omega), hB, show t - tx.inputs.length - (tx.outputs.length - 1) = 0 by omega, hg]
      simp [changeWord, hlot, F.hHP]
    · rw [if_neg hl, hleaf, ← hc]
      rw [List.getElem?_append_left (by rw [hB]; omega)]
      rw [List.getElem?_map, List.dropLast_eq_take, List.getElem?_take_of_lt (by omega), ho]
      simp

/-- The host rows of an inner position (successor is an input or output of the same tx) fire nothing. -/
theorem host_inner (F : RecFacts H b T segs h n s wired pub rest) (hpl : PlaceRec (segSpecsOf H b) h s)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (t : Nat) (ht : t + 1 < tx.inputs.length + tx.outputs.length)
    (x : Nat) (hx : 2 ≤ x ∧ x ≤ 4) :
    Specie.Machines.ColBuilder.c3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((startOf H b i + t) * h + x) = 0 := by
  have hh := F.hh
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  have hblk : tx.inputs.length + tx.outputs.length ≤ (blk H b i).length := by rw [blk_parts H b i tx htx]; simp
  have hq := pos_lt_segs F i t hi (by omega)
  rw [Specie.Block.DigWords.EventRows.c3443_host (by omega) _ x hx hq, hostw_row (wired := wired) hpl (by omega) _ x (by omega)]
  obtain ⟨y, hy, -, h0, h1, -⟩ := seg_spec (H := H) (b := b) i tx htx (t + 1) (by omega)
  have hop : y.op = 0 ∨ y.op = 1 := by
    by_cases hin : t + 1 < tx.inputs.length
    · exact Or.inl (h0 hin)
    · exact Or.inr (h1 (by omega) ht)
  have e : startOf H b i + t + 1 = startOf H b i + (t + 1) := by omega
  rw [e, hy]
  rcases hop with h | h <;> simp [h]

/-- Inside a transaction's block no segment after the first resets the accumulator. -/
theorem no_reset (F : RecFacts H b T segs h n s wired pub rest) (q : Nat) (hq : q + 1 < segs)
    (hR : dS (segSpecsOf H b) (q + 1) * (1 - dS (segSpecsOf H b) q) = 0) :
    ∀ r, q * h + 2 ≤ r → r ≤ (q + 1) * h + 1 →
      Specie.Machines.ColBuilder.c3444 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 := by
  have hh := F.hh
  intro r h1 h2
  rw [c3444_val (frOf (witOf s) wired) pub segs h n (by omega) (dS (segSpecsOf H b)) (fun rr _ => d_row F rr)]
  by_cases hc : r % h = 1 ∧ r < segs * h
  · rw [if_pos hc]
    have hr : r = (q + 1) * h + 1 := by
      have e1 : (q + 1) * h = q * h + h := by rw [Nat.succ_mul]
      obtain ⟨k, hk⟩ : ∃ k, r = q * h + k := ⟨r - q * h, by omega⟩
      have hk2 : 2 ≤ k ∧ k ≤ h + 1 := by omega
      by_cases kh : k < h
      · have : r % h = k := by rw [hk, Nat.mul_comm q h, Nat.mul_add_mod, Nat.mod_eq_of_lt kh]
        omega
      · by_cases kk : k = h
        · have : r % h = 0 := by rw [hk, kk, ← e1, Nat.mul_comm]; simp
          omega
        · omega
    have hd : r / h = q + 1 := by
      rw [hr, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
    rw [hd]
    simpa using hR
  · rw [if_neg hc]

/-- The segment-level delete bit along a block: a delete exactly on the inputs. -/
theorem dS_block (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (t : Nat) (ht : t < (blk H b i).length) :
    dS (segSpecsOf H b) (startOf H b i + t) = if t < tx.inputs.length then 1 else 0 := by
  obtain ⟨y, hy, -, h0, h1, h3⟩ := seg_spec (H := H) (b := b) i tx htx t ht
  unfold dS
  rw [hy]
  by_cases hin : t < tx.inputs.length
  · simp [h0 hin, hin]
  · rw [if_neg hin]
    have : y.op ≠ 0 := by
      by_cases ho : t < tx.inputs.length + tx.outputs.length
      · have := h1 (by omega) ho; omega
      · have := h3 (by omega); omega
    simp [this]

end Specie.Block.DigWords.RowOneAndNoReset



set_option maxHeartbeats 4000000

namespace Specie.Block.DigWords.IsDig

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxLatch Specie.Block.TxExact Specie.Block.AcbRows3
open Specie.Block.DigWords.EventRows Specie.Block.DigWords.SegmentFacts Specie.Block.DigWords.FoldFlags Specie.Block.DigWords.SegmentWord Specie.Block.DigWords.Accumulator Specie.Block.DigWords.HostRows Specie.Block.DigWords.HostRowsEval Specie.Block.DigWords.SegmentStep Specie.Block.DigWords.TxFold Specie.Block.DigWords.RowOneAndNoReset

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- One row after a fold row whose event fires, the accumulator is the perm output, reset flag aside. -/
theorem acc_row_fire {fr pp : Nat → Specie.Machines.ColBuilder.Row} {Tb : Nat}
    (hdig : ∀ r, r < Tb → (fun i : Fin 12 => fr r (3192 + i.val)) = Specie.Poseidon2.PZ (wd fr pp pub r 2977) (wd fr pp pub r 3431))
    (r : Nat) (hr : r < Tb) (he : Specie.Machines.ColBuilder.c3443 fr pp pub r = 1) :
    wd fr pp pub (r + 1) 2989 = Specie.Poseidon2.PZ (wd fr pp pub r 2977) (wd fr pp pub r 3431) := by
  funext i
  have a := acc_next fr pp pub r i.val i.isLt
  have hp := congrFun (hdig r hr) i
  show Specie.Machines.ColBuilder.col (2989 + i.val) fr pp pub (r + 1) = _
  rw [a, he, ← hp]
  simp

/-- Every row of a real segment is below the trace length. -/
theorem row_le {segs h T : Nat} (hh : 19 ≤ h) (hT : segs * h < T) (p : Nat) (hp : p < segs) : p * h + 2 ≤ T := by
  have : (p + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hp
  rw [Nat.succ_mul] at this; omega

/-- Folding `take (t + 1)` of a list is one step past `take t`. -/
theorem foldl_take_succ (f : Specie.Machines.LockAuth.Word → Specie.Machines.LockAuth.Word → Specie.Machines.LockAuth.Word) (L : List Specie.Machines.LockAuth.Word)
    (a w : Specie.Machines.LockAuth.Word) (t : Nat) (hw : L[t]? = some w) :
    ((L.take (t + 1)).foldl f a) = f ((L.take t).foldl f a) w := by
  rw [List.take_succ, hw]
  simp [List.foldl_append]

/-- The signed words split as a body of `n_in + n_out` words and the tail words of the kind. -/
theorem signedWords_split (Q : Params) (tx : Tx Sig) (h2 : 1 ≤ tx.outputs.length) :
    ∃ X : List Specie.Machines.LockAuth.Word, X.length = tx.inputs.length + tx.outputs.length
      ∧ signedWords Q H tx = X ++ (match tx.kind with
          | .spend => []
          | .lock a cid mc => [mc, cid.chainId, amountWord a]
          | .register cid _ => [cid]) := by
  obtain ⟨o, ho⟩ : ∃ o, tx.outputs.getLast? = some o := by
    rcases hg : tx.outputs.getLast? with _ | o
    · rw [List.getLast?_eq_none_iff] at hg; rw [hg] at h2; simp at h2
    · exact ⟨o, rfl⟩
  refine ⟨tx.inputs.map (fun i => commit H i.coin) ++ tx.outputs.dropLast.map (fun o => commit H o.coin) ++ [changeWord Q H o.coin], ?_, ?_⟩
  · simp [List.length_dropLast]; omega
  · unfold signedWords; rw [ho]; simp only [List.append_assoc]; congr 1

/-- After position `t` of a transaction the accumulator is the fold of the first `t + 1` signed words. -/
theorem dig_body (F : RecFacts H b T segs h n s wired pub rest) (hpl : PlaceRec (segSpecsOf H b) h s)
    (hS2 : s.pSLKTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 2))
    (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3))
    (hw0 : s.dW0F = w0fOf b (segSpecsOf H b) h)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length) (hT : segs * h < T)
    (hcw : Specie.V1.CwPermFaithful (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Poseidon2.PZ)
    (hdig : ∀ r, r < T → (fun i : Fin 12 => frOf (witOf s) wired r (3192 + i.val))
        = Specie.Poseidon2.PZ (wd (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r 2977) (wd (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r 3431))
    (Q : Params) (height : Int) (hdom : Q.DOM_DIGEST = 1397773400)
    (hnet0 : pub 164 = lo16 Q.netId) (hnet1 : pub 165 = hi16 Q.netId) (hfork : Q.forkIdAt height = 0)
    (hlot : lastOutTag Q = Specie.Machines.LockAuth.lastOutW)
    (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) :
    ∀ t, t < tx.inputs.length + tx.outputs.length →
      wd (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((startOf H b i + t) * h + 2) 2989
        = ((signedWords Q H tx).take (t + 1)).foldl Specie.Poseidon2.PZ (seed Q height tx) := by
  have hh := F.hh
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  obtain ⟨h1', h2'⟩ := hsh tx (List.mem_of_getElem? htx)
  have hblk : tx.inputs.length + tx.outputs.length ≤ (blk H b i).length := by rw [blk_parts H b i tx htx]; simp
  intro t
  induction t with
  | zero =>
    intro ht
    obtain ⟨hfd, sp, hsp, hop, htxi⟩ := first_del hsh F.h1 i tx htx
    have hq : startOf H b i < segs := by simpa using pos_lt_segs F i 0 hi (by omega)
    simp only [Nat.add_zero]
    have f := fold_row1 F hpl hsh i tx htx 0 (by omega)
    rw [Nat.add_zero, if_pos (by omega)] at f
    have R := acc_row_fire (pub := pub) hdig (startOf H b i * h + 1) (lt_of_lt_of_le (by omega) (row_le hh hT (startOf H b i) hq)) f
    have sd := Specie.Block.DigSeed.digin_seed F hw0 hS2 hS3 (startOf H b i) hq hfd sp hsp hop i tx htxi htx Q height hdom hnet0 hnet1 hfork
    have w := word_row1 F hpl hsh hT hcw Q hlot i tx htx 0 (by omega)
    rw [Nat.add_zero] at w
    have sd' : wd (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (startOf H b i * h + 1) 2977 = seed Q height tx := sd
    have ft := foldl_take_succ Specie.Poseidon2.PZ (signedWords Q H tx) (seed Q height tx) _ 0 w
    simp only [List.take_zero, List.foldl_nil, Nat.add_zero] at ft R
    rw [ft, R, sd']

  | succ t ih =>
    intro ht
    have iht := ih (by omega)
    have hq := pos_lt_segs F i (t + 1) hi (by omega)
    have hq0 := pos_lt_segs F i t hi (by omega)
    have e : startOf H b i + t + 1 = startOf H b i + (t + 1) := by omega
    have hn1 : ∀ x, 2 ≤ x → x ≤ 4 → Specie.Machines.ColBuilder.c3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((startOf H b i + t) * h + x) = 0 :=
      fun x a c => host_inner F hpl hsh i tx htx t ht x ⟨a, c⟩
    have f1 := fold_row1 F hpl hsh i tx htx (t + 1) (by omega)
    rw [if_pos ht, ← e] at f1
    have hR : dS (segSpecsOf H b) (startOf H b i + t + 1) * (1 - dS (segSpecsOf H b) (startOf H b i + t)) = 0 := by
      rw [e, dS_block hsh i tx htx (t + 1) (by omega), dS_block hsh i tx htx t (by omega)]
      by_cases hin : t + 1 < tx.inputs.length
      · have : t < tx.inputs.length := by omega
        simp [hin, this]
      · simp [hin]
    have nr := no_reset F (startOf H b i + t) (by rw [e]; exact hq) hR
    have S := seg_step (hpp := rfl) (by omega) hdig (startOf H b i + t) (by rw [e]; exact hq) (by rw [e]; exact row_le hh hT _ hq) 1 0 0 0
      (hn1 2 le_rfl (by omega)) (hn1 3 (by omega) (by omega)) (hn1 4 (by omega) le_rfl) f1
      (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) nr
    have w := word_row1 F hpl hsh hT hcw Q hlot i tx htx (t + 1) ht
    rw [← e] at w
    rw [← e, S, iht, foldl_take_succ Specie.Poseidon2.PZ _ _ _ (t + 1) w]
    simp [ap]

/-- Everything the digest fold needs from the construction and the instantiation. -/
structure DigHyp (H : Prim) {Sig : Type} (b : Body Sig) (T segs h n : Nat) (s : SelData)
    (wired : Nat → Nat → Specie.Poseidon2.St) (pub : Specie.Machines.ColBuilder.Row) (rest : Nat → Nat → Int) (Q : Params) (height : Int) : Prop where
  F : RecFacts H b T segs h n s wired pub rest
  hpl : PlaceRec (segSpecsOf H b) h s
  hS2 : s.pSLKTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 2)
  hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3)
  hw0 : s.dW0F = w0fOf b (segSpecsOf H b) h
  hcp : s.dCPERM = lkwOf h (inoOf H b h rest)
  hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length
  hT : segs * h < T
  hcw : Specie.V1.CwPermFaithful (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Poseidon2.PZ
  hdig : ∀ r, r < T → (fun i : Fin 12 => frOf (witOf s) wired r (3192 + i.val))
        = Specie.Poseidon2.PZ (wd (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r 2977) (wd (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r 3431)
  hdom : Q.DOM_DIGEST = 1397773400
  hnet0 : pub 164 = lo16 Q.netId
  hnet1 : pub 165 = hi16 Q.netId
  hfork : Q.forkIdAt height = 0
  hlot : lastOutTag Q = Specie.Machines.LockAuth.lastOutW

/-- `dig` is the `PZ` fold. -/
theorem dig_eq (D : DigHyp H b T segs h n s wired pub rest Q height) (tx : Tx Sig) :
    dig Q height H tx = (signedWords Q H tx).foldl Specie.Poseidon2.PZ (seed Q height tx) := by
  unfold dig
  have : H.P = Specie.Poseidon2.PZ := funext fun x => funext fun y => D.F.hHP x y
  rw [this]

/-- For a spend, the accumulator on row 2 of its last output's segment is `dig`. -/
theorem dig_spend (D : DigHyp H b T segs h n s wired pub rest Q height)
    (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (hk : tx.kind = .spend) :
    wd (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((startOf H b i + (tx.inputs.length + tx.outputs.length - 1)) * h + 2) 2989
      = dig Q height H tx := by
  obtain ⟨h1', h2'⟩ := D.hsh tx (List.mem_of_getElem? htx)
  have B := dig_body D.F D.hpl D.hS2 D.hS3 D.hw0 D.hsh D.hT D.hcw D.hdig Q height D.hdom D.hnet0 D.hnet1 D.hfork D.hlot i tx htx
    (tx.inputs.length + tx.outputs.length - 1) (by omega)
  rw [B, dig_eq D]
  obtain ⟨X, hX, hL⟩ := signedWords_split (H := H) Q tx h2'
  rw [hk] at hL
  simp only [List.append_nil] at hL
  rw [hL, show tx.inputs.length + tx.outputs.length - 1 + 1 = X.length by omega, List.take_length]

/-- For a lock, after the three host rows the accumulator on row 2 of the tail segment is `dig`. -/
theorem dig_lock (D : DigHyp H b T segs h n s wired pub rest Q height)
    (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (a : Int) (cidO : MintOpening) (mc : Specie.Machines.LockAuth.Word)
    (hk : tx.kind = .lock a cidO mc) :
    wd (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((startOf H b i + (tx.inputs.length + tx.outputs.length)) * h + 2) 2989
      = dig Q height H tx := by
  have hh := D.F.hh
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  obtain ⟨h1', h2'⟩ := D.hsh tx (List.mem_of_getElem? htx)
  have hlen : tx.inputs.length + tx.outputs.length < (blk H b i).length := by rw [blk_parts H b i tx htx, hk]; simp
  have hq : startOf H b i + (tx.inputs.length + tx.outputs.length) < segs := pos_lt_segs D.F i _ hi hlen
  have e : startOf H b i + (tx.inputs.length + tx.outputs.length - 1) + 1 = startOf H b i + (tx.inputs.length + tx.outputs.length) := by omega
  have B := dig_body D.F D.hpl D.hS2 D.hS3 D.hw0 D.hsh D.hT D.hcw D.hdig Q height D.hdom D.hnet0 D.hnet1 D.hfork D.hlot i tx htx
    (tx.inputs.length + tx.outputs.length - 1) (by omega)
  obtain ⟨hf, w2, w3, w4⟩ := host_lock D.F D.hpl D.hS3 D.hcp D.hsh i tx htx a cidO mc hk
  have f1 := fold_row1 D.F D.hpl D.hsh i tx htx (tx.inputs.length + tx.outputs.length) hlen
  rw [if_neg (by omega), ← e] at f1
  have hR : dS (segSpecsOf H b) (startOf H b i + (tx.inputs.length + tx.outputs.length - 1) + 1)
      * (1 - dS (segSpecsOf H b) (startOf H b i + (tx.inputs.length + tx.outputs.length - 1))) = 0 := by
    rw [e, dS_block D.hsh i tx htx _ hlen]; simp
  have nr := no_reset D.F (startOf H b i + (tx.inputs.length + tx.outputs.length - 1)) (by rw [e]; exact hq) hR
  have S := seg_step (hpp := rfl) (by omega) D.hdig (startOf H b i + (tx.inputs.length + tx.outputs.length - 1)) (by rw [e]; exact hq) (by rw [e]; exact row_le hh D.hT _ hq) 0 1 1 1
    (hf 2 le_rfl (by omega)) (hf 3 (by omega) (by omega)) (hf 4 (by omega) le_rfl) f1
    (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) nr
  rw [← e, S, w2, w3, w4, B, dig_eq D]
  obtain ⟨X, hX, hL⟩ := signedWords_split (H := H) Q tx h2'
  rw [hk] at hL
  simp only [] at hL
  rw [hL, show tx.inputs.length + tx.outputs.length - 1 + 1 = X.length by omega, List.take_left' rfl]
  simp [ap, List.foldl_append]

/-- For a register, the accumulator on row 2 of the tail segment is `dig`. -/
theorem dig_reg (D : DigHyp H b T segs h n s wired pub rest Q height)
    (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (cid : Specie.Machines.LockAuth.Word) (p : RegParams)
    (hk : tx.kind = .register cid p) :
    wd (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((startOf H b i + (tx.inputs.length + tx.outputs.length)) * h + 2) 2989
      = dig Q height H tx := by
  have hh := D.F.hh
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  obtain ⟨h1', h2'⟩ := D.hsh tx (List.mem_of_getElem? htx)
  have hlen : tx.inputs.length + tx.outputs.length < (blk H b i).length := by rw [blk_parts H b i tx htx, hk]; simp
  have hq : startOf H b i + (tx.inputs.length + tx.outputs.length) < segs := pos_lt_segs D.F i _ hi hlen
  have e : startOf H b i + (tx.inputs.length + tx.outputs.length - 1) + 1 = startOf H b i + (tx.inputs.length + tx.outputs.length) := by omega
  have B := dig_body D.F D.hpl D.hS2 D.hS3 D.hw0 D.hsh D.hT D.hcw D.hdig Q height D.hdom D.hnet0 D.hnet1 D.hfork D.hlot i tx htx
    (tx.inputs.length + tx.outputs.length - 1) (by omega)
  obtain ⟨hf2, hf3, hf4, w2⟩ := host_reg D.F D.hpl D.hS3 D.hcp D.hsh i tx htx cid p hk
  have f1 := fold_row1 D.F D.hpl D.hsh i tx htx (tx.inputs.length + tx.outputs.length) hlen
  rw [if_neg (by omega), ← e] at f1
  have hR : dS (segSpecsOf H b) (startOf H b i + (tx.inputs.length + tx.outputs.length - 1) + 1)
      * (1 - dS (segSpecsOf H b) (startOf H b i + (tx.inputs.length + tx.outputs.length - 1))) = 0 := by
    rw [e, dS_block D.hsh i tx htx _ hlen]; simp
  have nr := no_reset D.F (startOf H b i + (tx.inputs.length + tx.outputs.length - 1)) (by rw [e]; exact hq) hR
  have S := seg_step (hpp := rfl) (by omega) D.hdig (startOf H b i + (tx.inputs.length + tx.outputs.length - 1)) (by rw [e]; exact hq) (by rw [e]; exact row_le hh D.hT _ hq) 0 1 0 0
    hf2 hf3 hf4 f1
    (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) nr
  rw [← e, S, w2, B, dig_eq D]
  obtain ⟨X, hX, hL⟩ := signedWords_split (H := H) Q tx h2'
  rw [hk] at hL
  simp only [] at hL
  rw [hL, show tx.inputs.length + tx.outputs.length - 1 + 1 = X.length by omega, List.take_left' rfl]
  simp [ap, List.foldl_append]

end Specie.Block.DigWords.IsDig

