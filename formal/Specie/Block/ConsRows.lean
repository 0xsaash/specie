import Specie.Block.TxExact
import Specie.Block.ConsSat

/-!
Proves the value-conservation gates are satisfied on the constructed trace.
At a transaction's end-window row the four limb accumulators are the exact sums of that
transaction's own input and output amount limbs, the counters and the two version flags belong
to the same transaction, and the lock amount limbs are read off the next segment's INO lanes.
With these window facts and the protocol's per-transaction conservation equation (inputs minus
outputs minus the tail equals the size fee plus the ad-valorem security fee), the extracted
conservation constraints hold modulo p on every row.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.ConsRows

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxExact

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- Low limb of the transaction's lock amount; zero off a lock transaction. -/
def lockLo (k : Kind) : Int := match k with | .lock a _ _ => a % 65536 | _ => 0
def lockHi (k : Kind) : Int := match k with | .lock a _ _ => a / 65536 | _ => 0

/-- At an end-window row, the limb accumulators equal one transaction's own amount limb sums. -/
theorem window_facts (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h)
    (hp : opPreds (otOf (segSpecsOf H b) h) s)
    (hS2 : s.pSLKTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 2))
    (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3))
    (r : Nat) (hr : frOf (witOf s) wired r 2963 = 1) :
    ∃ (i : Nat) (tx : Tx Sig), b.txs[i]? = some tx
      ∧ Specie.Machines.ColBuilder.c538 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (tx.inputs.map (fun x => x.coin.amount % 65536)).sum
      ∧ Specie.Machines.ColBuilder.c539 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (tx.inputs.map (fun x => x.coin.amount / 65536)).sum
      ∧ Specie.Machines.ColBuilder.c540 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (tx.outputs.map (fun x => x.coin.amount % 65536)).sum
      ∧ Specie.Machines.ColBuilder.c541 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (tx.outputs.map (fun x => x.coin.amount / 65536)).sum
      ∧ Specie.Machines.ColBuilder.c4827 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (tx.inputs.length : Int)
      ∧ Specie.Machines.ColBuilder.c4828 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (tx.outputs.length : Int)
      ∧ frOf (witOf s) wired r 4378 = (if tx.kind.version = 2 then 1 else 0)
      ∧ frOf (witOf s) wired r 4380 = (if tx.kind.version = 3 then 1 else 0)
      ∧ Specie.Machines.ColBuilder.c4377 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r * Specie.Machines.ColBuilder.c1759 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = lockLo tx.kind
      ∧ Specie.Machines.ColBuilder.c4377 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r * Specie.Machines.ColBuilder.c1760 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = lockHi tx.kind
      ∧ (∃ q : Nat, r = q * h + (h - 1) ∧ q < segs ∧ q < (segSpecsOf H b).length ∧ (segSpecsOf H b).take (q + 1) = (cbmat H b ++ (List.range i).flatMap (blk H b))
        ++ (tx.inputs.map (fun i' => (⟨0, i + 1, i'.slot, commit H i'.coin, commit H i'.coin, 0⟩ : OpSpec))
          ++ tx.outputs.map (fun o => (⟨1, i + 1, o.slot, commit H o.coin, commit H o.coin, 0⟩ : OpSpec)))) := by

  have hh := F.hh
  obtain ⟨i, tx, q, a, htx, hqr, hqs, hqlen, hq1, hlockf, ⟨sp, hsp, hop, htxi⟩, c1, c2, s1, s2, s3, s4, hdecw⟩ := sums_at_window F hsh hstx r hr
  have hrq : r / h = q := by rw [hqr, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
  have hver : txVersionOf (segSpecsOf H b) h b r = some tx.kind.version := by
    unfold txVersionOf
    rw [hrq, hsp]
    simp only [htxi, hop]
    rw [if_pos (by omega)]
    simp [htx]
  have e4378 : frOf (witOf s) wired r 4378 = if s.pSLKTX r then 1 else 0 := by
    show (witOf s).SLKTX r = _; rfl
  have e4380 : frOf (witOf s) wired r 4380 = if s.pSRGTX r then 1 else 0 := rfl
  have f4378 : frOf (witOf s) wired r 4378 = (if tx.kind.version = 2 then 1 else 0) := by
    rw [e4378, hS2]; simp [hver]
  have f4380 : frOf (witOf s) wired r 4380 = (if tx.kind.version = 3 then 1 else 0) := by
    rw [e4380, hS3]; simp [hver]
  have h4377 : Specie.Machines.ColBuilder.c4377 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = frOf (witOf s) wired r 2963 * frOf (witOf s) wired r 4378 := rfl
  have lane : ∀ (l : Nat), (l = 0 ∨ l = 1) → Specie.Machines.ColBuilder.c4377 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r * (if l = 0 then Specie.Machines.ColBuilder.c1759 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r else Specie.Machines.ColBuilder.c1760 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
      = (if l = 0 then lockLo tx.kind else lockHi tx.kind) := by
    intro l hl
    rw [h4377, hr, f4378]
    cases hk : tx.kind with
    | spend => simp [lockLo, lockHi, Kind.version]
    | register cid p => simp [lockLo, lockHi, Kind.version]
    | lock a' o mc =>
      obtain ⟨hs1, hc1⟩ := hlockf a' o mc hk
      have e1 : Specie.Machines.LayoutJoint.ppAll segs h n r 3 = 1 := by rw [hqr]; exact pp3_last segs h n (by omega) q hqs
      have hr1 : r + 1 = (q + 1) * h := by rw [hqr]; rw [Nat.add_mul, Nat.one_mul]; omega
      have e2 : frOf (witOf s) wired (r + 1) 4374 = 1 := by
        rw [hr1]
        show (if s.pSLOCKW ((q + 1) * h) then (1 : Int) else 0) = 1
        rw [hp.2.2.2.1]
        have := ot_seg (H := H) (b := b) (h := h) (q + 1) 0 (by omega) _ hs1
        simp only [Nat.add_zero] at this
        simp [this]
      have e3 := ino_val F (q + 1) _ _ _ hc1
      have e4 := amount_limbs a'
      rcases hl with rfl | rfl
      · simp only [Specie.Machines.ColBuilder.c1759, e1, e2, lockLo, Kind.version, if_true, one_mul]
        rw [hr1, e3.1, e4.1]; try simp
      · simp only [Specie.Machines.ColBuilder.c1760, e1, e2, lockHi, Kind.version, if_true, one_mul]
        rw [hr1, e3.2, e4.2]; try simp
  refine ⟨i, tx, htx, s1, s2, s3, s4, c1, c2, f4378, f4380, ?_, ?_, q, hqr, hqs, hqlen, hdecw⟩
  · simpa using lane 0 (Or.inl rfl)
  · simpa using lane 1 (Or.inr rfl)

/-- The transaction's tail: the lock amount, the registration fee, or nothing. -/
def tailAmt (k : Kind) : Int := match k with | .spend => 0 | .lock a _ _ => a | .register _ _ => 210000

theorem sum_bound {α : Type} (g : α → Int) (M : Int) (hM : 0 ≤ M) :
    ∀ l : List α, (∀ x ∈ l, 0 ≤ g x ∧ g x ≤ M) → 0 ≤ (l.map g).sum ∧ (l.map g).sum ≤ M * l.length := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x l ih =>
    intro hl
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hl x (by simp)
    have h2 := ih (fun y hy => hl y (by simp [hy]))
    constructor <;> push_cast <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

theorem fee_limbs_eq (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hf : fr r 2963 = 1)
    (hnn : 0 ≤ (pub 90 + 65536 * pub 91) * (19 + 156 * fr r 4378 + 200 * fr r 4380 + 7300 * Specie.Machines.ColBuilder.c4827 fr pp pub r + 104 * Specie.Machines.ColBuilder.c4828 fr pp pub r) / 7527)
    (hlt : (pub 90 + 65536 * pub 91) * (19 + 156 * fr r 4378 + 200 * fr r 4380 + 7300 * Specie.Machines.ColBuilder.c4827 fr pp pub r + 104 * Specie.Machines.ColBuilder.c4828 fr pp pub r) / 7527 < 4294967296) :
    Specie.Machines.ColBuilder.c2658 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c2659 fr pp pub r
      = (pub 90 + 65536 * pub 91) * (19 + 156 * fr r 4378 + 200 * fr r 4380 + 7300 * Specie.Machines.ColBuilder.c4827 fr pp pub r + 104 * Specie.Machines.ColBuilder.c4828 fr pp pub r) / 7527 := by
  simp only [Specie.Machines.ColBuilder.c2658, Specie.Machines.ColBuilder.c2659, hf, one_mul]
  generalize (pub 90 + 65536 * pub 91) * (19 + 156 * fr r 4378 + 200 * fr r 4380 + 7300 * Specie.Machines.ColBuilder.c4827 fr pp pub r + 104 * Specie.Machines.ColBuilder.c4828 fr pp pub r) / 7527 = F at *
  omega

theorem sec_limbs_eq (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hf : fr r 2963 = 1)
    (hnn : 0 ≤ (4 * (Specie.Machines.ColBuilder.c5766 fr pp pub r + Specie.Machines.ColBuilder.c5767 fr pp pub r + Specie.Machines.ColBuilder.c5768 fr pp pub r + Specie.Machines.ColBuilder.c5769 fr pp pub r + Specie.Machines.ColBuilder.c5770 fr pp pub r + Specie.Machines.ColBuilder.c5771 fr pp pub r + Specie.Machines.ColBuilder.c5772 fr pp pub r) + 12 * Specie.Machines.ColBuilder.c5773 fr pp pub r + 16 * Specie.Machines.ColBuilder.c5774 fr pp pub r + 18 * Specie.Machines.ColBuilder.c5775 fr pp pub r + 19 * Specie.Machines.ColBuilder.c5776 fr pp pub r + 20 * (Specie.Machines.ColBuilder.c5777 fr pp pub r + Specie.Machines.ColBuilder.c5778 fr pp pub r + Specie.Machines.ColBuilder.c5779 fr pp pub r + Specie.Machines.ColBuilder.c5780 fr pp pub r + Specie.Machines.ColBuilder.c5781 fr pp pub r + Specie.Machines.ColBuilder.c5782 fr pp pub r + Specie.Machines.ColBuilder.c5783 fr pp pub r + Specie.Machines.ColBuilder.c5784 fr pp pub r + Specie.Machines.ColBuilder.c5785 fr pp pub r + Specie.Machines.ColBuilder.c5786 fr pp pub r + Specie.Machines.ColBuilder.c5787 fr pp pub r + Specie.Machines.ColBuilder.c5788 fr pp pub r + Specie.Machines.ColBuilder.c5789 fr pp pub r + Specie.Machines.ColBuilder.c5790 fr pp pub r + Specie.Machines.ColBuilder.c5791 fr pp pub r + Specie.Machines.ColBuilder.c5792 fr pp pub r + Specie.Machines.ColBuilder.c5793 fr pp pub r)) * (Specie.Machines.ColBuilder.c538 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c539 fr pp pub r) / 10000)
    (hlt : (4 * (Specie.Machines.ColBuilder.c5766 fr pp pub r + Specie.Machines.ColBuilder.c5767 fr pp pub r + Specie.Machines.ColBuilder.c5768 fr pp pub r + Specie.Machines.ColBuilder.c5769 fr pp pub r + Specie.Machines.ColBuilder.c5770 fr pp pub r + Specie.Machines.ColBuilder.c5771 fr pp pub r + Specie.Machines.ColBuilder.c5772 fr pp pub r) + 12 * Specie.Machines.ColBuilder.c5773 fr pp pub r + 16 * Specie.Machines.ColBuilder.c5774 fr pp pub r + 18 * Specie.Machines.ColBuilder.c5775 fr pp pub r + 19 * Specie.Machines.ColBuilder.c5776 fr pp pub r + 20 * (Specie.Machines.ColBuilder.c5777 fr pp pub r + Specie.Machines.ColBuilder.c5778 fr pp pub r + Specie.Machines.ColBuilder.c5779 fr pp pub r + Specie.Machines.ColBuilder.c5780 fr pp pub r + Specie.Machines.ColBuilder.c5781 fr pp pub r + Specie.Machines.ColBuilder.c5782 fr pp pub r + Specie.Machines.ColBuilder.c5783 fr pp pub r + Specie.Machines.ColBuilder.c5784 fr pp pub r + Specie.Machines.ColBuilder.c5785 fr pp pub r + Specie.Machines.ColBuilder.c5786 fr pp pub r + Specie.Machines.ColBuilder.c5787 fr pp pub r + Specie.Machines.ColBuilder.c5788 fr pp pub r + Specie.Machines.ColBuilder.c5789 fr pp pub r + Specie.Machines.ColBuilder.c5790 fr pp pub r + Specie.Machines.ColBuilder.c5791 fr pp pub r + Specie.Machines.ColBuilder.c5792 fr pp pub r + Specie.Machines.ColBuilder.c5793 fr pp pub r)) * (Specie.Machines.ColBuilder.c538 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c539 fr pp pub r) / 10000 < 4294967296) :
    Specie.Machines.ColBuilder.c5864 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c5865 fr pp pub r
      = (4 * (Specie.Machines.ColBuilder.c5766 fr pp pub r + Specie.Machines.ColBuilder.c5767 fr pp pub r + Specie.Machines.ColBuilder.c5768 fr pp pub r + Specie.Machines.ColBuilder.c5769 fr pp pub r + Specie.Machines.ColBuilder.c5770 fr pp pub r + Specie.Machines.ColBuilder.c5771 fr pp pub r + Specie.Machines.ColBuilder.c5772 fr pp pub r) + 12 * Specie.Machines.ColBuilder.c5773 fr pp pub r + 16 * Specie.Machines.ColBuilder.c5774 fr pp pub r + 18 * Specie.Machines.ColBuilder.c5775 fr pp pub r + 19 * Specie.Machines.ColBuilder.c5776 fr pp pub r + 20 * (Specie.Machines.ColBuilder.c5777 fr pp pub r + Specie.Machines.ColBuilder.c5778 fr pp pub r + Specie.Machines.ColBuilder.c5779 fr pp pub r + Specie.Machines.ColBuilder.c5780 fr pp pub r + Specie.Machines.ColBuilder.c5781 fr pp pub r + Specie.Machines.ColBuilder.c5782 fr pp pub r + Specie.Machines.ColBuilder.c5783 fr pp pub r + Specie.Machines.ColBuilder.c5784 fr pp pub r + Specie.Machines.ColBuilder.c5785 fr pp pub r + Specie.Machines.ColBuilder.c5786 fr pp pub r + Specie.Machines.ColBuilder.c5787 fr pp pub r + Specie.Machines.ColBuilder.c5788 fr pp pub r + Specie.Machines.ColBuilder.c5789 fr pp pub r + Specie.Machines.ColBuilder.c5790 fr pp pub r + Specie.Machines.ColBuilder.c5791 fr pp pub r + Specie.Machines.ColBuilder.c5792 fr pp pub r + Specie.Machines.ColBuilder.c5793 fr pp pub r)) * (Specie.Machines.ColBuilder.c538 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c539 fr pp pub r) / 10000 := by
  simp only [Specie.Machines.ColBuilder.c5864, Specie.Machines.ColBuilder.c5865, hf, one_mul]
  generalize (4 * (Specie.Machines.ColBuilder.c5766 fr pp pub r + Specie.Machines.ColBuilder.c5767 fr pp pub r + Specie.Machines.ColBuilder.c5768 fr pp pub r + Specie.Machines.ColBuilder.c5769 fr pp pub r + Specie.Machines.ColBuilder.c5770 fr pp pub r + Specie.Machines.ColBuilder.c5771 fr pp pub r + Specie.Machines.ColBuilder.c5772 fr pp pub r) + 12 * Specie.Machines.ColBuilder.c5773 fr pp pub r + 16 * Specie.Machines.ColBuilder.c5774 fr pp pub r + 18 * Specie.Machines.ColBuilder.c5775 fr pp pub r + 19 * Specie.Machines.ColBuilder.c5776 fr pp pub r + 20 * (Specie.Machines.ColBuilder.c5777 fr pp pub r + Specie.Machines.ColBuilder.c5778 fr pp pub r + Specie.Machines.ColBuilder.c5779 fr pp pub r + Specie.Machines.ColBuilder.c5780 fr pp pub r + Specie.Machines.ColBuilder.c5781 fr pp pub r + Specie.Machines.ColBuilder.c5782 fr pp pub r + Specie.Machines.ColBuilder.c5783 fr pp pub r + Specie.Machines.ColBuilder.c5784 fr pp pub r + Specie.Machines.ColBuilder.c5785 fr pp pub r + Specie.Machines.ColBuilder.c5786 fr pp pub r + Specie.Machines.ColBuilder.c5787 fr pp pub r + Specie.Machines.ColBuilder.c5788 fr pp pub r + Specie.Machines.ColBuilder.c5789 fr pp pub r + Specie.Machines.ColBuilder.c5790 fr pp pub r + Specie.Machines.ColBuilder.c5791 fr pp pub r + Specie.Machines.ColBuilder.c5792 fr pp pub r + Specie.Machines.ColBuilder.c5793 fr pp pub r)) * (Specie.Machines.ColBuilder.c538 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c539 fr pp pub r) / 10000 = F at *
  omega

/-- Per-transaction conservation in the body implies the extracted conservation gates hold. -/
theorem cons_sat (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hbound : ∀ tx ∈ b.txs, tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h)
    (hp : opPreds (otOf (segSpecsOf H b) h) s)
    (hS2 : s.pSLKTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 2))
    (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3))
    (htxA : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx →
      (∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295) ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295)
      ∧ (∀ a cid mc, tx.kind = .lock a cid mc → 0 ≤ a ∧ a ≤ 4294967295))
    (ht : Int) (hht : 0 ≤ ht) (hpub : pub 118 = ht % 65536 ∧ pub 119 = ht / 65536)
    (bf : Int) (hbf0 : 0 ≤ bf) (hbf1 : bf ≤ 4294967295) (hpb : pub 90 = bf % 65536 ∧ pub 91 = bf / 65536)
    (hfeeTx : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx →
      bf * (19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
        + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int)) / 7527 < 4294967296)
    (hcons : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx →
      (tx.inputs.map (fun x => x.coin.amount)).sum - (tx.outputs.map (fun x => x.coin.amount)).sum - tailAmt tx.kind
        = bf * (19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
          + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int)) / 7527
          + (tx.inputs.map (fun x => x.coin.amount)).sum * Specie.Machines.SecFee.bpsAtHeight ht / 10000) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      [Specie.Extracted.Cons.ogc2, Specie.Extracted.Cons.ogc3] := by
  refine Specie.Block.ConsSat.cons_sat_abs _ _ _ (Specie.Block.SecSat.at2963 F hstx) ?_
  intro r hr
  obtain ⟨i, tx, htx, e538, e539, e540, e541, en, em, f4378, f4380, el0, el1, -⟩ := window_facts F hsh hstx hp hS2 hS3 r hr
  obtain ⟨hI, hO, hL⟩ := htxA i tx htx
  have hb := hbound tx (List.mem_of_getElem? htx)
  have bIlo := sum_bound (fun x : Input Sig => x.coin.amount % 65536) 65535 (by norm_num) tx.inputs (fun x _ => ⟨Int.emod_nonneg _ (by norm_num), by (try dsimp only); omega⟩)
  have bIhi := sum_bound (fun x : Input Sig => x.coin.amount / 65536) 65535 (by norm_num) tx.inputs (fun x hx => by have := hI x hx; (try dsimp only); constructor <;> omega)
  have bOlo := sum_bound (fun x : Output => x.coin.amount % 65536) 65535 (by norm_num) tx.outputs (fun x _ => ⟨Int.emod_nonneg _ (by norm_num), by (try dsimp only); omega⟩)
  have bOhi := sum_bound (fun x : Output => x.coin.amount / 65536) 65535 (by norm_num) tx.outputs (fun x hx => by have := hO x hx; (try dsimp only); constructor <;> omega)
  have bIamt := sum_bound (fun x : Input Sig => x.coin.amount) 4294967295 (by norm_num) tx.inputs hI
  have lsI : (tx.inputs.map (fun x => x.coin.amount % 65536)).sum + 65536 * (tx.inputs.map (fun x => x.coin.amount / 65536)).sum
      = (tx.inputs.map (fun x => x.coin.amount)).sum := by
    simpa [List.map_map, Function.comp_def] using limbs_sum (tx.inputs.map (fun x => x.coin.amount))
  have lsO : (tx.outputs.map (fun x => x.coin.amount % 65536)).sum + 65536 * (tx.outputs.map (fun x => x.coin.amount / 65536)).sum
      = (tx.outputs.map (fun x => x.coin.amount)).sum := by
    simpa [List.map_map, Function.comp_def] using limbs_sum (tx.outputs.map (fun x => x.coin.amount))
  have hbfp : pub 90 + 65536 * pub 91 = bf := by omega
  have hS : Specie.Machines.ColBuilder.c538 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r + 65536 * Specie.Machines.ColBuilder.c539 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (tx.inputs.map (fun x => x.coin.amount)).sum := by
    rw [e538, e539]; exact lsI
  have hera := Specie.Block.EraBps.era_bps_val (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ht hht (by omega) r
  have hv0 : 0 ≤ 19 + 156 * (if tx.kind.version = 2 then (1 : Int) else 0) + 200 * (if tx.kind.version = 3 then (1 : Int) else 0)
      + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int) := by split_ifs <;> omega
  have hfeel := fee_limbs_eq (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r hr
    (by rw [en, em, f4378, f4380, hbfp]; exact Int.ediv_nonneg (mul_nonneg hbf0 hv0) (by norm_num))
    (by rw [en, em, f4378, f4380, hbfp]; exact hfeeTx i tx htx)
  rw [en, em, f4378, f4380, hbfp] at hfeel
  have hsecl := sec_limbs_eq (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r hr
    (by
      rw [hera.2, hS]
      rcases Specie.Machines.SecFee.rate_cases ht with h4 | h4 | h4 | h4 | h4 | h4 <;> rw [h4] <;> omega)
    (by
      rw [hera.2, hS]
      rcases Specie.Machines.SecFee.rate_cases ht with h4 | h4 | h4 | h4 | h4 | h4 <;> rw [h4] <;> omega)
  rw [hera.2, hS, Int.mul_comm (Specie.Machines.SecFee.bpsAtHeight ht) _] at hsecl
  have hc := hcons i tx htx
  have htail : lockLo tx.kind + 65536 * lockHi tx.kind + frOf (witOf s) wired r 4380 * 210000 = tailAmt tx.kind := by
    rw [f4380]
    cases hk : tx.kind with
    | spend => simp [lockLo, lockHi, tailAmt, Kind.version]
    | register cid p => simp [lockLo, lockHi, tailAmt, Kind.version]
    | lock a' o mc => simp [lockLo, lockHi, tailAmt, Kind.version]; omega
  have hlockb : 0 ≤ lockLo tx.kind ∧ lockLo tx.kind ≤ 65535 ∧ 0 ≤ lockHi tx.kind ∧ lockHi tx.kind ≤ 65535 := by
    cases hk : tx.kind with
    | spend => simp [lockLo, lockHi]
    | register cid p => simp [lockLo, lockHi]
    | lock a' o mc => have := hL a' o mc hk; simp only [lockLo, lockHi]; omega
  have hs2 : frOf (witOf s) wired r 4380 = 0 ∨ frOf (witOf s) wired r 4380 = 1 := by rw [f4380]; split_ifs <;> simp
  have bf1 : Specie.Machines.ColBuilder.c2658 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≥ 0 ∧ Specie.Machines.ColBuilder.c2658 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≤ 65535 := by
    simp only [Specie.Machines.ColBuilder.c2658, hr, one_mul]; constructor <;> omega
  have bf2 : Specie.Machines.ColBuilder.c2659 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≥ 0 ∧ Specie.Machines.ColBuilder.c2659 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≤ 65535 := by
    simp only [Specie.Machines.ColBuilder.c2659, hr, one_mul]; constructor <;> omega
  have bs1 : Specie.Machines.ColBuilder.c5864 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≥ 0 ∧ Specie.Machines.ColBuilder.c5864 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≤ 65535 := by
    simp only [Specie.Machines.ColBuilder.c5864, hr, one_mul]; constructor <;> omega
  have bs2 : Specie.Machines.ColBuilder.c5865 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≥ 0 ∧ Specie.Machines.ColBuilder.c5865 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r ≤ 65535 := by
    simp only [Specie.Machines.ColBuilder.c5865, hr, one_mul]; constructor <;> omega
  rw [e538, e539, e540, e541] 
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, ?_, hs2, ⟨bf1.1, bf1.2⟩, ⟨bf2.1, bf2.2⟩, ⟨bs1.1, bs1.2⟩, ⟨bs2.1, bs2.2⟩, ?_⟩
  · rw [el0]; exact ⟨hlockb.1, hlockb.2.1⟩
  · rw [el1]; exact ⟨hlockb.2.2.1, hlockb.2.2.2⟩
  · rw [el0, el1]
    omega

end Specie.Block.ConsRows
