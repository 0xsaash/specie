import Specie.Block.AcbRows3
import Specie.Block.ConsRows

/-!
Security-fee limbs summed over the transaction-end windows.
The accumulator columns `c5941` / `c5942` add up the two limbs of every transaction's security
fee at the transaction-end windows; at the block's last row they total
`Σ_tx ⌊Σin · bps / 10^4⌋`, where `Σin` is the transaction's gross input and `bps` the rate at
the block height. Also bounds the low limb by `65535` times the transaction count.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.AcbRows4

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxExact Specie.Block.AcbRows1 Specie.Block.AcbRows3 Specie.Block.ConsRows

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

theorem runSum_lin (W1 W2 : Nat → Int) (c : Int) : ∀ (m a : Nat),
    runSum (fun q => W1 q + c * W2 q) a m = runSum W1 a m + c * runSum W2 a m := by
  intro m
  induction m with
  | zero => intro a; simp [runSum_zero]
  | succ m ih => intro a; rw [runSum_succ, runSum_succ, runSum_succ, ih]; ring

/-- The window flag at the last row of segment `q` is `lastNonTail q`. -/
theorem stxew_row (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h) (hh : 2 ≤ h) (q : Nat) :
    (frOf (witOf s) wired) (q * h + (h - 1)) 2963 = if lastNonTail (segSpecsOf H b) q = true then 1 else 0 := by
  rw [Specie.Machines.WitnessOf.at_2963]
  show s.dSTXEW _ = _
  rw [hstx]; unfold stxewAt
  have hmod : (q * h + (h - 1)) % h = h - 1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hdiv : (q * h + (h - 1)) / h = q := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
  rw [hmod, hdiv]
  by_cases hc : lastNonTail (segSpecsOf H b) q = true <;> simp [hc]

/-- The segment at offset `t` of transaction `i`'s block carries that transaction's tag. -/
theorem txi_in_block (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) (t : Nat) (ht : t < (blk H b i).length) :
    ∃ x : OpSpec, (segSpecsOf H b)[startOf H b i + t]? = some x ∧ x.txi = i + 1 := by
  obtain ⟨Tl, R, hss, hblk, hTl, hR⟩ := ss_decomp (H := H) i tx htx
  rw [← hblk] at hss
  obtain ⟨x, hx⟩ : ∃ x, (blk H b i)[t]? = some x := ⟨_, List.getElem?_eq_getElem ht⟩
  refine ⟨x, ?_, blk_txi H b i x (List.mem_of_getElem? hx)⟩
  rw [hss]
  have := get_in_slice (cbmat H b ++ (List.range i).flatMap (blk H b)) (blk H b i) R
    ((cbmat H b ++ (List.range i).flatMap (blk H b)).length + t) (by omega) (by omega)
  rw [Nat.add_sub_cancel_left] at this
  exact this.trans hx

/-- At a transaction's window the fee limbs encode the security fee on its gross input. -/
theorem sec_at_window (ht : Int) (hht : 0 ≤ ht) (hpub : pub 118 + 65536 * pub 119 = ht)
    (r : Nat) (hr : (frOf (witOf s) wired) r 2963 = 1) (tx : Tx Sig)
    (hI : ∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295) (hb : tx.inputs.length ≤ 32)
    (e538 : Specie.Machines.ColBuilder.c538 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (tx.inputs.map (fun x => x.coin.amount % 65536)).sum)
    (e539 : Specie.Machines.ColBuilder.c539 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (tx.inputs.map (fun x => x.coin.amount / 65536)).sum) :
    Specie.Machines.ColBuilder.c5864 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r + 65536 * Specie.Machines.ColBuilder.c5865 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
      = (tx.inputs.map (fun x => x.coin.amount)).sum * Specie.Machines.SecFee.bpsAtHeight ht / 10000 := by
  have bIamt := sum_bound (fun x : Input Sig => x.coin.amount) 4294967295 (by norm_num) tx.inputs hI
  have lsI : (tx.inputs.map (fun x => x.coin.amount % 65536)).sum + 65536 * (tx.inputs.map (fun x => x.coin.amount / 65536)).sum
      = (tx.inputs.map (fun x => x.coin.amount)).sum := by
    simpa [List.map_map, Function.comp_def] using limbs_sum (tx.inputs.map (fun x => x.coin.amount))
  have hS : Specie.Machines.ColBuilder.c538 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r + 65536 * Specie.Machines.ColBuilder.c539 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (tx.inputs.map (fun x => x.coin.amount)).sum := by
    rw [e538, e539]; exact lsI
  have hera := Specie.Block.EraBps.era_bps_val (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ht hht hpub r
  have hsecl := sec_limbs_eq (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r hr
    (by
      rw [hera.2, hS]
      rcases Specie.Machines.SecFee.rate_cases ht with h4 | h4 | h4 | h4 | h4 | h4 <;> rw [h4] <;> omega)
    (by
      rw [hera.2, hS]
      rcases Specie.Machines.SecFee.rate_cases ht with h4 | h4 | h4 | h4 | h4 | h4 <;> rw [h4] <;> omega)
  rw [hera.2, hS, Int.mul_comm (Specie.Machines.SecFee.bpsAtHeight ht) _] at hsecl
  exact hsecl

/-- At the last row both fee accumulators total the sum over transactions of the security fee. -/
theorem sec_total (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hbound : ∀ tx ∈ b.txs, tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h)
    (hseg : (segSpecsOf H b).length ≤ segs) (hseg2 : 2 ≤ segs)
    (hI : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295)
    (ht : Int) (hht : 0 ≤ ht) (hpub : pub 118 + 65536 * pub 119 = ht) :
    (Specie.Machines.ColBuilder.c5941 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((segs - 1) * h + (h - 1)) + (frOf (witOf s) wired) ((segs - 1) * h + (h - 1)) 2963 * Specie.Machines.ColBuilder.c5864 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((segs - 1) * h + (h - 1)))
      + 65536 * (Specie.Machines.ColBuilder.c5942 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((segs - 1) * h + (h - 1)) + (frOf (witOf s) wired) ((segs - 1) * h + (h - 1)) 2963 * Specie.Machines.ColBuilder.c5865 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((segs - 1) * h + (h - 1)))
      = (b.txs.map (fun tx => (tx.inputs.map (fun x => x.coin.amount)).sum * Specie.Machines.SecFee.bpsAtHeight ht / 10000)).sum := by
  have hh := F.hh
  have h2 : 2 ≤ h := by omega
  let Wlo : Nat → Int := fun q => (frOf (witOf s) wired) (q * h + (h - 1)) 2963 * Specie.Machines.ColBuilder.c5864 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1))
  let Whi : Nat → Int := fun q => (frOf (witOf s) wired) (q * h + (h - 1)) 2963 * Specie.Machines.ColBuilder.c5865 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1))
  have hlo := acc_last segs h n h2 (Specie.Machines.ColBuilder.c5941 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (fun rr => (frOf (witOf s) wired) rr 2963 * Specie.Machines.ColBuilder.c5864 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub rr) Wlo rfl
    (fun r => by simp only [Specie.Machines.ColBuilder.c5941]; ring) (fun q _ => rfl) (segs - 1) (by omega)
  have hhi := acc_last segs h n h2 (Specie.Machines.ColBuilder.c5942 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (fun rr => (frOf (witOf s) wired) rr 2963 * Specie.Machines.ColBuilder.c5865 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub rr) Whi rfl
    (fun r => by simp only [Specie.Machines.ColBuilder.c5942]; ring) (fun q _ => rfl) (segs - 1) (by omega)
  rw [show segs - 1 + 1 = segs by omega] at hlo hhi
  rw [hlo, hhi, ← runSum_lin Wlo Whi 65536 segs 0]
  let Phi : Nat → Int := fun i => match b.txs[i]? with
    | some tx => (tx.inputs.map (fun x => x.coin.amount)).sum * Specie.Machines.SecFee.bpsAtHeight ht / 10000
    | none => 0
  have hws := window_sum (H := H) hsh (fun q => Wlo q + 65536 * Whi q) Phi
    (fun q hq => by
      have hf := stxew_row (H := H) (b := b) (wired := wired) hstx h2 q
      simp only [Wlo, Whi]
      rw [hf, hq]; simp)
    (fun i tx htx => by
      obtain ⟨hI1, hO1⟩ := hsh tx (List.mem_of_getElem? htx)
      obtain ⟨Tl, R, hss, hblk, hTl, hR⟩ := ss_decomp (H := H) i tx htx
      have hlen : tx.inputs.length + tx.outputs.length ≤ (blk H b i).length := by rw [hblk]; simp
      have hqt : startOf H b i + tx.inputs.length + tx.outputs.length - 1 = startOf H b i + (tx.inputs.length + tx.outputs.length - 1) := by omega
      have hlnt := (block_lnt (H := H) i tx htx (tx.inputs.length + tx.outputs.length - 1) (by omega)).2 (by omega)
      have hfr := stxew_row (H := H) (b := b) (wired := wired) hstx h2 (startOf H b i + tx.inputs.length + tx.outputs.length - 1)
      rw [hqt, if_pos hlnt] at hfr
      rw [hqt]
      obtain ⟨i', tx', q', a, htx', hqr, hqs, hqlen, hq1, hlockf, ⟨sp, hsp, hop, htxi⟩, c1, c2, s1, s2, s3, s4, hdecw⟩ :=
        sums_at_window F hsh hstx _ hfr
      have hq'q : q' = startOf H b i + (tx.inputs.length + tx.outputs.length - 1) := by
        have : q' * h = (startOf H b i + (tx.inputs.length + tx.outputs.length - 1)) * h := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega) this
      obtain ⟨x, hx, hxt⟩ := txi_in_block (H := H) i tx htx (tx.inputs.length + tx.outputs.length - 1) (by omega)
      rw [← hq'q] at hx
      have hxsp : x = sp := Option.some.inj (hx.symm.trans hsp)
      have hii : i' = i := by subst hxsp; omega
      subst hii
      have htt : tx' = tx := Option.some.inj (htx'.symm.trans htx)
      subst htt
      have hsec := sec_at_window ht hht hpub _ hfr tx'
        (hI i' tx' htx') (hbound tx' (List.mem_of_getElem? htx')).1 s1 s2
      simp only [Wlo, Whi, Phi, htx]
      rw [hfr, one_mul, one_mul]
      exact hsec)
    segs hseg
  rw [hws]
  exact runSum_list (fun tx : Tx Sig => (tx.inputs.map (fun x => x.coin.amount)).sum * Specie.Machines.SecFee.bpsAtHeight ht / 10000) Phi b.txs 0
    (fun t ht' => by
      obtain ⟨x, hx⟩ : ∃ x, b.txs[t]? = some x := ⟨b.txs[t], List.getElem?_eq_getElem ht'⟩
      exact ⟨x, hx, by simp only [Phi, Nat.zero_add, hx]⟩)

theorem runSum_le (W1 W2 : Nat → Int) : ∀ (m a : Nat), (∀ t, t < m → W1 (a + t) ≤ W2 (a + t)) → runSum W1 a m ≤ runSum W2 a m := by
  intro m
  induction m with
  | zero => intro a _; simp [runSum_zero]
  | succ m ih =>
    intro a hle
    rw [runSum_succ, runSum_succ]
    have h0 := hle 0 (by omega)
    have h1 := ih (a + 1) (fun t ht => by
      have := hle (t + 1) (by omega)
      rwa [show a + (t + 1) = a + 1 + t by omega] at this)
    simp only [Nat.add_zero] at h0
    omega

/-- The number of transaction-end windows equals the number of transactions. -/
theorem window_count (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hseg : (segSpecsOf H b).length ≤ segs) :
    runSum (fun q => if lastNonTail (segSpecsOf H b) q = true then (1 : Int) else 0) 0 segs = (b.txs.length : Int) := by
  rw [window_sum (H := H) hsh _ (fun _ => (1 : Int)) (fun q hq => by simp [hq])
    (fun i tx htx => by
      obtain ⟨hI1, hO1⟩ := hsh tx (List.mem_of_getElem? htx)
      obtain ⟨Tl, R, hss, hblk, hTl, hR⟩ := ss_decomp (H := H) i tx htx
      have hlen : tx.inputs.length + tx.outputs.length ≤ (blk H b i).length := by rw [hblk]; simp
      have hqt : startOf H b i + tx.inputs.length + tx.outputs.length - 1 = startOf H b i + (tx.inputs.length + tx.outputs.length - 1) := by omega
      have hlnt := (block_lnt (H := H) i tx htx (tx.inputs.length + tx.outputs.length - 1) (by omega)).2 (by omega)
      rw [hqt]; simp [hlnt]) segs hseg]
  have := runSum_list (fun _ : Tx Sig => (1 : Int)) (fun _ => (1 : Int)) b.txs 0 (fun t ht' => by
    obtain ⟨x, hx⟩ : ∃ x, b.txs[t]? = some x := ⟨b.txs[t], List.getElem?_eq_getElem ht'⟩
    exact ⟨x, hx, rfl⟩)
  rw [this]; simp

/-- The accumulated low fee limb lies between `0` and `65535` times the transaction count. -/
theorem sec_lo_bound (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h)
    (hseg : (segSpecsOf H b).length ≤ segs) (hseg2 : 2 ≤ segs) :
    0 ≤ Specie.Machines.ColBuilder.c5941 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((segs - 1) * h + (h - 1)) + (frOf (witOf s) wired) ((segs - 1) * h + (h - 1)) 2963 * Specie.Machines.ColBuilder.c5864 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((segs - 1) * h + (h - 1))
    ∧ Specie.Machines.ColBuilder.c5941 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((segs - 1) * h + (h - 1)) + (frOf (witOf s) wired) ((segs - 1) * h + (h - 1)) 2963 * Specie.Machines.ColBuilder.c5864 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((segs - 1) * h + (h - 1))
        ≤ 65535 * (b.txs.length : Int) := by
  have hh := F.hh
  have h2 : 2 ≤ h := by omega
  let Wlo : Nat → Int := fun q => (frOf (witOf s) wired) (q * h + (h - 1)) 2963 * Specie.Machines.ColBuilder.c5864 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1))
  have hlo := acc_last segs h n h2 (Specie.Machines.ColBuilder.c5941 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (fun rr => (frOf (witOf s) wired) rr 2963 * Specie.Machines.ColBuilder.c5864 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub rr) Wlo rfl
    (fun r => by simp only [Specie.Machines.ColBuilder.c5941]; ring) (fun q _ => rfl) (segs - 1) (by omega)
  rw [show segs - 1 + 1 = segs by omega] at hlo
  rw [hlo]
  have hW : ∀ q, 0 ≤ Wlo q ∧ Wlo q ≤ 65535 * (if lastNonTail (segSpecsOf H b) q = true then (1 : Int) else 0) := by
    intro q
    have hf := stxew_row (H := H) (b := b) (wired := wired) hstx h2 q
    simp only [Wlo, Specie.Machines.ColBuilder.c5864]
    rw [hf]
    by_cases hq : lastNonTail (segSpecsOf H b) q = true
    · simp only [hq, if_true, one_mul, mul_one]
      constructor
      · exact Int.emod_nonneg _ (by norm_num)
      · have := Int.emod_lt_of_pos (a := (4 * (Specie.Machines.ColBuilder.c5766 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5767 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5768 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5769 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5770 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5771 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5772 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1))) + 12 * Specie.Machines.ColBuilder.c5773 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + 16 * Specie.Machines.ColBuilder.c5774 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + 18 * Specie.Machines.ColBuilder.c5775 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + 19 * Specie.Machines.ColBuilder.c5776 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + 20 * (Specie.Machines.ColBuilder.c5777 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5778 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5779 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5780 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5781 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5782 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5783 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5784 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5785 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5786 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5787 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5788 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5789 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5790 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5791 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5792 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + Specie.Machines.ColBuilder.c5793 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1))) * (Specie.Machines.ColBuilder.c538 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1)) + 65536 * Specie.Machines.ColBuilder.c539 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1))) / 10000)) (b := 65536) (by norm_num)
        omega
    · simp [hq]
  have hcnt := window_count (H := H) (b := b) (segs := segs) hsh hseg
  constructor
  · have := runSum_le (fun _ => (0 : Int)) Wlo segs 0 (fun t _ => by simpa using (hW (0 + t)).1)
    simpa [runSum] using this
  · have := runSum_le Wlo (fun q => 65535 * (if lastNonTail (segSpecsOf H b) q = true then (1 : Int) else 0)) segs 0 (fun t _ => by
      simpa using (hW (0 + t)).2)
    have e : runSum (fun q => 65535 * (if lastNonTail (segSpecsOf H b) q = true then (1 : Int) else 0)) 0 segs
        = 65535 * runSum (fun q => if lastNonTail (segSpecsOf H b) q = true then (1 : Int) else 0) 0 segs := by
      have := runSum_lin (fun _ => (0 : Int)) (fun q => if lastNonTail (segSpecsOf H b) q = true then (1 : Int) else 0) 65535 segs 0
      simpa [runSum] using this
    rw [e, hcnt] at this
    exact this

end Specie.Block.AcbRows4
