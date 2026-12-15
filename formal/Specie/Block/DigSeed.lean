import Specie.Block.TxLatch
import Specie.Block.TxExact
import Specie.Block.DerivRest

/-!
The digest seed on the constructed trace.

At row 1 of a transaction's first delete segment (the `SDIGRST` reset row) the digest-fold input
`DIGIN` (`c2977 .. c2988`) equals `Specie.Protocol.ValidBlock.seed Q height tx`, i.e.
`[DOM_DIGEST, version, n_in, n_out, fee_lo, fee_hi, exp_lo, exp_hi, N0, N1, D0, D1]`.
This fixes the starting state of the transaction digest fold.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.DigSeed

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxLatch Specie.Block.TxExact

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- The reset flag `SDIGRST` (`c3444`) is 1 on row 1 of a first-delete segment. -/
theorem reset_one (F : RecFacts H b T segs h n s wired pub rest) (q : Nat) (hq : q < segs)
    (hf : firstDelAt (segSpecsOf H b) q = true) :
    Specie.Machines.ColBuilder.c3444 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 1) = 1 := by
  have hh := F.hh
  rw [c3444_val (frOf (witOf s) wired) pub segs h n (by omega) (dS (segSpecsOf H b)) (fun rr _ => d_row F rr)]
  have hmod : (q * h + 1) % h = 1 := by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hdv : (q * h + 1) / h = q := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
  have hlt : q * h + 1 < segs * h := by
    have : (q + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hq
    rw [Nat.succ_mul] at this; omega
  rw [if_pos ⟨hmod, hlt⟩, hdv]
  have := Rseg_firstDel (segSpecsOf H b) q
  rw [hf] at this
  simpa [Rseg, dprevS] using this

/-- The witnessed head lanes at the reset row are the transaction's `W0`. -/
theorem w0f_reset (hw0 : s.dW0F = w0fOf b (segSpecsOf H b) h) (hh : 2 ≤ h) (q : Nat)
    (hf : firstDelAt (segSpecsOf H b) q = true) (sp : OpSpec) (hsp : (segSpecsOf H b)[q]? = some sp)
    (i : Nat) (tx : Tx Sig) (htxi : sp.txi = i + 1) (htx : b.txs[i]? = some tx) (k : Nat) (hk : k < 6) :
    frOf (witOf s) wired (q * h + 1) (2971 + k) = w0Lane tx k := by
  rw [frOf_w0f _ _ _ _ hk]
  show s.dW0F (q * h + 1) k = _
  rw [hw0]
  have hmod : (q * h + 1) % h = 1 := by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hdv : (q * h + 1) / h = q := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
  unfold w0fOf
  simp only [hmod, hdv, true_and, hf, hsp, htxi, Nat.add_sub_cancel, htx, if_true]

/-- The version flags at the reset row match the transaction's version. -/
theorem version_flags (hS2 : s.pSLKTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 2))
    (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3)) (hh : 2 ≤ h) (q : Nat)
    (sp : OpSpec) (hsp : (segSpecsOf H b)[q]? = some sp) (hop : sp.op = 0)
    (i : Nat) (tx : Tx Sig) (htxi : sp.txi = i + 1) (htx : b.txs[i]? = some tx) :
    frOf (witOf s) wired (q * h + 1) 4378 = (if tx.kind.version = 2 then 1 else 0)
    ∧ frOf (witOf s) wired (q * h + 1) 4380 = (if tx.kind.version = 3 then 1 else 0) := by
  have hdv : (q * h + 1) / h = q := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
  have hver : txVersionOf (segSpecsOf H b) h b (q * h + 1) = some tx.kind.version := by
    unfold txVersionOf
    rw [hdv, hsp]
    simp only [htxi, hop]
    rw [if_pos (by omega)]
    simp [htx]
  constructor
  · show (if s.pSLKTX _ then (1 : Int) else 0) = _
    rw [hS2]; simp [hver]
  · show (if s.pSRGTX _ then (1 : Int) else 0) = _
    rw [hS3]; simp [hver]

open Specie.Machines.LockAuth (word) in
/-- `DIGIN` at the reset row is `ValidBlock.seed`, with domain tag, network and fork id pinned. -/
theorem digin_seed (F : RecFacts H b T segs h n s wired pub rest)
    (hw0 : s.dW0F = w0fOf b (segSpecsOf H b) h)
    (hS2 : s.pSLKTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 2))
    (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3))
    (q : Nat) (hq : q < segs) (hf : firstDelAt (segSpecsOf H b) q = true)
    (sp : OpSpec) (hsp : (segSpecsOf H b)[q]? = some sp) (hop : sp.op = 0)
    (i : Nat) (tx : Tx Sig) (htxi : sp.txi = i + 1) (htx : b.txs[i]? = some tx)
    (Q : Params) (height : Int) (hdom : Q.DOM_DIGEST = 1397773400)
    (hnet0 : pub 164 = lo16 Q.netId) (hnet1 : pub 165 = hi16 Q.netId) (hfork : Q.forkIdAt height = 0) :
    word (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (q * h + 1) 2977
      = seed Q height tx := by
  have hh := F.hh
  have r1 := reset_one F q hq hf
  obtain ⟨f78, f80⟩ := version_flags hS2 hS3 (by omega) q sp hsp hop i tx htxi htx
  have w0 : ∀ k, k < 6 → frOf (witOf s) wired (q * h + 1) (2971 + k) = w0Lane tx k := fun k hk => w0f_reset hw0 (by omega) q hf sp hsp i tx htxi htx k hk
  have hv : tx.kind.version = 1 ∨ tx.kind.version = 2 ∨ tx.kind.version = 3 := by
    cases hk : tx.kind <;> simp [Kind.version]
  have hf0 : lo16 (Q.forkIdAt height) = 0 := by rw [hfork]; rfl
  have hf1 : hi16 (Q.forkIdAt height) = 0 := by rw [hfork]; rfl
  funext idx
  rcases idx with ⟨idx, hidx⟩
  simp only [word, Specie.Machines.ConstructProbe.traceOfFree]
  interval_cases idx
  · show Specie.Machines.ColBuilder.col 2977 _ _ _ _ = _
    rw [Specie.Machines.ColBuilder.col_2977]; simp only [Specie.Machines.ColBuilder.c2977, r1, seed, w, hdom]; simp
  · show Specie.Machines.ColBuilder.col 2978 _ _ _ _ = _
    rw [Specie.Machines.ColBuilder.col_2978]; simp only [Specie.Machines.ColBuilder.c2978, r1, seed, w]
    rw [f78, f80]
    rcases hv with hv' | hv' | hv' <;> simp [hv']
  · show Specie.Machines.ColBuilder.col 2979 _ _ _ _ = _
    rw [Specie.Machines.ColBuilder.col_2979]; simp only [Specie.Machines.ColBuilder.c2979, r1, seed, w]; rw [w0 0 (by norm_num)]; simp [w0Lane]
  · show Specie.Machines.ColBuilder.col 2980 _ _ _ _ = _
    rw [Specie.Machines.ColBuilder.col_2980]; simp only [Specie.Machines.ColBuilder.c2980, r1, seed, w]; rw [w0 1 (by norm_num)]; simp [w0Lane]
  · show Specie.Machines.ColBuilder.col 2981 _ _ _ _ = _
    rw [Specie.Machines.ColBuilder.col_2981]; simp only [Specie.Machines.ColBuilder.c2981, r1, seed, w]; rw [w0 2 (by norm_num)]; simp [w0Lane]
  · show Specie.Machines.ColBuilder.col 2982 _ _ _ _ = _
    rw [Specie.Machines.ColBuilder.col_2982]; simp only [Specie.Machines.ColBuilder.c2982, r1, seed, w]; rw [w0 3 (by norm_num)]; simp [w0Lane]
  · show Specie.Machines.ColBuilder.col 2983 _ _ _ _ = _
    rw [Specie.Machines.ColBuilder.col_2983]; simp only [Specie.Machines.ColBuilder.c2983, r1, seed, w]; rw [w0 4 (by norm_num)]; simp [w0Lane]
  · show Specie.Machines.ColBuilder.col 2984 _ _ _ _ = _
    rw [Specie.Machines.ColBuilder.col_2984]; simp only [Specie.Machines.ColBuilder.c2984, r1, seed, w]; rw [w0 5 (by norm_num)]; simp [w0Lane]
  · show Specie.Machines.ColBuilder.col 2985 _ _ _ _ = _
    rw [Specie.Machines.ColBuilder.col_2985]; simp only [Specie.Machines.ColBuilder.c2985, r1, seed, w, hnet0]; simp
  · show Specie.Machines.ColBuilder.col 2986 _ _ _ _ = _
    rw [Specie.Machines.ColBuilder.col_2986]; simp only [Specie.Machines.ColBuilder.c2986, r1, seed, w, hnet1]; simp
  · show Specie.Machines.ColBuilder.col 2987 _ _ _ _ = _
    rw [Specie.Machines.ColBuilder.col_2987]; simp only [Specie.Machines.ColBuilder.c2987, r1, seed, w, Specie.Machines.ColBuilder.c5488, hf0]; simp
  · show Specie.Machines.ColBuilder.col 2988 _ _ _ _ = _
    rw [Specie.Machines.ColBuilder.col_2988]; simp only [Specie.Machines.ColBuilder.c2988, r1, seed, w, Specie.Machines.ColBuilder.c5489, hf1]; simp

end Specie.Block.DigSeed
