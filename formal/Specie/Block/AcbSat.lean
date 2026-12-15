import Specie.Block.AcbAlg
import Specie.Block.ReleaseFeeTotals
import Specie.Block.AcbRows4

/-!
Satisfaction of the block balance gates `AcbBind.ogc4` and `AcbBind.ogc5`.
At the block's last row, the coinbase limb sums, the block's emission, the accumulated security
fees and the release fees cancel, so both gates hold modulo the field prime. The proof combines
the coinbase, release and security-fee totals with the size bounds on transactions and releases.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.AcbSat

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxExact Specie.Block.AcbRows1 Specie.Block.AcbRows2 Specie.Block.AcbRows4 Specie.Block.ConsRows

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- The balance gates `ogc4` and `ogc5` are satisfied given the coinbase equals emission plus fees. -/
theorem acb_sat (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hbound : ∀ tx ∈ b.txs, tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h)
    (hseg2 : 2 ≤ segs)
    (hI : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295)
    (ht : Int) (hht : 0 ≤ ht) (hpub : pub 118 + 65536 * pub 119 = ht)
    (em : Int) (hEm : pub 24 = em % 65536 ∧ pub 25 = em / 65536)
    (hce : (b.coinbase.map (fun c => c.amount)).sum
      = em + (b.txs.map (fun tx => (tx.inputs.map (fun x => x.coin.amount)).sum * Specie.Machines.SecFee.bpsAtHeight ht / 10000)).sum
        + (b.releases.map (fun a => a.gross-a.net)).sum)
    (hntx : b.txs.length ≤ 1024) (hrel : b.releases.length ≤ 32)
    (fb : s.pRELFB = releaseFeeBits b (segSpecsOf H b) h)
    (feeBound : ∀ a ∈ b.releases, 0 ≤ a.gross-a.net ∧ a.gross-a.net < 4294967296) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      [Specie.Extracted.AcbBind.ogc4, Specie.Extracted.AcbBind.ogc5] := by
  have hh := F.hh
  have hseg := F.hL
  have h2 : 2 ≤ h := by omega
  have hC0 := coinbase_total F F.h1 F.h2 hseg2 0 (Or.inl rfl) (Specie.Machines.ColBuilder.c531 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) rfl (fun r => by simp only [Specie.Machines.ColBuilder.c531]; ring)
  have hC1 := coinbase_total F F.h1 F.h2 hseg2 1 (Or.inr rfl) (Specie.Machines.ColBuilder.c532 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) rfl (fun r => by simp only [Specie.Machines.ColBuilder.c532]; ring)
  obtain ⟨fee0,feeHi,feeSum⟩ := Specie.Block.ReleaseFeeTotals.totals H b segs h n s wired pub
    h2 hseg2 hseg F.gross_bits fb feeBound
  have hsec := sec_total F hsh hbound hstx hseg hseg2 hI ht hht hpub
  have hb := sec_lo_bound F hsh hstx hseg hseg2
  simp only [if_true, if_false, show ¬ ((1 : Nat) = 0) from by decide] at hC0 hC1
  have hlimb : (b.coinbase.map (fun c => c.amount % 65536)).sum + 65536 * (b.coinbase.map (fun c => c.amount / 65536)).sum
      = (b.coinbase.map (fun c => c.amount)).sum := by
    simpa [List.map_map, Function.comp_def] using limbs_sum (b.coinbase.map (fun c => c.amount))
  have hlo := sum_bound (fun c : Coin => c.amount % 65536) 65535 (by norm_num) b.coinbase
    (fun x _ => ⟨Int.emod_nonneg _ (by norm_num), by have := Int.emod_lt_of_pos x.amount (b := 65536) (by norm_num); (try dsimp only); omega⟩)
  have hcl : b.coinbase.length ≤ 2 := F.h2
  have hem0 : 0 ≤ em % 65536 := Int.emod_nonneg _ (by norm_num)
  have hem1 : em % 65536 < 65536 := Int.emod_lt_of_pos _ (by norm_num)
  refine Specie.Block.AcbAlg.acb_alg (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (fun r => by rw [Specie.Machines.EnvOf.pp_8]; split_ifs <;> simp) ?_
  intro r hr
  rw [Specie.Machines.EnvOf.pp_8] at hr
  have hrr : r + 1 = segs * h := by
    by_contra hc; simp [hc] at hr
  have e : segs * h = (segs - 1) * h + h := by
    conv_lhs => rw [show segs = (segs - 1) + 1 by omega]
    rw [Nat.succ_mul]
  have hrR : r = (segs - 1) * h + (h - 1) := by omega
  subst hrR
  have hlen : ((b.coinbase.map (fun c => c.amount % 65536)).sum) ≤ 65535 * (b.coinbase.length : Int) := by
    simpa [List.map_map, Function.comp_def] using hlo.2
  have hnt : (b.txs.length : Int) ≤ 1024 := by exact_mod_cast hntx
  have hrl : (b.releases.length : Int) ≤ 32 := by exact_mod_cast hrel
  have hcl' : (b.coinbase.length : Int) ≤ 2 := by exact_mod_cast hcl
  have hlo0 : 0 ≤ (b.coinbase.map (fun c => c.amount % 65536)).sum := by
    simpa [List.map_map, Function.comp_def] using hlo.1
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [hb.1, hb.2, fee0, feeHi, hC0, hlen, hlo0, hem0, hem1, hEm.1, hnt, hrl]
  · nlinarith [hb.1, hb.2, fee0, feeHi, hC0, hlen, hlo0, hem0, hem1, hEm.1, hnt, hrl]
  · omega

end Specie.Block.AcbSat
