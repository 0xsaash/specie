import Specie.Machines.AuthorizationModP
import Specie.Machines.SigLiftCore
import Specie.Gen.LiftBatchMsg
import Specie.Gen.LiftAuthPath
import Specie.Gen.LiftSig
import Specie.Machines.SigState
import Specie.Machines.BatchMsgFold
import Specie.Machines.AuthPathFold
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Signature-component lift: SigSat, MsdSat and ApSat over the integers.

These are the batch's root-set fold, message-set fold and auth-path regions. They follow from the
mod-p premises (sig_gates, batch_msg_gates, auth_path_gates) through the generated lifts
LiftSig, LiftBatchMsg and LiftAuthPath, each reading SigFacts. One lift is by hand: the
auth-path index gate (index = 2 * shifted + bit on path rows), whose factor is bounded only
through the downward index induction. BlockComposition consumes the results.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.SigLift

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Machines.LiftCore Specie.Machines.SigLiftCore

variable {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}

theorem sat_batch_msg (M : ModPremises t segs h E P) (S : SigFacts t) : SatAll t Specie.Gen.LiftBatchMsg.gates :=
  Specie.Gen.LiftBatchMsg.lift_all (canon M) (bools M) (dranges M) S M.batch_msg_gates
theorem sat_auth_path (M : ModPremises t segs h E P) (S : SigFacts t) : SatAll t Specie.Gen.LiftAuthPath.gates :=
  Specie.Gen.LiftAuthPath.lift_all (canon M) (bools M) (dranges M) S M.auth_path_gates
theorem sat_sig (M : ModPremises t segs h E P) (S : SigFacts t) : SatAll t Specie.Gen.LiftSig.gates :=
  Specie.Gen.LiftSig.lift_all (canon M) (bools M) (dranges M) S M.sig_gates

/-- On an auth path, the shifted index is below 2^k and the index below 2^(k+1) at distance k. -/
theorem apidx_range {n : Nat} (K : CanonCells t) (BL : Specie.Machines.SigState.BatchLayout t n) (AL : Specie.Machines.SigState.AuthLayout t n)
    (h0 : SatModP t Specie.Extracted.AuthPath.ogc0) (h1 : SatModP t Specie.Extracted.AuthPath.ogc1)
    (h26 : SatModP t Specie.Extracted.AuthPath.ogc26) (h39 : SatModP t Specie.Extracted.AuthPath.ogc39) :
    ∀ k, k ≤ 15 → ∀ r, r < t.T → r < n * 256 → r % 256 = 148 - k →
      (0 ≤ t.main r c_XM_PIDX ∧ t.main r c_XM_PIDX ≤ 2 ^ k - 1) ∧ (0 ≤ t.main r c_XM_GIDX ∧ t.main r c_XM_GIDX ≤ 2 ^ (k + 1) - 1) := by
  intro k
  induction k with
  | zero =>
    intro _ r hr hn hm
    have h56 : t.pp r 56 = 1 := by rw [AL.row, if_pos ⟨hn, by omega, by omega⟩]
    have h58 : t.pp r 58 = 1 := by rw [BL.last, if_pos ⟨hn, by omega⟩]
    have g26 := h26 r hr; have g1 := h1 r hr
    simp only [Specie.Extracted.AuthPath.ogc26, Specie.Extracted.AuthPath.ogc1, h58, h56, one_mul] at g26 g1
    have c3 := K.main r c_XM_GIDX; have c4 := K.main r c_XM_PIDX
    have hb := b01_range (apbit_bool K h0 r hr h56)
    have z26 := lift1 K.prime g26 (by omega)
    have z1 := lift1 K.prime g1 (by omega)
    norm_num; omega
  | succ k ih =>
    intro hk r hr hn hm
    have h56 : t.pp r 56 = 1 := by rw [AL.row, if_pos ⟨hn, by omega, by omega⟩]
    have h59 : t.pp r 59 = 1 := by rw [AL.link, if_pos ⟨hn, by omega, by omega⟩]
    have hm1 : (r + 1) % 256 = r % 256 + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 256 by norm_num), Nat.mod_eq_of_lt (by omega)]
    have hn1 : r + 1 < n * 256 := by
      by_contra hge; push_neg at hge
      have : r + 1 = n * 256 := by omega
      have : (r + 1) % 256 = 0 := by rw [this, Nat.mul_mod_left]
      omega
    have hlt : r + 1 < t.T := lt_of_lt_of_le hn1 BL.rows
    obtain ⟨-, ih3⟩ := ih (by omega) (r + 1) hlt hn1 (by omega)
    have g39 := h39 r hr
    rw [nextRow_of_lt hlt] at g39
    simp only [Specie.Extracted.AuthPath.ogc39, h59, one_mul] at g39
    have g1 := h1 r hr
    simp only [Specie.Extracted.AuthPath.ogc1, h56, one_mul] at g1
    have c3 := K.main r c_XM_GIDX; have c4 := K.main r c_XM_PIDX; have c3' := K.main (r + 1) c_XM_GIDX
    have hb := b01_range (apbit_bool K h0 r hr h56)
    have e1 : (2:Int) ^ (k + 1) = 2 * 2 ^ k := by ring
    have e2 : (2:Int) ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    have hpk : (0:Int) < 2 ^ k := by positivity
    have hpk' : (2:Int) ^ k ≤ 2 ^ 14 := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at hpk'
    have z39 := lift1 K.prime g39 (by omega)
    have z1 := lift1 K.prime g1 (by omega)
    omega

theorem apidx_of_layout {n : Nat} (K : CanonCells t) (BL : Specie.Machines.SigState.BatchLayout t n) (AL : Specie.Machines.SigState.AuthLayout t n)
    (h0 : SatModP t Specie.Extracted.AuthPath.ogc0) (h1 : SatModP t Specie.Extracted.AuthPath.ogc1)
    (h26 : SatModP t Specie.Extracted.AuthPath.ogc26) (h39 : SatModP t Specie.Extracted.AuthPath.ogc39)
    (r : Nat) (hr : r < t.T) (h56 : t.pp r 56 = 1) :
    (0 ≤ t.main r c_XM_PIDX ∧ t.main r c_XM_PIDX ≤ 32767) ∧ (0 ≤ t.main r c_XM_GIDX ∧ t.main r c_XM_GIDX ≤ 65535) := by
  have hrow : r < n * 256 ∧ 133 ≤ r % 256 ∧ r % 256 ≤ 148 := by
    have hs := h56; rw [AL.row] at hs; split at hs
    · rename_i hc; exact hc
    · exact absurd hs (by norm_num)
  have hk : r % 256 = 148 - (148 - r % 256) := by omega
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := apidx_range K BL AL h0 h1 h26 h39 (148 - r % 256) (by omega) r hr hrow.1 hk
  have hk15 : 148 - r % 256 ≤ 15 := by omega
  have p1 : (2:Int) ^ (148 - r % 256) ≤ 2 ^ 15 := pow_le_pow_right₀ (by norm_num) hk15
  have p2 : (2:Int) ^ (148 - r % 256 + 1) ≤ 2 ^ 16 := pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at p1 p2
  exact ⟨⟨a0, by omega⟩, b0, by omega⟩

/-- SigFacts follows from the batch layouts and the batch's own gates mod p. -/
theorem sigfacts_of {n : Nat} (K : CanonCells t) (BL : Specie.Machines.SigState.BatchLayout t n) (AL : Specie.Machines.SigState.AuthLayout t n)
    (hreal : SatModP t Specie.Extracted.BatchMsg.ogc61) (h0 : SatModP t Specie.Extracted.AuthPath.ogc0)
    (h1 : SatModP t Specie.Extracted.AuthPath.ogc1) (h26 : SatModP t Specie.Extracted.AuthPath.ogc26)
    (h39 : SatModP t Specie.Extracted.AuthPath.ogc39) : SigFacts t where
  pp01 := fun r c hc => by
    simp only [sigPp01Cols, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [BL.msgdone]; split <;> simp
    · rw [BL.msdbind]; split <;> simp
    · rw [BL.glink]; split <;> simp
    · rw [AL.row]; split <;> simp
    · rw [BL.last]; split <;> simp
    · rw [AL.link]; split <;> simp
    · rw [AL.seam]; split <;> simp
    · rw [BL.rsdbind]; split <;> simp
  b8005 := isreal_bool K hreal
  gb8030 := apbit_bool K h0
  apidx := apidx_of_layout K BL AL h0 h1 h26 h39

/-- SigFacts follows from the composition's batch layouts and the mod-p premises. -/
theorem sigfacts_of_M {n : Nat} (M : ModPremises t segs h E P) (BL : Specie.Machines.SigState.BatchLayout t n) (AL : Specie.Machines.SigState.AuthLayout t n) : SigFacts t :=
  sigfacts_of M.canon BL AL (M.batch_msg_gates _ (by simp [Specie.Gen.LiftBatchMsg.gates, Specie.Gen.LiftBatchMsg.gates0, Specie.Gen.LiftBatchMsg.gates1, Specie.Gen.LiftBatchMsg.gates2])) (M.auth_path_gates _ (by simp [Specie.Gen.LiftAuthPath.gates, Specie.Gen.LiftAuthPath.gates0, Specie.Gen.LiftAuthPath.gates1, Specie.Gen.LiftAuthPath.gates2]))
    M.auth_path_idx (M.auth_path_gates _ (by simp [Specie.Gen.LiftAuthPath.gates, Specie.Gen.LiftAuthPath.gates0, Specie.Gen.LiftAuthPath.gates1, Specie.Gen.LiftAuthPath.gates2])) (M.auth_path_gates _ (by simp [Specie.Gen.LiftAuthPath.gates, Specie.Gen.LiftAuthPath.gates0, Specie.Gen.LiftAuthPath.gates1, Specie.Gen.LiftAuthPath.gates2]))

/-- The auth-path index gate holds over the integers, bounded by the index induction. -/
theorem ap_ogc1_lift (M : ModPremises t segs h E P) (S : SigFacts t) : Sat t Specie.Extracted.AuthPath.ogc1 := by
  intro r hr
  have h := M.auth_path_idx r hr
  simp only [Specie.Extracted.AuthPath.ogc1] at h ⊢
  have C := canon M
  rcases S.pp01 r 56 (by decide) with h0 | h1
  · simp only [h0, zero_mul]
  · simp only [h1, one_mul] at h ⊢
    obtain ⟨⟨a0, a1⟩, b0, b1⟩ := S.apidx r hr h1
    have hb := b01_range (S.gb8030 r hr h1)
    exact lift1 C.prime h (by omega)

theorem sig_of_M (M : ModPremises t segs h E P) (S : SigFacts t) : Specie.Machines.SigState.SigSat t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [Specie.Machines.SigState.rseedGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact sat_sig M S _ (by simp [Specie.Gen.LiftSig.gates, Specie.Gen.LiftSig.gates0, Specie.Gen.LiftSig.gates1, Specie.Gen.LiftSig.gates2])
  · intro g hg
    simp only [Specie.Machines.SigState.rholdGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact sat_sig M S _ (by simp [Specie.Gen.LiftSig.gates, Specie.Gen.LiftSig.gates0, Specie.Gen.LiftSig.gates1, Specie.Gen.LiftSig.gates2])
  · intro g hg
    simp only [Specie.Machines.SigState.radvGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact sat_sig M S _ (by simp [Specie.Gen.LiftSig.gates, Specie.Gen.LiftSig.gates0, Specie.Gen.LiftSig.gates1, Specie.Gen.LiftSig.gates2])
  · intro g hg
    simp only [Specie.Machines.SigState.rbindGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact sat_sig M S _ (by simp [Specie.Gen.LiftSig.gates, Specie.Gen.LiftSig.gates0, Specie.Gen.LiftSig.gates1, Specie.Gen.LiftSig.gates2])

theorem msd_of_M (M : ModPremises t segs h E P) (S : SigFacts t) : Specie.Machines.SigState.MsdSat t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [Specie.Machines.SigState.mseedGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact sat_batch_msg M S _ (by simp [Specie.Gen.LiftBatchMsg.gates, Specie.Gen.LiftBatchMsg.gates0, Specie.Gen.LiftBatchMsg.gates1, Specie.Gen.LiftBatchMsg.gates2])
  · intro g hg
    simp only [Specie.Machines.SigState.mholdGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact sat_batch_msg M S _ (by simp [Specie.Gen.LiftBatchMsg.gates, Specie.Gen.LiftBatchMsg.gates0, Specie.Gen.LiftBatchMsg.gates1, Specie.Gen.LiftBatchMsg.gates2])
  · intro g hg
    simp only [Specie.Machines.SigState.madvGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact sat_batch_msg M S _ (by simp [Specie.Gen.LiftBatchMsg.gates, Specie.Gen.LiftBatchMsg.gates0, Specie.Gen.LiftBatchMsg.gates1, Specie.Gen.LiftBatchMsg.gates2])
  · intro g hg
    simp only [Specie.Machines.SigState.mbindGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact sat_batch_msg M S _ (by simp [Specie.Gen.LiftBatchMsg.gates, Specie.Gen.LiftBatchMsg.gates0, Specie.Gen.LiftBatchMsg.gates1, Specie.Gen.LiftBatchMsg.gates2])
  · exact sat_batch_msg M S _ (by simp [Specie.Gen.LiftBatchMsg.gates, Specie.Gen.LiftBatchMsg.gates0, Specie.Gen.LiftBatchMsg.gates1, Specie.Gen.LiftBatchMsg.gates2])
  · exact sat_batch_msg M S _ (by simp [Specie.Gen.LiftBatchMsg.gates, Specie.Gen.LiftBatchMsg.gates0, Specie.Gen.LiftBatchMsg.gates1, Specie.Gen.LiftBatchMsg.gates2])

theorem ap_of_M (M : ModPremises t segs h E P) (S : SigFacts t) : Specie.Machines.SigState.ApSat t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact sat_auth_path M S _ (by simp [Specie.Gen.LiftAuthPath.gates, Specie.Gen.LiftAuthPath.gates0, Specie.Gen.LiftAuthPath.gates1, Specie.Gen.LiftAuthPath.gates2])
  · exact ap_ogc1_lift M S
  · intro g hg
    simp only [Specie.Machines.SigState.apLeftGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact sat_auth_path M S _ (by simp [Specie.Gen.LiftAuthPath.gates, Specie.Gen.LiftAuthPath.gates0, Specie.Gen.LiftAuthPath.gates1, Specie.Gen.LiftAuthPath.gates2])
  · intro g hg
    simp only [Specie.Machines.SigState.apRightGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact sat_auth_path M S _ (by simp [Specie.Gen.LiftAuthPath.gates, Specie.Gen.LiftAuthPath.gates0, Specie.Gen.LiftAuthPath.gates1, Specie.Gen.LiftAuthPath.gates2])
  · exact sat_auth_path M S _ (by simp [Specie.Gen.LiftAuthPath.gates, Specie.Gen.LiftAuthPath.gates0, Specie.Gen.LiftAuthPath.gates1, Specie.Gen.LiftAuthPath.gates2])
  · intro g hg
    simp only [Specie.Machines.SigState.apLinkGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact sat_auth_path M S _ (by simp [Specie.Gen.LiftAuthPath.gates, Specie.Gen.LiftAuthPath.gates0, Specie.Gen.LiftAuthPath.gates1, Specie.Gen.LiftAuthPath.gates2])
  · exact sat_auth_path M S _ (by simp [Specie.Gen.LiftAuthPath.gates, Specie.Gen.LiftAuthPath.gates0, Specie.Gen.LiftAuthPath.gates1, Specie.Gen.LiftAuthPath.gates2])
  · intro g hg
    simp only [Specie.Machines.SigState.apKpGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact sat_auth_path M S _ (by simp [Specie.Gen.LiftAuthPath.gates, Specie.Gen.LiftAuthPath.gates0, Specie.Gen.LiftAuthPath.gates1, Specie.Gen.LiftAuthPath.gates2])
  · intro g hg
    simp only [Specie.Machines.SigState.apSeamGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact sat_auth_path M S _ (by simp [Specie.Gen.LiftAuthPath.gates, Specie.Gen.LiftAuthPath.gates0, Specie.Gen.LiftAuthPath.gates1, Specie.Gen.LiftAuthPath.gates2])

end Specie.Machines.SigLift
