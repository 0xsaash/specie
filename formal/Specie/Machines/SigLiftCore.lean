import Specie.Machines.LiftCore
import Specie.Gen.ExtractedBatchMsg
import Specie.Gen.ExtractedAuthPath
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Core of the signature-component lift.

The generated lifts of the composed AIR's batch regions (batch_msg, auth_path, sig) read facts
beyond the block-side Canon, Bools and DRanges. They are bundled as one premise, SigFacts, and
derived from the batch's preprocessed layouts (closed-form 0/1 selector columns) and the batch's
own booleanity gates mod p (IS_REAL and the auth-path bit). The auth-path index accumulators are
bounded by a downward induction from the top row; that fact feeds the hand lift of the index
gate. The layout-dependent derivations live in SigLift, because this module must stay below
AuthorizationModP.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.SigLiftCore

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Machines.LiftCore

variable {t : Trace}

/-- The batch and auth-path preprocessed selector columns the lifted gates read. -/
def sigPp01Cols : List Nat := [53, 54, 55, 56, 58, 59, 61, 62]

/-- The extra facts the generated batch-region lifts need: 0/1 columns and index bounds. -/
structure SigFacts (t : Trace) : Prop where
  pp01 : ∀ r c, c ∈ sigPp01Cols → t.pp r c = 0 ∨ t.pp r c = 1
  b8005 : ∀ r, r < t.T → t.main r c_MB_IS_REAL = 0 ∨ t.main r c_MB_IS_REAL = 1
  gb8030 : ∀ r, r < t.T → t.pp r 56 = 1 → t.main r c_XM_BIT = 0 ∨ t.main r c_XM_BIT = 1
  apidx : ∀ r, r < t.T → t.pp r 56 = 1 →
    (0 ≤ t.main r c_XM_PIDX ∧ t.main r c_XM_PIDX ≤ 32767) ∧ (0 ≤ t.main r c_XM_GIDX ∧ t.main r c_XM_GIDX ≤ 65535)

theorem isreal_bool (K : CanonCells t) (h : SatModP t Specie.Extracted.BatchMsg.ogc61) (r : Nat) (hr : r < t.T) :
    t.main r c_MB_IS_REAL = 0 ∨ t.main r c_MB_IS_REAL = 1 := by
  have g := h r hr
  simp only [Specie.Extracted.BatchMsg.ogc61] at g
  have c := K.main r c_MB_IS_REAL
  have hz := lift2 K.prime g (by omega) (by omega)
  rcases mul_eq_zero.mp hz with h0 | h0
  · left; exact h0
  · right; linarith

theorem apbit_bool (K : CanonCells t) (h : SatModP t Specie.Extracted.AuthPath.ogc0) (r : Nat) (hr : r < t.T) (h56 : t.pp r 56 = 1) :
    t.main r c_XM_BIT = 0 ∨ t.main r c_XM_BIT = 1 := by
  have g := h r hr
  simp only [Specie.Extracted.AuthPath.ogc0, h56, one_mul] at g
  have c := K.main r c_XM_BIT
  have hz := lift2 K.prime g (by omega) (by omega)
  rcases mul_eq_zero.mp hz with h0 | h0
  · left; exact h0
  · right; linarith


end Specie.Machines.SigLiftCore
