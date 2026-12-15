import Specie.Machines.TxEconomics
import Specie.Machines.MaturationGates
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
What the proof alone attests about a lock's amount, with no body in sight.
`lock_amount_attested` says that on any non-register commit row 0 the trace's word is the amount
word of a concrete integer reconstructed from the trace, and that integer lies in
[21000, 2^32). No body, wire transaction, `ValidTx` or collision alternative appears.
The pieces: limbs 0 and 1 are 16-bit (`TxEconomics.segment_amount_canonical`), limbs 2..11
vanish (`MaturationGates.amt_tail_zero`), and the lower bound comes from the lock's own compare.
Not covered here: the bindings that the segment's lock/mint-commitment pair reaches the
execution root and the bridge root; those welds live elsewhere in the corpus.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.LockAttested

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Machines.LockAuth Specie.Protocol Specie.AuthModP Specie.Machines.LiftCore

variable {t : Trace} {P : Word → Word → Word}

/-- Identifies one lock segment j: its commit row 0, lock flag, non-register flag, row bound. -/
structure LockSegment (t : Trace) (j h : Nat) : Prop where
  sc0 : t.pp (j * h) 0 = 1
  slock : t.main (j * h) c_SLOCKW = 1
  not_reg : t.main (j * h) c_SREGW = 0
  rows : j * h < t.T

/-- The amount the trace carries on a commit row 0: its two 16-bit limbs recombined. -/
def traceAmount (t : Trace) (r : Nat) : Int := t.main r c_INO + 65536 * t.main r c_INO_1

/-- The proof pins a lock's amount to an integer in [21000, 2^32), body-free. -/
theorem lock_amount_attested {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}
    (M : ModPremises t segs h E P) (Ec : Specie.Machines.TxEconomics.EconSat t)
    (C : Canon t) (G : Specie.Machines.MaturationGates.MatGates t)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (S : LockSegment t j h) :
    21000 ≤ traceAmount t (j * h) ∧ traceAmount t (j * h) ≤ 4294967295
      ∧ word t (j * h) 0 = amountWord (traceAmount t (j * h)) := by
  have hreg := S.not_reg
  have hrT := S.rows
  have hsc0 := S.sc0
  obtain ⟨⟨hl0, hl0'⟩, ⟨hl1, hl1'⟩⟩ := Specie.Machines.TxEconomics.segment_amount_canonical M Ec j hj hreg
  have htail := Specie.Machines.MaturationGates.amt_tail_zero C G (j * h) hrT hsc0 hreg
  have hfl : 21000 ≤ traceAmount t (j * h) := by
    -- The statement keeps 21000, the node's lock-amount threshold; the circuit proves a stronger bound.
    have := Specie.Machines.TxEconomics.lock_floor_on_row M (j * h) hrT S.slock S.sc0
    simp only [traceAmount]; omega
  refine ⟨hfl, by simp only [traceAmount]; omega, ?_⟩
  funext i
  have hL : word t (j * h) 0 i = t.main (j * h) i.val := by simp [word]
  rw [hL]
  simp only [amountWord, w, lo16, hi16, traceAmount]
  by_cases h0 : i.val = 0
  · rw [h0, if_pos rfl]; omega
  · rw [if_neg h0]
    by_cases h1 : i.val = 1
    · rw [h1, if_pos rfl]; omega
    · rw [if_neg h1]; exact htail i.val (by omega) i.isLt

end Specie.Block.LockAttested
