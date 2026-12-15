import Specie.Machines.LiftCore
import Specie.Gen.AirColumnSymbols
import Specie.Gen.ExtractedBridgeSuffix
import Specie.Machines.CanonicalLayout
import Specie.Machines.TraceSemantics
import Mathlib.Tactic

/-!
Proves from the extracted block-AIR constraints that bridge transactions form a suffix of the
block: once a bridge lock or registration transaction completes, a sticky flag is set, and every
later transaction start carries a lock or registration selector, so no ordinary spend can follow.
The argument is given both over the integers and from modular satisfaction with canonical cells.
-/

namespace Specie.Machines.BridgeSuffix

open Specie.Trace Specie.AirCol Specie.Layout Specie.Extracted.BridgeSuffix

/-- After a completed bridge transaction every later transaction start is a lock or registration. -/
theorem later_start_is_bridge (t : Trace) {segs h : Nat} (L : Layout segs h t.pp)
    (holdFlag : Sat t ogc6) (advanceFlag : Sat t ogc9) (startRule : Sat t ogc1)
    (b r : Nat) (later : b < r) (hr : r < t.T) (endRow : t.pp b 3 = 1)
    (bridge : t.main b c_SLOCKW + t.main b c_SREGW = 1) (start : t.main r c_STXSW = 1) :
    t.main r c_SLKTX + t.main r c_SRGTX = 1 := by
  have firstFlag := advanceFlag.interior b (by omega)
  simp only [ogc9, one_mul, endRow, bridge, mul_one] at firstFlag
  have flag : ∀ k, b < k → k < t.T → t.main k c_ANYBRG = 1 := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro hbk hk
      by_cases eq : b = k
      · subst k; linarith
      have prev := ih (by omega) (by omega)
      by_cases atEnd : k < segs * h ∧ k % h = h - 1
      · have step := advanceFlag.interior k hk
        simp [ogc9, L.smlast, atEnd, prev] at step
        omega
      · have step := holdFlag.interior k hk
        simp [ogc6, L.smlast, atEnd, prev] at step
        omega
  have rule := startRule.row r hr
  simp only [ogc1, start, flag r later hr, one_mul] at rule
  omega

/-- The constraints the suffix argument uses, as enforced by the field verifier. -/
def gates : List Gate := [Specie.Extracted.BridgeSuffix.ogc1, Specie.Extracted.BridgeSuffix.ogc6,
  Specie.Extracted.BridgeSuffix.ogc9]

/-- Under modular satisfaction no ordinary spend starts after a completed bridge operation. -/
theorem later_start_ne_spend {t : Trace} {segs h : Nat} (L : Layout segs h t.pp)
    (canon : Specie.Machines.LiftCore.CanonCells t) (air : Specie.Lift.SatAllModP t gates)
    (b r : Nat) (later : b < r) (hr : r < t.T) (endRow : t.pp b 3 = 1)
    (bridge : t.main b c_SLOCKW + t.main b c_SREGW = 1) (start : t.main r c_STXSW = 1)
    (lockOff : t.main r c_SLKTX = 0) (regOff : t.main r c_SRGTX = 0) : False := by
  have advance (i : Nat) (hi : i+1 < t.T) (atEnd : t.pp i 3 = 1)
      (one : t.main i c_SLOCKW + t.main i c_SREGW = 1 ∨ t.main i c_ANYBRG = 1) :
      t.main (i+1) c_ANYBRG = 1 := by
    have step := air ogc9 (by simp [gates]) i (by omega)
    simp only [ogc9, Specie.Trace.trans, if_pos hi, nextRow, Nat.mod_eq_of_lt hi, atEnd, one_mul] at step
    have bounds := canon.main (i+1) c_ANYBRG
    rcases one with br | prior
    · rw [br, mul_one] at step; omega
    · rw [prior, one_mul] at step; omega
  have flag : ∀ i, b < i → i < t.T → t.main i c_ANYBRG = 1 := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro laterI room
      by_cases eq : b = i
      · subst i; exact advance b room endRow (Or.inl bridge)
      have prior := ih (by omega) (by omega)
      by_cases atEnd : i < segs*h ∧ i % h = h-1
      · exact advance i room (by simp [L.smlast, atEnd]) (Or.inr prior)
      · have step := air ogc6 (by simp [gates]) i (by omega)
        have bounds := canon.main (i+1) c_ANYBRG
        simp [ogc6, Specie.Trace.trans, room, nextRow, Nat.mod_eq_of_lt room, L.smlast, atEnd, prior] at step
        omega
  have rule := air ogc1 (by simp [gates]) r hr
  simp [ogc1, start, flag r later hr, lockOff, regOff] at rule

end Specie.Machines.BridgeSuffix
