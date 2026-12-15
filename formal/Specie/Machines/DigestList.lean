import Specie.Machines.OpDigest
import Specie.Protocol.ExecLink
import Mathlib.Tactic

/-!
The op list of a segmented trace.

If the fold gate fires exactly on row 1 of each segment from `ncb` on, the executed op list is
the map of the per-segment leaf over those segments, in order.
This is pure list reasoning on `Specie.Machines.OpDigest.opList`. The trace-specific facts
(which rows the gate fires on, and what each leaf is) are the hypotheses `hz`, `hne` and
`hleaf`, which `DigestLink` discharges from the construction.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.DigestList

open Specie.Trace Specie.Machines.LockAuth Specie.Machines.OpDigest

variable (t : Trace) (P : Word → Word → Word)

theorem opList_flat (r0 : Nat) : ∀ n, (∀ r, r0 ≤ r → r < r0 + n → opGate t r = 0) →
    opList t P (r0 + n) = opList t P r0 := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hz
    have h1 : opList t P (r0 + n + 1) = opList t P (r0 + n) := by
      simp [opList, hz (r0 + n) (by omega) (by omega)]
    rw [← Nat.add_assoc, h1]; exact ih (fun r h1 h2 => hz r h1 (by omega))

/-- For one segment whose gate fires only on row 1, the op list gains at most one leaf. -/
theorem opList_block (h m : Nat) (hh : 2 ≤ h) (hz : ∀ i, i < h → i ≠ 1 → opGate t (m * h + i) = 0) :
    opList t P (m * h + h) = opList t P (m * h) ++ (if opGate t (m * h + 1) = 0 then [] else [P (opWord t (m * h + 1)) (word t (m * h + 1) 1018)]) := by
  have e0 : opList t P (m * h + 1) = opList t P (m * h) := by
    simp [opList, show opGate t (m * h) = 0 by simpa using hz 0 (by omega) (by omega)]
  have e1 : opList t P (m * h + 1 + 1) = opList t P (m * h) ++ (if opGate t (m * h + 1) = 0 then [] else [P (opWord t (m * h + 1)) (word t (m * h + 1) 1018)]) := by
    rw [opList, e0]
  have e2 := opList_flat t P (m * h + 2) (h - 2) (fun r h1 h2 => by
    have := hz (r - m * h) (by omega) (by omega)
    rwa [show m * h + (r - m * h) = r by omega] at this)
  rw [show m * h + h = m * h + 2 + (h - 2) by omega, e2]
  exact e1

theorem div_seg (h m i : Nat) (hi : i < h) : (m * h + i) / h = m := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi]; rfl

/-- The op list of the whole trace is the per-segment leaf over segments from ncb on. -/
theorem opList_segments (h L ncb : Nat) (hh : 2 ≤ h)
    (hz : ∀ r, (¬ ∃ j, ncb ≤ j ∧ j < L ∧ r = j * h + 1) → opGate t r = 0)
    (hne : ∀ j, ncb ≤ j → j < L → opGate t (j * h + 1) ≠ 0) (hT : L * h ≤ t.T - 1) :
    opList t P (t.T - 1) =
      ((List.range L).filter (fun j => decide (ncb ≤ j))).map (fun j => P (opWord t (j * h + 1)) (word t (j * h + 1) 1018)) := by
  have step : ∀ m, m ≤ L → opList t P (m * h) =
      ((List.range m).filter (fun j => decide (ncb ≤ j))).map (fun j => P (opWord t (j * h + 1)) (word t (j * h + 1) 1018)) := by
    intro m; induction m with
    | zero => intro _; simp [opList]
    | succ m ih =>
      intro hm
      have hblk := opList_block t P h m hh (fun i hi hne1 => by
        apply hz
        rintro ⟨j, _, _, hj⟩
        have a : (m * h + i) / h = m := div_seg h m i hi
        have b : (j * h + 1) / h = j := div_seg h j 1 (by omega)
        rw [hj, b] at a
        subst a
        omega)
      rw [Nat.succ_mul, hblk, ih (by omega), List.range_succ, List.filter_append, List.map_append]
      by_cases hc : ncb ≤ m
      · have hg : opGate t (m * h + 1) ≠ 0 := hne m hc (by omega)
        simp [hg, hc]
      · have hg : opGate t (m * h + 1) = 0 := hz _ (by rintro ⟨j, hj1, _, hj⟩; have := div_seg h m 1 (by omega); have := div_seg h j 1 (by omega); rw [hj] at *; omega)
        simp [hg, hc]
  have hfl := opList_flat t P (L * h) (t.T - 1 - L * h) (fun r h1 h2 => by
    apply hz
    rintro ⟨j, _, hj2, hj⟩
    have : j * h + 1 < L * h := by
      have : (j + 1) * h ≤ L * h := Nat.mul_le_mul_right h hj2
      rw [Nat.add_mul] at this; omega
    omega)
  rw [show t.T - 1 = L * h + (t.T - 1 - L * h) by omega, hfl]
  exact step L (le_refl L)

theorem filter_range_map {α β : Type} (ss : List α) (ncb : Nat) (f : Nat → β) (g : α → β)
    (hfg : ∀ j (hj : j < ss.length), ncb ≤ j → f j = g ss[j]) :
    ((List.range ss.length).filter (fun j => decide (ncb ≤ j))).map f = (ss.drop ncb).map g := by
  have key : ∀ m (hm : m ≤ ss.length), ((List.range m).filter (fun j => decide (ncb ≤ j))).map f = ((ss.take m).drop ncb).map g := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hlt : m < ss.length := by omega
      rw [List.range_succ, List.filter_append, List.map_append, ih (by omega), List.take_succ, List.getElem?_eq_getElem hlt]
      by_cases hc : ncb ≤ m
      · have e : (ss.take m ++ [ss[m]]).drop ncb = (ss.take m).drop ncb ++ [ss[m]] := by
          rw [List.drop_append_of_le_length (by simp [List.length_take]; omega)]
        rw [Option.toList_some, e, List.map_append]
        simp [hc, hfg m hlt hc]
      · have e1 : (ss.take m).drop ncb = [] := by
          apply List.drop_of_length_le; simp [List.length_take]; omega
        have e2 : (ss.take m ++ [ss[m]]).drop ncb = [] := by
          apply List.drop_of_length_le; simp [List.length_take]; omega
        rw [Option.toList_some, e1, e2]
        simp [hc]
  simpa using key ss.length le_rfl

end Specie.Machines.DigestList
