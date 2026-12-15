import Specie.Gen.ExtractedTxVersion
import Specie.Machines.TraceSemantics
import Specie.Machines.CanonicalLayout
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Specie.Gen.AirColumnSymbols

/-!
Tx version: a transaction's version selector is one value over the whole transaction.
From the machine-extracted tx_version gates, under the row semantics and the canonical layout,
the selector SLKTX (and SRGTX) is constant from the transaction's first fold row, where the signed
digest is seeded with it, to its tx-end, where the economics read it. A trailing bridge segment
forces that value.
It does not say that the value the signed digest folds is what the signer signed; that rests on
the lane weld and the Poseidon2 fold.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.TxVersion

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Layout Specie.Extracted.TxVersion


/-- SLKTX holds within a segment. -/
theorem slktx_hold (l n lp np pub_ : Nat → Int) (FIRST LAST TRANS : Int)
    (htrans : TRANS = 1) (hnot : lp 3 = 0) (h : ogc53 l n lp np pub_ FIRST LAST TRANS = 0) : n 4378 = l c_SLKTX := by
  simp only [ogc53, htrans, hnot] at h; omega

/-- SRGTX holds within a segment. -/
theorem srgtx_hold (l n lp np pub_ : Nat → Int) (FIRST LAST TRANS : Int)
    (htrans : TRANS = 1) (hnot : lp 3 = 0) (h : ogc54 l n lp np pub_ FIRST LAST TRANS = 0) : n 4380 = l c_SRGTX := by
  simp only [ogc54, htrans, hnot] at h; omega

/-- SLKTX is carried across a segment boundary whose next segment continues the transaction. -/
theorem slktx_broadcast (l n lp np pub_ : Nat → Int) (FIRST LAST TRANS : Int)
    (htrans : TRANS = 1) (hlast : lp 3 = 1) (hcont : n 2959 + n 2954 - n 2962 = 1)
    (h : ogc72 l n lp np pub_ FIRST LAST TRANS = 0) : n 4378 = l c_SLKTX := by
  simp only [ogc72, htrans, hlast, one_mul] at h
  rw [hcont] at h; omega

theorem srgtx_broadcast (l n lp np pub_ : Nat → Int) (FIRST LAST TRANS : Int)
    (htrans : TRANS = 1) (hlast : lp 3 = 1) (hcont : n 2959 + n 2954 - n 2962 = 1)
    (h : ogc73 l n lp np pub_ FIRST LAST TRANS = 0) : n 4380 = l c_SRGTX := by
  simp only [ogc73, htrans, hlast, one_mul] at h
  rw [hcont] at h; omega

/-- A tx-end row carrying the lock marker is followed by a lock segment. -/
theorem lock_next (l n lp np pub_ : Nat → Int) (FIRST LAST TRANS : Int)
    (htrans : TRANS = 1) (hend : l c_STXEW = 1) (hlk : l c_SLKTX = 1)
    (h : ogc68 l n lp np pub_ FIRST LAST TRANS = 0) : n 4374 = 1 := by
  simp only [ogc68, htrans, hend, hlk, one_mul] at h; omega

/-- A tx-end row carrying the register marker is followed by a register segment. -/
theorem register_next (l n lp np pub_ : Nat → Int) (FIRST LAST TRANS : Int)
    (htrans : TRANS = 1) (hend : l c_STXEW = 1) (hrg : l c_SRGTX = 1)
    (h : ogc69 l n lp np pub_ FIRST LAST TRANS = 0) : n 4376 = 1 := by
  simp only [ogc69, htrans, hend, hrg, one_mul] at h; omega

/-- A tx-end followed by a lock segment carries SLKTX = 1. -/
theorem lock_converse (l n lp np pub_ : Nat → Int) (FIRST LAST TRANS : Int)
    (htrans : TRANS = 1) (hend : l c_STXEW = 1) (hlock : n 4374 = 1)
    (h : ogc70 l n lp np pub_ FIRST LAST TRANS = 0) : l c_SLKTX = 1 := by
  simp only [ogc70, htrans, hend, hlock] at h; omega

/-- A lock segment's predecessor row is a tx-end. -/
theorem lock_predecessor (l n lp np pub_ : Nat → Int) (FIRST LAST TRANS : Int)
    (htrans : TRANS = 1) (hlast : lp 3 = 1) (hlock : n 4374 = 1)
    (h : ogc74 l n lp np pub_ FIRST LAST TRANS = 0) : l c_STXEW = 1 := by
  simp only [ogc74, htrans, hlast, hlock] at h; omega

/-- A tx-end followed by a register segment carries SRGTX = 1. -/
theorem register_converse (l n lp np pub_ : Nat → Int) (FIRST LAST TRANS : Int)
    (htrans : TRANS = 1) (hend : l c_STXEW = 1) (hreg : n 4376 = 1)
    (h : ogc71 l n lp np pub_ FIRST LAST TRANS = 0) : l c_SRGTX = 1 := by
  simp only [ogc71, htrans, hend, hreg] at h; omega

/-- The lock-end marker: STXLOCKW = STXEW * SLKTX on every row. -/
theorem marker (l n lp np pub_ : Nat → Int) (FIRST LAST TRANS : Int)
    (h : ogc102 l n lp np pub_ FIRST LAST TRANS = 0) : l c_STXLOCKW = l c_STXEW * l c_SLKTX := by
  simp only [ogc102] at h; omega

/-- The lock and register selectors are mutually exclusive and boolean. -/
theorem exclusive (l n lp np pub_ : Nat → Int) (FIRST LAST TRANS : Int)
    (h : ogc104 l n lp np pub_ FIRST LAST TRANS = 0) : l c_SLKTX * l c_SRGTX = 0 := by simp only [ogc104] at h; omega
theorem slktx_bool (l n lp np pub_ : Nat → Int) (FIRST LAST TRANS : Int)
    (h : ogc103 l n lp np pub_ FIRST LAST TRANS = 0) : l c_SLKTX = 0 ∨ l c_SLKTX = 1 := by
  simp only [ogc103] at h
  rcases mul_eq_zero.mp h with h0 | h1
  · left; exact h0
  · right; omega

/-- STXSW = DEL * (1 - PREVDEL). -/
theorem stxsw_derived (l n lp np pub_ : Nat → Int) (FIRST LAST TRANS : Int)
    (h : ogc84 l n lp np pub_ FIRST LAST TRANS = 0) : l c_STXSW = l c_DEL * (1 - l c_PREVDEL) := by
  simp only [ogc84] at h; omega


variable {t : Trace} {segs h : Nat}

/-- The continuation predicate at a segment's first row: a delete continuation or an output. -/
def Continues (t : Trace) (r : Nat) : Prop := t.main r c_OUT + t.main r c_DEL - t.main r c_STXSW = 1

theorem slktx_step (L : Layout segs h t.pp) (hs : SatAll t [ogc53, ogc72]) (r : Nat) (hr : r + 1 < t.T)
    (hreal : r + 1 < segs * h) (hcont : t.pp r 3 = 1 → Continues t (r + 1)) :
    t.main (r + 1) c_SLKTX = t.main r c_SLKTX := by
  have h53 := (hs ogc53 (by simp)).interior r hr
  have h72 := (hs ogc72 (by simp)).interior r hr
  have hsm := L.smlast r
  by_cases hb : r < segs * h ∧ r % h = h - 1
  · have : t.pp r 3 = 1 := by rw [hsm]; simp [hb]
    exact slktx_broadcast _ _ _ _ _ _ _ _ rfl this (hcont this) h72
  · have : t.pp r 3 = 0 := by rw [hsm]; simp [hb]
    exact slktx_hold _ _ _ _ _ _ _ _ rfl this h53

/-- SLKTX is one value over a whole transaction's rows. -/
theorem slktx_const (L : Layout segs h t.pp) (hs : SatAll t [ogc53, ogc72]) (a b : Nat) (hab : a ≤ b)
    (hreal : b < segs * h) (hT : segs * h ≤ t.T)
    (hcont : ∀ r, a ≤ r → r < b → t.pp r 3 = 1 → Continues t (r + 1)) :
    ∀ r, a ≤ r → r ≤ b → t.main r c_SLKTX = t.main a c_SLKTX := by
  intro r har hrb
  induction r with
  | zero => have : a = 0 := by omega
            subst this; rfl
  | succ k ih =>
    by_cases hk : a ≤ k
    · have hkb : k < b := by omega
      have step := slktx_step L hs k (by omega) (by omega) (hcont k hk hkb)
      rw [step]; exact ih hk (by omega)
    · have : a = k + 1 := by omega
      subst this; rfl

/-- A trailing lock segment forces the transaction's version. -/
theorem lock_forces_v2 (L : Layout segs h t.pp) (hs : SatAll t [ogc70, ogc74]) (e : Nat) (he : e + 1 < t.T)
    (hlast : t.pp e 3 = 1) (hlock : t.main (e + 1) c_SLOCKW = 1) :
    t.main e c_STXEW = 1 ∧ t.main e c_SLKTX = 1 := by
  have h70 := (hs ogc70 (by simp)).interior e he
  have h74 := (hs ogc74 (by simp)).interior e he
  have hend := lock_predecessor _ _ _ _ _ _ _ _ rfl hlast hlock h74
  exact ⟨hend, lock_converse _ _ _ _ _ _ _ _ rfl hend hlock h70⟩

/-- The authorization chain for a lock transaction, composed from the version facts. -/
theorem lock_tx_version_bound (L : Layout segs h t.pp) (hs : SatAll t [ogc53, ogc70, ogc72, ogc74, ogc102])
    (a e : Nat) (hae : a ≤ e) (hreal : e < segs * h) (hT : segs * h ≤ t.T) (he : e + 1 < t.T)
    (hcont : ∀ r, a ≤ r → r < e → t.pp r 3 = 1 → Continues t (r + 1))
    (hlast : t.pp e 3 = 1) (hlock : t.main (e + 1) c_SLOCKW = 1) :
    (∀ r, a ≤ r → r ≤ e → t.main r c_SLKTX = 1) ∧ t.main e c_STXLOCKW = 1 := by
  have hs' : SatAll t [ogc53, ogc72] := fun g hg => hs g (by simp at hg; rcases hg with h | h <;> simp [h])
  have hs'' : SatAll t [ogc70, ogc74] := fun g hg => hs g (by simp at hg; rcases hg with h | h <;> simp [h])
  obtain ⟨hend, hv⟩ := lock_forces_v2 L hs'' e he hlast hlock
  have hc := slktx_const L hs' a e hae hreal hT hcont
  have ha : t.main a c_SLKTX = 1 := by have := hc e hae le_rfl; rw [this] at hv; exact hv
  refine ⟨fun r har hre => by rw [hc r har hre]; exact ha, ?_⟩
  have h99 := (hs ogc102 (by simp)).row e (by omega)
  have hm := marker _ _ _ _ _ _ _ _ h99
  rw [hm, hend, hv]; norm_num

end Specie.Machines.TxVersion
