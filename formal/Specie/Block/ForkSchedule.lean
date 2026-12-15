import Specie.Gen.AirColumns
import Specie.Gen.ExtractedForkDomain
import Specie.Gen.LiftForkDomain
import Specie.Machines.DigestLink
import Specie.Gen.AirColumnSymbols

/-!
Derives the fork-domain half of the signing domain from the AIR constraints instead of assuming it.

The seed word reads the cells FD_D and FD_D+1, and the protocol says those cells carry the low and
high 16 bits of the fork id. Neither fact says the cells hold the schedule's value at the
authenticated height. This module closes that step from the extracted constraint fragment.

The fork half is complete: each limb is pinned to the selected pair's fork, and every production
entry has fork 0, so both limbs are zero on every row whichever pair is selected.
The network half is only a membership: the public network id is one of the three designated
networks. It cannot say which one, because the three schedules are identical.
If a schedule ever gains an entry with a non-zero fork, fork_limbs_zero stops being provable;
that is the intended tripwire, and the activation-comparison constraints would then be needed.
-/

namespace Specie.ForkDomain

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Extracted.ForkDomain

/-- Both derived fork limbs are zero on any row, for any selector assignment. -/
theorem fork_limbs_zero (l n lp np pub_ : Nat → Int) (FIRST LAST TRANS : Int)
    (h72 : ogc72 l n lp np pub_ FIRST LAST TRANS = 0)
    (h73 : ogc73 l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_FD_D = 0 ∧ l c_FD_D_1 = 0 := by
  simp only [ogc72] at h72
  simp only [ogc73] at h73
  exact ⟨by linarith, by linarith⟩

private theorem sel_bool {x : Int} (h : x * (x - 1) = 0) : x = 0 ∨ x = 1 := by
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- The public network id is one of the three designated ids, and its high limb is zero. -/
theorem network_is_designated (l n lp np pub_ : Nat → Int) (FIRST LAST TRANS : Int)
    (h5 : ogc5 l n lp np pub_ FIRST LAST TRANS = 0)
    (h9 : ogc9 l n lp np pub_ FIRST LAST TRANS = 0)
    (h11 : ogc11 l n lp np pub_ FIRST LAST TRANS = 0)
    (h13 : ogc13 l n lp np pub_ FIRST LAST TRANS = 0)
    (h135 : ogc135 l n lp np pub_ FIRST LAST TRANS = 0)
    (h136 : ogc136 l n lp np pub_ FIRST LAST TRANS = 0) :
    (pub_ Specie.Gen.AirColumns.PI_NETWORK = 1 ∨ pub_ Specie.Gen.AirColumns.PI_NETWORK = 2
      ∨ pub_ Specie.Gen.AirColumns.PI_NETWORK = 3) ∧ pub_ (Specie.Gen.AirColumns.PI_NETWORK + 1) = 0 := by
  simp only [ogc5] at h5
  simp only [ogc9] at h9
  simp only [ogc11] at h11
  simp only [ogc13] at h13
  simp only [ogc135] at h135
  simp only [ogc136] at h136
  refine ⟨?_, by linarith⟩
  rcases sel_bool h9 with a | a <;> rcases sel_bool h11 with b | b <;> rcases sel_bool h13 with c | c <;>
    rw [a, b, c] at h5 h135 <;> (try norm_num at h5) <;> (try norm_num at h135) <;> (try norm_num)
  · exact Or.inr (Or.inr (by omega))
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)


section FromModP
open Specie.Trace Specie.Machines.LiftCore

variable {t : Trace}

/-- fork_limbs_zero derived from mod-p satisfaction of the two constraints at any row. -/
theorem fork_limbs_zero_modp (C : Canon t) (B : Bools t) (D : DRanges t)
    (m72 : SatModP t ogc72) (m73 : SatModP t ogc73) (r : Nat) (hr : r < t.T) :
    t.main r Specie.Gen.AirColumns.FD_D = 0 ∧ t.main r (Specie.Gen.AirColumns.FD_D + 1) = 0 :=
  fork_limbs_zero (t.main r) (t.main (nextRow t.T r)) (t.pp r) (t.pp (nextRow t.T r)) t.pub_
    (first r) (last t.T r) (trans t.T r)
    (Specie.Gen.LiftForkDomain.lift_ogc72 C B D m72 r hr)
    (Specie.Gen.LiftForkDomain.lift_ogc73 C B D m73 r hr)

/-- network_is_designated derived from mod-p satisfaction of its constraints at any row. -/
theorem network_is_designated_modp (C : Canon t) (B : Bools t) (D : DRanges t)
    (m5 : SatModP t ogc5) (m9 : SatModP t ogc9) (m11 : SatModP t ogc11) (m13 : SatModP t ogc13)
    (m135 : SatModP t ogc135) (m136 : SatModP t ogc136) (r : Nat) (hr : r < t.T) :
    (t.pub_ Specie.Gen.AirColumns.PI_NETWORK = 1 ∨ t.pub_ Specie.Gen.AirColumns.PI_NETWORK = 2
      ∨ t.pub_ Specie.Gen.AirColumns.PI_NETWORK = 3)
    ∧ t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + 1) = 0 :=
  network_is_designated (t.main r) (t.main (nextRow t.T r)) (t.pp r) (t.pp (nextRow t.T r)) t.pub_
    (first r) (last t.T r) (trans t.T r)
    (Specie.Gen.LiftForkDomain.lift_ogc5 C B D m5 r hr)
    (Specie.Gen.LiftForkDomain.lift_ogc9 C B D m9 r hr)
    (Specie.Gen.LiftForkDomain.lift_ogc11 C B D m11 r hr)
    (Specie.Gen.LiftForkDomain.lift_ogc13 C B D m13 r hr)
    (Specie.Gen.LiftForkDomain.lift_ogc135 C B D m135 r hr)
    (Specie.Gen.LiftForkDomain.lift_ogc136 C B D m136 r hr)

end FromModP

end Specie.ForkDomain


