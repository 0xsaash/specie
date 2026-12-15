import Specie.Gen.ExtractedStateRail
import Specie.Gen.ExtractedOpStructure
import Specie.Machines.CanonicalLayout
import Specie.Machines.LiftCore
import Mathlib.Tactic

/-!
Field lift of the NNODE rail seed gates (state_rail gc60 to gc71).
This is the one gate family whose integer form is a sum that the per-cell interval analysis of the
lift generator cannot bound: NNODE' * sc1 - (SICM1 - SCBC1 - SCB2C1 + MATC1) * IS * C.
The sum is bounded only jointly: the coefficient is 0/1 on active rows (op one-hot, pins 3/4/5,
SCB2 implies INS, and the Layout facts SCBC1 = sc1 * scb and scb * IS_SEG1 = 0), so it equals
n - k * C with k in {0, 1}, inside (-p, p). Every premise is a lifted gate or a Layout closed form;
no integer-gate premise is assumed.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.LiftRailSeeds
open Specie.Trace Specie.Machines.LiftCore Specie.Layout
variable {t : Trace} {segs h : Nat}

/-- The integer core of the seed lift, over the cells of one row (n is the next row's NNODE limb). -/
theorem nnode_core (hp : Nat.Prime 2130706433) {tr lp1 lp6 lp32 lp36 n ins scb2 mat is srel c del slock sreg i2958 i4824 i2970 : Int}
    (htr : tr = 0 ∨ tr = 1) (h1 : lp1 = 0 ∨ lp1 = 1) (h6 : lp6 = 0 ∨ lp6 = 1) (h32 : lp32 = lp1 * lp6) (h636 : lp6 * lp36 = 0)
    (hn : 0 ≤ n ∧ n < 2130706433) (hc : 0 ≤ c ∧ c < 2130706433)
    (his : is = 0 ∨ is = 1) (hins : ins = 0 ∨ ins = 1) (hscb2 : scb2 = 0 ∨ scb2 = 1) (hmat : mat = 0 ∨ mat = 1)
    (hsrel : srel = 0 ∨ srel = 1) (hdel : del = 0 ∨ del = 1) (hslock : slock = 0 ∨ slock = 1) (hsreg : sreg = 0 ∨ sreg = 1)
    (hpart : ((((del + ins) + slock) + sreg) + mat) - is = 0)
    (hone : del + ins + mat + slock + sreg ≤ 1)
    (hpin3 : lp6 * del = 0) (hpin4 : lp6 * (((slock + sreg) + srel) + mat) = 0)
    (hpin5 : scb2 * ((((srel + mat) + del) + slock) + sreg) = 0)
    (hseg1 : scb2 * (1 - lp36) = 0)
    (hd2958 : i2958 - lp1 * ins = 0) (hd4824 : i4824 - lp1 * scb2 = 0) (hd2970 : i2970 - lp1 * mat = 0)
    (hm : (tr * (((((n * lp1) - ((i2958 * is) * c)) + ((lp32 * is) * c)) + ((i4824 * is) * c)) - ((i2970 * is) * c))) % 2130706433 = 0) :
    tr * (((((n * lp1) - ((i2958 * is) * c)) + ((lp32 * is) * c)) + ((i4824 * is) * c)) - ((i2970 * is) * c)) = 0 := by
  refine mul_liftable hp (bounded_liftable _ (by omega)) (bounded_liftable _ ?_) hm
  subst h32
  have e2958 : i2958 = lp1 * ins := by linarith
  have e4824 : i4824 = lp1 * scb2 := by linarith
  have e2970 : i2970 = lp1 * mat := by linarith
  subst e2958 e4824 e2970
  rcases h1 with rfl | rfl
  · simp
  · simp only [one_mul, mul_one]
    have hx : lp6 * scb2 = 0 := by
      rcases hscb2 with rfl | rfl
      · ring
      · rcases h6 with rfl | rfl
        · ring
        · simp at hseg1 h636; omega
    rcases his with rfl | rfl <;> rcases hins with rfl | rfl <;> rcases h6 with rfl | rfl <;> rcases hscb2 with rfl | rfl <;>
      rcases hmat with rfl | rfl <;> simp at hpin3 hpin4 hpin5 hpart hone hx ⊢ <;> omega

/-- The lifted op-structure gates the seed lift consumes: partition, derivations, pins. -/
structure SeedFacts (t : Trace) : Prop where
  part : Sat t Specie.Extracted.OpStructure.ogc0
  icm1 : Sat t Specie.Extracted.OpStructure.ogc440
  matc1 : Sat t Specie.Extracted.OpStructure.ogc464
  scb2c1 : Sat t Specie.Extracted.OpStructure.ogc477
  pin3 : Sat t Specie.Extracted.OpStructure.ogc481
  pin4 : Sat t Specie.Extracted.OpStructure.ogc479
  pin5 : Sat t Specie.Extracted.OpStructure.ogc473
  seg1 : Sat t Specie.Extracted.OpStructure.ogc475

theorem lift_ogc60 (L : Layout segs h t.pp) (C : Canon t) (B : Bools t) (D : DRanges t) (S : SeedFacts t)
    (hm : SatModP t Specie.Extracted.StateRail.ogc60) : Sat t Specie.Extracted.StateRail.ogc60 := by
  intro r hr
  have h := hm r hr
  simp only [Specie.Extracted.StateRail.ogc60] at h ⊢
  have hpart := S.part r hr; have hicm1 := S.icm1 r hr; have hmatc1 := S.matc1 r hr; have hscb2c1 := S.scb2c1 r hr
  have hpin3 := S.pin3 r hr; have hpin4 := S.pin4 r hr; have hpin5 := S.pin5 r hr; have hseg1 := S.seg1 r hr
  simp only [Specie.Extracted.OpStructure.ogc0, Specie.Extracted.OpStructure.ogc440, Specie.Extracted.OpStructure.ogc464,
    Specie.Extracted.OpStructure.ogc477, Specie.Extracted.OpStructure.ogc481,
    Specie.Extracted.OpStructure.ogc479, Specie.Extracted.OpStructure.ogc473, Specie.Extracted.OpStructure.ogc475] at hpart hicm1 hmatc1 hscb2c1 hpin3 hpin4 hpin5 hseg1
  exact nnode_core C.prime (trans_01 t.T r) (C.pp01 r 1 (by decide)) (C.pp01 r 6 (by decide)) (L.scbc1_mul r) (L.scb_seg1_excl r)
    (C.main (nextRow t.T r) 60) (C.main r 263)
    (B.b 2953 (by decide) r hr) (B.b 2955 (by decide) r hr) (B.b 4608 (by decide) r hr) (B.b 2969 (by decide) r hr)
    (B.b 4375 (by decide) r hr) (B.b 2954 (by decide) r hr) (B.b 4374 (by decide) r hr) (B.b 4376 (by decide) r hr)
    hpart (D.onehot r hr) hpin3 hpin4 hpin5 hseg1 hicm1 hscb2c1 hmatc1 h

theorem lift_ogc61 (L : Layout segs h t.pp) (C : Canon t) (B : Bools t) (D : DRanges t) (S : SeedFacts t)
    (hm : SatModP t Specie.Extracted.StateRail.ogc61) : Sat t Specie.Extracted.StateRail.ogc61 := by
  intro r hr
  have h := hm r hr
  simp only [Specie.Extracted.StateRail.ogc61] at h ⊢
  have hpart := S.part r hr; have hicm1 := S.icm1 r hr; have hmatc1 := S.matc1 r hr; have hscb2c1 := S.scb2c1 r hr
  have hpin3 := S.pin3 r hr; have hpin4 := S.pin4 r hr; have hpin5 := S.pin5 r hr; have hseg1 := S.seg1 r hr
  simp only [Specie.Extracted.OpStructure.ogc0, Specie.Extracted.OpStructure.ogc440, Specie.Extracted.OpStructure.ogc464,
    Specie.Extracted.OpStructure.ogc477, Specie.Extracted.OpStructure.ogc481,
    Specie.Extracted.OpStructure.ogc479, Specie.Extracted.OpStructure.ogc473, Specie.Extracted.OpStructure.ogc475] at hpart hicm1 hmatc1 hscb2c1 hpin3 hpin4 hpin5 hseg1
  exact nnode_core C.prime (trans_01 t.T r) (C.pp01 r 1 (by decide)) (C.pp01 r 6 (by decide)) (L.scbc1_mul r) (L.scb_seg1_excl r)
    (C.main (nextRow t.T r) 61) (C.main r 264)
    (B.b 2953 (by decide) r hr) (B.b 2955 (by decide) r hr) (B.b 4608 (by decide) r hr) (B.b 2969 (by decide) r hr)
    (B.b 4375 (by decide) r hr) (B.b 2954 (by decide) r hr) (B.b 4374 (by decide) r hr) (B.b 4376 (by decide) r hr)
    hpart (D.onehot r hr) hpin3 hpin4 hpin5 hseg1 hicm1 hscb2c1 hmatc1 h

theorem lift_ogc62 (L : Layout segs h t.pp) (C : Canon t) (B : Bools t) (D : DRanges t) (S : SeedFacts t)
    (hm : SatModP t Specie.Extracted.StateRail.ogc62) : Sat t Specie.Extracted.StateRail.ogc62 := by
  intro r hr
  have h := hm r hr
  simp only [Specie.Extracted.StateRail.ogc62] at h ⊢
  have hpart := S.part r hr; have hicm1 := S.icm1 r hr; have hmatc1 := S.matc1 r hr; have hscb2c1 := S.scb2c1 r hr
  have hpin3 := S.pin3 r hr; have hpin4 := S.pin4 r hr; have hpin5 := S.pin5 r hr; have hseg1 := S.seg1 r hr
  simp only [Specie.Extracted.OpStructure.ogc0, Specie.Extracted.OpStructure.ogc440, Specie.Extracted.OpStructure.ogc464,
    Specie.Extracted.OpStructure.ogc477, Specie.Extracted.OpStructure.ogc481,
    Specie.Extracted.OpStructure.ogc479, Specie.Extracted.OpStructure.ogc473, Specie.Extracted.OpStructure.ogc475] at hpart hicm1 hmatc1 hscb2c1 hpin3 hpin4 hpin5 hseg1
  exact nnode_core C.prime (trans_01 t.T r) (C.pp01 r 1 (by decide)) (C.pp01 r 6 (by decide)) (L.scbc1_mul r) (L.scb_seg1_excl r)
    (C.main (nextRow t.T r) 62) (C.main r 265)
    (B.b 2953 (by decide) r hr) (B.b 2955 (by decide) r hr) (B.b 4608 (by decide) r hr) (B.b 2969 (by decide) r hr)
    (B.b 4375 (by decide) r hr) (B.b 2954 (by decide) r hr) (B.b 4374 (by decide) r hr) (B.b 4376 (by decide) r hr)
    hpart (D.onehot r hr) hpin3 hpin4 hpin5 hseg1 hicm1 hscb2c1 hmatc1 h

theorem lift_ogc63 (L : Layout segs h t.pp) (C : Canon t) (B : Bools t) (D : DRanges t) (S : SeedFacts t)
    (hm : SatModP t Specie.Extracted.StateRail.ogc63) : Sat t Specie.Extracted.StateRail.ogc63 := by
  intro r hr
  have h := hm r hr
  simp only [Specie.Extracted.StateRail.ogc63] at h ⊢
  have hpart := S.part r hr; have hicm1 := S.icm1 r hr; have hmatc1 := S.matc1 r hr; have hscb2c1 := S.scb2c1 r hr
  have hpin3 := S.pin3 r hr; have hpin4 := S.pin4 r hr; have hpin5 := S.pin5 r hr; have hseg1 := S.seg1 r hr
  simp only [Specie.Extracted.OpStructure.ogc0, Specie.Extracted.OpStructure.ogc440, Specie.Extracted.OpStructure.ogc464,
    Specie.Extracted.OpStructure.ogc477, Specie.Extracted.OpStructure.ogc481,
    Specie.Extracted.OpStructure.ogc479, Specie.Extracted.OpStructure.ogc473, Specie.Extracted.OpStructure.ogc475] at hpart hicm1 hmatc1 hscb2c1 hpin3 hpin4 hpin5 hseg1
  exact nnode_core C.prime (trans_01 t.T r) (C.pp01 r 1 (by decide)) (C.pp01 r 6 (by decide)) (L.scbc1_mul r) (L.scb_seg1_excl r)
    (C.main (nextRow t.T r) 63) (C.main r 266)
    (B.b 2953 (by decide) r hr) (B.b 2955 (by decide) r hr) (B.b 4608 (by decide) r hr) (B.b 2969 (by decide) r hr)
    (B.b 4375 (by decide) r hr) (B.b 2954 (by decide) r hr) (B.b 4374 (by decide) r hr) (B.b 4376 (by decide) r hr)
    hpart (D.onehot r hr) hpin3 hpin4 hpin5 hseg1 hicm1 hscb2c1 hmatc1 h

theorem lift_ogc64 (L : Layout segs h t.pp) (C : Canon t) (B : Bools t) (D : DRanges t) (S : SeedFacts t)
    (hm : SatModP t Specie.Extracted.StateRail.ogc64) : Sat t Specie.Extracted.StateRail.ogc64 := by
  intro r hr
  have h := hm r hr
  simp only [Specie.Extracted.StateRail.ogc64] at h ⊢
  have hpart := S.part r hr; have hicm1 := S.icm1 r hr; have hmatc1 := S.matc1 r hr; have hscb2c1 := S.scb2c1 r hr
  have hpin3 := S.pin3 r hr; have hpin4 := S.pin4 r hr; have hpin5 := S.pin5 r hr; have hseg1 := S.seg1 r hr
  simp only [Specie.Extracted.OpStructure.ogc0, Specie.Extracted.OpStructure.ogc440, Specie.Extracted.OpStructure.ogc464,
    Specie.Extracted.OpStructure.ogc477, Specie.Extracted.OpStructure.ogc481,
    Specie.Extracted.OpStructure.ogc479, Specie.Extracted.OpStructure.ogc473, Specie.Extracted.OpStructure.ogc475] at hpart hicm1 hmatc1 hscb2c1 hpin3 hpin4 hpin5 hseg1
  exact nnode_core C.prime (trans_01 t.T r) (C.pp01 r 1 (by decide)) (C.pp01 r 6 (by decide)) (L.scbc1_mul r) (L.scb_seg1_excl r)
    (C.main (nextRow t.T r) 64) (C.main r 267)
    (B.b 2953 (by decide) r hr) (B.b 2955 (by decide) r hr) (B.b 4608 (by decide) r hr) (B.b 2969 (by decide) r hr)
    (B.b 4375 (by decide) r hr) (B.b 2954 (by decide) r hr) (B.b 4374 (by decide) r hr) (B.b 4376 (by decide) r hr)
    hpart (D.onehot r hr) hpin3 hpin4 hpin5 hseg1 hicm1 hscb2c1 hmatc1 h

theorem lift_ogc65 (L : Layout segs h t.pp) (C : Canon t) (B : Bools t) (D : DRanges t) (S : SeedFacts t)
    (hm : SatModP t Specie.Extracted.StateRail.ogc65) : Sat t Specie.Extracted.StateRail.ogc65 := by
  intro r hr
  have h := hm r hr
  simp only [Specie.Extracted.StateRail.ogc65] at h ⊢
  have hpart := S.part r hr; have hicm1 := S.icm1 r hr; have hmatc1 := S.matc1 r hr; have hscb2c1 := S.scb2c1 r hr
  have hpin3 := S.pin3 r hr; have hpin4 := S.pin4 r hr; have hpin5 := S.pin5 r hr; have hseg1 := S.seg1 r hr
  simp only [Specie.Extracted.OpStructure.ogc0, Specie.Extracted.OpStructure.ogc440, Specie.Extracted.OpStructure.ogc464,
    Specie.Extracted.OpStructure.ogc477, Specie.Extracted.OpStructure.ogc481,
    Specie.Extracted.OpStructure.ogc479, Specie.Extracted.OpStructure.ogc473, Specie.Extracted.OpStructure.ogc475] at hpart hicm1 hmatc1 hscb2c1 hpin3 hpin4 hpin5 hseg1
  exact nnode_core C.prime (trans_01 t.T r) (C.pp01 r 1 (by decide)) (C.pp01 r 6 (by decide)) (L.scbc1_mul r) (L.scb_seg1_excl r)
    (C.main (nextRow t.T r) 65) (C.main r 268)
    (B.b 2953 (by decide) r hr) (B.b 2955 (by decide) r hr) (B.b 4608 (by decide) r hr) (B.b 2969 (by decide) r hr)
    (B.b 4375 (by decide) r hr) (B.b 2954 (by decide) r hr) (B.b 4374 (by decide) r hr) (B.b 4376 (by decide) r hr)
    hpart (D.onehot r hr) hpin3 hpin4 hpin5 hseg1 hicm1 hscb2c1 hmatc1 h

theorem lift_ogc66 (L : Layout segs h t.pp) (C : Canon t) (B : Bools t) (D : DRanges t) (S : SeedFacts t)
    (hm : SatModP t Specie.Extracted.StateRail.ogc66) : Sat t Specie.Extracted.StateRail.ogc66 := by
  intro r hr
  have h := hm r hr
  simp only [Specie.Extracted.StateRail.ogc66] at h ⊢
  have hpart := S.part r hr; have hicm1 := S.icm1 r hr; have hmatc1 := S.matc1 r hr; have hscb2c1 := S.scb2c1 r hr
  have hpin3 := S.pin3 r hr; have hpin4 := S.pin4 r hr; have hpin5 := S.pin5 r hr; have hseg1 := S.seg1 r hr
  simp only [Specie.Extracted.OpStructure.ogc0, Specie.Extracted.OpStructure.ogc440, Specie.Extracted.OpStructure.ogc464,
    Specie.Extracted.OpStructure.ogc477, Specie.Extracted.OpStructure.ogc481,
    Specie.Extracted.OpStructure.ogc479, Specie.Extracted.OpStructure.ogc473, Specie.Extracted.OpStructure.ogc475] at hpart hicm1 hmatc1 hscb2c1 hpin3 hpin4 hpin5 hseg1
  exact nnode_core C.prime (trans_01 t.T r) (C.pp01 r 1 (by decide)) (C.pp01 r 6 (by decide)) (L.scbc1_mul r) (L.scb_seg1_excl r)
    (C.main (nextRow t.T r) 66) (C.main r 269)
    (B.b 2953 (by decide) r hr) (B.b 2955 (by decide) r hr) (B.b 4608 (by decide) r hr) (B.b 2969 (by decide) r hr)
    (B.b 4375 (by decide) r hr) (B.b 2954 (by decide) r hr) (B.b 4374 (by decide) r hr) (B.b 4376 (by decide) r hr)
    hpart (D.onehot r hr) hpin3 hpin4 hpin5 hseg1 hicm1 hscb2c1 hmatc1 h

theorem lift_ogc67 (L : Layout segs h t.pp) (C : Canon t) (B : Bools t) (D : DRanges t) (S : SeedFacts t)
    (hm : SatModP t Specie.Extracted.StateRail.ogc67) : Sat t Specie.Extracted.StateRail.ogc67 := by
  intro r hr
  have h := hm r hr
  simp only [Specie.Extracted.StateRail.ogc67] at h ⊢
  have hpart := S.part r hr; have hicm1 := S.icm1 r hr; have hmatc1 := S.matc1 r hr; have hscb2c1 := S.scb2c1 r hr
  have hpin3 := S.pin3 r hr; have hpin4 := S.pin4 r hr; have hpin5 := S.pin5 r hr; have hseg1 := S.seg1 r hr
  simp only [Specie.Extracted.OpStructure.ogc0, Specie.Extracted.OpStructure.ogc440, Specie.Extracted.OpStructure.ogc464,
    Specie.Extracted.OpStructure.ogc477, Specie.Extracted.OpStructure.ogc481,
    Specie.Extracted.OpStructure.ogc479, Specie.Extracted.OpStructure.ogc473, Specie.Extracted.OpStructure.ogc475] at hpart hicm1 hmatc1 hscb2c1 hpin3 hpin4 hpin5 hseg1
  exact nnode_core C.prime (trans_01 t.T r) (C.pp01 r 1 (by decide)) (C.pp01 r 6 (by decide)) (L.scbc1_mul r) (L.scb_seg1_excl r)
    (C.main (nextRow t.T r) 67) (C.main r 270)
    (B.b 2953 (by decide) r hr) (B.b 2955 (by decide) r hr) (B.b 4608 (by decide) r hr) (B.b 2969 (by decide) r hr)
    (B.b 4375 (by decide) r hr) (B.b 2954 (by decide) r hr) (B.b 4374 (by decide) r hr) (B.b 4376 (by decide) r hr)
    hpart (D.onehot r hr) hpin3 hpin4 hpin5 hseg1 hicm1 hscb2c1 hmatc1 h

theorem lift_ogc68 (L : Layout segs h t.pp) (C : Canon t) (B : Bools t) (D : DRanges t) (S : SeedFacts t)
    (hm : SatModP t Specie.Extracted.StateRail.ogc68) : Sat t Specie.Extracted.StateRail.ogc68 := by
  intro r hr
  have h := hm r hr
  simp only [Specie.Extracted.StateRail.ogc68] at h ⊢
  have hpart := S.part r hr; have hicm1 := S.icm1 r hr; have hmatc1 := S.matc1 r hr; have hscb2c1 := S.scb2c1 r hr
  have hpin3 := S.pin3 r hr; have hpin4 := S.pin4 r hr; have hpin5 := S.pin5 r hr; have hseg1 := S.seg1 r hr
  simp only [Specie.Extracted.OpStructure.ogc0, Specie.Extracted.OpStructure.ogc440, Specie.Extracted.OpStructure.ogc464,
    Specie.Extracted.OpStructure.ogc477, Specie.Extracted.OpStructure.ogc481,
    Specie.Extracted.OpStructure.ogc479, Specie.Extracted.OpStructure.ogc473, Specie.Extracted.OpStructure.ogc475] at hpart hicm1 hmatc1 hscb2c1 hpin3 hpin4 hpin5 hseg1
  exact nnode_core C.prime (trans_01 t.T r) (C.pp01 r 1 (by decide)) (C.pp01 r 6 (by decide)) (L.scbc1_mul r) (L.scb_seg1_excl r)
    (C.main (nextRow t.T r) 68) (C.main r 271)
    (B.b 2953 (by decide) r hr) (B.b 2955 (by decide) r hr) (B.b 4608 (by decide) r hr) (B.b 2969 (by decide) r hr)
    (B.b 4375 (by decide) r hr) (B.b 2954 (by decide) r hr) (B.b 4374 (by decide) r hr) (B.b 4376 (by decide) r hr)
    hpart (D.onehot r hr) hpin3 hpin4 hpin5 hseg1 hicm1 hscb2c1 hmatc1 h

theorem lift_ogc69 (L : Layout segs h t.pp) (C : Canon t) (B : Bools t) (D : DRanges t) (S : SeedFacts t)
    (hm : SatModP t Specie.Extracted.StateRail.ogc69) : Sat t Specie.Extracted.StateRail.ogc69 := by
  intro r hr
  have h := hm r hr
  simp only [Specie.Extracted.StateRail.ogc69] at h ⊢
  have hpart := S.part r hr; have hicm1 := S.icm1 r hr; have hmatc1 := S.matc1 r hr; have hscb2c1 := S.scb2c1 r hr
  have hpin3 := S.pin3 r hr; have hpin4 := S.pin4 r hr; have hpin5 := S.pin5 r hr; have hseg1 := S.seg1 r hr
  simp only [Specie.Extracted.OpStructure.ogc0, Specie.Extracted.OpStructure.ogc440, Specie.Extracted.OpStructure.ogc464,
    Specie.Extracted.OpStructure.ogc477, Specie.Extracted.OpStructure.ogc481,
    Specie.Extracted.OpStructure.ogc479, Specie.Extracted.OpStructure.ogc473, Specie.Extracted.OpStructure.ogc475] at hpart hicm1 hmatc1 hscb2c1 hpin3 hpin4 hpin5 hseg1
  exact nnode_core C.prime (trans_01 t.T r) (C.pp01 r 1 (by decide)) (C.pp01 r 6 (by decide)) (L.scbc1_mul r) (L.scb_seg1_excl r)
    (C.main (nextRow t.T r) 69) (C.main r 272)
    (B.b 2953 (by decide) r hr) (B.b 2955 (by decide) r hr) (B.b 4608 (by decide) r hr) (B.b 2969 (by decide) r hr)
    (B.b 4375 (by decide) r hr) (B.b 2954 (by decide) r hr) (B.b 4374 (by decide) r hr) (B.b 4376 (by decide) r hr)
    hpart (D.onehot r hr) hpin3 hpin4 hpin5 hseg1 hicm1 hscb2c1 hmatc1 h

theorem lift_ogc70 (L : Layout segs h t.pp) (C : Canon t) (B : Bools t) (D : DRanges t) (S : SeedFacts t)
    (hm : SatModP t Specie.Extracted.StateRail.ogc70) : Sat t Specie.Extracted.StateRail.ogc70 := by
  intro r hr
  have h := hm r hr
  simp only [Specie.Extracted.StateRail.ogc70] at h ⊢
  have hpart := S.part r hr; have hicm1 := S.icm1 r hr; have hmatc1 := S.matc1 r hr; have hscb2c1 := S.scb2c1 r hr
  have hpin3 := S.pin3 r hr; have hpin4 := S.pin4 r hr; have hpin5 := S.pin5 r hr; have hseg1 := S.seg1 r hr
  simp only [Specie.Extracted.OpStructure.ogc0, Specie.Extracted.OpStructure.ogc440, Specie.Extracted.OpStructure.ogc464,
    Specie.Extracted.OpStructure.ogc477, Specie.Extracted.OpStructure.ogc481,
    Specie.Extracted.OpStructure.ogc479, Specie.Extracted.OpStructure.ogc473, Specie.Extracted.OpStructure.ogc475] at hpart hicm1 hmatc1 hscb2c1 hpin3 hpin4 hpin5 hseg1
  exact nnode_core C.prime (trans_01 t.T r) (C.pp01 r 1 (by decide)) (C.pp01 r 6 (by decide)) (L.scbc1_mul r) (L.scb_seg1_excl r)
    (C.main (nextRow t.T r) 70) (C.main r 273)
    (B.b 2953 (by decide) r hr) (B.b 2955 (by decide) r hr) (B.b 4608 (by decide) r hr) (B.b 2969 (by decide) r hr)
    (B.b 4375 (by decide) r hr) (B.b 2954 (by decide) r hr) (B.b 4374 (by decide) r hr) (B.b 4376 (by decide) r hr)
    hpart (D.onehot r hr) hpin3 hpin4 hpin5 hseg1 hicm1 hscb2c1 hmatc1 h

theorem lift_ogc71 (L : Layout segs h t.pp) (C : Canon t) (B : Bools t) (D : DRanges t) (S : SeedFacts t)
    (hm : SatModP t Specie.Extracted.StateRail.ogc71) : Sat t Specie.Extracted.StateRail.ogc71 := by
  intro r hr
  have h := hm r hr
  simp only [Specie.Extracted.StateRail.ogc71] at h ⊢
  have hpart := S.part r hr; have hicm1 := S.icm1 r hr; have hmatc1 := S.matc1 r hr; have hscb2c1 := S.scb2c1 r hr
  have hpin3 := S.pin3 r hr; have hpin4 := S.pin4 r hr; have hpin5 := S.pin5 r hr; have hseg1 := S.seg1 r hr
  simp only [Specie.Extracted.OpStructure.ogc0, Specie.Extracted.OpStructure.ogc440, Specie.Extracted.OpStructure.ogc464,
    Specie.Extracted.OpStructure.ogc477, Specie.Extracted.OpStructure.ogc481,
    Specie.Extracted.OpStructure.ogc479, Specie.Extracted.OpStructure.ogc473, Specie.Extracted.OpStructure.ogc475] at hpart hicm1 hmatc1 hscb2c1 hpin3 hpin4 hpin5 hseg1
  exact nnode_core C.prime (trans_01 t.T r) (C.pp01 r 1 (by decide)) (C.pp01 r 6 (by decide)) (L.scbc1_mul r) (L.scb_seg1_excl r)
    (C.main (nextRow t.T r) 71) (C.main r 274)
    (B.b 2953 (by decide) r hr) (B.b 2955 (by decide) r hr) (B.b 4608 (by decide) r hr) (B.b 2969 (by decide) r hr)
    (B.b 4375 (by decide) r hr) (B.b 2954 (by decide) r hr) (B.b 4374 (by decide) r hr) (B.b 4376 (by decide) r hr)
    hpart (D.onehot r hr) hpin3 hpin4 hpin5 hseg1 hicm1 hscb2c1 hmatc1 h

/-- The twelve rail seed gates. -/
def gates : List Gate := [Specie.Extracted.StateRail.ogc60, Specie.Extracted.StateRail.ogc61, Specie.Extracted.StateRail.ogc62, Specie.Extracted.StateRail.ogc63, Specie.Extracted.StateRail.ogc64, Specie.Extracted.StateRail.ogc65, Specie.Extracted.StateRail.ogc66, Specie.Extracted.StateRail.ogc67, Specie.Extracted.StateRail.ogc68, Specie.Extracted.StateRail.ogc69, Specie.Extracted.StateRail.ogc70, Specie.Extracted.StateRail.ogc71]
/-- All twelve rail seed gates hold over the integers given they hold mod p. -/
theorem lift_all (L : Layout segs h t.pp) (C : Canon t) (B : Bools t) (D : DRanges t) (S : SeedFacts t)
    (hm : SatAllModP t gates) : SatAll t gates := by
  intro g hg
  simp only [gates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lift_ogc60 L C B D S (hm _ (by simp [gates]))
  · exact lift_ogc61 L C B D S (hm _ (by simp [gates]))
  · exact lift_ogc62 L C B D S (hm _ (by simp [gates]))
  · exact lift_ogc63 L C B D S (hm _ (by simp [gates]))
  · exact lift_ogc64 L C B D S (hm _ (by simp [gates]))
  · exact lift_ogc65 L C B D S (hm _ (by simp [gates]))
  · exact lift_ogc66 L C B D S (hm _ (by simp [gates]))
  · exact lift_ogc67 L C B D S (hm _ (by simp [gates]))
  · exact lift_ogc68 L C B D S (hm _ (by simp [gates]))
  · exact lift_ogc69 L C B D S (hm _ (by simp [gates]))
  · exact lift_ogc70 L C B D S (hm _ (by simp [gates]))
  · exact lift_ogc71 L C B D S (hm _ (by simp [gates]))

end Specie.Machines.LiftRailSeeds
