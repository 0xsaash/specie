import Specie.Gen.ExtractedW0Mux
import Mathlib.Tactic
import Specie.Gen.AirColumns
import Specie.Gen.AirColumnSymbols

/-!
Seed-word mux on a transaction's reset row.

On a tx's reset row (SDIGRST = 1) the dig-fold input DIGIN is the seed word W0(version, W0F), a
function of the version selectors SLKTX / SRGTX and the witnessed head W0F, taken from the
machine-extracted w0_mux gates. The seed is [DOM, v, nin, nout, f0, f1, e0, e1, N0, N1, D0, D1]
for every version, so limb 1 is the version value and the head sits at limbs 2..8; the network
limbs come from the authenticated public network id and the fork limbs from derived cells.
Composed with the tx-end version bound, the dig the lane weld compares with the signed message
was seeded with the version the economics read. That the signature fixes the version further
needs the Poseidon2 fold premise that v1 and v2 folds are distinct sequences; not proved here.
-/

set_option linter.unusedVariables false

namespace Specie.Machines.W0Mux

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Extracted.W0Mux

/-- Limb 1 of the seed word is the version value: 1, 2 or 3 by SLKTX / SRGTX. -/
theorem seed_version_limb (l n lp np pub_ : Nat → Int) (FIRST LAST TRANS : Int)
    (hrst : l c_SDIGRST = 1) (h : ogc1 l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_DIGIN_1 = (1 - l c_SLKTX - l c_SRGTX) * 1 + 2 * l c_SLKTX + 3 * l c_SRGTX := by
  simp only [ogc1, hrst] at h; linear_combination h

/-- Limb 7 of the seed word is W0F[5] for every version. -/
theorem seed_limb7 (l n lp np pub_ : Nat → Int) (FIRST LAST TRANS : Int)
    (hrst : l c_SDIGRST = 1) (h : ogc7 l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_DIGIN_7 = l c_W0F_5 := by
  simp only [ogc7, hrst] at h; linear_combination h

/-- The seed word's network limbs are the authenticated public network id. -/
theorem seed_network_limbs (l n lp np pub_ : Nat → Int) (FIRST LAST TRANS : Int)
    (hrst : l c_SDIGRST = 1) (h8 : ogc8 l n lp np pub_ FIRST LAST TRANS = 0)
    (h9 : ogc9 l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_DIGIN_8 = pub_ Specie.Gen.AirColumns.PI_NETWORK ∧
      l c_DIGIN_9 = pub_ (Specie.Gen.AirColumns.PI_NETWORK + 1) := by
  refine ⟨?_, ?_⟩
  · simp only [ogc8, hrst] at h8; linear_combination h8
  · simp only [ogc9, hrst] at h9; linear_combination h9

/-- The seed word's fork limbs are the derived fork cells. -/
theorem seed_fork_limbs (l n lp np pub_ : Nat → Int) (FIRST LAST TRANS : Int)
    (hrst : l c_SDIGRST = 1) (h10 : ogc10 l n lp np pub_ FIRST LAST TRANS = 0)
    (h11 : ogc11 l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_DIGIN_10 = l c_FD_D ∧ l c_DIGIN_11 = l c_FD_D_1 := by
  refine ⟨?_, ?_⟩
  · simp only [ogc10, hrst] at h10; linear_combination h10
  · simp only [ogc11, hrst] at h11; linear_combination h11

/-- Limb 0 of the seed word is DOM_DIGEST for every version. -/
theorem seed_domain (l n lp np pub_ : Nat → Int) (FIRST LAST TRANS : Int)
    (hrst : l c_SDIGRST = 1) (h : ogc0 l n lp np pub_ FIRST LAST TRANS = 0) : l c_DIGIN = 1397773400 := by
  simp only [ogc0, hrst] at h; linear_combination h

/-- Seed words of distinct versions differ, by limb 1 alone. -/
theorem seed_versions_pairwise_differ :
    ((1 - 0 - 0) * 1 + 2 * 0 + 3 * 0 ≠ (1 - 1 - 0) * 1 + 2 * 1 + 3 * 0) ∧
    ((1 - 0 - 0) * 1 + 2 * 0 + 3 * 0 ≠ (1 - 0 - 1) * 1 + 2 * 0 + 3 * 1) ∧
    ((1 - 1 - 0) * 1 + 2 * 1 + 3 * 0 ≠ (1 - 0 - 1) * 1 + 2 * 0 + 3 * 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end Specie.Machines.W0Mux
