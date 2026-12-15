
import Specie.Gen.ExtractedNonmemOrder

/-!
Proves the sentinel arithmetic of the ordering weld `nonmem_order24` from its extracted gates.
The weld is the containment guard of the permissionless bridge: a non-membership proof spliced
against the wrong low leaf would allow a double release or a duplicate chain_id registration.
The generated module Specie.Gen.ExtractedNonmemOrder is produced from the AIR eval.
Columns: z_0..z_11 (3072..3083) flag each limb of `low_next` being zero, rp_0..rp_11
(3096..3107) is their running product with rp_11 = is_inf, and lt2 (3023) is `key < low_next`.
Gates ogc1..ogc12 are the recurrence rp_0 = z_0, rp_i = rp_(i-1) * z_i; ogc0 is
(1 - is_inf) * (1 - lt2). The strict word comparisons and the booleanity and binding of the z_i
are fixed by gates outside this region, so they enter as premises.
-/

set_option linter.unusedVariables false

namespace Specie.Extracted.NonmemOrder

/-- Unless low_next is the all-zero +infinity sentinel, key < low_next must hold. -/
theorem upper_bound_or_infinity
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hinf : l 3107 = 0 ∨ l 3107 = 1) (hlt : l 3023 = 0 ∨ l 3023 = 1)
    (h : ogc0 l n lp np pub_ FIRST LAST TRANS = 0) :
    l 3107 = 1 ∨ l 3023 = 1 := by
  unfold ogc0 at h
  rcases hinf with hi | hi <;> rcases hlt with hl | hl <;> rw [hi, hl] at h <;> omega

/-- If every per-limb zero flag is 1, the running product forces is_inf to 1. -/
theorem is_inf_of_all_zero_flags
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (z0 : l 3072 = 1) (z1 : l 3073 = 1) (z2 : l 3074 = 1) (z3 : l 3075 = 1)
    (z4 : l 3076 = 1) (z5 : l 3077 = 1) (z6 : l 3078 = 1) (z7 : l 3079 = 1)
    (z8 : l 3080 = 1) (z9 : l 3081 = 1) (z10 : l 3082 = 1) (z11 : l 3083 = 1)
    (h1 : ogc1 l n lp np pub_ FIRST LAST TRANS = 0)
    (h2 : ogc2 l n lp np pub_ FIRST LAST TRANS = 0)
    (h3 : ogc3 l n lp np pub_ FIRST LAST TRANS = 0)
    (h4 : ogc4 l n lp np pub_ FIRST LAST TRANS = 0)
    (h5 : ogc5 l n lp np pub_ FIRST LAST TRANS = 0)
    (h6 : ogc6 l n lp np pub_ FIRST LAST TRANS = 0)
    (h7 : ogc7 l n lp np pub_ FIRST LAST TRANS = 0)
    (h8 : ogc8 l n lp np pub_ FIRST LAST TRANS = 0)
    (h9 : ogc9 l n lp np pub_ FIRST LAST TRANS = 0)
    (h10 : ogc10 l n lp np pub_ FIRST LAST TRANS = 0)
    (h11 : ogc11 l n lp np pub_ FIRST LAST TRANS = 0)
    (h12 : ogc12 l n lp np pub_ FIRST LAST TRANS = 0) :
    l 3107 = 1 := by
  unfold ogc1 ogc2 ogc3 ogc4 ogc5 ogc6 ogc7 ogc8 ogc9 ogc10 ogc11 ogc12 at *
  rw [z0] at h1
  rw [z1] at h2
  rw [z2] at h3
  rw [z3] at h4
  rw [z4] at h5
  rw [z5] at h6
  rw [z6] at h7
  rw [z7] at h8
  rw [z8] at h9
  rw [z9] at h10
  rw [z10] at h11
  rw [z11] at h12
  omega

end Specie.Extracted.NonmemOrder
