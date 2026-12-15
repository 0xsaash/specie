import Specie.Block.JointHeaders
import Specie.Block.JointAccumulator

/-!
Aggregate public-input family for the joint instance, with the identifier mux proved over it.

`Usable.vec` has zero cumulative work, which is refuted against a real difficulty (`acc_split_mod`
would demand `0 ≡ 65535 (mod p)`), and zero identifiers, which are never shown equal to the computed
identifier. `vec` replaces exactly those two fields: `cum` from the accumulator and `idLatest`
as `idOf` of the height's header vector, so `id_combined` holds by construction.
The identifier mux selects the initial side (genesis zeros) at the base step and the inner
aggregate's `idLatest` at the recursive step, where the successor's window is `idOf pw0`. No digest
is evaluated; only length and canonicality are used. Native genesis identity and header validity
remain open.
-/

set_option autoImplicit false

namespace Specie.Block.JointModelPIs

open Specie.Block.AggInterface

/-- The header vector at each height: base at height 1, successor at height 2. -/
noncomputable def pwH (h : Nat) : List Nat :=
  if h = 2 then Specie.Block.JointHeaders.pw1 else Specie.Block.JointHeaders.pw0

/-- The public-input family: `Usable.vec` with real cumulative work and computed identifier. -/
noncomputable def vec (h : Nat) : AggPIs :=
  { Specie.Block.AggDescent.Usable.vec h with
      cum := Specie.Block.JointAccumulator.cumAt h
      idLatest := Specie.Block.JointIdentifier.idOf (pwH h) }

@[simp] theorem vec_cum (h : Nat) : (vec h).cum = Specie.Block.JointAccumulator.cumAt h := rfl
@[simp] theorem vec_idLatest (h : Nat) :
    (vec h).idLatest = Specie.Block.JointIdentifier.idOf (pwH h) := rfl
@[simp] theorem vec_idInitial (h : Nat) : (vec h).idInitial = List.replicate 16 0 := rfl
@[simp] theorem vec_height (h : Nat) : (vec h).height = h := rfl

/-- Every identifier limb is under the field modulus `p`. -/
theorem idOf_canon_p (v : List Nat) : ∀ z ∈ Specie.Block.JointIdentifier.idOf v, z < p := by
  intro z hz
  have h := Specie.Block.JointIdentifier.idOf_bounded v z hz
  unfold p Specie.Poseidon2.p
  omega

/-- The genesis identifier zeros are under the field modulus `p`. -/
theorem idInitial_canon_p : ∀ z ∈ (List.replicate 16 (0 : Nat)), z < p := by
  intro z hz
  simp only [List.mem_replicate] at hz
  rw [hz.2]
  unfold p Specie.Poseidon2.p
  omega

/-- At the base step the identifier mux selects the genesis zeros. -/
theorem id_select_base (hi : Nat) :
    selModList 0 (vec hi).idLatest (vec 1).idInitial = List.replicate 16 0 := by
  rw [selModList_eq_selList (Or.inl rfl)
      (by rw [vec_idLatest]; exact idOf_canon_p _)
      (by rw [vec_idInitial]; exact idInitial_canon_p),
    selList_zero (by rw [vec_idLatest, vec_idInitial, Specie.Block.JointIdentifier.idOf_len]; simp),
    vec_idInitial]

/-- At the recursive step the identifier mux selects the base header's identifier. -/
theorem id_select_rec :
    selModList 1 (vec 1).idLatest (vec 2).idInitial
      = Specie.Block.JointIdentifier.idOf Specie.Block.JointHeaders.pw0 := by
  rw [selModList_eq_selList (Or.inr rfl)
      (by rw [vec_idLatest]; exact idOf_canon_p _)
      (by rw [vec_idInitial]; exact idInitial_canon_p),
    selList_one (by rw [vec_idLatest, vec_idInitial, Specie.Block.JointIdentifier.idOf_len]; simp),
    vec_idLatest]
  show Specie.Block.JointIdentifier.idOf (pwH 1) = _
  rfl

/-- The successor's `hashPrev` window equals the mux output at the pinned offset. -/
theorem rec_window_is_mux (k : Nat) (hk : k < 16) :
    Specie.Block.JointHeaders.pw1.getD (Specie.JointModel.cfg.pwOffHashPrev + k) 0
      = (selModList 1 (vec 1).idLatest (vec 2).idInitial).getD k 0 := by
  rw [id_select_rec, Specie.Block.JointHeaders.pw1_parent_at_offset k hk]

/-- The configuration's combiner on a height's header vector is the family's `idLatest`. -/
theorem id_combined (h : Nat) :
    Specie.JointModel.cfg.powIdOf (pwH h) = (vec h).idLatest := rfl

end Specie.Block.JointModelPIs
