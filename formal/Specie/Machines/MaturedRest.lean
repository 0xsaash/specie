import Specie.Block.ClassShape
import Specie.Machines.WitnessSel
import Specie.Machines.SelCanon
import Specie.Machines.SelCanon
import Specie.Protocol.ExecLink
import Specie.Gen.WitnessBool
import Specie.Machines.BaseDigits
import Specie.Machines.DigitExtraction
import Mathlib.Tactic

/-!
Builds the rest-lane record that carries each matured coin's preimage on its two commit rows.
`matRest` places a matured coin's amount, owner and salt on rows 0 and 1 of each op-2 segment and
zero elsewhere. `matRest_hmat0` and `matRest_hmatR0` are the `hmat0` / `hmatR0` premises of
`Specie.Block.ClassComplete.modPremises_of_valid` for it, and `matRest_cn` shows every limb is
canonical. All need each matured commitment to have a canonical preimage (`hM`), which follows
from the ring invariant and is not assumed here.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.MaturedRest

open Specie.Machines.BaseDigits Specie.Machines.DigitExtraction

open Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SelCanon.CommitRows Specie.Block.ClassShape Specie.Protocol.ExecLink Specie.Gen.WitnessBool

/-- a coin whose words are canonical field elements and whose amount is a 32-bit value -/
def CanonCoin (c : Coin) : Prop := WCanon c.owner ∧ WCanon c.salt ∧ 0 ≤ c.amount ∧ c.amount ≤ 4294967295

/-- the all-zero record -/
noncomputable def zeroRest : SelData := by
  constructor <;> intros <;> first | exact (0 : Int) | exact false

open Classical in
/-- a canonical coin opening the commitment w, when there is one -/
noncomputable def coinOf (H : Prim) (w : Specie.Machines.LockAuth.Word) : Coin :=
  if h : ∃ c, CanonCoin c ∧ commit H c = w then Classical.choose h else ⟨0, Specie.Machines.LockAuth.ZERO, Specie.Machines.LockAuth.ZERO⟩

/-- the record carrying each matured coin's preimage on rows 0 and 1 of its segment, zero elsewhere -/
noncomputable def matRest (H : Prim) {Sig : Type} (b : Body Sig) : SelData :=
  { zeroRest with
    dINO := fun r l =>
      match (segSpecsOf H b)[r / classH]? with
      | none => 0
      | some a =>
        if a.op = 2 then
          if r % classH = 0 then
            (if l < 12 then wlimb (amountWord (coinOf H a.right).amount) l else wlimb (coinOf H a.right).owner (l - 12))
          else if r % classH = 1 then
            (if l < 12 then wlimb (H.P (amountWord (coinOf H a.right).amount) (coinOf H a.right).owner) l
             else wlimb (coinOf H a.right).salt (l - 12))
          else 0
        else 0 }

theorem coinOf_spec (H : Prim) {Sig : Type} (b : Body Sig)
    (hM : ∀ m ∈ b.matured, ∃ c, CanonCoin c ∧ commit H c = m.1)
    (a : OpSpec) (ha : a ∈ segSpecsOf H b) (h2 : a.op = 2) :
    CanonCoin (coinOf H a.right) ∧ commit H (coinOf H a.right) = a.right := by
  have hop : a ∈ opSpecs H b := by
    unfold segSpecsOf at ha
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 ha
      simp at h2
    · exact ha
  obtain ⟨m, hm, rfl⟩ := spec_of_op2 H b a hop h2
  obtain ⟨c, hc, hcm⟩ := hM m hm
  have hex : ∃ c, CanonCoin c ∧ commit H c = m.1 := ⟨c, hc, hcm⟩
  show CanonCoin (coinOf H m.1) ∧ commit H (coinOf H m.1) = m.1
  unfold coinOf
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem matRest_row0 (H : Prim) {Sig : Type} (b : Body Sig) (j : Nat) (a : OpSpec)
    (hj : (segSpecsOf H b)[j]? = some a) (h2 : a.op = 2) (l : Nat) :
    (matRest H b).dINO (j * classH) l =
      (if l < 12 then wlimb (amountWord (coinOf H a.right).amount) l else wlimb (coinOf H a.right).owner (l - 12)) := by
  have e1 : (j * classH) / classH = j := by unfold classH; omega
  have e2 : (j * classH) % classH = 0 := by unfold classH; omega
  simp only [matRest, e1, e2, hj, if_pos h2, if_true]

theorem matRest_row1 (H : Prim) {Sig : Type} (b : Body Sig) (j : Nat) (a : OpSpec)
    (hj : (segSpecsOf H b)[j]? = some a) (h2 : a.op = 2) (l : Nat) :
    (matRest H b).dINO (j * classH + 1) l =
      (if l < 12 then wlimb (H.P (amountWord (coinOf H a.right).amount) (coinOf H a.right).owner) l
       else wlimb (coinOf H a.right).salt (l - 12)) := by
  have e1 : (j * classH + 1) / classH = j := by unfold classH; omega
  have e2 : (j * classH + 1) % classH = 1 := by unfold classH; omega
  simp only [matRest, e1, e2, hj, if_pos h2, if_true]
  simp

theorem matRest_hmat0 (H : Prim) {Sig : Type} (b : Body Sig)
    (hM : ∀ m ∈ b.matured, ∃ c, CanonCoin c ∧ commit H c = m.1) :
    ∀ (j : Nat) (a : OpSpec), (segSpecsOf H b)[j]? = some a → a.op = 2 →
      ∃ aw ow sl : Specie.Machines.LockAuth.Word, (∃ amt, aw = amountWord amt) ∧ a.right = H.P (H.P aw ow) sl
        ∧ (∀ l, l < 24 → (matRest H b).dINO (j * classH) l = if l < 12 then wlimb aw l else wlimb ow (l - 12))
        ∧ (∀ l, l < 24 → (matRest H b).dINO (j * classH + 1) l = if l < 12 then wlimb (H.P aw ow) l else wlimb sl (l - 12)) := by
  intro j a hj h2
  have hs := coinOf_spec H b hM a (List.mem_of_getElem? hj) h2
  refine ⟨amountWord (coinOf H a.right).amount, (coinOf H a.right).owner, (coinOf H a.right).salt, ⟨_, rfl⟩, ?_, ?_, ?_⟩
  · exact hs.2.symm
  · intro l _; exact matRest_row0 H b j a hj h2 l
  · intro l _; exact matRest_row1 H b j a hj h2 l

theorem matRest_hmatR0 (H : Prim) {Sig : Type} (b : Body Sig)
    (hM : ∀ m ∈ b.matured, ∃ c, CanonCoin c ∧ commit H c = m.1) :
    ∀ (j : Nat) (a : OpSpec), (segSpecsOf H b)[j]? = some a → a.op = 2 →
      0 ≤ (matRest H b).dINO (j * classH) 1 ∧ (matRest H b).dINO (j * classH) 1 < 65536 := by
  intro j a hj h2
  have hs := coinOf_spec H b hM a (List.mem_of_getElem? hj) h2
  rw [matRest_row0 H b j a hj h2 1]
  obtain ⟨-, -, h0, h1⟩ := hs.1
  simp only [show (1 : Nat) < 12 by norm_num, if_true, wlimb, amountWord, Specie.Protocol.w, hi16]
  simp
  constructor <;> omega

theorem matRest_cn (H : Prim) {Sig : Type} (b : Body Sig) (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y)
    (hM : ∀ m ∈ b.matured, ∃ c, CanonCoin c ∧ commit H c = m.1) :
    Specie.Machines.SelCanon.BlockRecord.RestCn (matRest H b) := by
  have zero : Cn 0 := ⟨le_refl _, by norm_num⟩
  constructor
  · intro r l
    simp only [matRest]
    cases hs : (segSpecsOf H b)[r / classH]? with
    | none => exact zero
    | some a =>
      by_cases h2 : a.op = 2
      · have hc := (coinOf_spec H b hM a (List.mem_of_getElem? hs) h2).1
        obtain ⟨ho, hsl, h0, h1⟩ := hc
        simp only [if_pos h2]
        split_ifs
        · exact wlimb_canon (wcanon_amount _ h0 h1) _
        · exact wlimb_canon ho _
        · exact wlimb_canon (by rw [hHP]; exact wcanon_PZ _ _) _
        · exact wlimb_canon hsl _
        · exact zero
      · simp only [if_neg h2]; exact zero
  all_goals (intros; exact zero)

end Specie.Machines.MaturedRest
