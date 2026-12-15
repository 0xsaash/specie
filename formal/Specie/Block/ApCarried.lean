import Specie.Block.AuthPathWitness
import Specie.Machines.WitnessOf
import Specie.Gen.WitnessBool
import Specie.Machines.ConstructProbe
import Mathlib.Tactic

/-!
Constructs the signature's authentication path on the trace, discharging ApCarries.

ApCarries says a signature's auth-path columns carry the tweaked Merkle path of its leaf: siblings,
index bits and shifted indices, for heights below the tree height D. The bound k < D is essential:
the cell for height k of a signature at base a is row a + k, so with unbounded k two adjacent
signatures would share cells and tie one signature's top sibling to the next one's bottom sibling.
The unbounded form ApCarriesUnbounded is kept only to prove that overlap; nothing may assume it.
The tweak columns (AuthPath.ogc40..43, 7883-7886) are the signature record's XM_KPX lane.
The witness override selAp places signature s at rows base + s * D, so one definition serves all.
-/

set_option maxRecDepth 100000

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.ApCarried

open Specie.Trace Specie.Machines.LockAuth Specie.Machines.SigState Specie.Machines.ConstructProbe
open Specie.Machines.MerklePath Specie.Block.TweakedPath Specie.Block.AuthPathWitness

abbrev Row := Specie.Machines.ColBuilder.Row

/-- Rejected variant of ApCarries with unbounded heights; kept to show why the bound is needed. -/
def ApCarriesUnbounded (t : Trace) (P : Word → Word → Word) (kp : Fin 4 → Int) (st : Nat → Word)
    (a i : Nat) : Prop :=
  (∀ k, apSibs t a k = xsibsOf P kp st i k)
  ∧ (∀ k, apBits t a k = bitsOf i k)
  ∧ (∀ k, apIdx t a k = xidxOf i k)
  ∧ word t (a - 1) 7203 = st i


theorem apSibs_overlap (t : Trace) (a D : Nat) : apSibs t a D = apSibs t (a + D) 0 := by
  unfold apSibs; congr 1

theorem apBits_overlap (t : Trace) (a D : Nat) : apBits t a D = apBits t (a + D) 0 := by
  unfold apBits; congr 1

theorem apIdx_overlap (t : Trace) (a D : Nat) : apIdx t a D = apIdx t (a + D) 0 := by
  unfold apIdx; congr 1

theorem carried_adjacent_forces (t : Trace) (P : Word → Word → Word) (kp : Fin 4 → Int)
    (st st' : Nat → Word) (a D i i' : Nat)
    (h1 : ApCarriesUnbounded t P kp st a i) (h2 : ApCarriesUnbounded t P kp st' (a + D) i') :
    xsibsOf P kp st i D = xsibsOf P kp st' i' 0 := by
  rw [← h1.1 D, ← h2.1 0, apSibs_overlap]

theorem carried_adjacent_forces_bits (t : Trace) (P : Word → Word → Word) (kp : Fin 4 → Int)
    (st st' : Nat → Word) (a D i i' : Nat)
    (h1 : ApCarriesUnbounded t P kp st a i) (h2 : ApCarriesUnbounded t P kp st' (a + D) i') :
    bitsOf i D = bitsOf i' 0 := by
  rw [← h1.2.1 D, ← h2.2.1 0, apBits_overlap]

theorem overlap_is_not_vacuous : ¬ (bitsOf 0 1 = bitsOf 1 0) := by
  unfold bitsOf; norm_num

/-- At the real height the unbounded form forces every later signature to have an even leaf index. -/
theorem later_leaf_even (t : Trace) (P : Word → Word → Word) (kp : Fin 4 → Int)
    (st st' : Nat → Word) (a D i i' : Nat) (hi : i < 2 ^ D)
    (h1 : ApCarriesUnbounded t P kp st a i) (h2 : ApCarriesUnbounded t P kp st' (a + D) i') :
    bitsOf i' 0 = 0 := by
  rw [← carried_adjacent_forces_bits t P kp st st' a D i i' h1 h2]
  unfold bitsOf
  have : i >>> D = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hi
  simp [this]


/-- The auth-path tweak columns equal the signature record's XM_KPX lane. -/
theorem apKp_of_frOf (T : Nat) (w : Specie.Machines.WitnessInput.Wit)
    (wired : Nat → Nat → Poseidon2.St) (pp : Nat → Row) (pub : Row) (a : Nat) :
    apKp (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) pp pub) a = fun i : Fin 4 => w.XM_KPX a i.val := by
  funext i
  fin_cases i <;> rfl


/-- Witness override placing signature s at rows base + s * D with its tweaked path columns. -/
def selAp (P : Word → Word → Word) (kp : Fin 4 → Int) (st : Nat → Word) (D base : Nat)
    (leafOf : Nat → Nat) (rest : Specie.Gen.WitnessBool.SelData) : Specie.Gen.WitnessBool.SelData :=
  { rest with
    dXM_SIB := fun r i =>
      if hi : i < 12 then xsibsOf P kp st (leafOf ((r - base) / D)) ((r - base) % D) ⟨i, hi⟩ else 0
    pXM_BIT := fun r => decide (bitsOf (leafOf ((r - base) / D)) ((r - base) % D) = 1)
    dXM_PIDX := fun r => xidxOf (leafOf ((r - base) / D)) ((r - base) % D) }

theorem sig_div (base D s k : Nat) (hD : 0 < D) (hk : k < D) :
    (base + s * D + k - base) / D = s := by
  have he : base + s * D + k - base = k + D * s := by
    rw [Nat.add_assoc, Nat.add_sub_cancel_left]; ring
  rw [he, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hk]
  omega

theorem sig_mod (base D s k : Nat) (hk : k < D) :
    (base + s * D + k - base) % D = k := by
  have he : base + s * D + k - base = k + D * s := by
    rw [Nat.add_assoc, Nat.add_sub_cancel_left]; ring
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]

theorem apSibs_of_wit (T : Nat) (w : Specie.Machines.WitnessInput.Wit) (wired : Nat → Nat → Poseidon2.St)
    (pp : Nat → Row) (pub : Row) (a k : Nat) :
    apSibs (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) pp pub) a k
      = fun i : Fin 12 => w.XM_SIB (a + k) i.val := by
  funext i
  fin_cases i <;> rfl

theorem apBits_of_wit (T : Nat) (w : Specie.Machines.WitnessInput.Wit) (wired : Nat → Nat → Poseidon2.St)
    (pp : Nat → Row) (pub : Row) (a k : Nat) :
    apBits (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) pp pub) a k = w.XM_BIT (a + k) := rfl

theorem apIdx_of_wit (T : Nat) (w : Specie.Machines.WitnessInput.Wit) (wired : Nat → Nat → Poseidon2.St)
    (pp : Nat → Row) (pub : Row) (a k : Nat) :
    apIdx (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) pp pub) a k = w.XM_PIDX (a + k) := rfl

/-- All three bounded path conjuncts hold by computation for every signature of selAp. -/
theorem apCarries_of_selAp (T : Nat) (P : Word → Word → Word) (kp : Fin 4 → Int)
    (st : Nat → Word) (D base : Nat) (hD : 0 < D) (leafOf : Nat → Nat)
    (rest : Specie.Gen.WitnessBool.SelData) (wired : Nat → Nat → Poseidon2.St)
    (pp : Nat → Row) (pub : Row) (s : Nat)
    (hleaf : word (traceOfFree T (Specie.Machines.WitnessOf.frOf
        (Specie.Gen.WitnessBool.witOf (selAp P kp st D base leafOf rest)) wired) pp pub)
        (base + s * D - 1) 7203 = st (leafOf s)) :
    ApCarries
      (traceOfFree T (Specie.Machines.WitnessOf.frOf
        (Specie.Gen.WitnessBool.witOf (selAp P kp st D base leafOf rest)) wired) pp pub)
      P kp st (base + s * D) (leafOf s) D := by
  refine ⟨?_, ?_, ?_, hleaf⟩
  · intro k hk
    rw [apSibs_of_wit T _ wired pp pub (base + s * D) k]
    funext i
    simp only [Specie.Gen.WitnessBool.witOf, selAp, sig_div base D s k hD hk, sig_mod base D s k hk,
      dif_pos i.isLt, Fin.eta]
  · intro k hk
    rw [apBits_of_wit T _ wired pp pub (base + s * D) k]
    simp only [Specie.Gen.WitnessBool.witOf, selAp, sig_div base D s k hD hk, sig_mod base D s k hk]
    rcases bitsOf_01 (leafOf s) k with hb | hb <;> simp [hb]
  · intro k hk
    rw [apIdx_of_wit T _ wired pp pub (base + s * D) k]
    simp only [Specie.Gen.WitnessBool.witOf, selAp, sig_div base D s k hD hk, sig_mod base D s k hk]

end Specie.Block.ApCarried
