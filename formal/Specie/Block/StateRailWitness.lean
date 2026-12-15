import Specie.Machines.MerklePath
import Specie.Machines.StateSeq

/-!
State rails carried by the map: the completeness mirror of
`Specie.Machines.StateSeq.roots_are_stSeq`. The soundness direction reads a trace and, given
`ModPremises` and no run-path collision, shows the rail roots are the running map's Merkle roots.
This file asks what the rail columns must hold for that to be true of a trace a prover builds.
The answer is `RailCarries`: the segment's siblings and bits are those `MerklePath` constructs for
the running map at the segment's slot, and the old leaf
is what the map holds there.
With no cryptographic assumption it yields both root equations, the recorded slot and
`not PathCollision` for the segment. A carried trace's children are the map's own subtrees, so no
collision can exist; this discharges the premise only for the honest prover's trace and does not
weaken the collision-resistance assumption the soundness direction needs.
-/

set_option linter.unusedVariables false

namespace Specie.Block.StateRailWitness

open Specie.Trace Specie.Machines.LockAuth Specie.Protocol
open Specie.Machines.MerklePath

variable {t : Trace} {P : Word → Word → Word} {st : State} {segs h i j : Nat}


/-- The path root over depth D depends only on siblings and bits below D. -/
theorem pathRoot_congr (P : Word → Word → Word) (leaf : Word) (s1 s2 : Nat → Word)
    (b1 b2 : Nat → Int) : ∀ D, (∀ k, k < D → s1 k = s2 k) → (∀ k, k < D → b1 k = b2 k) →
    Specie.Machines.StateRail.pathRoot P leaf s1 b1 D = Specie.Machines.StateRail.pathRoot P leaf s2 b2 D
  | 0, _, _ => rfl
  | D + 1, hs, hb => by
      have ih := pathRoot_congr P leaf s1 s2 b1 b2 D
        (fun k hk => hs k (by omega)) (fun k hk => hb k (by omega))
      simp only [Specie.Machines.StateRail.pathRoot, ih, hs D (by omega), hb D (by omega)]

/-- The index computed over depth D depends only on bits below D. -/
theorem idx_congr (b1 b2 : Nat → Int) : ∀ D, (∀ k, k < D → b1 k = b2 k) →
    Specie.Machines.Merkle.idx b1 D = Specie.Machines.Merkle.idx b2 D
  | 0, _ => rfl
  | D + 1, hb => by
      have ih := idx_congr b1 b2 D (fun k hk => hb k (by omega))
      simp only [Specie.Machines.Merkle.idx, ih, hb D (by omega)]

/-- The high index over depth D depends only on bits below D. -/
theorem hiIdx_congr (b1 b2 : Nat → Int) (l : Nat) : ∀ D, (∀ k, k < D → b1 k = b2 k) →
    Specie.Machines.Merkle.hiIdx b1 l D = Specie.Machines.Merkle.hiIdx b2 l D
  | 0, _ => rfl
  | D + 1, hb => by
      have ih := hiIdx_congr b1 b2 l D (fun k hk => hb k (by omega))
      simp only [Specie.Machines.Merkle.hiIdx, ih, hb D (by omega)]

/-- Path collision over depth D depends only on siblings and bits below D. -/
theorem pathCollision_congr (P : Word → Word → Word) (leaf : Word) (s1 s2 : Nat → Word)
    (b1 b2 : Nat → Int) (st : Nat → Word) (base D : Nat)
    (hs : ∀ k, k < D → s1 k = s2 k) (hb : ∀ k, k < D → b1 k = b2 k) :
    Specie.Machines.Merkle.PathCollision P leaf s1 b1 st base D ↔ Specie.Machines.Merkle.PathCollision P leaf s2 b2 st base D := by
  unfold Specie.Machines.Merkle.PathCollision
  constructor
  · rintro ⟨l, hl, hc⟩
    refine ⟨l, hl, ?_⟩
    rw [← pathRoot_congr P leaf s1 s2 b1 b2 l (fun k hk => hs k (by omega))
          (fun k hk => hb k (by omega)), ← hs l hl, ← hb l hl, ← hiIdx_congr b1 b2 l D hb]
    exact hc
  · rintro ⟨l, hl, hc⟩
    refine ⟨l, hl, ?_⟩
    rw [pathRoot_congr P leaf s1 s2 b1 b2 l (fun k hk => hs k (by omega))
          (fun k hk => hb k (by omega)), hs l hl, hb l hl, hiIdx_congr b1 b2 l D hb]
    exact hc

/-- Segment j's rails carry the map's path at slot i, over the levels the fold walks. -/
def RailCarries (t : Trace) (P : Word → Word → Word) (st : State) (j h i : Nat) : Prop :=
  (∀ k, k < h - 2 → Specie.Machines.StateRail.sibs t j h k = sibsOf P st i k)
  ∧ (∀ k, k < h - 2 → Specie.Machines.StateRail.bits t j h k = bitsOf i k)
  ∧ Specie.Machines.StateRail.leafOld t j h = st i

/-- The recorded slot is below 2^(h-2), since it is the index of 0/1 bits. -/
theorem slot_lt (hc : RailCarries t P st j h i) : Specie.Machines.StateSeq.slotJ t h j < 2 ^ (h - 2) := by
  obtain ⟨-, hb, -⟩ := hc
  unfold Specie.Machines.StateSeq.slotJ
  rw [idx_congr (Specie.Machines.StateRail.bits t j h) (bitsOf i) (h - 2) hb]
  exact Specie.Machines.Merkle.idx_lt _ (h - 2) (fun l _ => bitsOf_01 i l)

/-- A carried segment enters at the map's root and exits at the root after the write. -/
theorem rail_facts (hc : RailCarries t P st j h i) (hi : i < 2 ^ (h - 2)) :
    Specie.Machines.StateRail.oldRoot t P j h = Specie.Machines.Merkle.merkle P (h - 2) st
  ∧ Specie.Machines.StateRail.newRoot t P j h
      = Specie.Machines.Merkle.merkle P (h - 2) (fun n => if n = i then Specie.Machines.StateRail.leafNew t j h else st n)
  ∧ Specie.Machines.StateSeq.slotJ t h j = i
  ∧ ¬ Specie.Machines.Merkle.PathCollision P (Specie.Machines.StateRail.leafOld t j h) (Specie.Machines.StateRail.sibs t j h)
        (Specie.Machines.StateRail.bits t j h) st 0 (h - 2) := by
  obtain ⟨hs, hb, hl⟩ := hc
  obtain ⟨h1, h2, h3, -⟩ :=
    path_witness P st (h - 2) i (Specie.Machines.StateRail.leafNew t j h) hi
  have hpo := pathRoot_congr P (Specie.Machines.StateRail.leafOld t j h) (Specie.Machines.StateRail.sibs t j h) (sibsOf P st i)
    (Specie.Machines.StateRail.bits t j h) (bitsOf i) (h - 2) hs hb
  have hpn := pathRoot_congr P (Specie.Machines.StateRail.leafNew t j h) (Specie.Machines.StateRail.sibs t j h) (sibsOf P st i)
    (Specie.Machines.StateRail.bits t j h) (bitsOf i) (h - 2) hs hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Specie.Machines.StateRail.oldRoot; rw [hpo, hl]; exact h1
  · unfold Specie.Machines.StateRail.newRoot; rw [hpn]; exact h2
  · unfold Specie.Machines.StateSeq.slotJ; rw [idx_congr (Specie.Machines.StateRail.bits t j h) (bitsOf i) (h - 2) hb]
    exact idx_bitsOf i (h - 2) hi
  · rw [pathCollision_congr P (Specie.Machines.StateRail.leafOld t j h) (Specie.Machines.StateRail.sibs t j h) (sibsOf P st i)
        (Specie.Machines.StateRail.bits t j h) (bitsOf i) st 0 (h - 2) hs hb, hl]
    exact h3

/-- A carried trace has no run-path collision. -/
theorem no_run_collision_of_carried
    (hcar : ∀ j, j < segs → RailCarries t P (Specie.Machines.StateSeq.stSeq t h st j) j h (Specie.Machines.StateSeq.slotJ t h j)) :
    ¬ Specie.Machines.StateSeq.RunPathCollision t P h st segs := by
  rintro ⟨j, hj, hc⟩
  exact (rail_facts (hcar j hj) (slot_lt (hcar j hj))).2.2.2 hc

/-- For a carried trace the rail roots are the running map's roots. -/
theorem roots_are_maps_of_carried
    (hR : (fun i : Fin 12 => t.pub_ i) = Specie.Machines.Merkle.merkle P (h - 2) st)
    (hcar : ∀ j, j < segs → RailCarries t P (Specie.Machines.StateSeq.stSeq t h st j) j h (Specie.Machines.StateSeq.slotJ t h j)) :
    ∀ j, j ≤ segs → Specie.Machines.StateRail.roots t P h j = Specie.Machines.Merkle.merkle P (h - 2) (Specie.Machines.StateSeq.stSeq t h st j) := by
  intro j
  cases j with
  | zero => intro _; simpa [Specie.Machines.StateSeq.stSeq, Specie.Machines.StateRail.roots] using hR
  | succ j =>
      intro hj
      have hjs : j < segs := by omega
      have hf := rail_facts (hcar j hjs) (slot_lt (hcar j hjs))
      have hstep : Specie.Machines.StateSeq.stSeq t h st (j + 1)
          = (fun n => if n = Specie.Machines.StateSeq.slotJ t h j then Specie.Machines.StateRail.leafNew t j h
                      else Specie.Machines.StateSeq.stSeq t h st j n) := rfl
      rw [show Specie.Machines.StateRail.roots t P h (j + 1) = Specie.Machines.StateRail.newRoot t P j h from rfl, hf.2.1, hstep]

end Specie.Block.StateRailWitness
