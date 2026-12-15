import Specie.Machines.FoldPair
import Specie.Machines.MsgLane
import Specie.Machines.WotsSponge
import Specie.Machines.FieldCollision
import Mathlib.Tactic

/-!
Inner message connection: the batch's sixteen packed words equal the transaction's sixteen
low-16 expansion words, or the trace exhibits a concrete compression collision.
The outer-list collision predicate `MsgFoldCollision` only compares per-position message digests,
so two different sixteen-word sequences folding to one digest would escape it; this module closes
that gap. Both sides are sixteen-step folds of the same compression from the same seed ZERO
(block side `MsgLane.msgAcc`, batch side `WotsSponge.sfold`), so `FoldPair.eq_or_collision_map`
applies with the injective embedding single x = [x, 0^11].
Assumed: the digests agree and both sides use the same compression (`hPZ`). No property of the
compression is used; the collision disjunct is a witness a forger must have produced.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.MsgConnection

open Specie.AirCol Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2

/-- The batch group's sixteen packed words in word order, read at each word's last row. -/
def batchWords (t : Trace) (base : Nat) : List Int :=
  (List.range 16).map (fun j => t.main (base + 8 * j + 7) c_MB_WORD)

/-- The transaction's sixteen low-16 expansion words in lane order. -/
def txWords (E : Word → Specie.Machines.MsgLane.Lanes) (d : Word) : List Int :=
  (List.range 16).map (fun j => if h : j < 16 then E d ⟨j, h⟩ % 65536 else 0)

/-- `single` is injective: the padded word is read back at limb 0. -/
theorem single_inj : Function.Injective Specie.Machines.MsgLane.single := by
  intro x y h
  have := congrFun h (0 : Fin 12)
  simpa [Specie.Machines.MsgLane.single] using this

/-- The batch's absorbed block is `single` of that word's packed value. -/
theorem absorbed_single (t : Trace) (base j : Nat) :
    Specie.Machines.WotsSponge.absorbed t base j = Specie.Machines.MsgLane.single (t.main (base + 8 * j + 7) c_MB_WORD) := by
  funext i
  simp only [Specie.Machines.WotsSponge.absorbed, Specie.Machines.WotsPermLiftRaw.wordW, Specie.Machines.MsgLane.single]

/-- The batch's sponge is a fold of the compression over its words. -/
theorem batch_fold (t : Trace) (base : Nat) :
    Specie.Machines.WotsSponge.sfold t base 16 = ((batchWords t base).map Specie.Machines.MsgLane.single).foldl PZ ZERO := by
  have hlist : (List.range 16).map (Specie.Machines.WotsSponge.absorbed t base)
      = (batchWords t base).map Specie.Machines.MsgLane.single := by
    simp only [batchWords, List.map_map]
    exact List.map_congr_left (fun j _ => absorbed_single t base j)
  have hrec := Specie.Machines.FoldPair.rec_eq_foldl PZ ZERO (Specie.Machines.WotsSponge.absorbed t base) (Specie.Machines.WotsSponge.sfold t base)
    (by rfl) (fun j => rfl) 16
  rw [hrec, hlist]

/-- The transaction's message is a fold of the compression over its words. -/
theorem tx_fold (E : Word → Specie.Machines.MsgLane.Lanes) (P : Word → Word → Word) (d : Word) :
    Specie.Machines.MsgLane.txMessage E P d = ((txWords E d).map Specie.Machines.MsgLane.single).foldl P ZERO := by
  have hlist : (List.range 16).map
        (fun j => Specie.Machines.MsgLane.single (if h : j < 16 then E d ⟨j, h⟩ % 65536 else 0))
      = (txWords E d).map Specie.Machines.MsgLane.single := by
    simp only [txWords, List.map_map]
    rfl
  have hrec := Specie.Machines.FoldPair.rec_eq_foldl P ZERO
    (fun j => Specie.Machines.MsgLane.single (if h : j < 16 then E d ⟨j, h⟩ % 65536 else 0))
    (Specie.Machines.MsgLane.msgAcc E P d) (by rfl) (fun j => rfl) 16
  show Specie.Machines.MsgLane.msgAcc E P d 16 = _
  rw [hrec, hlist]

/-- Equal digests give equal word lists, or the two folds collide. -/
theorem words_eq_or_collision {t : Trace} {base : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    {d : Word} (hPZ : P = PZ)
    (hdig : Specie.Machines.WotsSponge.sfold t base 16 = Specie.Machines.MsgLane.txMessage E P d) :
    batchWords t base = txWords E d
      ∨ Specie.Machines.FoldPair.FoldsCollide P ZERO ((batchWords t base).map Specie.Machines.MsgLane.single)
          ((txWords E d).map Specie.Machines.MsgLane.single) := by
  have hb := batch_fold t base
  have hx := tx_fold E P d
  rw [← hPZ] at hb
  rw [hb, hx] at hdig
  exact Specie.Machines.FoldPair.eq_or_collision_map P ZERO Specie.Machines.MsgLane.single single_inj
    (batchWords t base) (txWords E d) (by simp [batchWords, txWords]) hdig

/-- Every entry of `txWords` is a 16-bit value, hence canonical. -/
theorem txWords_canon (E : Word → Specie.Machines.MsgLane.Lanes) (d : Word) :
    ∀ w ∈ txWords E d, Specie.Machines.FieldCollision.Canon w := by
  intro w hw
  simp only [txWords, List.mem_map] at hw
  obtain ⟨j, _, rfl⟩ := hw
  constructor
  · split <;> [exact Int.emod_nonneg _ (by norm_num); norm_num]
  · split
    · have := Int.emod_lt_of_pos (E d ⟨_, by assumption⟩) (show (0:Int) < 65536 by norm_num)
      omega
    · norm_num

/-- A one-limb padded word is canonical exactly when its payload is. -/
theorem single_canon {w : Int} (h : Specie.Machines.FieldCollision.Canon w) : ∀ i, Specie.Machines.FieldCollision.Canon (Specie.Machines.MsgLane.single w i) := by
  intro i
  simp only [Specie.Machines.MsgLane.single]
  split
  · exact h
  · exact ⟨le_refl 0, by norm_num⟩

/-- The batch's packed words are canonical, since each is a 16-bit value by the AIR. -/
theorem batchWords_canon {t : Trace} (hp : Nat.Prime 2130706433) (C : Specie.Machines.MsgLaneLift.LaneCanon t)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (MP : Specie.Machines.WotsPacking.PackingMod t) {base : Nat}
    (WL : ∀ j, j < 16 → Specie.Machines.WotsPacking.WordLayout t (base + 8 * j)) :
    ∀ w ∈ batchWords t base, Specie.Machines.FieldCollision.Canon w := by
  intro w hw
  simp only [batchWords, List.mem_map] at hw
  obtain ⟨j, hj, rfl⟩ := hw
  have hj16 : j < 16 := by simpa using List.mem_range.mp hj
  have := Specie.Machines.WotsPacking.word_range hp C ME MP (WL j hj16)
  exact ⟨this.1, by omega⟩

/-- With canonical words, a fold collision yields a genuine compression collision over field elements. -/
theorem compression_collision_of_words {t : Trace} {base : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}
    {P : Word → Word → Word} {d : Word} (hPZ : P = PZ)
    (hp : Nat.Prime 2130706433) (C : Specie.Machines.MsgLaneLift.LaneCanon t) (ME : Specie.Machines.WotsEndpoint.EndpointMod t)
    (MP : Specie.Machines.WotsPacking.PackingMod t) (WL : ∀ j, j < 16 → Specie.Machines.WotsPacking.WordLayout t (base + 8 * j))
    (hc : Specie.Machines.FoldPair.FoldsCollide P ZERO ((batchWords t base).map Specie.Machines.MsgLane.single)
            ((txWords E d).map Specie.Machines.MsgLane.single)) :
    ∃ k x y, k < 16
      ∧ ((batchWords t base).map Specie.Machines.MsgLane.single)[k]? = some x
      ∧ ((txWords E d).map Specie.Machines.MsgLane.single)[k]? = some y
      ∧ Specie.Machines.FieldCollision.CompressionCollisionAt
          ((((batchWords t base).map Specie.Machines.MsgLane.single).take k).foldl PZ ZERO) x
          ((((txWords E d).map Specie.Machines.MsgLane.single).take k).foldl PZ ZERO) y := by
  subst hPZ
  refine Specie.Machines.FieldCollision.compression_collision_of_folds _ _ 16 (by simp [batchWords]) (by simp [txWords])
    ?_ ?_ hc
  · intro w hw
    simp only [List.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact single_canon (batchWords_canon hp C ME MP WL v hv)
  · intro w hw
    simp only [List.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact single_canon (txWords_canon E d v hv)

end Specie.Machines.MsgConnection
