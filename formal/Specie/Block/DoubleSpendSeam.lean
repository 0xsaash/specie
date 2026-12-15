/-!
Set-based double-spend seam of `provable => node_valid`.

Models the live coin set as a characteristic function over leaves and proves that the circuit's
threaded delete check (each delete is a member of the state left by the earlier deletes) forces the
node's no-double-spend check. It also proves the controls: a membership check against a fixed root
admits a double spend, and membership against the threaded root admits a chained spend (spending a
leaf created in the same block). Checking against the fixed prior root forbids chained and unknown
inputs. Leaves are state slots, so this is slot-level; the Merkle tree is an external premise.
-/

set_option linter.unusedVariables false

namespace Specie.DoubleSpend

/-- An index-keyed state-tree leaf; index-keyed leaves are unique. -/
abbrev Leaf := Nat

/-- The live coin set as a characteristic function (true means present). -/
def Live := Leaf → Bool

/-- Removes a leaf from the live set; a removed leaf is never re-added. -/
def remove (S : Live) (d : Leaf) : Live := fun x => if x = d then false else S x

/-- Boolean membership of a leaf in a list of spent leaves. -/
def memB (d : Leaf) : List Leaf → Bool
  | []      => false
  | e :: es => if e = d then true else memB d es

/-- True when the spent-leaf list contains a repeated leaf. -/
def hasDup : List Leaf → Bool
  | []      => false
  | d :: es => memB d es || hasDup es

/-- Threaded delete check: each leaf must be live in the state left by earlier deletes. -/
def applyDeletes : Live → List Leaf → Bool
  | _, []      => true
  | S, d :: ds => S d && applyDeletes (remove S d) ds

/-- The node's no-double-spend predicate: the spent-leaf list has no repeat. -/
def nodeNoDoubleSpend (ds : List Leaf) : Prop := hasDup ds = false


/-- A leaf absent from the state stays absent from every later threaded delete. -/
theorem mono_absent (d : Leaf) : ∀ (ds : List Leaf) (S : Live),
    S d = false → applyDeletes S ds = true → memB d ds = false := by
  intro ds
  induction ds with
  | nil => intro S _ _; rfl
  | cons e es ih =>
      intro S hSd hok
      simp only [applyDeletes, Bool.and_eq_true] at hok
      obtain ⟨hSe, hrest⟩ := hok
      have hde : d ≠ e := by
        intro h; rw [h] at hSd; rw [hSe] at hSd; exact Bool.noConfusion hSd
      simp only [memB]
      rw [if_neg (Ne.symm hde)]
      apply ih (remove S e)
      · simp only [remove]; rw [if_neg hde]; exact hSd
      · exact hrest

/-- If the threaded membership checks all pass, the node's no-double-spend check holds. -/
theorem threaded_no_double_spend : ∀ (ds : List Leaf) (S : Live),
    applyDeletes S ds = true → nodeNoDoubleSpend ds := by
  intro ds
  induction ds with
  | nil => intro S _; rfl
  | cons d es ih =>
      intro S hok
      simp only [applyDeletes, Bool.and_eq_true] at hok
      obtain ⟨hSd, hrest⟩ := hok
      unfold nodeNoDoubleSpend
      simp only [hasDup, Bool.or_eq_false_iff]
      refine ⟨?_, ih (remove S d) hrest⟩
      apply mono_absent d es (remove S d)
      · simp [remove]
      · exact hrest


/-- Fixed-root check: each delete is tested against the initial state only. -/
def applyDeletesFixed (S : Live) (ds : List Leaf) : Bool := ds.all (fun d => S d)

/-- The fixed-root check passes a double spend, so threading is necessary. -/
theorem fixed_root_admits_double_spend :
    ∃ (S : Live) (ds : List Leaf),
      applyDeletesFixed S ds = true ∧ hasDup ds = true := by
  refine ⟨fun _ => true, [0, 0], ?_, ?_⟩ <;> decide


/-- Each delete's leaf is a member of the fixed prior root. -/
def allInRprev (Rprev : Live) (ds : List Leaf) : Bool := ds.all (fun d => Rprev d)

/-- Leaves created in this block are absent from the prior root. -/
def freshCreated (Rprev created : Live) : Prop := ∀ x, created x = true → Rprev x = false

/-- No delete targets a leaf created in the same block. -/
def nodeNoChainedSpend (created : Live) (ds : List Leaf) : Prop := ∀ d, d ∈ ds → created d = false

/-- Prior-root membership plus fresh creations forbids spending a leaf created in the block. -/
theorem rprev_membership_forbids_chained_spend
    (Rprev created : Live) (ds : List Leaf)
    (hfresh : freshCreated Rprev created)
    (hok : allInRprev Rprev ds = true) :
    nodeNoChainedSpend created ds := by
  unfold allInRprev at hok
  rw [List.all_eq_true] at hok
  intro d hd
  have hR : Rprev d = true := hok d hd
  cases hcd : created d with
  | false => rfl
  | true  => rw [hfresh d hcd] at hR; exact Bool.noConfusion hR

/-- Membership against the threaded root admits a chained spend, so the fixed prior root is needed. -/
theorem threaded_root_admits_chained_spend :
    ∃ (Rprev created : Live) (ds : List Leaf),
      freshCreated Rprev created
      ∧ ds.all (fun d => Rprev d || created d) = true
      ∧ ¬ nodeNoChainedSpend created ds := by
  refine ⟨(fun _ => false), (fun x => x == 0), [0], ?_, ?_, ?_⟩
  · intro x _; rfl
  · decide
  · intro h; exact absurd (h 0 (by decide)) (by decide)


/-- Every spent leaf exists in the committed prior state. -/
def nodeNoUnknownInput (Rprev : Live) (ds : List Leaf) : Prop := ∀ d, d ∈ ds → Rprev d = true

/-- Prior-root membership of every delete implies no input is unknown. -/
theorem allInRprev_forbids_unknown (Rprev : Live) (ds : List Leaf)
    (hok : allInRprev Rprev ds = true) : nodeNoUnknownInput Rprev ds := by
  unfold nodeNoUnknownInput allInRprev at *
  rw [List.all_eq_true] at hok
  intro d hd
  exact hok d hd

end Specie.DoubleSpend
