import Specie.Machines.BridgeModel
import Specie.Block.BridgeEnvelope
import Mathlib.Tactic

/-!
Finite slot-map representation of the bridge registry and nullifier set, with decision procedures.
The bridge model states its relations over total maps `Nat -> Option _`. Here a map is built from a
list of (slot, value) pairs (`regOf`, `nullOf`), and each model relation gets a Boolean checker
(`*B`) with a soundness theorem (`*B_sound`) showing that a passing check implies the relation.
A slot map built from a list is `none` off the list's keys, so a universal statement over all slots
reduces to a scan of the keys, and two such maps are equal iff they agree on the union of their keys
(`regOf_ext` / `nullOf_ext`). That makes a splice's `r' = fun k => ...` conclusion checkable.
Deciding a relation at one state is agreement at that state only; it does not prove that the
transition function always lands in the relation. The `BurnVerified` conjunct of release
acceptance is not decided: it is the foreign proof system and stays a parameter.
-/

set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Specie.Block.BridgeFinite

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.BridgeModel Specie.Block.BridgeEnvelope

variable {H : Prim}


/-- Registry slot map built from an occupancy list; the first matching key wins. -/
def regOf (occ : List (Nat × Entry)) : RegistryM := fun k => (occ.find? (fun p => decide (p.1 = k))).map Prod.snd
/-- Nullifier slot map built from an occupancy list; the first matching key wins. -/
def nullOf (occ : List (Nat × NLeaf)) : NullifierM := fun k => (occ.find? (fun p => decide (p.1 = k))).map Prod.snd

/-- A registry slot outside the occupancy keys is empty. -/
theorem regOf_none {occ : List (Nat × Entry)} {k : Nat} (h : k ∉ occ.map Prod.fst) : regOf occ k = none := by
  simp only [regOf, Option.map_eq_none_iff]
  rw [List.find?_eq_none]
  intro p hp hd
  exact h (by simp only [List.mem_map]; exact ⟨p, hp, by simpa using hd⟩)

/-- A nullifier slot outside the occupancy keys is empty. -/
theorem nullOf_none {occ : List (Nat × NLeaf)} {k : Nat} (h : k ∉ occ.map Prod.fst) : nullOf occ k = none := by
  simp only [nullOf, Option.map_eq_none_iff]
  rw [List.find?_eq_none]
  intro p hp hd
  exact h (by simp only [List.mem_map]; exact ⟨p, hp, by simpa using hd⟩)



/-- Boolean lexicographic less-than on words, comparing limbs from the top limb down. -/
def lexLtB (x y : Word) : Nat → Bool
  | 0 => false
  | i + 1 => decide (limb x i < limb y i) || (decide (limb x i = limb y i) && lexLtB x y i)

theorem lexLtB_sound {x y : Word} : ∀ i, lexLtB x y i = true → lexLtFrom x y i := by
  intro i
  induction i with
  | zero => intro h; simp [lexLtB] at h
  | succ i ih =>
    intro h
    simp only [lexLtB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [lexLtFrom]
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, ih h2⟩

/-- Boolean strict word order. -/
def wordLtB (x y : Word) : Bool := lexLtB x y 12
theorem wordLtB_sound {x y : Word} (h : wordLtB x y = true) : wordLt x y := lexLtB_sound 12 h

/-- Boolean test that a word is the infinity sentinel (the zero word). -/
def isInfB (x : Word) : Bool := wEqB x ZERO
theorem isInfB_sound {x : Word} (h : isInfB x = true) : isInf x := wEqB_iff.mp h

/-- Boolean equality of registry entries. -/
def entryEqB (a b : Entry) : Bool :=
  wEqB a.chainId b.chainId && wEqB a.anchor b.anchor && decide (a.mono = b.mono) &&
  decide (a.balance = b.balance) && decide (a.nextIndex = b.nextIndex) && wEqB a.nextValue b.nextValue

theorem entryEqB_sound {a b : Entry} (h : entryEqB a b = true) : a = b := by
  simp only [entryEqB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact Entry.ext (wEqB_iff.mp h1) (wEqB_iff.mp h2) h3 h4 h5 (wEqB_iff.mp h6)

/-- Boolean equality of nullifier leaves. -/
def nleafEqB (a b : NLeaf) : Bool :=
  wEqB a.v b.v && decide (a.nextIndex = b.nextIndex) && wEqB a.nextValue b.nextValue

theorem nleafEqB_sound {a b : NLeaf} (h : nleafEqB a b = true) : a = b := by
  simp only [nleafEqB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  cases a; cases b
  simp only [NLeaf.mk.injEq]
  exact ⟨wEqB_iff.mp h1, h2, wEqB_iff.mp h3⟩

def optEntryEqB : Option Entry → Option Entry → Bool
  | none, none => true
  | some a, some b => entryEqB a b
  | _, _ => false

theorem optEntryEqB_sound : ∀ {a b : Option Entry}, optEntryEqB a b = true → a = b
  | none, none, _ => rfl
  | some _, some _, h => by rw [entryEqB_sound h]
  | none, some _, h => by simp [optEntryEqB] at h
  | some _, none, h => by simp [optEntryEqB] at h

def optNLeafEqB : Option NLeaf → Option NLeaf → Bool
  | none, none => true
  | some a, some b => nleafEqB a b
  | _, _ => false

theorem optNLeafEqB_sound : ∀ {a b : Option NLeaf}, optNLeafEqB a b = true → a = b
  | none, none, _ => rfl
  | some _, some _, h => by rw [nleafEqB_sound h]
  | none, some _, h => by simp [optNLeafEqB] at h
  | some _, none, h => by simp [optNLeafEqB] at h


/-- A slot that is an occupancy key is occupied. -/
theorem regOf_ne_none {occ : List (Nat × Entry)} {k : Nat} (h : k ∈ occ.map Prod.fst) : regOf occ k ≠ none := by
  intro hn
  simp only [regOf, Option.map_eq_none_iff] at hn
  rw [List.find?_eq_none] at hn
  obtain ⟨p, hp, hpk⟩ := List.mem_map.mp h
  exact absurd (hn p hp) (by simp [hpk])

/-- A nullifier slot that is an occupancy key is occupied. -/
theorem nullOf_ne_none {occ : List (Nat × NLeaf)} {k : Nat} (h : k ∈ occ.map Prod.fst) : nullOf occ k ≠ none := by
  intro hn
  simp only [nullOf, Option.map_eq_none_iff] at hn
  rw [List.find?_eq_none] at hn
  obtain ⟨p, hp, hpk⟩ := List.mem_map.mp h
  exact absurd (hn p hp) (by simp [hpk])

/-- An occupied registry slot is one of the occupancy keys. -/
theorem mem_keys_of_regOf {occ : List (Nat × Entry)} {k : Nat} {e : Entry} (h : regOf occ k = some e) :
    k ∈ occ.map Prod.fst := by
  by_contra hn
  rw [regOf_none hn] at h
  cases h

/-- An occupied nullifier slot is one of the occupancy keys. -/
theorem mem_keys_of_nullOf {occ : List (Nat × NLeaf)} {k : Nat} {l : NLeaf} (h : nullOf occ k = some l) :
    k ∈ occ.map Prod.fst := by
  by_contra hn
  rw [nullOf_none hn] at h
  cases h


/-- Two registry maps agree everywhere if they agree on the keys and are empty elsewhere. -/
theorem regOf_ext {occ : List (Nat × Entry)} {f : RegistryM} {keys : List Nat}
    (hk : ∀ k, k ∈ occ.map Prod.fst ∨ k ∈ keys → regOf occ k = f k)
    (hf : ∀ k, k ∉ occ.map Prod.fst → k ∉ keys → f k = none) : regOf occ = f := by
  funext k
  by_cases h1 : k ∈ occ.map Prod.fst
  · exact hk k (Or.inl h1)
  by_cases h2 : k ∈ keys
  · exact hk k (Or.inr h2)
  rw [regOf_none h1, hf k h1 h2]

/-- Two nullifier maps agree everywhere if they agree on the keys and are empty elsewhere. -/
theorem nullOf_ext {occ : List (Nat × NLeaf)} {f : NullifierM} {keys : List Nat}
    (hk : ∀ k, k ∈ occ.map Prod.fst ∨ k ∈ keys → nullOf occ k = f k)
    (hf : ∀ k, k ∉ occ.map Prod.fst → k ∉ keys → f k = none) : nullOf occ = f := by
  funext k
  by_cases h1 : k ∈ occ.map Prod.fst
  · exact hk k (Or.inl h1)
  by_cases h2 : k ∈ keys
  · exact hk k (Or.inr h2)
  rw [nullOf_none h1, hf k h1 h2]

/-- The union of the keys of two occupancy lists. -/
def bothKeys {α : Type} (a b : List (Nat × α)) : List Nat := a.map Prod.fst ++ b.map Prod.fst

theorem mem_bothKeys_left {α : Type} {a b : List (Nat × α)} {k : Nat} (h : k ∈ a.map Prod.fst) :
    k ∈ bothKeys a b := by simp only [bothKeys, List.mem_append]; exact Or.inl h
theorem mem_bothKeys_right {α : Type} {a b : List (Nat × α)} {k : Nat} (h : k ∈ b.map Prod.fst) :
    k ∈ bothKeys a b := by simp only [bothKeys, List.mem_append]; exact Or.inr h

/-- Checks that a registry list and a registry function agree on the given keys. -/
def agreeOnB (occ' : List (Nat × Entry)) (f : RegistryM) (keys : List Nat) : Bool :=
  keys.all (fun k => optEntryEqB (regOf occ' k) (f k))

theorem agreeOnB_sound {occ' : List (Nat × Entry)} {f : RegistryM} {keys : List Nat}
    (h : agreeOnB occ' f keys = true) : ∀ k ∈ keys, regOf occ' k = f k :=
  fun k hk => optEntryEqB_sound ((List.all_eq_true.mp h) k hk)

/-- Checks that a nullifier list and a nullifier function agree on the given keys. -/
def nAgreeOnB (occ' : List (Nat × NLeaf)) (f : NullifierM) (keys : List Nat) : Bool :=
  keys.all (fun k => optNLeafEqB (nullOf occ' k) (f k))

theorem nAgreeOnB_sound {occ' : List (Nat × NLeaf)} {f : NullifierM} {keys : List Nat}
    (h : nAgreeOnB occ' f keys = true) : ∀ k ∈ keys, nullOf occ' k = f k :=
  fun k hk => optNLeafEqB_sound ((List.all_eq_true.mp h) k hk)


/-- Looks up a registered chain at a nonzero slot. -/
def indexOfB (occ : List (Nat × Entry)) (cid : Word) (i : Nat) : Bool :=
  match regOf occ i with
  | none => false
  | some e => wEqB e.chainId cid && decide (i ≠ 0)

theorem indexOfB_sound {occ : List (Nat × Entry)} {cid : Word} {i : Nat} (h : indexOfB occ cid i = true) :
    indexOf (regOf occ) cid i := by
  simp only [indexOfB] at h
  cases hr : regOf occ i with
  | none => rw [hr] at h; simp at h
  | some e =>
    rw [hr] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨e, hr, wEqB_iff.mp h.1, h.2⟩

/-- Checks a lock step: the balance at slot `i` rises by `a` and nothing else changes. -/
def lockStepB (occ occ' : List (Nat × Entry)) (cid : Word) (a : Int) (i : Nat) : Bool :=
  indexOfB occ cid i && agreeOnB occ' (updateBalance (regOf occ) i (· + a)) (bothKeys occ occ')

theorem lockStepB_sound (occ occ' : List (Nat × Entry)) (cid : Word) (a : Int) (i : Nat)
    (h : lockStepB occ occ' cid a i = true) : LockStep (regOf occ) cid a (regOf occ') := by
  simp only [lockStepB, Bool.and_eq_true] at h
  obtain ⟨hidx, hagree⟩ := h
  have hi : i ∈ occ.map Prod.fst := by
    obtain ⟨e, he, _⟩ := indexOfB_sound hidx; exact mem_keys_of_regOf he
  refine ⟨i, indexOfB_sound hidx, ?_⟩
  refine regOf_ext (keys := bothKeys occ occ') (fun k hk => ?_) (fun k h1 h2 => ?_)
  · exact agreeOnB_sound hagree k (match hk with
      | Or.inl h => mem_bothKeys_right h
      | Or.inr h => h)
  · have hko : k ∉ occ.map Prod.fst := fun hm => h2 (mem_bothKeys_left hm)
    have hne : k ≠ i := fun he => hko (he ▸ hi)
    simp only [updateBalance, if_neg hne]
    exact regOf_none hko


/-- Checks that no occupied slot carries the chain id. -/
def keyAbsentB (occ : List (Nat × Entry)) (cid : Word) : Bool :=
  (occ.map Prod.fst).all (fun i => match regOf occ i with
                                   | none => true
                                   | some e => !wEqB e.chainId cid)

theorem keyAbsentB_sound {occ : List (Nat × Entry)} {cid : Word} (h : keyAbsentB occ cid = true) :
    KeyAbsent (regOf occ) cid := by
  intro i e hi hc
  have := (List.all_eq_true.mp h) i (mem_keys_of_regOf hi)
  simp only [hi] at this
  rw [hc, wEqB_iff.mpr (rfl : cid = cid)] at this
  simp at this

/-- Checks that slot `j` is empty and every slot below it is occupied. -/
def freshIndexB (occ : List (Nat × Entry)) (j : Nat) : Bool :=
  decide (j ∉ occ.map Prod.fst) && (List.range j).all (fun k => decide (k ∈ occ.map Prod.fst))

theorem freshIndexB_sound {occ : List (Nat × Entry)} {j : Nat} (h : freshIndexB occ j = true) :
    FreshIndex (regOf occ) j := by
  simp only [freshIndexB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hj, hbelow⟩ := h
  refine ⟨regOf_none hj, fun k hk => ?_⟩
  have hm : k ∈ occ.map Prod.fst :=
    of_decide_eq_true ((List.all_eq_true.mp hbelow) k (List.mem_range.mpr hk))
  exact regOf_ne_none hm

/-- Checks that slot `low` holds `e` and `cid` falls in the gap after `e`. -/
def lowLeafB (occ : List (Nat × Entry)) (cid : Word) (low : Nat) (e : Entry) : Bool :=
  optEntryEqB (regOf occ low) (some e) && wordLtB e.chainId cid && (isInfB e.nextValue || wordLtB cid e.nextValue)

theorem lowLeafB_sound {occ : List (Nat × Entry)} {cid : Word} {low : Nat} {e : Entry}
    (h : lowLeafB occ cid low e = true) : LowLeaf (regOf occ) cid low e := by
  simp only [lowLeafB, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨optEntryEqB_sound h1, wordLtB_sound h2, ?_⟩
  rcases h3 with hh | hh
  · exact Or.inl (isInfB_sound hh)
  · exact Or.inr (wordLtB_sound hh)

/-- The registry after a registration: new entry at `j`, low leaf repointed to it. -/
def spliceReg (occ : List (Nat × Entry)) (cid anchor : Word) (j low : Nat) (e : Entry) : RegistryM :=
  fun k => if k = j then some ⟨cid, anchor, 0, 0, e.nextIndex, e.nextValue⟩
    else if k = low then some { e with nextIndex := j, nextValue := cid } else regOf occ k

/-- Checks a registration step against the model's `RegisterStepP`. -/
def registerStepPB (occ occ' : List (Nat × Entry)) (cid : Word) (p : RegParams) (j low : Nat) (e : Entry) : Bool :=
  keyAbsentB occ cid && freshIndexB occ j && decide (j < 2 ^ 30) && lowLeafB occ cid low e &&
  agreeOnB occ' (spliceReg occ cid p.anchorGenesis j low e) (bothKeys occ occ') &&
  decide (j ∈ occ'.map Prod.fst) && decide (low ∈ occ.map Prod.fst)

theorem registerStepPB_sound (occ occ' : List (Nat × Entry)) (cid : Word) (p : RegParams) (j low : Nat)
    (e : Entry) (ps : Nat → Option RegParams)
    (h : registerStepPB occ occ' cid p j low e = true) :
    RegisterStepP (regOf occ) ps cid p (regOf occ') (fun k => if k = j then some p else ps k) := by
  simp only [registerStepPB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hnr, hfr⟩, hcap⟩, hll⟩, hagree⟩, hj'⟩, hlow⟩ := h
  refine ⟨keyAbsentB_sound hnr, j, low, e, freshIndexB_sound hfr, hcap, lowLeafB_sound hll, ?_, rfl⟩
  refine regOf_ext (keys := bothKeys occ occ') (fun k hk => ?_) (fun k h1 h2 => ?_)
  · exact agreeOnB_sound hagree k (match hk with
      | Or.inl hh => mem_bothKeys_right hh
      | Or.inr hh => hh)
  · have hko : k ∉ occ.map Prod.fst := fun hm => h2 (mem_bothKeys_left hm)
    have hkj : k ≠ j := fun he => h1 (he ▸ hj')
    have hkl : k ≠ low := fun he => hko (he ▸ hlow)
    simp only [spliceReg, if_neg hkj, if_neg hkl]
    exact regOf_none hko


/-- Checks that no nullifier leaf holds the value. -/
def nullAbsentB (occ : List (Nat × NLeaf)) (v : Word) : Bool :=
  (occ.map Prod.fst).all (fun i => match nullOf occ i with
                                   | none => true
                                   | some l => !wEqB l.v v)

theorem nullAbsentB_sound {occ : List (Nat × NLeaf)} {v : Word} (h : nullAbsentB occ v = true) :
    ∀ k l, nullOf occ k = some l → l.v ≠ v := by
  intro k l hk hv
  have := (List.all_eq_true.mp h) k (mem_keys_of_nullOf hk)
  simp only [nullAbsentB, hk] at this
  rw [hv, wEqB_iff.mpr (rfl : v = v)] at this
  simp at this

/-- Checks that nullifier slot `j` is empty and every slot below it is occupied. -/
def nullFreshB (occ : List (Nat × NLeaf)) (j : Nat) : Bool :=
  decide (j ∉ occ.map Prod.fst) && (List.range j).all (fun k => decide (k ∈ occ.map Prod.fst))

theorem nullFreshB_sound {occ : List (Nat × NLeaf)} {j : Nat} (h : nullFreshB occ j = true) :
    NullFresh (nullOf occ) j := by
  simp only [nullFreshB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hj, hbelow⟩ := h
  refine ⟨nullOf_none hj, fun k hk => ?_⟩
  exact nullOf_ne_none (of_decide_eq_true ((List.all_eq_true.mp hbelow) k (List.mem_range.mpr hk)))

/-- Checks that slot `low` holds `l` and `v` falls in the gap after `l`. -/
def nullLowLeafB (occ : List (Nat × NLeaf)) (v : Word) (low : Nat) (l : NLeaf) : Bool :=
  optNLeafEqB (nullOf occ low) (some l) && wordLtB l.v v && (isInfB l.nextValue || wordLtB v l.nextValue)

theorem nullLowLeafB_sound {occ : List (Nat × NLeaf)} {v : Word} {low : Nat} {l : NLeaf}
    (h : nullLowLeafB occ v low l = true) : NullLowLeaf (nullOf occ) v low l := by
  simp only [nullLowLeafB, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨optNLeafEqB_sound h1, wordLtB_sound h2, ?_⟩
  rcases h3 with hh | hh
  · exact Or.inl (isInfB_sound hh)
  · exact Or.inr (wordLtB_sound hh)

/-- The nullifier set after inserting `v` at `j`, with the low leaf repointed to it. -/
def spliceNull (occ : List (Nat × NLeaf)) (v : Word) (j low : Nat) (l : NLeaf) : NullifierM :=
  fun k => if k = j then some ⟨v, l.nextIndex, l.nextValue⟩
    else if k = low then some { l with nextIndex := j, nextValue := v } else nullOf occ k

/-- Checks a nullifier insertion against the model's `NullInsert`. -/
def nullInsertB (occ occ' : List (Nat × NLeaf)) (v : Word) (j low : Nat) (l : NLeaf) : Bool :=
  nullAbsentB occ v && nullFreshB occ j && decide (j < 2 ^ 30) && nullLowLeafB occ v low l &&
  nAgreeOnB occ' (spliceNull occ v j low l) (bothKeys occ occ') &&
  decide (j ∈ occ'.map Prod.fst) && decide (low ∈ occ.map Prod.fst)

theorem nullInsertB_sound (occ occ' : List (Nat × NLeaf)) (v : Word) (j low : Nat) (l : NLeaf)
    (h : nullInsertB occ occ' v j low l = true) : NullInsert (nullOf occ) v (nullOf occ') := by
  simp only [nullInsertB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hab, hfr⟩, hcap⟩, hll⟩, hagree⟩, hj'⟩, hlow⟩ := h
  refine ⟨nullAbsentB_sound hab, j, low, l, nullFreshB_sound hfr, hcap, nullLowLeafB_sound hll, ?_⟩
  refine nullOf_ext (keys := bothKeys occ occ') (fun k hk => ?_) (fun k h1 h2 => ?_)
  · exact nAgreeOnB_sound hagree k (match hk with
      | Or.inl hh => mem_bothKeys_right hh
      | Or.inr hh => hh)
  · have hko : k ∉ occ.map Prod.fst := fun hm => h2 (mem_bothKeys_left hm)
    have hkj : k ≠ j := fun he => h1 (he ▸ hj')
    have hkl : k ≠ low := fun he => hko (he ▸ hlow)
    simp only [spliceNull, if_neg hkj, if_neg hkl]
    exact nullOf_none hko


/-- Checks a release debit of `gross` at slot `i` and that nothing else changes. -/
def debitB (occ occ' : List (Nat × Entry)) (cid : Word) (gross : Int) (i : Nat) : Bool :=
  indexOfB occ cid i &&
  (match regOf occ i with | none => false | some e => decide (gross ≤ e.balance)) &&
  agreeOnB occ' (updateBalance (regOf occ) i (· - gross)) (bothKeys occ occ')

theorem debitB_sound (occ occ' : List (Nat × Entry)) (cid : Word) (gross : Int) (i : Nat)
    (h : debitB occ occ' cid gross i = true) :
    ∃ i e, regOf occ i = some e ∧ e.chainId = cid ∧ gross ≤ e.balance ∧
      regOf occ' = updateBalance (regOf occ) i (· - gross) := by
  simp only [debitB, Bool.and_eq_true] at h
  obtain ⟨⟨hidx, hbal⟩, hagree⟩ := h
  obtain ⟨e, he, hc, _⟩ := indexOfB_sound hidx
  have hi : i ∈ occ.map Prod.fst := mem_keys_of_regOf he
  refine ⟨i, e, he, hc, ?_, ?_⟩
  · rw [he] at hbal; exact of_decide_eq_true hbal
  · refine regOf_ext (keys := bothKeys occ occ') (fun k hk => ?_) (fun k h1 h2 => ?_)
    · exact agreeOnB_sound hagree k (match hk with
        | Or.inl hh => mem_bothKeys_right hh
        | Or.inr hh => hh)
    · have hko : k ∉ occ.map Prod.fst := fun hm => h2 (mem_bothKeys_left hm)
      have hne : k ≠ i := fun hee => hko (hee ▸ hi)
      simp only [updateBalance, if_neg hne]
      exact regOf_none hko


/-- Checks that a chain's registry balance covers the sum of its releases plus fees. -/
def coverOneB (occ : List (Nat × Entry)) (Q : Params) (rels : List Release) (rl : Release) (i : Nat) : Bool :=
  indexOfB occ rl.chain i &&
  (match regOf occ i with
   | none => false
   | some e => decide (((rels.filter (fun x => decide (x.chain = rl.chain))).map (fun x => x.gross)).sum ≤ e.balance))

theorem coverOneB_sound (occ : List (Nat × Entry)) (Q : Params) (rels : List Release) (rl : Release) (i : Nat)
    (h : coverOneB occ Q rels rl i = true) :
    ∃ i e, regOf occ i = some e ∧ e.chainId = rl.chain ∧
      ((rels.filter (fun x => decide (x.chain = rl.chain))).map (fun x => x.gross)).sum ≤ e.balance := by
  simp only [coverOneB, Bool.and_eq_true] at h
  obtain ⟨hidx, hrest⟩ := h
  obtain ⟨e, he, hc, _⟩ := indexOfB_sound hidx
  rw [he] at hrest
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
  exact ⟨i, e, he, hc, hrest⟩


end Specie.Block.BridgeFinite
