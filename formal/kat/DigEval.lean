import Specie.Protocol.ValidBlock
import Specie.Machines.Poseidon2Spec
import Specie.Machines.FieldCollision
import PermEvalMod
import Mathlib.Tactic

/-!
The `dig` pipeline at the array level, proved to carry the same values.
`Protocol.dig` folds `Word`-valued intermediates (each a function of 12 lanes) that are
re-derived at every lane read, which is far too slow to evaluate. Every intermediate here is an
`Array K`, i.e. data, so a fold cannot recompute its accumulator.
Nothing is re-implemented and compared by eye: `pzA_holds` ties the compression to `Poseidon2.PZ`
and `digA_holds` ties the whole array pipeline to `Protocol.dig`.
The executable path is `digA`; `dig` itself is not run, and the proofs show the two agree.
The derived words (mint commitment, chain id) get the same treatment.
-/

set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Specie.DigEval

open Specie.Protocol Specie.Poseidon2 Specie.Machines.LockAuth Specie.PermEval

/-- The `K`-image round-trips through the canonical representative. -/
theorem cast_val (v : K) : (((v.val : Nat) : Int) : K) = v := by
  push_cast
  simp [ZMod.natCast_val, ZMod.cast_id]


theorem begState_congr {s t : St} (h : Agree s t) : ∀ k, Agree (begState s k) (begState t k) := by
  intro k
  induction k with
  | zero => intro i hi; simp only [begState]; exact extLin_congr h i hi
  | succ n ih => intro i hi; simp only [begState]; exact fullRound_congr ih i hi

theorem partState_congr {s t : St} (h : Agree s t) : ∀ k, Agree (partState s k) (partState t k) := by
  intro k
  induction k with
  | zero => exact begState_congr h 4
  | succ n ih => intro i hi; simp only [partState]; exact partRound_congr ih i hi

theorem endState_congr {s t : St} (h : Agree s t) : ∀ k, Agree (endState s k) (endState t k) := by
  intro k
  induction k with
  | zero => exact partState_congr h 23
  | succ n ih => intro i hi; simp only [endState]; exact fullRound_congr ih i hi

theorem permute_congr {s t : St} (h : Agree s t) : Agree (permute s) (permute t) := by
  intro i hi; simp only [permute]; exact endState_congr h 4 i hi


/-- The array `v` carries the `K`-images of the twelve limbs of `x`. -/
def Holds (v : Array K) (x : Word) : Prop := ∀ i, i < 12 → v.getD i 0 = ofWord x i

/-- A word's limbs, materialised as an array. -/
def toA12 (x : Word) : Array K := Array.ofFn (fun i : Fin 12 => ofWord x i.val)

theorem holds_toA12 (x : Word) : Holds (toA12 x) x := by
  intro i hi
  simp [toA12, Array.getD, hi]

/-- The compression on arrays, with no `Word` involved. -/
def pzA (a b : Array K) : Array K :=
  permArr (fun i => if i < 12 then a.getD i 0 else b.getD (i - 12) 0)

theorem pzA_holds {a b : Array K} {x y : Word} (ha : Holds a x) (hb : Holds b y) :
    Holds (pzA a b) (PZ x y) := by
  intro i hi
  have hagree : Agree (fun j => if j < 12 then a.getD j 0 else b.getD (j - 12) 0)
      (packW (ofWord x) (ofWord y)) := by
    intro j hj
    simp only [packW]
    split
    · rename_i h12; exact ha j h12
    · rename_i h12; exact hb (j - 12) (by omega)
  calc (pzA a b).getD i 0
      = permute (fun j => if j < 12 then a.getD j 0 else b.getD (j - 12) 0) i := by
        simpa [pzA] using permArr_agree _ i (by omega)
    _ = permute (packW (ofWord x) (ofWord y)) i := permute_congr hagree i (by omega)
    _ = ofWord (PZ x y) i := by
        simp only [ofWord, PZ, dif_pos hi, compress]
        exact (cast_val _).symm


theorem foldl_holds : ∀ (ws : List (Array K)) (xs : List Word), List.Forall₂ Holds ws xs →
    ∀ (a0 : Array K) (x0 : Word), Holds a0 x0 → Holds (ws.foldl pzA a0) (xs.foldl PZ x0) := by
  intro ws xs h
  induction h with
  | nil => intro a0 x0 h0; simpa using h0
  | cons hhead htail ih =>
    intro a0 x0 h0
    simp only [List.foldl_cons]
    exact ih _ _ (pzA_holds h0 hhead)


variable {H : Prim}

def commitA (c : Coin) : Array K :=
  pzA (pzA (toA12 (amountWord c.amount)) (toA12 c.owner)) (toA12 c.salt)

def changeWordA (Q : Params) (c : Coin) : Array K :=
  pzA (pzA (toA12 (lastOutTag Q)) (toA12 c.owner)) (toA12 c.salt)

theorem commitA_holds (hP : H.P = PZ) (c : Coin) : Holds (commitA c) (commit H c) := by
  simp only [commitA, commit, hP]
  exact pzA_holds (pzA_holds (holds_toA12 _) (holds_toA12 _)) (holds_toA12 _)

theorem changeWordA_holds (hP : H.P = PZ) (Q : Params) (c : Coin) :
    Holds (changeWordA Q c) (changeWord Q H c) := by
  simp only [changeWordA, changeWord, hP]
  exact pzA_holds (pzA_holds (holds_toA12 _) (holds_toA12 _)) (holds_toA12 _)

/-- The signed words as arrays, in the order `signedWords` produces them. -/
def signedWordsA (Q : Params) {Sig : Type} (tx : Tx Sig) : List (Array K) :=
  tx.inputs.map (fun i => commitA i.coin)
  ++ (tx.outputs.dropLast.map (fun o => commitA o.coin))
  ++ (match tx.outputs.getLast? with | some o => [changeWordA Q o.coin] | none => [])
  ++ (match tx.kind with
      | .spend => []
      | .lock a cid mc => [toA12 mc, toA12 cid.chainId, toA12 (amountWord a)]
      | .register cid _ => [toA12 cid])

theorem signedWordsA_holds (Q : Params) {Sig : Type} (hP : H.P = PZ) (tx : Tx Sig) :
    List.Forall₂ Holds (signedWordsA Q tx) (signedWords Q H tx) := by
  simp only [signedWordsA, signedWords]
  refine List.rel_append (List.rel_append (List.rel_append ?_ ?_) ?_) ?_
  · exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (List.forall₂_same.2 (fun i _ => commitA_holds hP i.coin)))
  · exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (List.forall₂_same.2 (fun o _ => commitA_holds hP o.coin)))
  · cases tx.outputs.getLast? with
    | none => exact List.Forall₂.nil
    | some o => exact List.Forall₂.cons (changeWordA_holds hP Q o.coin) List.Forall₂.nil
  · cases tx.kind with
    | spend => exact List.Forall₂.nil
    | lock a cid mc =>
      exact List.Forall₂.cons (holds_toA12 _)
        (List.Forall₂.cons (holds_toA12 _) (List.Forall₂.cons (holds_toA12 _) List.Forall₂.nil))
    | register cid p => exact List.Forall₂.cons (holds_toA12 _) List.Forall₂.nil

/-- The transaction digest, computed entirely on arrays. -/
def digA {Sig : Type} (Q : Params) (hgt : Int) (tx : Tx Sig) : Array K :=
  (signedWordsA Q tx).foldl pzA (toA12 (seed Q hgt tx))

/-- The array pipeline carries exactly the `K`-images of `dig`'s limbs. -/
theorem digA_holds {Sig : Type} (hP : H.P = PZ) (Q : Params) (hgt : Int) (tx : Tx Sig) :
    Holds (digA Q hgt tx) (dig Q hgt H tx) := by
  simp only [digA, dig, hP]
  exact foldl_holds _ _ (signedWordsA_holds Q hP tx) _ _ (holds_toA12 _)

/-- The digest limbs as the harness prints and compares them. -/
def digLimbs {Sig : Type} (Q : Params) (hgt : Int) (tx : Tx Sig) : List Nat :=
  (List.range 12).map (fun i => ((digA Q hgt tx).getD i 0).val)

/-- The limb comparison is sound as an integer comparison when `dig`'s limbs are canonical. -/
theorem digLimbs_eq {Sig : Type} (hP : H.P = PZ) (Q : Params) (hgt : Int) (tx : Tx Sig)
    (i : Nat) (hi : i < 12) (hc : Specie.Machines.FieldCollision.Canon (dig Q hgt H tx ⟨i, hi⟩)) :
    (((digA Q hgt tx).getD i 0).val : Int) = dig Q hgt H tx ⟨i, hi⟩ := by
  rw [digA_holds hP Q hgt tx i hi]
  simpa only [ofWord, dif_pos hi] using Poseidon2.val_of_canon hc


/-- Every limb of a compression output is canonical (nonnegative and below p). -/
theorem canon_PZ (a b : Word) (i : Fin 12) : Specie.Machines.FieldCollision.Canon (PZ a b i) := by
  have h := ZMod.val_lt (compress (ofWord a) (ofWord b) i.val)
  simp only [Specie.Poseidon2.p] at h
  simp only [PZ, Specie.Machines.FieldCollision.Canon]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast h⟩

/-- An array read back as a `Word`. -/
def wordOfK (v : Array K) : Word := fun i => ((v.getD i.val 0).val : Int)

theorem wordOfK_of_holds {v : Array K} {x : Word} (h : Holds v x)
    (hc : ∀ i : Fin 12, Specie.Machines.FieldCollision.Canon (x i)) : wordOfK v = x := by
  funext i
  simp only [wordOfK]
  rw [h i.val i.isLt]
  simpa only [ofWord, dif_pos i.isLt] using Poseidon2.val_of_canon (hc i)

def tokenWordA (Q : Params) (chainId : Word) (mintSelector : Int) : Array K :=
  pzA (toA12 (tokenStruct Q mintSelector)) (toA12 chainId)

def mintCommitA (Q : Params) (o : MintOpening) : Array K :=
  pzA (pzA (tokenWordA Q o.chainId o.mintSelector) (toA12 o.dest)) (toA12 o.nonce)

theorem mintCommitA_holds (hP : H.P = PZ) (Q : Params) (o : MintOpening) :
    Holds (mintCommitA Q o) (mintCommit Q H o) := by
  simp only [mintCommitA, tokenWordA, mintCommit, tokenWord, hP]
  exact pzA_holds (pzA_holds (pzA_holds (holds_toA12 _) (holds_toA12 _)) (holds_toA12 _))
    (holds_toA12 _)

/-- The array-computed mint commitment equals `mintCommit`. -/
theorem mintCommitW (hP : H.P = PZ) (Q : Params) (o : MintOpening) :
    wordOfK (mintCommitA Q o) = mintCommit Q H o := by
  refine wordOfK_of_holds (mintCommitA_holds hP Q o) (fun i => ?_)
  simp only [mintCommit, hP]
  exact Specie.Machines.FieldCollision.pz_canon _ _ i

def chainIdFoldA (Q : Params) (p : RegParams) : Array K :=
  [toA12 p.burnContract, toA12 p.anchorGenesis, toA12 p.recoveryRule, toA12 p.releaseVkCommit,
   toA12 p.config].foldl pzA
    (toA12 (w fun i => if i = 0 then Q.DOM_CHAIN_ID else 0))

theorem chainIdFoldA_holds (hP : H.P = PZ) (Q : Params) (p : RegParams) :
    Holds (chainIdFoldA Q p) (chainIdFold Q H p) := by
  simp only [chainIdFoldA, chainIdFold, hP]
  refine foldl_holds _ _ ?_ _ _ (holds_toA12 _)
  exact List.Forall₂.cons (holds_toA12 _) (List.Forall₂.cons (holds_toA12 _)
    (List.Forall₂.cons (holds_toA12 _) (List.Forall₂.cons (holds_toA12 _)
    (List.Forall₂.cons (holds_toA12 _) List.Forall₂.nil))))

/-- The array-computed chain id equals `chainIdFold`. -/
theorem chainIdFoldW (hP : H.P = PZ) (Q : Params) (p : RegParams) :
    wordOfK (chainIdFoldA Q p) = chainIdFold Q H p := by
  refine wordOfK_of_holds (chainIdFoldA_holds hP Q p) (fun i => ?_)
  simp only [chainIdFold, hP, List.foldl]
  exact Specie.Machines.FieldCollision.pz_canon _ _ i


theorem foldl_pz_canon : ∀ (ws : List Word) (x0 : Word), ws ≠ [] → ∀ i : Fin 12,
    Specie.Machines.FieldCollision.Canon ((ws.foldl PZ x0) i) := by
  intro ws
  induction ws with
  | nil => intro _ h; exact absurd rfl h
  | cons a t ih =>
    intro x0 _ i
    rcases t with _ | ⟨b, t'⟩
    · simp only [List.foldl_cons, List.foldl_nil]
      exact Specie.Machines.FieldCollision.pz_canon x0 a i
    · rw [List.foldl_cons]
      exact ih (PZ x0 a) (List.cons_ne_nil b t') i

theorem signedWords_ne_nil (Q : Params) {Sig : Type} (H : Prim) (tx : Tx Sig) (h : tx.inputs ≠ []) :
    signedWords Q H tx ≠ [] := by
  refine List.ne_nil_of_length_pos ?_
  have hin : 0 < tx.inputs.length := List.length_pos_iff.mpr h
  simp only [signedWords, List.length_append, List.length_map]
  omega

theorem dig_canon (hP : H.P = PZ) (Q : Params) (hgt : Int) {Sig : Type} (tx : Tx Sig)
    (hne : signedWords Q H tx ≠ []) (i : Fin 12) : Specie.Machines.FieldCollision.Canon (dig Q hgt H tx i) := by
  simp only [dig, hP]
  exact foldl_pz_canon _ _ (by simpa only [hP] using hne) i

/-- For any transaction with an input, the harness limb is `Protocol.dig`'s limb as an integer. -/
theorem digLimbs_eq_dig (hP : H.P = PZ) (Q : Params) (hgt : Int) {Sig : Type} (tx : Tx Sig)
    (h : tx.inputs ≠ []) (i : Nat) (hi : i < 12) :
    (((digLimbs Q hgt tx).getD i 0 : Nat) : Int) = dig Q hgt H tx ⟨i, hi⟩ := by
  have hd : (digLimbs Q hgt tx).getD i 0 = ((digA Q hgt tx).getD i 0).val := by
    simp [digLimbs, List.getD, List.getElem?_map, List.getElem?_range, hi]
  rw [hd]
  exact digLimbs_eq hP Q hgt tx i hi (dig_canon hP Q hgt tx (signedWords_ne_nil Q H tx h) ⟨i, hi⟩)

end Specie.DigEval
