import Specie.Protocol.ValidBlock
import Specie.Machines.Poseidon2Spec
import Specie.Machines.FieldCollision
import Mathlib.Tactic
/-!
Probe: array-level digest evaluator, with the permutation and digest layers it rests on.

This file holds the array permutation evaluator (state carried as an `Array K` between rounds, with
`PZM_eq : PZM = PZ`) and the array digest pipeline (`pzA`, `digA`, proved against `Protocol.dig` by
`digA_holds`). Its `main` runs `digLimbs` on a one-input, one-output transaction and compares the
twelve limbs against known production values, printing MATCH or MISMATCH with the elapsed time.
-/
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Specie.PermEval

open Specie.Poseidon2

/-- The state as data: 24 materialised lanes. -/
def toArr (s : St) : Array K := Array.ofFn (fun i : Fin 24 => s i.val)

-- `v` must stay a parameter: if inlined, the array is recomputed on every lane read.
/-- An array read back as a lane function; reads outside the array are 0. -/
@[noinline] def ofArr (v : Array K) : St := fun i => v.getD i 0

/-- Two states agree on the lanes the permutation actually reads (below 24). -/
def Agree (s t : St) : Prop := ∀ i, i < 24 → s i = t i

theorem getD_toArr (s : St) {i : Nat} (h : i < 24) : (toArr s).getD i 0 = s i := by
  simp [toArr, Array.getD, h]

theorem ofArr_toArr (s : St) : Agree (ofArr (toArr s)) s := by
  intro i h; simp only [ofArr]; exact getD_toArr s h


theorem fullSum_congr {s t : St} (h : Agree s t) : fullSum s = fullSum t := by
  simp only [fullSum]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega),
      h 6 (by omega), h 7 (by omega), h 8 (by omega), h 9 (by omega), h 10 (by omega), h 11 (by omega),
      h 12 (by omega), h 13 (by omega), h 14 (by omega), h 15 (by omega), h 16 (by omega), h 17 (by omega),
      h 18 (by omega), h 19 (by omega), h 20 (by omega), h 21 (by omega), h 22 (by omega), h 23 (by omega)]

theorem mds4_congr {s t : St} (h : Agree s t) (i : Nat) (hi : i < 24) : mds4 s i = mds4 t i := by
  simp only [mds4]
  rw [h (4 * (i / 4)) (by omega), h (4 * (i / 4) + 1) (by omega),
      h (4 * (i / 4) + 2) (by omega), h (4 * (i / 4) + 3) (by omega)]

theorem colSum_congr {f g : St} (h : ∀ j, j < 24 → f j = g j) (k : Nat) (hk : k < 4) :
    colSum f k = colSum g k := by
  simp only [colSum]
  rw [h k (by omega), h (k + 4) (by omega), h (k + 8) (by omega), h (k + 12) (by omega),
      h (k + 16) (by omega), h (k + 20) (by omega)]

theorem extLin_congr {s t : St} (h : Agree s t) (i : Nat) (hi : i < 24) :
    extLin s i = extLin t i := by
  simp only [extLin]
  rw [mds4_congr h i hi, colSum_congr (fun j hj => mds4_congr h j hj) (i % 4) (by omega)]

theorem intLin_congr {s t : St} (h : Agree s t) (i : Nat) (hi : i < 24) :
    intLin s i = intLin t i := by
  simp only [intLin]
  rw [fullSum_congr h, h i hi]

theorem fullRound_congr {rc : Nat → K} {s t : St} (h : Agree s t) (i : Nat) (hi : i < 24) :
    fullRound rc s i = fullRound rc t i := by
  simp only [fullRound]
  exact extLin_congr (fun j hj => by rw [h j hj]) i hi

theorem partRound_congr {c : K} {s t : St} (h : Agree s t) (i : Nat) (hi : i < 24) :
    partRound c s i = partRound c t i := by
  simp only [partRound]
  refine intLin_congr (fun j hj => ?_) i hi
  by_cases hj0 : j = 0
  · simp only [hj0, if_pos]
    rw [h 0 (by omega)]
  · simp only [if_neg hj0]
    exact h j hj


def begA (x : St) : Nat → Array K
  | 0 => toArr (extLin x)
  | k + 1 => toArr (fullRound (begC k) (ofArr (begA x k)))

def partA (x : St) : Nat → Array K
  | 0 => begA x 4
  | k + 1 => toArr (partRound (partC k) (ofArr (partA x k)))

def endA (x : St) : Nat → Array K
  | 0 => partA x 23
  | k + 1 => toArr (fullRound (endC k) (ofArr (endA x k)))

/-- The permutation's 24 output lanes, as data. -/
def permArr (x : St) : Array K := endA x 4

/-- An output `Word` backed by an already-computed array, so each limb read is O(1). -/
@[noinline] def wordOf (v : Array K) : Specie.Machines.LockAuth.Word :=
  fun i => ((v.getD i.val 0).val : Int)

/-- The Int-word compression, mirroring `PZ` exactly. -/
def PZM (a b : Specie.Machines.LockAuth.Word) : Specie.Machines.LockAuth.Word :=
  wordOf (permArr (packW (ofWord a) (ofWord b)))


theorem begA_agree (x : St) : ∀ k, Agree (ofArr (begA x k)) (begState x k) := by
  intro k
  induction k with
  | zero => intro i hi; simp only [begA, begState, ofArr]; exact getD_toArr _ hi
  | succ n ih =>
    intro i hi
    simp only [begA, begState, ofArr]
    rw [getD_toArr _ hi]
    exact fullRound_congr ih i hi

theorem partA_agree (x : St) : ∀ k, Agree (ofArr (partA x k)) (partState x k) := by
  intro k
  induction k with
  | zero => exact begA_agree x 4
  | succ n ih =>
    intro i hi
    simp only [partA, partState, ofArr]
    rw [getD_toArr _ hi]
    exact partRound_congr ih i hi

theorem endA_agree (x : St) : ∀ k, Agree (ofArr (endA x k)) (endState x k) := by
  intro k
  induction k with
  | zero => exact partA_agree x 23
  | succ n ih =>
    intro i hi
    simp only [endA, endState, ofArr]
    rw [getD_toArr _ hi]
    exact fullRound_congr ih i hi

theorem permArr_agree (x : St) (i : Nat) (hi : i < 24) :
    (permArr x).getD i 0 = permute x i := by
  have h := endA_agree x 4 i hi
  simpa [permArr, permute, ofArr] using h

/-- `PZM` equals `PZ`: the fact the harness rests on. -/
theorem PZM_eq : PZM = PZ := by
  funext a b i
  simp only [PZM, PZ, compress, wordOf]
  rw [permArr_agree _ i.val (by omega)]

end Specie.PermEval

set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Specie.DigEval

open Specie.Protocol Specie.Poseidon2 Specie.Machines.LockAuth Specie.PermEval

/-- The field image round-trips through the canonical representative. -/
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


/-- `v` carries the field images of `x`'s twelve limbs. -/
def Holds (v : Array K) (x : Word) : Prop := ∀ i, i < 12 → v.getD i 0 = ofWord x i

/-- A word's limbs, materialised. -/
def toA12 (x : Word) : Array K := Array.ofFn (fun i : Fin 12 => ofWord x i.val)

theorem holds_toA12 (x : Word) : Holds (toA12 x) x := by
  intro i hi
  simp [toA12, Array.getD, hi]

/-- The compression on arrays, with no `Word` anywhere. -/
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

/-- The digest computed entirely on arrays. -/
def digA {Sig : Type} (Q : Params) (hgt : Int) (tx : Tx Sig) : Array K :=
  (signedWordsA Q tx).foldl pzA (toA12 (seed Q hgt tx))

/-- The array pipeline carries exactly the field images of `dig`'s limbs. -/
theorem digA_holds {Sig : Type} (hP : H.P = PZ) (Q : Params) (hgt : Int) (tx : Tx Sig) :
    Holds (digA Q hgt tx) (dig Q hgt H tx) := by
  simp only [digA, dig, hP]
  exact foldl_holds _ _ (signedWordsA_holds Q hP tx) _ _ (holds_toA12 _)

/-- The digest limbs as the harness prints and compares them. -/
def digLimbs {Sig : Type} (Q : Params) (hgt : Int) (tx : Tx Sig) : List Nat :=
  (List.range 12).map (fun i => ((digA Q hgt tx).getD i 0).val)

/-- The limb comparison is sound as an integer comparison, not only mod p. -/
theorem digLimbs_eq {Sig : Type} (hP : H.P = PZ) (Q : Params) (hgt : Int) (tx : Tx Sig)
    (i : Nat) (hi : i < 12) (hc : Specie.Machines.FieldCollision.Canon (dig Q hgt H tx ⟨i, hi⟩)) :
    (((digA Q hgt tx).getD i 0).val : Int) = dig Q hgt H tx ⟨i, hi⟩ := by
  rw [digA_holds hP Q hgt tx i hi]
  simpa only [ofWord, dif_pos hi] using Poseidon2.val_of_canon hc


/-- Every limb of a compression output is canonical. -/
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

/-- The mint commitment computed on arrays is `mintCommit`. -/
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

/-- The chain id computed on arrays is `chainIdFold`. -/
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

/-- For any transaction with an input, the harness limb equals `Protocol.dig`'s limb as integers. -/
theorem digLimbs_eq_dig (hP : H.P = PZ) (Q : Params) (hgt : Int) {Sig : Type} (tx : Tx Sig)
    (h : tx.inputs ≠ []) (i : Nat) (hi : i < 12) :
    (((digLimbs Q hgt tx).getD i 0 : Nat) : Int) = dig Q hgt H tx ⟨i, hi⟩ := by
  have hd : (digLimbs Q hgt tx).getD i 0 = ((digA Q hgt tx).getD i 0).val := by
    simp [digLimbs, List.getD, List.getElem?_map, List.getElem?_range, hi]
  rw [hd]
  exact digLimbs_eq hP Q hgt tx i hi (dig_canon hP Q hgt tx (signedWords_ne_nil Q H tx h) ⟨i, hi⟩)

end Specie.DigEval

open Specie.Protocol Specie.Poseidon2 Specie.Machines.LockAuth Specie.PermEval Specie.DigEval
namespace Specie.Probe1
def mkW (xs : List Int) : Word := w (fun k => xs.getD k 0)
def limbs (x : Word) : List Int := [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11]
def Qk : Params := {
  DOM_DIGEST := 1397773400, DOM_LAST_OUTPUT := 1279349588, DOM_BRIDGE_MINT := 1112362580, DOM_CHAIN_ID := 1128810820,
  netId := 1, forkSchedule := [(0, 0)], FLOOR := 21000, A_MAX := 4294967295, MAX_INPUTS := 32, MAX_OUTPUTS := 32, MAXCB := 2,
  CAPACITY := 1073741824, AGG_LAG := 0, MAX_RELEASE_AMOUNT := 1000000000, REGISTRATION_FEE := 210000,
  DOM_REGISTRY := 0, DOM_NULLIFIER := 0, DOM_BRIDGE_ROOT := 0, DOM_BRIDGE_SALT := 0,
  F_FEE := 0, MAX_BLOCK_LOAD := 0, MAX_PAYLOAD := 0,
  FORMAT_VERSION := 1, ACCEPTED_RULES := [1], MAX_TARGET_NBITS := 0, FUTURE_BOUND := 0 }
def Hk : Prim := {
  P := PZM, txMessage := fun x => x,
  emission := fun _ => 0, realizedFee := fun _ _ => 0, secFee := fun _ _ => 0,
  vsize := fun _ _ _ => 0, baseFeeNext := fun _ _ _ => 0,
  blockLoad := fun _ _ _ _ _ _ => 0, blockCapacityLoad := fun _ _ _ _ _ _ _ => 0,
  asertNbits := fun _ _ _ => 0,
  treeRoot := fun _ => mkW [], coinbaseSalt := fun _ _ => mkW [], releaseSalt := fun _ => mkW [],
  payloadRoot := fun _ => mkW [], payloadLen := fun _ => 0, payloadBytes := fun _ => 0 }
def tx : Tx Unit := {
  kind := Kind.spend,
  feeMax := 100,
  expiry := 1000000,
  inputs := [
    { coin := { amount := 30000, owner := (mkW [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]), salt := (mkW [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45]) }, slot := 0, sig := () }
  ],
  outputs := [
    { coin := { amount := 29999, owner := (mkW [51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62]), salt := (mkW [68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79]) }, slot := 0 }
  ] }

def main : IO Unit := do
  let out ← IO.getStdout
  let t0 ← IO.monoMsNow
  IO.println "start"
  out.flush
  let got := digLimbs Qk 0 tx
  let t1 ← IO.monoMsNow
  IO.println s!"digA        +{t1 - t0}ms"
  IO.println s!"got  {got}"
  IO.println s!"want {[114316517, 954757344, 1599990661, 619241647, 729907195, 619394561, 1846566704, 1410736053, 626198680, 1307262175, 286365180, 47339071]}"
  IO.println (if got == [114316517, 954757344, 1599990661, 619241647, 729907195, 619394561, 1846566704, 1410736053, 626198680, 1307262175, 286365180, 47339071] then "ok    MATCH" else "FAIL  MISMATCH")
  out.flush

end Specie.Probe1

def main : IO Unit := Specie.Probe1.main

