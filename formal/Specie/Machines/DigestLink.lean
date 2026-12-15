import Specie.Gen.AirColumns
import Specie.Protocol.ValidBlock
import Specie.Machines.V1Authorization
import Specie.Machines.LockSequence
import Specie.Machines.RegisterAuthorization
import Mathlib.Tactic

/-!
Links the wire transaction to the trace: its digest seed and signed words are the trace's own.
From the message identity of the composition's input map, either the wire seed and signed words
equal the trace's, or the trace exhibits one of two concrete collisions: `TxMessageCollision`
(different digests expanding to the same tx message) or `DigestFoldCollision` (different
(seed, word list) pairs folding to the same digest). Both are local to this block and trace; no
global hash property is assumed. For a v1 tx, `v1_seed_fields` shows the wire input and output
counts, fee ceiling and expiry are the trace's W0F limbs, and `DOM_DIGEST` is the trace constant.
-/

set_option linter.unusedVariables false

namespace Specie.Machines.DigestLink
open Specie.Trace Specie.Machines.LockAuth Specie.Protocol

variable {Sig : Type} {t : Trace} {P : Word → Word → Word} {E : Word → Specie.Machines.MsgLane.Lanes}

/-- The W0F limbs of the transaction whose first segment starts at segment `j0`. -/
def w0f (t : Trace) (h j0 : Nat) : Nat → Int := fun i => t.main (j0 * h + 1) (2971 + i)

/-- The (seed, word list) pairs a trace window folds, for v1, v2 (lock) and v3 (register) txs. -/
def IsTraceDig (t : Trace) (h segs : Nat) (sd : Word) (L : List Word) : Prop :=
  (∃ j0 jd je : Nat, V1.ShapeV1 t h j0 jd je ∧ (je + 1) * h ≤ segs * h
      ∧ sd = V1.seedV1 (w0f t h j0) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i)) ∧ L = V1.segWords t h j0 (je - j0 + 1))
  ∨ (∃ j0 jd js : Nat, Specie.Machines.TxParse.Shape t h j0 jd js ∧ (js + 1) * h ≤ segs * h ∧ sd = LockSeq.seedV2 (w0f t h j0) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))
      ∧ L = V1.segWords t h j0 (js - j0) ++ [word t (js * h) 12, word t (js * h + 1) 12, word t (js * h) 0])
  ∨ (∃ j0 jd js : Nat, V3.ShapeV3 t h j0 jd js ∧ (js + 1) * h ≤ segs * h ∧ sd = LockSeq.seedV3 (w0f t h j0) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))
      ∧ L = V1.segWords t h j0 (js - j0) ++ [word t (js * h) 12])

/-- Some tx's wire digest differs from a trace fold yet both expand to the same message. -/
def TxMessageCollision (E : Word → Specie.Machines.MsgLane.Lanes) (P : Word → Word → Word) (Q : Params) (hgt : Int) (H : Prim) (b : Body Sig) (t : Trace) (h segs : Nat) : Prop :=
  ∃ k : Nat, ∃ tx : Tx Sig, ∃ sd : Word, ∃ L : List Word, b.txs[k]? = some tx ∧ IsTraceDig t h segs sd L
    ∧ dig Q hgt H tx ≠ L.foldl P sd
    ∧ Specie.Machines.MsgLane.txMessage E P (dig Q hgt H tx) = Specie.Machines.MsgLane.txMessage E P (L.foldl P sd)

/-- Some tx's wire (seed, signed words) differs from a trace pair yet both fold equal. -/
def DigestFoldCollision (P : Word → Word → Word) (Q : Params) (hgt : Int) (H : Prim) (b : Body Sig) (t : Trace) (h segs : Nat) : Prop :=
  ∃ k : Nat, ∃ tx : Tx Sig, ∃ sd : Word, ∃ L : List Word, b.txs[k]? = some tx ∧ IsTraceDig t h segs sd L
    ∧ (seed Q hgt tx ≠ sd ∨ signedWords Q H tx ≠ L)
    ∧ (signedWords Q H tx).foldl P (seed Q hgt tx) = L.foldl P sd

/-- Equal messages give equal seed and signed words, absent the two collisions. -/
theorem seed_and_words_of_message (Q : Params) (hgt : Int) (H : Prim) (hP : H.P = P) (hM : H.txMessage = Specie.Machines.MsgLane.txMessage E P)
    (b : Body Sig) (h segs : Nat) (hnc1 : ¬ TxMessageCollision E P Q hgt H b t h segs) (hnc2 : ¬ DigestFoldCollision P Q hgt H b t h segs)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) (sd : Word) (L : List Word) (hL : IsTraceDig t h segs sd L)
    (hmsg : message Q hgt H tx = Specie.Machines.MsgLane.txMessage E P (L.foldl P sd)) 
    :
    seed Q hgt tx = sd ∧ signedWords Q H tx = L := by
  have hmsg' : Specie.Machines.MsgLane.txMessage E P (dig Q hgt H tx) = Specie.Machines.MsgLane.txMessage E P (L.foldl P sd) := by
    simp only [message] at hmsg; rw [hM] at hmsg; exact hmsg
  have hdig : dig Q hgt H tx = L.foldl P sd := by
    by_contra hne
    exact hnc1 ⟨k, tx, sd, L, htx, hL, hne, hmsg'⟩
  have hfold : (signedWords Q H tx).foldl P (seed Q hgt tx) = L.foldl P sd := by
    simp only [dig, hP] at hdig; exact hdig
  by_contra hne
  apply hnc2 ⟨k, tx, sd, L, htx, hL, ?_, hfold⟩
  by_contra h2; push_neg at h2; exact hne ⟨h2.1, h2.2⟩

/-- The seed-and-words link for a v1 transaction. -/
theorem v1_seed_and_words (Q : Params) (hgt : Int) (H : Prim) (hP : H.P = P) (hM : H.txMessage = Specie.Machines.MsgLane.txMessage E P)
    (b : Body Sig) (h segs : Nat) (hnc1 : ¬ TxMessageCollision E P Q hgt H b t h segs) (hnc2 : ¬ DigestFoldCollision P Q hgt H b t h segs)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    (hmsg : message Q hgt H tx = Specie.Machines.MsgLane.txMessage E P ((V1.segWords t h j0 (je - j0 + 1)).foldl P (V1.seedV1 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))))) 
    :
    seed Q hgt tx = V1.seedV1 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i)) ∧ signedWords Q H tx = V1.segWords t h j0 (je - j0 + 1) :=
  seed_and_words_of_message Q hgt H hP hM b h segs hnc1 hnc2 k tx htx _ _ (Or.inl ⟨j0, jd, je, Sh, hje, rfl, rfl⟩) hmsg

/-- The seed-and-words link for a v2 (lock) transaction. -/
theorem v2_seed_and_words (Q : Params) (hgt : Int) (H : Prim) (hP : H.P = P) (hM : H.txMessage = Specie.Machines.MsgLane.txMessage E P)
    (b : Body Sig) (h segs : Nat) (hnc1 : ¬ TxMessageCollision E P Q hgt H b t h segs) (hnc2 : ¬ DigestFoldCollision P Q hgt H b t h segs)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) {j0 jd js : Nat} (Sh : Specie.Machines.TxParse.Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h)
    (hmsg : message Q hgt H tx = Specie.Machines.MsgLane.txMessage E P
      ((V1.segWords t h j0 (js - j0) ++ [word t (js * h) 12, word t (js * h + 1) 12, word t (js * h) 0]).foldl P
        (LockSeq.seedV2 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))))) 
    :
    seed Q hgt tx = LockSeq.seedV2 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))
    ∧ signedWords Q H tx = V1.segWords t h j0 (js - j0) ++ [word t (js * h) 12, word t (js * h + 1) 12, word t (js * h) 0] :=
  seed_and_words_of_message Q hgt H hP hM b h segs hnc1 hnc2 k tx htx _ _ (Or.inr (Or.inl ⟨j0, jd, js, Sh, hjs, rfl, rfl⟩)) hmsg

/-- The seed-and-words link for a v3 (register) transaction. -/
theorem v3_seed_and_words (Q : Params) (hgt : Int) (H : Prim) (hP : H.P = P) (hM : H.txMessage = Specie.Machines.MsgLane.txMessage E P)
    (b : Body Sig) (h segs : Nat) (hnc1 : ¬ TxMessageCollision E P Q hgt H b t h segs) (hnc2 : ¬ DigestFoldCollision P Q hgt H b t h segs)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) {j0 jd js : Nat} (Sh : V3.ShapeV3 t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h)
    (hmsg : message Q hgt H tx = Specie.Machines.MsgLane.txMessage E P
      ((V1.segWords t h j0 (js - j0) ++ [word t (js * h) 12]).foldl P (LockSeq.seedV3 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))))) 
    :
    seed Q hgt tx = LockSeq.seedV3 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))
    ∧ signedWords Q H tx = V1.segWords t h j0 (js - j0) ++ [word t (js * h) 12] :=
  seed_and_words_of_message Q hgt H hP hM b h segs hnc1 hnc2 k tx htx _ _ (Or.inr (Or.inr ⟨j0, jd, js, Sh, hjs, rfl, rfl⟩)) hmsg

/-- A v1 seed identity gives the counts, fee ceiling, expiry, network and fork limbs. -/
theorem v1_seed_fields (Q : Params) (hgt : Int) (tx : Tx Sig) (hk : tx.kind = .spend)
    (w0f netLimb forkLimb : Nat → Int)
    (hs : seed Q hgt tx = V1.seedV1 w0f netLimb forkLimb) 
    :
    Q.DOM_DIGEST = 1397773400
    ∧ (tx.inputs.length : Int) = w0f 0 ∧ (tx.outputs.length : Int) = w0f 1
    ∧ lo16 tx.feeMax = w0f 2 ∧ hi16 tx.feeMax = w0f 3 ∧ lo16 tx.expiry = w0f 4 ∧ hi16 tx.expiry = w0f 5
    ∧ lo16 Q.netId = netLimb 0 ∧ hi16 Q.netId = netLimb 1
    ∧ lo16 (Q.forkIdAt hgt) = forkLimb 0 ∧ hi16 (Q.forkIdAt hgt) = forkLimb 1 := by
  have f := fun (i : Fin 12) => congrFun hs i
  have f0 := f ⟨0, by omega⟩; have f2 := f ⟨2, by omega⟩; have f3 := f ⟨3, by omega⟩
  have f4 := f ⟨4, by omega⟩; have f5 := f ⟨5, by omega⟩; have f6 := f ⟨6, by omega⟩
  have f7 := f ⟨7, by omega⟩
  have f8 := f ⟨8, by omega⟩; have f9 := f ⟨9, by omega⟩
  have f10 := f ⟨10, by omega⟩; have f11 := f ⟨11, by omega⟩
  simp [seed, V1.seedV1, w, hk] at f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  exact ⟨f0, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩

/-- A v2 seed identity gives the counts, fee ceiling, expiry, network and fork limbs. -/
theorem v2_seed_fields (Q : Params) (hgt : Int) (tx : Tx Sig) (a : Int) (cid : MintOpening) (mc : Word) (hk : tx.kind = .lock a cid mc) (w0f : Nat → Int)
    (netLimb forkLimb : Nat → Int)
    (hs : seed Q hgt tx = LockSeq.seedV2 w0f netLimb forkLimb) 
    :
    Q.DOM_DIGEST = 1397773400
    ∧ (tx.inputs.length : Int) = w0f 0 ∧ (tx.outputs.length : Int) = w0f 1
    ∧ lo16 tx.feeMax = w0f 2 ∧ hi16 tx.feeMax = w0f 3 ∧ lo16 tx.expiry = w0f 4 ∧ hi16 tx.expiry = w0f 5
    ∧ lo16 Q.netId = netLimb 0 ∧ hi16 Q.netId = netLimb 1
    ∧ lo16 (Q.forkIdAt hgt) = forkLimb 0 ∧ hi16 (Q.forkIdAt hgt) = forkLimb 1 := by
  have f := fun (i : Fin 12) => congrFun hs i
  have f0 := f ⟨0, by omega⟩; have f2 := f ⟨2, by omega⟩; have f3 := f ⟨3, by omega⟩; have f4 := f ⟨4, by omega⟩
  have f5 := f ⟨5, by omega⟩; have f6 := f ⟨6, by omega⟩; have f7 := f ⟨7, by omega⟩
  have f8 := f ⟨8, by omega⟩; have f9 := f ⟨9, by omega⟩
  have f10 := f ⟨10, by omega⟩; have f11 := f ⟨11, by omega⟩
  simp [seed, LockSeq.seedV2, w, hk] at f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  exact ⟨f0, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩

/-- A v3 seed identity gives the counts, fee ceiling, expiry, network and fork limbs. -/
theorem v3_seed_fields (Q : Params) (hgt : Int) (tx : Tx Sig) (cid : Word) (p : RegParams) (hk : tx.kind = .register cid p) (w0f : Nat → Int)
    (netLimb forkLimb : Nat → Int)
    (hs : seed Q hgt tx = LockSeq.seedV3 w0f netLimb forkLimb) 
    :
    Q.DOM_DIGEST = 1397773400
    ∧ (tx.inputs.length : Int) = w0f 0 ∧ (tx.outputs.length : Int) = w0f 1
    ∧ lo16 tx.feeMax = w0f 2 ∧ hi16 tx.feeMax = w0f 3 ∧ lo16 tx.expiry = w0f 4 ∧ hi16 tx.expiry = w0f 5
    ∧ lo16 Q.netId = netLimb 0 ∧ hi16 Q.netId = netLimb 1
    ∧ lo16 (Q.forkIdAt hgt) = forkLimb 0 ∧ hi16 (Q.forkIdAt hgt) = forkLimb 1 := by
  have f := fun (i : Fin 12) => congrFun hs i
  have f0 := f ⟨0, by omega⟩; have f2 := f ⟨2, by omega⟩; have f3 := f ⟨3, by omega⟩; have f4 := f ⟨4, by omega⟩
  have f5 := f ⟨5, by omega⟩; have f6 := f ⟨6, by omega⟩; have f7 := f ⟨7, by omega⟩
  have f8 := f ⟨8, by omega⟩; have f9 := f ⟨9, by omega⟩
  have f10 := f ⟨10, by omega⟩; have f11 := f ⟨11, by omega⟩
  simp [seed, LockSeq.seedV3, w, hk] at f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  exact ⟨f0, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩

/-- The v2 signed words split at the tail into mint, chain and amount words plus the leaf words. -/
theorem v2_words_split (H : Prim) (tx : Tx Sig) (a : Int) (cid : MintOpening) (mc : Word) (hk : tx.kind = .lock a cid mc)
    (L : List Word) (m1 m2 m3 : Word) (hw : signedWords Q H tx = L ++ [m1, m2, m3]) :
    mc = m1 ∧ cid.chainId = m2 ∧ amountWord a = m3
    ∧ tx.inputs.map (fun i => commit H i.coin) ++ tx.outputs.dropLast.map (fun o => commit H o.coin)
        ++ (match tx.outputs.getLast? with | some o => [changeWord Q H o.coin] | none => []) = L := by
  simp only [signedWords, hk] at hw
  have ht := List.append_inj_right' hw (by simp)
  have hl := List.append_inj_left' hw (by simp)
  simp only [List.cons.injEq, and_true] at ht
  exact ⟨ht.1, ht.2.1, ht.2.2, hl⟩

/-- The v3 signed words split at the tail into the chain word plus the leaf words. -/
theorem v3_words_split (H : Prim) (tx : Tx Sig) (cid : Word) (p : RegParams) (hk : tx.kind = .register cid p)
    (L : List Word) (m1 : Word) (hw : signedWords Q H tx = L ++ [m1]) :
    cid = m1
    ∧ tx.inputs.map (fun i => commit H i.coin) ++ tx.outputs.dropLast.map (fun o => commit H o.coin)
        ++ (match tx.outputs.getLast? with | some o => [changeWord Q H o.coin] | none => []) = L := by
  simp only [signedWords, hk] at hw
  have ht := List.append_inj_right' hw (by simp)
  have hl := List.append_inj_left' hw (by simp)
  simp only [List.cons.injEq, and_true] at ht
  exact ⟨ht, hl⟩

/-- The low and high 16-bit limbs reassemble any integer. -/
theorem lo16_hi16 (x : Int) : lo16 x + 65536 * hi16 x = x := by
  simp only [lo16, hi16]; exact Int.emod_add_mul_ediv x 65536

end Specie.Machines.DigestLink
