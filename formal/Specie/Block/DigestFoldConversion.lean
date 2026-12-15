import Specie.Gen.AirColumns
import Specie.Block.FoldPairTwo
import Specie.Machines.LiftCore
import Specie.Machines.FieldCollision
import Specie.Machines.DigestLink
import Specie.Machines.LockSequence
import Mathlib.Tactic

/-!
Converts a digest-fold collision into compression collisions, for the transaction digest link.

A digest-fold collision compares a wire transaction's (seed, signed words) against a trace
window's (seed, words): the pairs differ yet folding each through the compression function gives
the same digest. Two seeds are involved, so the single-seed fold lemmas do not apply; the two-seed
primitive in `FoldPairTwo` is used instead, whose cross-seed cases cover lists of unequal length.
The trace side is canonical from canonical cells alone. On the wire side, commitments and the change
word are compression outputs; the version tail is covered by earlier range obligations. The seed
packs counts, fee and expiry into 16-bit limbs, so it needs `SeedRanges`: `hi16` is only canonical
when the u64 wire fields are bounded (production rejects larger values at decode time).
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.DigestFoldConversion

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.FieldCollision Specie.Protocol

variable {t : Trace} {H : Prim} {Sig : Type}


theorem segWords_canon (C : Specie.Machines.LiftCore.CanonCells t) (h j0 : Nat) :
    ∀ n, ∀ wd ∈ V1.segWords t h j0 n, ∀ i, Canon (wd i) := by
  intro n
  induction n with
  | zero => intro wd hw; simp [V1.segWords] at hw
  | succ n ih =>
    intro wd hw
    simp only [V1.segWords, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | hw
    · exact ih wd hw
    · subst hw; intro i; exact C.main _ _

/-- The three trace seeds are canonical: a literal, a small version tag and trace cells. -/
theorem seedV1_canon (C : Specie.Machines.LiftCore.CanonCells t) (h j0 : Nat) :
    ∀ i, Canon (V1.seedV1 (Specie.Machines.DigestLink.w0f t h j0) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i)) i) := by
  intro i
  simp only [V1.seedV1, Specie.Machines.DigestLink.w0f]
  split
  · exact ⟨by norm_num, by norm_num⟩
  · split
    · exact ⟨by norm_num, by norm_num⟩
    · split
      · exact C.main _ _
      · split
        · exact C.pub _
        · exact C.main _ _

theorem seedV2_canon (C : Specie.Machines.LiftCore.CanonCells t) (h j0 : Nat) :
    ∀ i, Canon (LockSeq.seedV2 (Specie.Machines.DigestLink.w0f t h j0) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i)) i) := by
  intro i
  simp only [LockSeq.seedV2, Specie.Machines.DigestLink.w0f]
  split
  · exact ⟨by norm_num, by norm_num⟩
  · split
    · exact ⟨by norm_num, by norm_num⟩
    · split
      · exact C.main _ _
      · split
        · exact C.pub _
        · exact C.main _ _

theorem seedV3_canon (C : Specie.Machines.LiftCore.CanonCells t) (h j0 : Nat) :
    ∀ i, Canon (LockSeq.seedV3 (Specie.Machines.DigestLink.w0f t h j0) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i)) i) := by
  intro i
  simp only [LockSeq.seedV3, Specie.Machines.DigestLink.w0f]
  split
  · exact ⟨by norm_num, by norm_num⟩
  · split
    · exact ⟨by norm_num, by norm_num⟩
    · split
      · exact C.main _ _
      · split
        · exact C.pub _
        · exact C.main _ _

/-- Both the seed and every word of a digest fold on the trace side are canonical. -/
theorem traceDig_canon (C : Specie.Machines.LiftCore.CanonCells t) {h segs : Nat} {sd : Word} {L : List Word}
    (hd : Specie.Machines.DigestLink.IsTraceDig t h segs sd L) :
    (∀ i, Canon (sd i)) ∧ (∀ wd ∈ L, ∀ i, Canon (wd i)) := by
  rcases hd with ⟨j0, jd, je, _, _, hsd, hL⟩ | ⟨j0, jd, js, _, _, hsd, hL⟩
    | ⟨j0, jd, js, _, _, hsd, hL⟩
  · subst hsd; subst hL
    exact ⟨seedV1_canon C h j0, segWords_canon C h j0 _⟩
  · subst hsd; subst hL
    refine ⟨seedV2_canon C h j0, ?_⟩
    intro wd hw
    simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw | hw | hw
    · exact segWords_canon C h j0 _ wd hw
    · subst hw; intro i; exact C.main _ _
    · subst hw; intro i; exact C.main _ _
    · subst hw; intro i; exact C.main _ _
  · subst hsd; subst hL
    refine ⟨seedV3_canon C h j0, ?_⟩
    intro wd hw
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | hw
    · exact segWords_canon C h j0 _ wd hw
    · subst hw; intro i; exact C.main _ _


/-- Range bounds on the signing domain, fee, expiry and counts that make the seed canonical. -/
structure SeedRanges (Q : Params) (b : Body Sig) : Prop where
  netId : 0 ≤ Q.netId ∧ Q.netId ≤ 4294967295
  forkId : ∀ h, 0 ≤ Q.forkIdAt h ∧ Q.forkIdAt h ≤ 4294967295
  fee : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → 0 ≤ tx.feeMax ∧ tx.feeMax ≤ 4294967295
  expiry : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → 0 ≤ tx.expiry ∧ tx.expiry ≤ 4294967295
  n_in : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → tx.inputs.length ≤ 32
  n_out : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → tx.outputs.length ≤ 32

theorem lo16_canon (x : Int) : Canon (lo16 x) := by
  simp only [lo16, Canon]
  exact ⟨Int.emod_nonneg x (by norm_num), by
    have := Int.emod_lt_of_pos x (show (0:Int) < 65536 by norm_num); omega⟩

theorem hi16_canon {x : Int} (h0 : 0 ≤ x) (h1 : x ≤ 4294967295) : Canon (hi16 x) := by
  simp only [hi16, Canon]
  refine ⟨Int.ediv_nonneg h0 (by norm_num), ?_⟩
  have : x / 65536 ≤ 4294967295 / 65536 := Int.ediv_le_ediv (by norm_num) h1
  norm_num at this; omega

/-- The transaction seed word is canonical given the domain pin and the wire range bounds. -/
theorem seed_canon {Q : Params} (hgt : Int) (hdom : Q.DOM_DIGEST = 1397773400) {tx : Tx Sig}
    (hfee : 0 ≤ tx.feeMax ∧ tx.feeMax ≤ 4294967295)
    (hexp : 0 ≤ tx.expiry ∧ tx.expiry ≤ 4294967295)
    (hnet : 0 ≤ Q.netId ∧ Q.netId ≤ 4294967295)
    (hfork : ∀ h, 0 ≤ Q.forkIdAt h ∧ Q.forkIdAt h ≤ 4294967295)
    (hin : tx.inputs.length ≤ 32) (hout : tx.outputs.length ≤ 32) :
    ∀ i, Canon (seed Q hgt tx i) := by
  intro i
  obtain ⟨hn0, hn1⟩ := hnet
  obtain ⟨hd0, hd1⟩ := hfork hgt
  obtain ⟨hf0, hf1⟩ := hfee
  obtain ⟨he0, he1⟩ := hexp
  simp only [seed, w, hdom]
  rcases hk : tx.kind with _ | ⟨a, o, mc⟩ | ⟨cid, pp⟩ <;>
    simp only [hk, Kind.version] <;> split_ifs <;>
      simp only [Canon, lo16, hi16] <;> omega

/-- Canonicality of the version-tail words, the only signed words not compression outputs. -/
def TailCanon (Q : Params) (H : Prim) (tx : Tx Sig) : Prop :=
  ∀ wd ∈ (match tx.kind with
      | .spend => ([] : List Word)
      | .lock a cid mc => [mc, cid.chainId, amountWord a]
      | .register cid _ => [cid]), ∀ i, Canon (wd i)

/-- Every signed word of a transaction is canonical, given canonical tail words. -/
theorem signedWords_canon {Q : Params} (hP : H.P = PZ) {tx : Tx Sig} (T : TailCanon Q H tx) :
    ∀ wd ∈ signedWords Q H tx, ∀ i, Canon (wd i) := by
  have hout : ∀ x y : Word, ∀ i, Canon (H.P x y i) := by
    intro x y i; rw [hP]; exact pz_canon _ _ i
  intro wd hw
  simp only [signedWords, List.mem_append] at hw
  rcases hw with ((hw | hw) | hw) | hw
  · obtain ⟨inp, -, rfl⟩ := List.mem_map.mp hw
    intro i; simp only [commit]; exact hout _ _ i
  · obtain ⟨o, -, rfl⟩ := List.mem_map.mp hw
    intro i; simp only [commit]; exact hout _ _ i
  · revert hw
    cases h : tx.outputs.getLast? with
    | none => intro hw; simp at hw
    | some o =>
      intro hw
      simp only [List.mem_singleton] at hw
      subst hw; intro i; simp only [changeWord]; exact hout _ _ i
  · exact T wd hw


/-- A digest-fold collision yields a two-list compression collision or a prefix reaching the other seed. -/
theorem digestFoldCollision_field_events {Q : Params} {b : Body Sig} {h segs : Nat}
    (C : Specie.Machines.LiftCore.CanonCells t) (hP : H.P = PZ) (hdom : Q.DOM_DIGEST = 1397773400)
    (R : SeedRanges Q b) (T : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → TailCanon Q H tx)
    (hgt : Int) (hc : Specie.Machines.DigestLink.DigestFoldCollision PZ Q hgt H b t h segs) :
    ∃ (k : Nat) (tx : Tx Sig) (sd : Word) (L : List Word), b.txs[k]? = some tx
      ∧ Specie.Machines.DigestLink.IsTraceDig t h segs sd L
      ∧ (Specie.Block.FoldPairTwo.CollidesAt2 PZ (seed Q hgt tx) sd (signedWords Q H tx) L
         ∨ Specie.Block.FoldPairTwo.ReachesSeed PZ (seed Q hgt tx) sd (signedWords Q H tx)
         ∨ Specie.Block.FoldPairTwo.ReachesSeed PZ sd (seed Q hgt tx) L) := by
  obtain ⟨k, tx, sd, L, htx, hdig, hne, heq⟩ := hc
  refine ⟨k, tx, sd, L, htx, hdig, ?_⟩
  rcases Specie.Block.FoldPairTwo.eq_or_collision_or_cross PZ (seed Q hgt tx) sd
      ((signedWords Q H tx).length + L.length) (signedWords Q H tx) L le_rfl heq with
    ⟨hs, hl⟩ | hcol | hr | hr
  · exact absurd (by rw [hs, hl]; exact ⟨rfl, rfl⟩ : seed Q hgt tx = sd ∧ signedWords Q H tx = L)
      (by rcases hne with h | h
          · exact fun hx => h hx.1
          · exact fun hx => h hx.2)
  · exact Or.inl hcol
  · exact Or.inr (Or.inl hr)
  · exact Or.inr (Or.inr hr)

/-- With canonical inputs, the collision case becomes a compression collision at named positions. -/
theorem digestFold_compression {Q : Params} {b : Body Sig} {h segs : Nat} {k : Nat} {tx : Tx Sig}
    {sd : Word} {L : List Word}
    (C : Specie.Machines.LiftCore.CanonCells t) (hP : H.P = PZ) (hdom : Q.DOM_DIGEST = 1397773400)
    (R : SeedRanges Q b) (htx : b.txs[k]? = some tx) (T : TailCanon Q H tx)
    (hdig : Specie.Machines.DigestLink.IsTraceDig t h segs sd L)
    (hgt : Int) (hcol : Specie.Block.FoldPairTwo.CollidesAt2 PZ (seed Q hgt tx) sd (signedWords Q H tx) L) :
    ∃ kx ky x y, kx < (signedWords Q H tx).length ∧ ky < L.length
      ∧ (signedWords Q H tx)[kx]? = some x ∧ L[ky]? = some y
      ∧ CompressionCollisionAt (((signedWords Q H tx).take kx).foldl PZ (seed Q hgt tx)) x
          ((L.take ky).foldl PZ sd) y := by
  obtain ⟨kx, ky, x, y, hk1, hk2, hx, hy, hne, heq⟩ := hcol
  obtain ⟨hsd, hLc⟩ := traceDig_canon C hdig
  have hseed := seed_canon (Q := Q) hgt hdom (R.fee k tx htx) (R.expiry k tx htx) R.netId R.forkId
    (R.n_in k tx htx) (R.n_out k tx htx)
  have hsw := signedWords_canon (Q := Q) hP T
  refine ⟨kx, ky, x, y, hk1, hk2, hx, hy, ?_⟩
  have hdiff : ((signedWords Q H tx).take kx).foldl PZ (seed Q hgt tx) ≠ (L.take ky).foldl PZ sd ∨ x ≠ y := by
    by_contra hcon
    push_neg at hcon
    exact hne (by rw [hcon.1, hcon.2])
  exact pair_collision (foldl_canon _ _ hseed) (hsw x (List.mem_of_getElem? hx))
    (foldl_canon _ _ hsd) (hLc y (List.mem_of_getElem? hy)) hdiff heq


/-- Full conversion: field-level compression collision or one of the two reach-the-seed cases. -/
theorem digestFoldCollision_field_events_full {Q : Params} {b : Body Sig} {h segs : Nat}
    (C : Specie.Machines.LiftCore.CanonCells t) (hP : H.P = PZ) (hdom : Q.DOM_DIGEST = 1397773400)
    (R : SeedRanges Q b) (T : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → TailCanon Q H tx)
    (hgt : Int) (hc : Specie.Machines.DigestLink.DigestFoldCollision PZ Q hgt H b t h segs) :
    ∃ (k : Nat) (tx : Tx Sig) (sd : Word) (L : List Word), b.txs[k]? = some tx
      ∧ Specie.Machines.DigestLink.IsTraceDig t h segs sd L
      ∧ ((∃ kx ky x y, kx < (signedWords Q H tx).length ∧ ky < L.length
            ∧ (signedWords Q H tx)[kx]? = some x ∧ L[ky]? = some y
            ∧ CompressionCollisionAt (((signedWords Q H tx).take kx).foldl PZ (seed Q hgt tx)) x
                ((L.take ky).foldl PZ sd) y)
         ∨ Specie.Block.FoldPairTwo.ReachesSeed PZ (seed Q hgt tx) sd (signedWords Q H tx)
         ∨ Specie.Block.FoldPairTwo.ReachesSeed PZ sd (seed Q hgt tx) L) := by
  obtain ⟨k, tx, sd, L, htx, hdig, hbr⟩ := digestFoldCollision_field_events (hgt := hgt) C hP hdom R T hc
  refine ⟨k, tx, sd, L, htx, hdig, ?_⟩
  rcases hbr with hcol | hr | hr
  · exact Or.inl (digestFold_compression (hgt := hgt) C hP hdom R htx (T k tx htx) hdig hcol)
  · exact Or.inr (Or.inl hr)
  · exact Or.inr (Or.inr hr)

end Specie.Block.DigestFoldConversion
