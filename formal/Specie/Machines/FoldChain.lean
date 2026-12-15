import Specie.Machines.RailRow1
import Specie.Machines.CbWeld

/-!
Old-path and new-path fold chains on a fold-row run of the block AIR trace.
Given the siblings, the path bits and the free INO lanes, the commitment perm (base 72) folds
the old path: each fold row's output is the next node. The new path is folded the same way by
the second commitment perm (287).
On a fold row (`pp2 = 1`, `pp0 = pp1 = 0`) the builder feeds the perm `[left | right]` with
`left = (1-bit)*node + bit*sib` and `right = (1-bit)*sib + bit*node`, where `node` is the latch
`c48..c59` (the previous row's output) and `sib = c502..c513`. Only limbs 0, 1 of `left` are
witness cells (INO). If they are the limbs of `left`, the output is `PZ left right`
(`Specie.Machines.StateRail.orderL` / `orderR`) and the latch carries it forward, so the chain
is an induction on the depth.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.FoldChain

open Specie.Poseidon2 Specie.Machines.PermWired Specie.Machines.PermWiring Specie.Machines.CommitChain Specie.Machines.LockAuth Specie.Machines.StateRail
open Specie.Machines.ColBuilder (col)
open Specie.Gen.PubOfBlock (lb)

/-- Low lanes c2..c11 of a fold row select between the latch and the sibling by the path bit. -/
theorem col_lo_fold (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : 2 ≤ i ∧ i < 12)
    (p0 : pp r 0 = 0) (p1 : pp r 1 = 0) (p2 : pp r 2 = 1) :
    col i fr pp pub r = (1 - fr r 514) * col (48 + i) fr pp pub r + fr r 514 * fr r (502 + i) := by
  obtain ⟨h1, h2⟩ := hi
  interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c2, Specie.Machines.ColBuilder.c3, Specie.Machines.ColBuilder.c4, Specie.Machines.ColBuilder.c5, Specie.Machines.ColBuilder.c6, Specie.Machines.ColBuilder.c7, Specie.Machines.ColBuilder.c8, Specie.Machines.ColBuilder.c9, Specie.Machines.ColBuilder.c10, Specie.Machines.ColBuilder.c11, p0, p1, p2]

/-- High lanes c12..c23 of a fold row are the swapped selection: sibling versus latch. -/
theorem col_hi_fold (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12)
    (p0 : pp r 0 = 0) (p1 : pp r 1 = 0) (p2 : pp r 2 = 1) :
    col (12 + i) fr pp pub r = (1 - fr r 514) * fr r (502 + i) + fr r 514 * col (48 + i) fr pp pub r := by
  interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c12, Specie.Machines.ColBuilder.c13, Specie.Machines.ColBuilder.c14, Specie.Machines.ColBuilder.c15, Specie.Machines.ColBuilder.c16, Specie.Machines.ColBuilder.c17, Specie.Machines.ColBuilder.c18, Specie.Machines.ColBuilder.c19, Specie.Machines.ColBuilder.c20, Specie.Machines.ColBuilder.c21, Specie.Machines.ColBuilder.c22, Specie.Machines.ColBuilder.c23, Specie.Machines.ColBuilder.c48, Specie.Machines.ColBuilder.c49, Specie.Machines.ColBuilder.c50, Specie.Machines.ColBuilder.c51, Specie.Machines.ColBuilder.c52, Specie.Machines.ColBuilder.c53, Specie.Machines.ColBuilder.c54, Specie.Machines.ColBuilder.c55, Specie.Machines.ColBuilder.c56, Specie.Machines.ColBuilder.c57, Specie.Machines.ColBuilder.c58, Specie.Machines.ColBuilder.c59, Specie.Machines.ColBuilder.c4824, p0, p1, p2]

/-- On a non-final fold row the latch takes the commitment perm output. -/
theorem latch_fold (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12)
    (p0 : pp r 0 = 0) (p1 : pp r 1 = 0) (p2 : pp r 2 = 1) (p3 : pp r 3 = 0) :
    col (48 + i) fr pp pub (r + 1) = fr r (263 + i) := by
  interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c48, Specie.Machines.ColBuilder.c49, Specie.Machines.ColBuilder.c50, Specie.Machines.ColBuilder.c51, Specie.Machines.ColBuilder.c52, Specie.Machines.ColBuilder.c53, Specie.Machines.ColBuilder.c54, Specie.Machines.ColBuilder.c55, Specie.Machines.ColBuilder.c56, Specie.Machines.ColBuilder.c57, Specie.Machines.ColBuilder.c58, Specie.Machines.ColBuilder.c59, p0, p1, p2, p3]

theorem fold_pp (segs h n j d : Nat) (hh : 4 ≤ h) (hjs : j < segs) (hd : d < h - 2) :
    Specie.Machines.LayoutJoint.ppAll segs h n (j * h + 2 + d) 0 = 0 ∧ Specie.Machines.LayoutJoint.ppAll segs h n (j * h + 2 + d) 1 = 0
    ∧ Specie.Machines.LayoutJoint.ppAll segs h n (j * h + 2 + d) 2 = 1
    ∧ (d + 1 < h - 2 → Specie.Machines.LayoutJoint.ppAll segs h n (j * h + 2 + d) 3 = 0) := by
  have hm : (j * h + 2 + d) % h = 2 + d := by
    rw [show j * h + 2 + d = j * h + (2 + d) by omega, Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hlt : j * h + 2 + d < segs * h := by
    have : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hjs
    rw [Nat.add_mul] at this; omega
  refine ⟨?_, ?_, ?_, fun hd1 => ?_⟩
  · rw [Specie.Machines.EnvOf.pp_0]; simp [hm]
  · rw [Specie.Machines.EnvOf.pp_1]; simp [hm] <;> omega
  · rw [Specie.Machines.EnvOf.pp_2]; simp [hm, hlt]
  · rw [Specie.Machines.EnvOf.pp_3]; simp [hm]; omega

/-- One fold row: if the latch holds node d, the perm output is node d+1. -/
theorem fold_step (segs h n j : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (hh : 4 ≤ h) (hjs : j < segs)
    (W : Nat → St) (hP : PermCarried fr 72 W)
    (hW : ∀ r, W r = wired_72 (fun r' c => col c fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (node sib : Nat → Word) (bit : Nat → Int)
    (hnode : ∀ d, node (d + 1) = PZ (orderL (bit d) (node d) (sib d)) (orderR (bit d) (node d) (sib d)))
    (hsib : ∀ d, d < h - 2 → ∀ i, i < 12 → fr (j * h + 2 + d) (502 + i) = lb (sib d) i)
    (hbit : ∀ d, d < h - 2 → fr (j * h + 2 + d) 514 = bit d)
    (hino : ∀ d, d < h - 2 → ∀ l, l < 2 → fr (j * h + 2 + d) l = lb (orderL (bit d) (node d) (sib d)) l)
    (d : Nat) (hd : d < h - 2)
    (hlat : ∀ i, i < 12 → col (48 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + d) = lb (node d) i) :
    ∀ i, i < 12 → fr (j * h + 2 + d) (263 + i) = lb (node (d + 1)) i := by
  obtain ⟨p0, p1, p2, -⟩ := fold_pp segs h n j d hh hjs hd
  have hlo : ∀ i, i < 12 → col i fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + d) = lb (orderL (bit d) (node d) (sib d)) i := by
    intro i hi
    by_cases hi2 : i < 2
    · rw [Specie.Machines.CbWeld.col01 _ _ pub _ i hi2]; exact hino d hd i hi2
    · rw [col_lo_fold _ _ pub _ i ⟨by omega, hi⟩ p0 p1 p2, hbit d hd, hsib d hd i hi, hlat i hi]
      simp [orderL, lb, hi]
  have hhi : ∀ i, i < 12 → col (12 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + d) = lb (orderR (bit d) (node d) (sib d)) i := by
    intro i hi
    rw [col_hi_fold _ _ pub _ i hi p0 p1 p2, hbit d hd, hsib d hd i hi, hlat i hi]
    simp [orderR, lb, hi]
  intro i hi
  rw [commit_out fr _ pub W hP hW (j * h + 2 + d) _ _ hlo hhi i hi, hnode d]

/-- Old-path chain: with siblings, bits and free INO limbs, each fold row outputs the next node. -/
theorem fold_chain (segs h n j : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (hh : 4 ≤ h) (hjs : j < segs)
    (W : Nat → St) (hP : PermCarried fr 72 W)
    (hW : ∀ r, W r = wired_72 (fun r' c => col c fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (node sib : Nat → Word) (bit : Nat → Int)
    (hnode : ∀ d, node (d + 1) = PZ (orderL (bit d) (node d) (sib d)) (orderR (bit d) (node d) (sib d)))
    (hsib : ∀ d, d < h - 2 → ∀ i, i < 12 → fr (j * h + 2 + d) (502 + i) = lb (sib d) i)
    (hbit : ∀ d, d < h - 2 → fr (j * h + 2 + d) 514 = bit d)
    (hino : ∀ d, d < h - 2 → ∀ l, l < 2 → fr (j * h + 2 + d) l = lb (orderL (bit d) (node d) (sib d)) l)
    (hbase : ∀ i, i < 12 → col (48 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2) = lb (node 0) i) :
    ∀ d, d < h - 2 → (∀ i, i < 12 → col (48 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + d) = lb (node d) i)
      ∧ (∀ i, i < 12 → fr (j * h + 2 + d) (263 + i) = lb (node (d + 1)) i) := by
  intro d
  induction d with
  | zero =>
    intro hd
    refine ⟨fun i hi => by simpa using hbase i hi, ?_⟩
    exact fold_step segs h n j fr pub hh hjs W hP hW node sib bit hnode hsib hbit hino 0 hd (fun i hi => by simpa using hbase i hi)
  | succ d ih =>
    intro hd
    obtain ⟨-, hout⟩ := ih (by omega)
    obtain ⟨p0, p1, p2, p3⟩ := fold_pp segs h n j d hh hjs (by omega)
    have lat : ∀ i, i < 12 → col (48 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + (d + 1)) = lb (node (d + 1)) i := by
      intro i hi
      have := latch_fold fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + d) i hi p0 p1 p2 (p3 hd)
      rw [show j * h + 2 + (d + 1) = j * h + 2 + d + 1 by omega, this, hout i hi]
    exact ⟨lat, fold_step segs h n j fr pub hh hjs W hP hW node sib bit hnode hsib hbit hino (d + 1) hd lat⟩

/-- New-path low lanes c24..c35 of a fold row select between the new latch and the sibling. -/
theorem col_nlo_fold (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12)
    (p2 : pp r 2 = 1) :
    col (24 + i) fr pp pub r = (1 - fr r 514) * col (60 + i) fr pp pub r + fr r 514 * fr r (502 + i) := by
  interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c24, Specie.Machines.ColBuilder.c25, Specie.Machines.ColBuilder.c26, Specie.Machines.ColBuilder.c27, Specie.Machines.ColBuilder.c28, Specie.Machines.ColBuilder.c29, Specie.Machines.ColBuilder.c30, Specie.Machines.ColBuilder.c31, Specie.Machines.ColBuilder.c32, Specie.Machines.ColBuilder.c33, Specie.Machines.ColBuilder.c34, Specie.Machines.ColBuilder.c35, Specie.Machines.ColBuilder.c60, Specie.Machines.ColBuilder.c61, Specie.Machines.ColBuilder.c62, Specie.Machines.ColBuilder.c63, Specie.Machines.ColBuilder.c64, Specie.Machines.ColBuilder.c65, Specie.Machines.ColBuilder.c66, Specie.Machines.ColBuilder.c67, Specie.Machines.ColBuilder.c68, Specie.Machines.ColBuilder.c69, Specie.Machines.ColBuilder.c70, Specie.Machines.ColBuilder.c71, p2]

/-- New-path high lanes c36..c47 of a fold row are the swapped selection. -/
theorem col_nhi_fold (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12)
    (p2 : pp r 2 = 1) :
    col (36 + i) fr pp pub r = (1 - fr r 514) * fr r (502 + i) + fr r 514 * col (60 + i) fr pp pub r := by
  interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c36, Specie.Machines.ColBuilder.c37, Specie.Machines.ColBuilder.c38, Specie.Machines.ColBuilder.c39, Specie.Machines.ColBuilder.c40, Specie.Machines.ColBuilder.c41, Specie.Machines.ColBuilder.c42, Specie.Machines.ColBuilder.c43, Specie.Machines.ColBuilder.c44, Specie.Machines.ColBuilder.c45, Specie.Machines.ColBuilder.c46, Specie.Machines.ColBuilder.c47, Specie.Machines.ColBuilder.c60, Specie.Machines.ColBuilder.c61, Specie.Machines.ColBuilder.c62, Specie.Machines.ColBuilder.c63, Specie.Machines.ColBuilder.c64, Specie.Machines.ColBuilder.c65, Specie.Machines.ColBuilder.c66, Specie.Machines.ColBuilder.c67, Specie.Machines.ColBuilder.c68, Specie.Machines.ColBuilder.c69, Specie.Machines.ColBuilder.c70, Specie.Machines.ColBuilder.c71, p2]

/-- On a non-final fold row the new-path latch takes the perm-287 output. -/
theorem latch_nfold (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12)
    (p1 : pp r 1 = 0) (p2 : pp r 2 = 1) (p3 : pp r 3 = 0) :
    col (60 + i) fr pp pub (r + 1) = fr r (478 + i) := by
  interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c60, Specie.Machines.ColBuilder.c61, Specie.Machines.ColBuilder.c62, Specie.Machines.ColBuilder.c63, Specie.Machines.ColBuilder.c64, Specie.Machines.ColBuilder.c65, Specie.Machines.ColBuilder.c66, Specie.Machines.ColBuilder.c67, Specie.Machines.ColBuilder.c68, Specie.Machines.ColBuilder.c69, Specie.Machines.ColBuilder.c70, Specie.Machines.ColBuilder.c71, p1, p2, p3]

/-- The wired commitment-perm input of row r packs a into lanes 0..11 and b into 12..23. -/
theorem wired287_pack (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (a b : Specie.Machines.LockAuth.Word)
    (hlo : ∀ i, i < 12 → col (24 + i) fr pp pub r = Specie.Gen.PubOfBlock.lb a i)
    (hhi : ∀ i, i < 12 → col (36 + i) fr pp pub r = Specie.Gen.PubOfBlock.lb b i) :
    wired_287 (fun r' c => col c fr pp pub r') pp pub r = packW (ofWord a) (ofWord b) := by
  funext i
  unfold wired_287 packW ofWord
  by_cases h1 : i < 12
  · simp only [h1, if_true]
    have := hlo i h1
    interval_cases i <;> simp_all [Specie.Gen.PubOfBlock.lb]
  · simp only [h1, if_false]
    by_cases h2 : i < 24
    · have := hhi (i - 12) (by omega)
      have e : 36 + (i - 12) = 24 + i := by omega
      rw [e] at this
      have h3 : i - 12 < 12 := by omega
      interval_cases i <;> simp_all [Specie.Gen.PubOfBlock.lb]
    · have h3 : ¬ (i - 12 < 12) := by omega
      simp only [h3, dif_neg, not_false_eq_true]
      repeat rw [if_neg (by omega)]

/-- When the commitment perm input is [a || b], its output cells are PZ a b. -/
theorem commit_out287 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (W72 : Nat → St)
    (hP : PermCarried fr 287 W72)
    (hW : ∀ r, W72 r = wired_287 (fun r' c => col c fr pp pub r') pp pub r) (r : Nat) (a b : Specie.Machines.LockAuth.Word)
    (hlo : ∀ i, i < 12 → col (24 + i) fr pp pub r = Specie.Gen.PubOfBlock.lb a i)
    (hhi : ∀ i, i < 12 → col (36 + i) fr pp pub r = Specie.Gen.PubOfBlock.lb b i) (i : Nat) (hi : i < 12) :
    fr r (478 + i) = Specie.Gen.PubOfBlock.lb (PZ a b) i := by
  have h1 := out_is_perm hP r i hi
  have e : 287 + 191 + i = 478 + i := by omega
  rw [e] at h1
  rw [h1, hW r, wired287_pack fr pp pub r a b hlo hhi]
  simp only [Specie.Gen.PubOfBlock.lb, hi, dif_pos, PZ, compress, permute, toInt]


/-- One new-path fold row advances the new-path latch by one level. -/
theorem nfold_step (segs h n j : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (hh : 4 ≤ h) (hjs : j < segs)
    (W : Nat → St) (hP : PermCarried fr 287 W)
    (hW : ∀ r, W r = wired_287 (fun r' c => col c fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (node sib : Nat → Word) (bit : Nat → Int)
    (hnode : ∀ d, node (d + 1) = PZ (orderL (bit d) (node d) (sib d)) (orderR (bit d) (node d) (sib d)))
    (hsib : ∀ d, d < h - 2 → ∀ i, i < 12 → fr (j * h + 2 + d) (502 + i) = lb (sib d) i)
    (hbit : ∀ d, d < h - 2 → fr (j * h + 2 + d) 514 = bit d)
    (d : Nat) (hd : d < h - 2)
    (hlat : ∀ i, i < 12 → col (60 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + d) = lb (node d) i) :
    ∀ i, i < 12 → fr (j * h + 2 + d) (478 + i) = lb (node (d + 1)) i := by
  obtain ⟨-, -, p2, -⟩ := fold_pp segs h n j d hh hjs hd
  have hlo : ∀ i, i < 12 → col (24 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + d) = lb (orderL (bit d) (node d) (sib d)) i := by
    intro i hi
    rw [col_nlo_fold _ _ pub _ i hi p2, hbit d hd, hsib d hd i hi, hlat i hi]
    simp [orderL, lb, hi]
  have hhi : ∀ i, i < 12 → col (36 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + d) = lb (orderR (bit d) (node d) (sib d)) i := by
    intro i hi
    rw [col_nhi_fold _ _ pub _ i hi p2, hbit d hd, hsib d hd i hi, hlat i hi]
    simp [orderR, lb, hi]
  intro i hi
  rw [commit_out287 fr _ pub W hP hW (j * h + 2 + d) _ _ hlo hhi i hi, hnode d]

/-- New-path chain (perm 287): only the leaf load, siblings and bits are needed. -/
theorem nfold_chain (segs h n j : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (hh : 4 ≤ h) (hjs : j < segs)
    (W : Nat → St) (hP : PermCarried fr 287 W)
    (hW : ∀ r, W r = wired_287 (fun r' c => col c fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (node sib : Nat → Word) (bit : Nat → Int)
    (hnode : ∀ d, node (d + 1) = PZ (orderL (bit d) (node d) (sib d)) (orderR (bit d) (node d) (sib d)))
    (hsib : ∀ d, d < h - 2 → ∀ i, i < 12 → fr (j * h + 2 + d) (502 + i) = lb (sib d) i)
    (hbit : ∀ d, d < h - 2 → fr (j * h + 2 + d) 514 = bit d)
    (hbase : ∀ i, i < 12 → col (60 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2) = lb (node 0) i) :
    ∀ d, d < h - 2 → (∀ i, i < 12 → col (60 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + d) = lb (node d) i)
      ∧ (∀ i, i < 12 → fr (j * h + 2 + d) (478 + i) = lb (node (d + 1)) i) := by
  intro d
  induction d with
  | zero =>
    intro hd
    refine ⟨fun i hi => by simpa using hbase i hi, ?_⟩
    exact nfold_step segs h n j fr pub hh hjs W hP hW node sib bit hnode hsib hbit 0 hd (fun i hi => by simpa using hbase i hi)
  | succ d ih =>
    intro hd
    obtain ⟨-, hout⟩ := ih (by omega)
    obtain ⟨p0, p1, p2, p3⟩ := fold_pp segs h n j d hh hjs (by omega)
    have lat : ∀ i, i < 12 → col (60 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + (d + 1)) = lb (node (d + 1)) i := by
      intro i hi
      have := latch_nfold fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + d) i hi p1 p2 (p3 hd)
      rw [show j * h + 2 + (d + 1) = j * h + 2 + d + 1 by omega, this, hout i hi]
    exact ⟨lat, nfold_step segs h n j fr pub hh hjs W hP hW node sib bit hnode hsib hbit (d + 1) hd lat⟩

end Specie.Machines.FoldChain
