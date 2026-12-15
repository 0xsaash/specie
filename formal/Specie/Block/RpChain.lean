import Specie.Machines.FoldChain

/-!
Chain lemmas for the third state rail, which folds the slot path through the entering tree.
The rail walks the same slot path and bit column as the running rails, but through the entering
tree's siblings, with its own commitment perm. Every lane of that perm's input is built, so the
chain needs only the siblings, the bits and the seed. The text is generated from the new-path
chain's text (FoldChain).
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.RpChain

open Specie.Poseidon2 Specie.Machines.PermWired Specie.Machines.PermWiring Specie.Machines.CommitChain Specie.Machines.LockAuth Specie.Machines.StateRail Specie.Machines.FoldChain
open Specie.Machines.ColBuilder (col)
open Specie.Gen.PubOfBlock (lb)

/-- On a fold row, the perm's low lanes select latch or sibling by the path bit. -/
theorem col_rlo_fold (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12)
    (p2 : pp r 2 = 1) :
    col (1054 + i) fr pp pub r = (1 - fr r 514) * col (1030 + i) fr pp pub r + fr r 514 * fr r (1042 + i) := by
  interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c1054, Specie.Machines.ColBuilder.c1055, Specie.Machines.ColBuilder.c1056, Specie.Machines.ColBuilder.c1057, Specie.Machines.ColBuilder.c1058, Specie.Machines.ColBuilder.c1059, Specie.Machines.ColBuilder.c1060, Specie.Machines.ColBuilder.c1061, Specie.Machines.ColBuilder.c1062, Specie.Machines.ColBuilder.c1063, Specie.Machines.ColBuilder.c1064, Specie.Machines.ColBuilder.c1065, Specie.Machines.ColBuilder.c1030, Specie.Machines.ColBuilder.c1031, Specie.Machines.ColBuilder.c1032, Specie.Machines.ColBuilder.c1033, Specie.Machines.ColBuilder.c1034, Specie.Machines.ColBuilder.c1035, Specie.Machines.ColBuilder.c1036, Specie.Machines.ColBuilder.c1037, Specie.Machines.ColBuilder.c1038, Specie.Machines.ColBuilder.c1039, Specie.Machines.ColBuilder.c1040, Specie.Machines.ColBuilder.c1041, p2]

/-- On a fold row, the perm's high lanes select sibling or latch by the path bit. -/
theorem col_rhi_fold (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12)
    (p2 : pp r 2 = 1) :
    col (1066 + i) fr pp pub r = (1 - fr r 514) * fr r (1042 + i) + fr r 514 * col (1030 + i) fr pp pub r := by
  interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c1066, Specie.Machines.ColBuilder.c1067, Specie.Machines.ColBuilder.c1068, Specie.Machines.ColBuilder.c1069, Specie.Machines.ColBuilder.c1070, Specie.Machines.ColBuilder.c1071, Specie.Machines.ColBuilder.c1072, Specie.Machines.ColBuilder.c1073, Specie.Machines.ColBuilder.c1074, Specie.Machines.ColBuilder.c1075, Specie.Machines.ColBuilder.c1076, Specie.Machines.ColBuilder.c1077, Specie.Machines.ColBuilder.c1030, Specie.Machines.ColBuilder.c1031, Specie.Machines.ColBuilder.c1032, Specie.Machines.ColBuilder.c1033, Specie.Machines.ColBuilder.c1034, Specie.Machines.ColBuilder.c1035, Specie.Machines.ColBuilder.c1036, Specie.Machines.ColBuilder.c1037, Specie.Machines.ColBuilder.c1038, Specie.Machines.ColBuilder.c1039, Specie.Machines.ColBuilder.c1040, Specie.Machines.ColBuilder.c1041, p2]

/-- The latch takes the perm output on a fold row that is not the segment's last. -/
theorem latch_rpfold (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12)
    (p1 : pp r 1 = 0) (p2 : pp r 2 = 1) (p3 : pp r 3 = 0) :
    col (1030 + i) fr pp pub (r + 1) = fr r (1269 + i) := by
  interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c1030, Specie.Machines.ColBuilder.c1031, Specie.Machines.ColBuilder.c1032, Specie.Machines.ColBuilder.c1033, Specie.Machines.ColBuilder.c1034, Specie.Machines.ColBuilder.c1035, Specie.Machines.ColBuilder.c1036, Specie.Machines.ColBuilder.c1037, Specie.Machines.ColBuilder.c1038, Specie.Machines.ColBuilder.c1039, Specie.Machines.ColBuilder.c1040, Specie.Machines.ColBuilder.c1041, p1, p2, p3]

/-- The wired perm input of a row packs its low lanes as a and its high lanes as b. -/
theorem wired1078_pack (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (a b : Specie.Machines.LockAuth.Word)
    (hlo : ∀ i, i < 12 → col (1054 + i) fr pp pub r = Specie.Gen.PubOfBlock.lb a i)
    (hhi : ∀ i, i < 12 → col (1066 + i) fr pp pub r = Specie.Gen.PubOfBlock.lb b i) :
    wired_1078 (fun r' c => col c fr pp pub r') pp pub r = packW (ofWord a) (ofWord b) := by
  funext i
  unfold wired_1078 packW ofWord
  by_cases h1 : i < 12
  · simp only [h1, if_true]
    have := hlo i h1
    interval_cases i <;> simp_all [Specie.Gen.PubOfBlock.lb]
  · simp only [h1, if_false]
    by_cases h2 : i < 24
    · have := hhi (i - 12) (by omega)
      have e : 1066 + (i - 12) = 1054 + i := by omega
      rw [e] at this
      have h3 : i - 12 < 12 := by omega
      interval_cases i <;> simp_all [Specie.Gen.PubOfBlock.lb]
    · have h3 : ¬ (i - 12 < 12) := by omega
      simp only [h3, dif_neg, not_false_eq_true]
      repeat rw [if_neg (by omega)]

/-- The commitment perm's output cells equal PZ a b when its input row is a then b. -/
theorem commit_out1078 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (W72 : Nat → St)
    (hP : PermCarried fr 1078 W72)
    (hW : ∀ r, W72 r = wired_1078 (fun r' c => col c fr pp pub r') pp pub r) (r : Nat) (a b : Specie.Machines.LockAuth.Word)
    (hlo : ∀ i, i < 12 → col (1054 + i) fr pp pub r = Specie.Gen.PubOfBlock.lb a i)
    (hhi : ∀ i, i < 12 → col (1066 + i) fr pp pub r = Specie.Gen.PubOfBlock.lb b i) (i : Nat) (hi : i < 12) :
    fr r (1269 + i) = Specie.Gen.PubOfBlock.lb (PZ a b) i := by
  have h1 := out_is_perm hP r i hi
  have e : 1078 + 191 + i = 1269 + i := by omega
  rw [e] at h1
  rw [h1, hW r, wired1078_pack fr pp pub r a b hlo hhi]
  simp only [Specie.Gen.PubOfBlock.lb, hi, dif_pos, PZ, compress, permute, toInt]


/-- One fold row advances the node by one level of the path. -/
theorem rpfold_step (segs h n j : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (hh : 4 ≤ h) (hjs : j < segs)
    (W : Nat → St) (hP : PermCarried fr 1078 W)
    (hW : ∀ r, W r = wired_1078 (fun r' c => col c fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (node sib : Nat → Word) (bit : Nat → Int)
    (hnode : ∀ d, node (d + 1) = PZ (orderL (bit d) (node d) (sib d)) (orderR (bit d) (node d) (sib d)))
    (hsib : ∀ d, d < h - 2 → ∀ i, i < 12 → fr (j * h + 2 + d) (1042 + i) = lb (sib d) i)
    (hbit : ∀ d, d < h - 2 → fr (j * h + 2 + d) 514 = bit d)
    (d : Nat) (hd : d < h - 2)
    (hlat : ∀ i, i < 12 → col (1030 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + d) = lb (node d) i) :
    ∀ i, i < 12 → fr (j * h + 2 + d) (1269 + i) = lb (node (d + 1)) i := by
  obtain ⟨-, -, p2, -⟩ := fold_pp segs h n j d hh hjs hd
  have hlo : ∀ i, i < 12 → col (1054 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + d) = lb (orderL (bit d) (node d) (sib d)) i := by
    intro i hi
    rw [col_rlo_fold _ _ pub _ i hi p2, hbit d hd, hsib d hd i hi, hlat i hi]
    simp [orderL, lb, hi]
  have hhi : ∀ i, i < 12 → col (1066 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + d) = lb (orderR (bit d) (node d) (sib d)) i := by
    intro i hi
    rw [col_rhi_fold _ _ pub _ i hi p2, hbit d hd, hsib d hd i hi, hlat i hi]
    simp [orderR, lb, hi]
  intro i hi
  rw [commit_out1078 fr _ pub W hP hW (j * h + 2 + d) _ _ hlo hhi i hi, hnode d]

/-- Folding the path with the given siblings and bits yields every intermediate node. -/
theorem rpfold_chain (segs h n j : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (hh : 4 ≤ h) (hjs : j < segs)
    (W : Nat → St) (hP : PermCarried fr 1078 W)
    (hW : ∀ r, W r = wired_1078 (fun r' c => col c fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (node sib : Nat → Word) (bit : Nat → Int)
    (hnode : ∀ d, node (d + 1) = PZ (orderL (bit d) (node d) (sib d)) (orderR (bit d) (node d) (sib d)))
    (hsib : ∀ d, d < h - 2 → ∀ i, i < 12 → fr (j * h + 2 + d) (1042 + i) = lb (sib d) i)
    (hbit : ∀ d, d < h - 2 → fr (j * h + 2 + d) 514 = bit d)
    (hbase : ∀ i, i < 12 → col (1030 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2) = lb (node 0) i) :
    ∀ d, d < h - 2 → (∀ i, i < 12 → col (1030 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + d) = lb (node d) i)
      ∧ (∀ i, i < 12 → fr (j * h + 2 + d) (1269 + i) = lb (node (d + 1)) i) := by
  intro d
  induction d with
  | zero =>
    intro hd
    refine ⟨fun i hi => by simpa using hbase i hi, ?_⟩
    exact rpfold_step segs h n j fr pub hh hjs W hP hW node sib bit hnode hsib hbit 0 hd (fun i hi => by simpa using hbase i hi)
  | succ d ih =>
    intro hd
    obtain ⟨-, hout⟩ := ih (by omega)
    obtain ⟨p0, p1, p2, p3⟩ := fold_pp segs h n j d hh hjs (by omega)
    have lat : ∀ i, i < 12 → col (1030 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + (d + 1)) = lb (node (d + 1)) i := by
      intro i hi
      have := latch_rpfold fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + d) i hi p1 p2 (p3 hd)
      rw [show j * h + 2 + (d + 1) = j * h + 2 + d + 1 by omega, this, hout i hi]
    exact ⟨lat, rpfold_step segs h n j fr pub hh hjs W hP hW node sib bit hnode hsib hbit (d + 1) hd lat⟩


end Specie.Block.RpChain
