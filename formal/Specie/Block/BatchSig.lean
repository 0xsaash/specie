
import Specie.Machines.AuthPathFold
import Specie.Block.BatchMsg
import Specie.Block.BatchPermOf
import Specie.Protocol.SigVerifyInst
import Specie.Machines.WotsChainEndpoint

/-!
Batch-signature verification on the constructed block witness, in five sections:
  ChainSteps     with the three WOTS chain permutations faithful, each endpoint is the protocol's
                 chain value from the signature element at the row's digit;
  EndsFold       the running ends fold over endpoints, and the public-key leaf it hashes to;
  RootSetDigest  the gated fold register and the bind row that reads its final value;
  Levels         along the auth rows the node is the XMSS node after each level;
  RootAndWelds   a real group's last auth row yields the signature's XMSS root, and the gated
                 root-set digest equals the fold of the spent coins' owners, one per input.
-/



set_option maxHeartbeats 4000000

namespace Specie.Block.BatchSig.ChainSteps

open Specie.Poseidon2 Specie.Machines.PermWired Specie.Machines.PermWiring Specie.Machines.ColBuilder Specie.Block.BatchMsg.Sponge

/-- The chain tweak the chain permutation reads on a row at a given step. -/
def tweakCells (fr pp : Nat → Specie.Machines.ColBuilder.Row) (r : Nat) (step : Int) : Specie.Machines.LockAuth.Word := fun i =>
  if i.val = 0 then 1464812360 else if i.val = 1 then pp r 43 else if i.val = 2 then step
  else if i.val = 3 then fr r 6886 else if i.val = 4 then fr r 6887 else if i.val = 5 then fr r 6888
  else if i.val = 6 then fr r 6889 else if i.val = 7 then fr r 6890 else 0

/-- The word at columns starting at `c0` of a row of the free assignment. -/
def cellsW (fr : Nat → Specie.Machines.ColBuilder.Row) (c0 r : Nat) : Specie.Machines.LockAuth.Word := fun i => fr r (c0 + i.val)

theorem col_free (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6860 fr pp pub r = fr r 6860 ∧ col 6861 fr pp pub r = fr r 6861 := ⟨rfl, rfl⟩

theorem wired6215_pack (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    wired_6215 (fun r' c => col c fr pp pub r') pp pub r = packW (ofWord (cellsW fr 6203 r)) (ofWord (tweakCells fr pp r (dg fr r))) := by
  funext i
  unfold wired_6215 packW ofWord
  by_cases h1 : i < 12
  · simp only [h1, if_true]
    interval_cases i <;> simp [cellsW] <;> rfl
  · simp only [h1, if_false]
    by_cases h4 : i < 24
    · have h5 : i - 12 < 12 := by omega
      interval_cases i <;> simp [tweakCells, dg, h5, (col_free fr pp pub r).1, (col_free fr pp pub r).2] <;> first | rfl | ring
    · have h5 : ¬ (i - 12 < 12) := by omega
      simp only [h5, dif_neg, not_false_eq_true]
      repeat rw [if_neg (by omega)]

/-- Built columns starting at `c0`, as a word. -/
def colW (c0 : Nat) (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) : Specie.Machines.LockAuth.Word := fun i => col (c0 + i.val) fr pp pub r

/-- The public-key tweak the pk permutation reads. -/
def pkCells (fr : Nat → Specie.Machines.ColBuilder.Row) (r : Nat) : Specie.Machines.LockAuth.Word := fun i =>
  if i.val = 0 then 1464815691 else if i.val = 1 then fr r 6886 else if i.val = 2 then fr r 6887 else if i.val = 3 then fr r 6888
  else if i.val = 4 then fr r 6889 else if i.val = 5 then fr r 6890 else 0

/-- The tree tweak the XMSS outer permutation reads. -/
def treeCells (fr pp : Nat → Specie.Machines.ColBuilder.Row) (r : Nat) : Specie.Machines.LockAuth.Word := fun i =>
  if i.val = 0 then 1481462611 else if i.val = 1 then pp r 60 else if i.val = 2 then fr r 8032 else if i.val = 3 then fr r 8033
  else if i.val = 4 then fr r 8034 else if i.val = 5 then fr r 8035 else if i.val = 6 then fr r 8036 else 0

theorem wired6430_pack (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    wired_6430 (fun r' c => col c fr pp pub r') pp pub r = packW (ofWord (cellsW fr 6406 r)) (ofWord (tweakCells fr pp r (dg fr r + 1))) := by
  funext i
  unfold wired_6430 packW ofWord
  by_cases h1 : i < 12
  · simp only [h1, if_true]
    interval_cases i <;> simp [cellsW, colW] <;> first | rfl | ring
  · simp only [h1, if_false]
    by_cases h4 : i < 24
    · have h5 : i - 12 < 12 := by omega
      interval_cases i <;> simp [tweakCells, pkCells, treeCells, cellsW, colW, dg, h5, (col_free fr pp pub r).1, (col_free fr pp pub r).2] <;> first | rfl | ring
    · have h5 : ¬ (i - 12 < 12) := by omega
      simp only [h5, dif_neg, not_false_eq_true]
      repeat rw [if_neg (by omega)]

theorem wired6645_pack (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    wired_6645 (fun r' c => col c fr pp pub r') pp pub r = packW (ofWord (cellsW fr 6621 r)) (ofWord (tweakCells fr pp r (dg fr r + 2))) := by
  funext i
  unfold wired_6645 packW ofWord
  by_cases h1 : i < 12
  · simp only [h1, if_true]
    interval_cases i <;> simp [cellsW, colW] <;> first | rfl | ring
  · simp only [h1, if_false]
    by_cases h4 : i < 24
    · have h5 : i - 12 < 12 := by omega
      interval_cases i <;> simp [tweakCells, pkCells, treeCells, cellsW, colW, dg, h5, (col_free fr pp pub r).1, (col_free fr pp pub r).2] <;> first | rfl | ring
    · have h5 : ¬ (i - 12 < 12) := by omega
      simp only [h5, dif_neg, not_false_eq_true]
      repeat rw [if_neg (by omega)]

theorem wired6891_pack (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    wired_6891 (fun r' c => col c fr pp pub r') pp pub r = packW (ofWord (colW 6874 fr pp pub r)) (ofWord (colW 6862 fr pp pub r)) := by
  funext i
  unfold wired_6891 packW ofWord
  by_cases h1 : i < 12
  · simp only [h1, if_true]
    interval_cases i <;> simp [cellsW, colW] <;> first | rfl | ring
  · simp only [h1, if_false]
    by_cases h4 : i < 24
    · have h5 : i - 12 < 12 := by omega
      interval_cases i <;> simp [tweakCells, pkCells, treeCells, cellsW, colW, dg, h5, (col_free fr pp pub r).1, (col_free fr pp pub r).2] <;> first | rfl | ring
    · have h5 : ¬ (i - 12 < 12) := by omega
      simp only [h5, dif_neg, not_false_eq_true]
      repeat rw [if_neg (by omega)]

theorem wired7790_pack (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    wired_7790 (fun r' c => col c fr pp pub r') pp pub r = packW (ofWord (cellsW fr 7082 r)) (ofWord (pkCells fr r)) := by
  funext i
  unfold wired_7790 packW ofWord
  by_cases h1 : i < 12
  · simp only [h1, if_true]
    interval_cases i <;> simp [cellsW, colW] <;> first | rfl | ring
  · simp only [h1, if_false]
    by_cases h4 : i < 24
    · have h5 : i - 12 < 12 := by omega
      interval_cases i <;> simp [tweakCells, pkCells, treeCells, cellsW, colW, dg, h5, (col_free fr pp pub r).1, (col_free fr pp pub r).2] <;> first | rfl | ring
    · have h5 : ¬ (i - 12 < 12) := by omega
      simp only [h5, dif_neg, not_false_eq_true]
      repeat rw [if_neg (by omega)]

theorem wired8061_pack (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    wired_8061 (fun r' c => col c fr pp pub r') pp pub r = packW (ofWord (colW 8037 fr pp pub r)) (ofWord (colW 8049 fr pp pub r)) := by
  funext i
  unfold wired_8061 packW ofWord
  by_cases h1 : i < 12
  · simp only [h1, if_true]
    interval_cases i <;> simp [cellsW, colW] <;> first | rfl | ring
  · simp only [h1, if_false]
    by_cases h4 : i < 24
    · have h5 : i - 12 < 12 := by omega
      interval_cases i <;> simp [tweakCells, pkCells, treeCells, cellsW, colW, dg, h5, (col_free fr pp pub r).1, (col_free fr pp pub r).2] <;> first | rfl | ring
    · have h5 : ¬ (i - 12 < 12) := by omega
      simp only [h5, dif_neg, not_false_eq_true]
      repeat rw [if_neg (by omega)]

theorem wired8276_pack (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    wired_8276 (fun r' c => col c fr pp pub r') pp pub r = packW (ofWord (cellsW fr 8252 r)) (ofWord (treeCells fr pp r)) := by
  funext i
  unfold wired_8276 packW ofWord
  by_cases h1 : i < 12
  · simp only [h1, if_true]
    interval_cases i <;> simp [cellsW, colW] <;> first | rfl | ring
  · simp only [h1, if_false]
    by_cases h4 : i < 24
    · have h5 : i - 12 < 12 := by omega
      interval_cases i <;> simp [tweakCells, pkCells, treeCells, cellsW, colW, dg, h5, (col_free fr pp pub r).1, (col_free fr pp pub r).2] <;> first | rfl | ring
    · have h5 : ¬ (i - 12 < 12) := by omega
      simp only [h5, dif_neg, not_false_eq_true]
      repeat rw [if_neg (by omega)]

theorem wired8503_pack (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    wired_8503 (fun r' c => col c fr pp pub r') pp pub r = packW (ofWord (colW 8491 fr pp pub r)) (ofWord (cellsW fr 8467 r)) := by
  funext i
  unfold wired_8503 packW ofWord
  by_cases h1 : i < 12
  · simp only [h1, if_true]
    interval_cases i <;> simp [cellsW, colW] <;> first | rfl | ring
  · simp only [h1, if_false]
    by_cases h4 : i < 24
    · have h5 : i - 12 < 12 := by omega
      interval_cases i <;> simp [tweakCells, pkCells, treeCells, cellsW, colW, dg, h5, (col_free fr pp pub r).1, (col_free fr pp pub r).2] <;> first | rfl | ring
    · have h5 : ¬ (i - 12 < 12) := by omega
      simp only [h5, dif_neg, not_false_eq_true]
      repeat rw [if_neg (by omega)]

theorem chain1_faith (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (W : Nat → St)
    (hP : PermCarried fr 6215 W) (hW : ∀ r, W r = wired_6215 (fun r' c => col c fr pp pub r') pp pub r) (r : Nat) :
    (fun i : Fin 12 => fr r (6406 + i.val)) = PZ (cellsW fr 6203 r) (tweakCells fr pp r (dg fr r)) := by
  funext i
  have h1 := out_is_perm hP r i.val i.isLt
  have e : 6215 + 191 + i.val = 6406 + i.val := by omega
  rw [e] at h1
  rw [h1, hW r, wired6215_pack fr pp pub r]
  simp only [PZ, compress, permute, toInt]

theorem chain2_faith (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (W : Nat → St)
    (hP : PermCarried fr 6430 W) (hW : ∀ r, W r = wired_6430 (fun r' c => col c fr pp pub r') pp pub r) (r : Nat) :
    (fun i : Fin 12 => fr r (6621 + i.val)) = PZ (cellsW fr 6406 r) (tweakCells fr pp r (dg fr r + 1)) := by
  funext i
  have h1 := out_is_perm hP r i.val i.isLt
  have e : 6430 + 191 + i.val = 6621 + i.val := by omega
  rw [e] at h1
  rw [h1, hW r, wired6430_pack fr pp pub r]
  simp only [PZ, compress, permute, toInt]

theorem chain3_faith (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (W : Nat → St)
    (hP : PermCarried fr 6645 W) (hW : ∀ r, W r = wired_6645 (fun r' c => col c fr pp pub r') pp pub r) (r : Nat) :
    (fun i : Fin 12 => fr r (6836 + i.val)) = PZ (cellsW fr 6621 r) (tweakCells fr pp r (dg fr r + 2)) := by
  funext i
  have h1 := out_is_perm hP r i.val i.isLt
  have e : 6645 + 191 + i.val = 6836 + i.val := by omega
  rw [e] at h1
  rw [h1, hW r, wired6645_pack fr pp pub r]
  simp only [PZ, compress, permute, toInt]

theorem ends_faith (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (W : Nat → St)
    (hP : PermCarried fr 6891 W) (hW : ∀ r, W r = wired_6891 (fun r' c => col c fr pp pub r') pp pub r) (r : Nat) :
    (fun i : Fin 12 => fr r (7082 + i.val)) = PZ (colW 6874 fr pp pub r) (colW 6862 fr pp pub r) := by
  funext i
  have h1 := out_is_perm hP r i.val i.isLt
  have e : 6891 + 191 + i.val = 7082 + i.val := by omega
  rw [e] at h1
  rw [h1, hW r, wired6891_pack fr pp pub r]
  simp only [PZ, compress, permute, toInt]

theorem pk_faith (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (W : Nat → St)
    (hP : PermCarried fr 7790 W) (hW : ∀ r, W r = wired_7790 (fun r' c => col c fr pp pub r') pp pub r) (r : Nat) :
    (fun i : Fin 12 => fr r (7981 + i.val)) = PZ (cellsW fr 7082 r) (pkCells fr r) := by
  funext i
  have h1 := out_is_perm hP r i.val i.isLt
  have e : 7790 + 191 + i.val = 7981 + i.val := by omega
  rw [e] at h1
  rw [h1, hW r, wired7790_pack fr pp pub r]
  simp only [PZ, compress, permute, toInt]

theorem ipm_faith (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (W : Nat → St)
    (hP : PermCarried fr 8061 W) (hW : ∀ r, W r = wired_8061 (fun r' c => col c fr pp pub r') pp pub r) (r : Nat) :
    (fun i : Fin 12 => fr r (8252 + i.val)) = PZ (colW 8037 fr pp pub r) (colW 8049 fr pp pub r) := by
  funext i
  have h1 := out_is_perm hP r i.val i.isLt
  have e : 8061 + 191 + i.val = 8252 + i.val := by omega
  rw [e] at h1
  rw [h1, hW r, wired8061_pack fr pp pub r]
  simp only [PZ, compress, permute, toInt]

theorem opm_faith (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (W : Nat → St)
    (hP : PermCarried fr 8276 W) (hW : ∀ r, W r = wired_8276 (fun r' c => col c fr pp pub r') pp pub r) (r : Nat) :
    (fun i : Fin 12 => fr r (8467 + i.val)) = PZ (cellsW fr 8252 r) (treeCells fr pp r) := by
  funext i
  have h1 := out_is_perm hP r i.val i.isLt
  have e : 8276 + 191 + i.val = 8467 + i.val := by omega
  rw [e] at h1
  rw [h1, hW r, wired8276_pack fr pp pub r]
  simp only [PZ, compress, permute, toInt]

theorem rsdp_faith (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (W : Nat → St)
    (hP : PermCarried fr 8503 W) (hW : ∀ r, W r = wired_8503 (fun r' c => col c fr pp pub r') pp pub r) (r : Nat) :
    (fun i : Fin 12 => fr r (8694 + i.val)) = PZ (colW 8491 fr pp pub r) (cellsW fr 8467 r) := by
  funext i
  have h1 := out_is_perm hP r i.val i.isLt
  have e : 8503 + 191 + i.val = 8694 + i.val := by omega
  rw [e] at h1
  rw [h1, hW r, wired8503_pack fr pp pub r]
  simp only [PZ, compress, permute, toInt]

theorem E_lane (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12) :
    col (6862 + i) fr pp pub r
      = (1 - fr r 6860) * (1 - fr r 6861) * fr r (6836 + i) + fr r 6860 * (1 - fr r 6861) * fr r (6621 + i)
        + (1 - fr r 6860) * fr r 6861 * fr r (6406 + i) + fr r 6860 * fr r 6861 * fr r (6203 + i) := by
  interval_cases i <;> rfl

/-- The tweak read from the cells is the protocol's chain tweak for the row's chain. -/
theorem tweak_eq (fr pp : Nat → Specie.Machines.ColBuilder.Row) (r l : Nat) (kp : Fin 5 → Int) (hpp : pp r 43 = l)
    (hkp : ∀ j : Fin 5, fr r (6886 + j.val) = kp j) (s : Int) :
    tweakCells fr pp r s = Specie.Machines.WotsChainEndpoint.chainTweakOf kp l s := by
  funext i
  unfold tweakCells Specie.Machines.WotsChainEndpoint.chainTweakOf
  have : i.val < 12 := i.isLt
  by_cases h0 : i.val = 0
  · simp [h0, Specie.Machines.WotsPermLiftRaw.DOM_CHAIN]
  by_cases h1 : i.val = 1
  · simp [h1, hpp]
  by_cases h2 : i.val = 2
  · simp [h2]
  by_cases h3 : 3 ≤ i.val ∧ i.val ≤ 7
  · have e : i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
    rcases e with e | e | e | e | e <;> simp [e, h0, h1, h2] <;> first | exact hkp ⟨0, by omega⟩ | exact hkp ⟨1, by omega⟩ | exact hkp ⟨2, by omega⟩ | exact hkp ⟨3, by omega⟩ | exact hkp ⟨4, by omega⟩
  · have e : ¬ (i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7) := by omega
    simp [h0, h1, h2, h3]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- With faithful chain permutations, the endpoint is the protocol's chain value at the row's digit. -/
theorem E_eq (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r l : Nat) (kp : Fin 5 → Int)
    (hpp : pp r 43 = l) (hkp : ∀ j : Fin 5, fr r (6886 + j.val) = kp j)
    (h0 : fr r 6860 = 0 ∨ fr r 6860 = 1) (h1 : fr r 6861 = 0 ∨ fr r 6861 = 1)
    (f1 : (fun i : Fin 12 => fr r (6406 + i.val)) = PZ (cellsW fr 6203 r) (tweakCells fr pp r (dg fr r)))
    (f2 : (fun i : Fin 12 => fr r (6621 + i.val)) = PZ (cellsW fr 6406 r) (tweakCells fr pp r (dg fr r + 1)))
    (f3 : (fun i : Fin 12 => fr r (6836 + i.val)) = PZ (cellsW fr 6621 r) (tweakCells fr pp r (dg fr r + 2))) :
    colW 6862 fr pp pub r
      = Specie.Machines.WotsChainEndpoint.chainFrom PZ (Specie.Machines.WotsChainEndpoint.chainTweakOf kp l) (dg fr r) (cellsW fr 6203 r) := by
  have tw := tweak_eq fr pp r l kp hpp hkp
  rw [tw] at f1 f2 f3
  have g1 : cellsW fr 6406 r = PZ (cellsW fr 6203 r) (Specie.Machines.WotsChainEndpoint.chainTweakOf kp l (dg fr r)) := f1
  have g2 : cellsW fr 6621 r = PZ (cellsW fr 6406 r) (Specie.Machines.WotsChainEndpoint.chainTweakOf kp l (dg fr r + 1)) := f2
  have g3 : cellsW fr 6836 r = PZ (cellsW fr 6621 r) (Specie.Machines.WotsChainEndpoint.chainTweakOf kp l (dg fr r + 2)) := f3
  have hE : ∀ i : Fin 12, colW 6862 fr pp pub r i = (1 - fr r 6860) * (1 - fr r 6861) * cellsW fr 6836 r i + fr r 6860 * (1 - fr r 6861) * cellsW fr 6621 r i
        + (1 - fr r 6860) * fr r 6861 * cellsW fr 6406 r i + fr r 6860 * fr r 6861 * cellsW fr 6203 r i := fun i => E_lane fr pp pub r i.val i.isLt
  have hdg : dg fr r = fr r 6860 + fr r 6861 * 2 := rfl
  funext i
  rw [hE i]
  unfold Specie.Machines.WotsChainEndpoint.chainFrom
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · have hd : dg fr r = 0 := by rw [hdg, h0, h1]; norm_num
    rw [hd] at g1 g2 g3; norm_num at g2 g3
    have key : cellsW fr 6836 r = PZ (PZ (PZ (cellsW fr 6203 r) (Specie.Machines.WotsChainEndpoint.chainTweakOf kp l 0)) (Specie.Machines.WotsChainEndpoint.chainTweakOf kp l 1)) (Specie.Machines.WotsChainEndpoint.chainTweakOf kp l 2) := by
      rw [g3, g2, g1]
    rw [hd, h0, h1]; simp only [if_true]; norm_num
    exact congrFun key i
  · have hd : dg fr r = 2 := by rw [hdg, h0, h1]; norm_num
    rw [hd] at g1 g2 g3; norm_num at g2 g3
    rw [hd, h0, h1]; norm_num
    exact congrFun g1 i
  · have hd : dg fr r = 1 := by rw [hdg, h0, h1]; norm_num
    rw [hd] at g1 g2 g3; norm_num at g2 g3
    have key : cellsW fr 6621 r = PZ (PZ (cellsW fr 6203 r) (Specie.Machines.WotsChainEndpoint.chainTweakOf kp l 1)) (Specie.Machines.WotsChainEndpoint.chainTweakOf kp l 2) := by
      rw [g2, g1]
    rw [hd, h0, h1]; norm_num
    exact congrFun key i
  · have hd : dg fr r = 3 := by rw [hdg, h0, h1]; norm_num
    rw [hd, h0, h1]; norm_num

end Specie.Block.BatchSig.ChainSteps


set_option maxRecDepth 100000

set_option maxHeartbeats 4000000

namespace Specie.Block.BatchSig.EndsFold

open Specie.Poseidon2 Specie.Machines.ColBuilder Specie.Block.BatchMsg.Sponge Specie.Block.BatchSig.ChainSteps Specie.Machines.SigLanes Specie.Protocol.SigVerifyInst Specie.Gen.WitnessBool Specie.Machines.WitnessOf

variable {segs h n : Nat} {s : SelData} {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row}

theorem pp43_val (r : Nat) : Specie.Machines.LayoutJoint.ppAll segs h n r 43 = if r < n * 256 ∧ r % 256 < 133 then ((r % 256 : Nat) : Int) else 0 := rfl

theorem a0_cell (r i : Nat) (hi : i < 12) : frOf (witOf s) wired r (6203 + i) = s.dMB_A0 r i := by
  interval_cases i <;> rfl

theorem kpw_cell (r j : Nat) (hj : j < 5) : frOf (witOf s) wired r (6886 + j) = s.dMB_KPW r j := by
  interval_cases j <;> rfl

/-- On each chain row of a real group the endpoint is the signature's computed endpoint. -/
theorem endpoint_row (sigs : List SigWitness) (hD0 : s.pMB_D0 = mbD0 sigs) (hD1 : s.pMB_D1 = mbD1 sigs)
    (hA0 : s.dMB_A0 = mbA0 sigs) (hKPW : s.dMB_KPW = mbKPW sigs)
    (g l : Nat) (hgn : g < n) (hl : l < 133) (sg : SigWitness) (hg : sigs[g]? = some sg)
    (hd : ∀ i, i < 133 → 0 ≤ sg.digits i ∧ sg.digits i ≤ 3)
    (f1 : (fun i : Fin 12 => frOf (witOf s) wired (g * 256 + l) (6406 + i.val))
      = PZ (cellsW (frOf (witOf s) wired) 6203 (g * 256 + l)) (tweakCells (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (g * 256 + l) (dg (frOf (witOf s) wired) (g * 256 + l))))
    (f2 : (fun i : Fin 12 => frOf (witOf s) wired (g * 256 + l) (6621 + i.val))
      = PZ (cellsW (frOf (witOf s) wired) 6406 (g * 256 + l)) (tweakCells (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (g * 256 + l) (dg (frOf (witOf s) wired) (g * 256 + l) + 1)))
    (f3 : (fun i : Fin 12 => frOf (witOf s) wired (g * 256 + l) (6836 + i.val))
      = PZ (cellsW (frOf (witOf s) wired) 6621 (g * 256 + l)) (tweakCells (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (g * 256 + l) (dg (frOf (witOf s) wired) (g * 256 + l) + 2))) :
    colW 6862 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + l) = endsOf PZ sg l := by
  have hlt : g * 256 + l < n * 256 := by
    have : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hgn
    rw [Nat.succ_mul] at this; omega
  have hm : (g * 256 + l) % 256 = l := by omega
  have hsa : sigAt sigs (g * 256 + l) = sg := by
    unfold Specie.Machines.SigLanes.sigAt Specie.Machines.SigLanes.GROUP
    rw [show (g * 256 + l) / 256 = g by omega, List.getD_eq_getElem?_getD, hg]; rfl
  have hch : isChain (g * 256 + l) = true := by unfold isChain; simp [GROUP, CHAINS] <;> first | omega | (apply decide_eq_true; omega)
  have hpp : Specie.Machines.LayoutJoint.ppAll segs h n (g * 256 + l) 43 = (l : Int) := by
    rw [pp43_val, if_pos ⟨hlt, by omega⟩, hm]
  have hkp : ∀ j : Fin 5, frOf (witOf s) wired (g * 256 + l) (6886 + j.val) = sg.kp j := by
    intro j
    rw [kpw_cell _ _ j.isLt, hKPW]
    unfold mbKPW; rw [if_pos hch, hsa, dif_pos j.isLt]
  have b0 : frOf (witOf s) wired (g * 256 + l) 6860 = 0 ∨ frOf (witOf s) wired (g * 256 + l) 6860 = 1 := by
    have e : frOf (witOf s) wired (g * 256 + l) 6860 = if s.pMB_D0 (g * 256 + l) then 1 else 0 := rfl
    rw [e]; by_cases h : s.pMB_D0 (g * 256 + l) <;> simp [h]
  have b1 : frOf (witOf s) wired (g * 256 + l) 6861 = 0 ∨ frOf (witOf s) wired (g * 256 + l) 6861 = 1 := by
    have e : frOf (witOf s) wired (g * 256 + l) 6861 = if s.pMB_D1 (g * 256 + l) then 1 else 0 := rfl
    rw [e]; by_cases h : s.pMB_D1 (g * 256 + l) <;> simp [h]
  have hdg : dg (frOf (witOf s) wired) (g * 256 + l) = sg.digits l := by
    have := Specie.Block.BatchMsg.GroupMessage.dg_row (s := s) (wired := wired) sigs hD0 hD1 (g * 256 + l) (by omega) (by rw [hsa, hm]; exact hd l hl)
    rw [this, hsa, hm]
  have hx : cellsW (frOf (witOf s) wired) 6203 (g * 256 + l) = sg.sigma l := by
    funext i
    unfold cellsW
    rw [a0_cell _ _ i.isLt, hA0]
    unfold mbA0; rw [if_pos hch, hsa, show (g * 256 + l) % GROUP = l from hm]
    simp [Specie.Gen.PubOfBlock.lb, i.isLt]
  have E := E_eq (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + l) l sg.kp hpp hkp b0 b1 f1 f2 f3
  rw [E, hdg, hx]
  rfl

theorem pp44_val (r : Nat) : Specie.Machines.LayoutJoint.ppAll segs h n r 44 = if r < n * 256 ∧ r % 256 = 0 then 1 else 0 := rfl
theorem pp45_val (r : Nat) : Specie.Machines.LayoutJoint.ppAll segs h n r 45 = if r < n * 256 ∧ 1 ≤ r % 256 ∧ r % 256 ≤ 131 then 1 else 0 := rfl

theorem left_next {fr : Nat → Specie.Machines.ColBuilder.Row} (r k : Nat) (hk : k < 12) :
    col (6874 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (r + 1)
      = Specie.Machines.LayoutJoint.ppAll segs h n r 44 * col (6862 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
        + Specie.Machines.LayoutJoint.ppAll segs h n r 45 * fr r (7082 + k)
        + (1 - (Specie.Machines.LayoutJoint.ppAll segs h n r 44 + Specie.Machines.LayoutJoint.ppAll segs h n r 45)) * col (6874 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r := by
  interval_cases k <;> rfl

/-- The ends fold entering chain row `l + 1` is the fold of the first `l + 1` endpoints. -/
theorem left_fold {fr : Nat → Specie.Machines.ColBuilder.Row} (sg : SigWitness) (g : Nat) (hgn : g < n)
    (hE : ∀ l, l < 133 → colW 6862 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + l) = endsOf PZ sg l)
    (hends : ∀ l, l < 133 → (fun i : Fin 12 => fr (g * 256 + l) (7082 + i.val))
      = PZ (colW 6874 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + l)) (colW 6862 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + l))) :
    ∀ l, l ≤ 131 → colW 6874 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + l + 1) = efoldOf PZ sg l := by
  have hlt : ∀ l, l < 256 → g * 256 + l < n * 256 := fun l hl => by
    have : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hgn
    rw [Nat.succ_mul] at this; omega
  intro l
  induction l with
  | zero =>
    intro _
    funext i
    show col (6874 + i.val) _ _ _ (g * 256 + 0 + 1) = _
    rw [Nat.add_zero, left_next _ i.val i.isLt]
    have a : Specie.Machines.LayoutJoint.ppAll segs h n (g * 256) 44 = 1 := by rw [pp44_val, if_pos ⟨by have := hlt 0 (by omega); omega, Nat.mul_mod_left _ _⟩]
    have b : Specie.Machines.LayoutJoint.ppAll segs h n (g * 256) 45 = 0 := by rw [pp45_val, if_neg]; rintro ⟨-, h1, -⟩; omega
    rw [a, b]
    have := congrFun (hE 0 (by omega)) i
    simp only [Nat.add_zero] at this
    have e : col (6862 + i.val) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256) = colW 6862 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256) i := rfl
    rw [e, this]; simp [efoldOf]
  | succ l ih =>
    intro hl
    funext i
    show col (6874 + i.val) _ _ _ (g * 256 + (l + 1) + 1) = _
    rw [left_next _ i.val i.isLt]
    have a : Specie.Machines.LayoutJoint.ppAll segs h n (g * 256 + (l + 1)) 44 = 0 := by rw [pp44_val, if_neg]; rintro ⟨-, h1⟩; omega
    have b : Specie.Machines.LayoutJoint.ppAll segs h n (g * 256 + (l + 1)) 45 = 1 := by rw [pp45_val, if_pos ⟨hlt _ (by omega), by omega, by omega⟩]
    rw [a, b]
    have ih' : colW 6874 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + (l + 1)) = efoldOf PZ sg l := by
      have := ih (by omega); rwa [Nat.add_assoc] at this
    have hE' := hE (l + 1) (by omega)
    have key : fr (g * 256 + (l + 1)) (7082 + i.val) = efoldOf PZ sg (l + 1) i := by
      rw [congrFun (hends (l + 1) (by omega)) i, ih', hE']; rfl
    have z : (1 - (0 + 1 : Int)) = 0 := by norm_num
    rw [z]
    simp only [zero_mul, one_mul, zero_add, add_zero]
    exact key

theorem pkCells_eq (fr : Nat → Specie.Machines.ColBuilder.Row) (r : Nat) (kp : Fin 5 → Int) (hkp : ∀ j : Fin 5, fr r (6886 + j.val) = kp j) :
    pkCells fr r = Specie.Machines.WotsChainEndpoint.pkTweakOf kp := by
  funext i
  unfold pkCells Specie.Machines.WotsChainEndpoint.pkTweakOf
  by_cases h0 : i.val = 0
  · simp [h0, Specie.Machines.WotsPermLiftRaw.DOM_PK]
  by_cases h1 : 1 ≤ i.val ∧ i.val ≤ 5
  · have e : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
    rcases e with e | e | e | e | e <;> simp [e, h0] <;> first | exact hkp ⟨0, by omega⟩ | exact hkp ⟨1, by omega⟩ | exact hkp ⟨2, by omega⟩ | exact hkp ⟨3, by omega⟩ | exact hkp ⟨4, by omega⟩
  · simp [h0, h1]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- On the last chain row the pk permutation outputs the hash of the ends fold and the pk tag. -/
theorem cpk_out {fr : Nat → Specie.Machines.ColBuilder.Row} (sg : SigWitness) (g : Nat) (hgn : g < n)
    (hE : ∀ l, l < 133 → colW 6862 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + l) = endsOf PZ sg l)
    (hends : ∀ l, l < 133 → (fun i : Fin 12 => fr (g * 256 + l) (7082 + i.val))
      = PZ (colW 6874 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + l)) (colW 6862 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + l)))
    (hpk : (fun i : Fin 12 => fr (g * 256 + 132) (7981 + i.val)) = PZ (cellsW fr 7082 (g * 256 + 132)) (pkCells fr (g * 256 + 132)))
    (hkp : ∀ j : Fin 5, fr (g * 256 + 132) (6886 + j.val) = sg.kp j) :
    (fun i : Fin 12 => fr (g * 256 + 132) (7981 + i.val)) = PZ (efoldOf PZ sg 132) (Specie.Machines.WotsChainEndpoint.pkTweakOf sg.kp) := by
  have a := hends 132 (by omega)
  have b' : colW 6874 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 132) = efoldOf PZ sg 131 :=
    left_fold (pub := pub) (segs := segs) (h := h) sg g hgn hE hends 131 (by omega)
  have c := hE 132 (by omega)
  have hw : cellsW fr 7082 (g * 256 + 132) = efoldOf PZ sg 132 := by
    show (fun i : Fin 12 => fr (g * 256 + 132) (7082 + i.val)) = _
    rw [a, b', c]
    rfl
  rw [hpk, hw, pkCells_eq fr _ sg.kp hkp]

end Specie.Block.BatchSig.EndsFold



set_option maxHeartbeats 4000000

namespace Specie.Block.BatchSig.RootSetDigest

open Specie.Machines.ColBuilder Specie.Block.BatchMsg.Sponge Specie.Block.BatchMsg.SetDigest

variable {segs h n : Nat} {fr : Nat → Row} {pub : Row}

theorem pp58_val (r : Nat) : Specie.Machines.LayoutJoint.ppAll segs h n r 58 = if r < n * 256 ∧ r % 256 = 148 then 1 else 0 := rfl
theorem pp62_val (r : Nat) : Specie.Machines.LayoutJoint.ppAll segs h n r 62 = if r = (n - 1) * 256 + 148 then 1 else 0 := rfl

/-- The RSDL digest register as a word. -/
def rsdlW (fr : Nat → Row) (pp : Nat → Row) (pub : Row) (r : Nat) : Specie.Machines.LockAuth.Word := fun i => col (8491 + i.val) fr pp pub r

theorem rsdl_next0 (r k : Nat) (hk : k < 12) :
    col (8491 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (r + 1)
      = (1 - Specie.Machines.LayoutJoint.ppAll segs h n r 58) * col (8491 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
        + (1 - (1 - Specie.Machines.LayoutJoint.ppAll segs h n r 58)) * (fr r 8005 * fr r (8694 + k) + (1 - fr r 8005) * col (8491 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r) := by
  interval_cases k <;> rfl

theorem rsdl_next (r k : Nat) (hk : k < 12) :
    col (8491 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (r + 1)
      = Specie.Machines.LayoutJoint.ppAll segs h n r 58 * (fr r 8005 * fr r (8694 + k) + (1 - fr r 8005) * col (8491 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
        + (1 - Specie.Machines.LayoutJoint.ppAll segs h n r 58) * col (8491 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r := by
  rw [rsdl_next0 r k hk]; ring

/-- The RSDL register holds its value on rows where its update selector is off. -/
theorem rsdl_hold (r : Nat) (h0 : Specie.Machines.LayoutJoint.ppAll segs h n r 58 = 0) :
    rsdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (r + 1) = rsdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r := by
  funext i
  show col (8491 + i.val) _ _ _ (r + 1) = col (8491 + i.val) _ _ _ r
  rw [rsdl_next _ _ i.isLt, h0]; ring

theorem rsdl_hold_span (a : Nat) : ∀ d, (∀ r, a ≤ r → r < a + d → Specie.Machines.LayoutJoint.ppAll segs h n r 58 = 0) →
    rsdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (a + d) = rsdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub a := by
  intro d
  induction d with
  | zero => intro _; rw [Nat.add_zero]
  | succ d ih =>
    intro hz
    rw [← Nat.add_assoc, rsdl_hold _ (hz _ (by omega) (by omega)), ih (fun r h1 h2 => hz r h1 (by omega))]

theorem pp58_off (g l : Nat) (hl : l ≠ 148) (hl2 : l < 256) : Specie.Machines.LayoutJoint.ppAll segs h n (g * 256 + l) 58 = 0 := by
  rw [pp58_val, if_neg]; rintro ⟨-, h2⟩; omega

theorem pp58_on (g : Nat) (hg : g < n) : Specie.Machines.LayoutJoint.ppAll segs h n (g * 256 + 148) 58 = 1 := by
  rw [pp58_val, if_pos]
  refine ⟨?_, by omega⟩
  have : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hg
  rw [Nat.succ_mul] at this; omega

/-- At a group's first row the register is the gated fold of the earlier groups' words. -/
theorem rsdl_fold (ir : Nat → Int) (m : Nat → Specie.Machines.LockAuth.Word)
    (hir : ∀ g, g < n → fr (g * 256 + 148) 8005 = ir g) (hb : ∀ g, g < n → ir g = 0 ∨ ir g = 1)
    (hmsd : ∀ g, g < n → (fun i : Fin 12 => fr (g * 256 + 148) (8694 + i.val))
      = Specie.Poseidon2.PZ (rsdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 148)) (m g)) :
    ∀ g, g ≤ n → rsdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256) = foldMsg ir m g := by
  intro g
  induction g with
  | zero =>
    intro _
    funext i
    show col (8491 + i.val) _ _ _ 0 = _
    have := i.isLt
    interval_cases (i.val) <;> rfl
  | succ g ih =>
    intro hg
    have hgn : g < n := by omega
    have e1 : rsdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 148) = rsdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256) := by
      have := rsdl_hold_span (fr := fr) (pub := pub) (segs := segs) (h := h) (n := n) (g * 256) 148
        (fun r h1 h2 => by
          have : r = g * 256 + (r - g * 256) := by omega
          rw [this]; exact pp58_off g _ (by omega) (by omega))
      exact this
    have e2 : rsdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 149) = foldMsg ir m (g + 1) := by
      funext i
      show col (8491 + i.val) _ _ _ (g * 256 + 149) = _
      rw [show g * 256 + 149 = (g * 256 + 148) + 1 by omega, rsdl_next _ _ i.isLt, pp58_on g hgn, hir g hgn]
      have hp := congrFun (hmsd g hgn) i
      show _ = (foldMsg ir m (g + 1)) i
      unfold foldMsg
      rcases hb g hgn with h0 | h1
      · rw [h0]; simp
        exact congrFun (e1.trans (ih (by omega))) i
      · rw [h1]; simp
        rw [hp, e1, ih (by omega)]
    have e3 := rsdl_hold_span (fr := fr) (pub := pub) (segs := segs) (h := h) (n := n) (g * 256 + 149) 107
      (fun r h1 h2 => by
        have : r = g * 256 + (r - g * 256) := by omega
        rw [this]; exact pp58_off g _ (by omega) (by omega))
    rw [show (g + 1) * 256 = g * 256 + 149 + 107 by omega, e3, e2]

/-- At the bind row the weld expression is the gated fold over all groups. -/
theorem rsd_weld (ir : Nat → Int) (m : Nat → Specie.Machines.LockAuth.Word) (hn : 1 ≤ n)
    (hir : ∀ g, g < n → fr (g * 256 + 148) 8005 = ir g) (hb : ∀ g, g < n → ir g = 0 ∨ ir g = 1)
    (hmsd : ∀ g, g < n → (fun i : Fin 12 => fr (g * 256 + 148) (8694 + i.val))
      = Specie.Poseidon2.PZ (rsdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 148)) (m g)) (k : Nat) (hk : k < 12) :
    fr ((n - 1) * 256 + 148) 8005 * fr ((n - 1) * 256 + 148) (8694 + k)
      + (1 - fr ((n - 1) * 256 + 148) 8005) * col (8491 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((n - 1) * 256 + 148)
      = foldMsg ir m n ⟨k, hk⟩ := by
  obtain ⟨g, rfl⟩ : ∃ g, n = g + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hgn : g < g + 1 := by omega
  have e1 : rsdlW fr (Specie.Machines.LayoutJoint.ppAll segs h (g + 1)) pub (g * 256 + 148) = rsdlW fr (Specie.Machines.LayoutJoint.ppAll segs h (g + 1)) pub (g * 256) :=
    rsdl_hold_span (fr := fr) (pub := pub) (segs := segs) (h := h) (n := g + 1) (g * 256) 148
      (fun r h1 h2 => by
        have : r = g * 256 + (r - g * 256) := by omega
        rw [this]; exact pp58_off g _ (by omega) (by omega))
  have ef := rsdl_fold ir m hir hb hmsd g (by omega)
  have hp := congrFun (hmsd g hgn) ⟨k, hk⟩
  have hl := congrFun (e1.trans ef) ⟨k, hk⟩
  simp only [rsdlW] at hl
  rw [hir g hgn]
  unfold foldMsg
  rcases hb g hgn with h0 | h1
  · rw [h0]; simp; exact hl
  · rw [h1]; simp; rw [hp, e1.trans ef]

end Specie.Block.BatchSig.RootSetDigest


set_option maxRecDepth 100000

set_option maxHeartbeats 4000000

namespace Specie.Block.BatchSig.Levels

open Specie.Poseidon2 Specie.Machines.ColBuilder Specie.Block.BatchMsg.Sponge Specie.Block.BatchSig.ChainSteps Specie.Protocol.SigVerifyInst Specie.Machines.SigState Specie.Machines.LockAuth

variable {segs h n : Nat} {fr : Nat → Specie.Machines.ColBuilder.Row} {pub : Specie.Machines.ColBuilder.Row}

theorem pp56_val (r : Nat) : Specie.Machines.LayoutJoint.ppAll segs h n r 56 = if r < n * 256 ∧ 133 ≤ r % 256 ∧ r % 256 ≤ 148 then 1 else 0 := rfl
theorem pp59_val (r : Nat) : Specie.Machines.LayoutJoint.ppAll segs h n r 59 = if r < n * 256 ∧ 133 ≤ r % 256 ∧ r % 256 < 148 then 1 else 0 := rfl
theorem pp60_val (r : Nat) : Specie.Machines.LayoutJoint.ppAll segs h n r 60 = if r < n * 256 ∧ 133 ≤ r % 256 ∧ r % 256 ≤ 148 then ((r % 256 - 133 : Nat) : Int) else 0 := rfl
theorem pp61_val (r : Nat) : Specie.Machines.LayoutJoint.ppAll segs h n r 61 = if r < n * 256 ∧ r % 256 = 132 then 1 else 0 := rfl

theorem node_next (r k : Nat) (hk : k < 12) :
    col (8006 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (r + 1)
      = Specie.Machines.LayoutJoint.ppAll segs h n r 59 * fr r (8467 + k) + Specie.Machines.LayoutJoint.ppAll segs h n r 61 * fr r (7981 + k)
        + (1 - (Specie.Machines.LayoutJoint.ppAll segs h n r 59 + Specie.Machines.LayoutJoint.ppAll segs h n r 61)) * col (8006 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r := by
  interval_cases k <;> rfl

theorem in_lo (r k : Nat) (hk : k < 12) :
    col (8037 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
      = Specie.Machines.LayoutJoint.ppAll segs h n r 56 * (fr r 8030 * fr r (8018 + k) + (1 - fr r 8030) * col (8006 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r) := by
  interval_cases k <;> rfl

theorem in_hi (r k : Nat) (hk : k < 12) :
    col (8049 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
      = Specie.Machines.LayoutJoint.ppAll segs h n r 56 * (fr r 8030 * col (8006 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r + (1 - fr r 8030) * fr r (8018 + k)) := by
  interval_cases k <;> rfl

theorem treeCells_eq (fr pp : Nat → Specie.Machines.ColBuilder.Row) (r : Nat) (kp : Fin 4 → Int) (lv : Nat) (idx : Int)
    (h60 : pp r 60 = lv) (hid : fr r 8032 = idx) (hkp : ∀ j : Fin 4, fr r (8033 + j.val) = kp j) :
    treeCells fr pp r = Specie.Machines.SigState.tweakW kp lv idx := by
  funext i
  unfold treeCells Specie.Machines.SigState.tweakW
  by_cases h0 : i.val = 0
  · simp [h0, Specie.Machines.SigState.DOM_TREE]
  by_cases h1 : i.val = 1
  · simp [h1, h60]
  by_cases h2 : i.val = 2
  · simp [h2, hid]
  by_cases h3 : 3 ≤ i.val ∧ i.val ≤ 6
  · have e : i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
    rcases e with e | e | e | e <;> simp [e, h0, h1, h2] <;> first | exact hkp ⟨0, by omega⟩ | exact hkp ⟨1, by omega⟩ | exact hkp ⟨2, by omega⟩ | exact hkp ⟨3, by omega⟩
  · simp [h0, h1, h2, h3]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- Along a group's auth rows the node is the XMSS node after each level, and the output the next. -/
theorem xmss_levels (kpx : Fin 4 → Int) (leaf : Word) (sibs : Nat → Word) (bits idx : Nat → Int) (g : Nat) (hgn : g < n)
    (hL : (fun i : Fin 12 => fr (g * 256 + 132) (7981 + i.val)) = leaf)
    (hbit : ∀ lv, lv ≤ 15 → fr (g * 256 + 133 + lv) 8030 = bits lv)
    (hsib : ∀ lv, lv ≤ 15 → cellsW fr 8018 (g * 256 + 133 + lv) = sibs lv)
    (hid : ∀ lv, lv ≤ 15 → fr (g * 256 + 133 + lv) 8032 = idx lv)
    (hkpx : ∀ lv, lv ≤ 15 → ∀ j : Fin 4, fr (g * 256 + 133 + lv) (8033 + j.val) = kpx j)
    (hipm : ∀ lv, lv ≤ 15 → (fun i : Fin 12 => fr (g * 256 + 133 + lv) (8252 + i.val))
      = PZ (colW 8037 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 133 + lv)) (colW 8049 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 133 + lv)))
    (hopm : ∀ lv, lv ≤ 15 → (fun i : Fin 12 => fr (g * 256 + 133 + lv) (8467 + i.val))
      = PZ (cellsW fr 8252 (g * 256 + 133 + lv)) (treeCells fr (Specie.Machines.LayoutJoint.ppAll segs h n) (g * 256 + 133 + lv))) :
    ∀ lv, lv ≤ 15 → colW 8006 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 133 + lv) = Specie.Machines.SigState.xnode PZ kpx leaf sibs bits idx lv
      ∧ (fun i : Fin 12 => fr (g * 256 + 133 + lv) (8467 + i.val)) = Specie.Machines.SigState.xnode PZ kpx leaf sibs bits idx (lv + 1) := by
  have hlt : ∀ l, l < 256 → g * 256 + l < n * 256 := fun l hl => by
    have : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hgn
    rw [Nat.succ_mul] at this; omega
  have opm : ∀ lv, lv ≤ 15 → colW 8006 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 133 + lv) = Specie.Machines.SigState.xnode PZ kpx leaf sibs bits idx lv →
      (fun i : Fin 12 => fr (g * 256 + 133 + lv) (8467 + i.val)) = Specie.Machines.SigState.xnode PZ kpx leaf sibs bits idx (lv + 1) := by
    intro lv hlv hnode
    have hm : (g * 256 + 133 + lv) % 256 = 133 + lv := by omega
    have p56 : Specie.Machines.LayoutJoint.ppAll segs h n (g * 256 + 133 + lv) 56 = 1 := by
      rw [pp56_val, if_pos ⟨(by have := hlt (133 + lv) (by omega); omega), by omega, by omega⟩]
    have p60 : Specie.Machines.LayoutJoint.ppAll segs h n (g * 256 + 133 + lv) 60 = (lv : Int) := by
      rw [pp60_val, if_pos ⟨(by have := hlt (133 + lv) (by omega); omega), by omega, by omega⟩, hm, show 133 + lv - 133 = lv by omega]
    have hs := hsib lv hlv
    have inlo : colW 8037 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 133 + lv) = Specie.Machines.StateRail.orderL (bits lv) (Specie.Machines.SigState.xnode PZ kpx leaf sibs bits idx lv) (sibs lv) := by
      funext i
      show col (8037 + i.val) _ _ _ _ = _
      rw [in_lo _ _ i.isLt, p56, hbit lv hlv]
      have a0 : colW 8006 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 133 + lv) i = Specie.Machines.SigState.xnode PZ kpx leaf sibs bits idx lv i := congrFun hnode i
      have a : col (8006 + i.val) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 133 + lv) = Specie.Machines.SigState.xnode PZ kpx leaf sibs bits idx lv i := a0
      have b : fr (g * 256 + 133 + lv) (8018 + i.val) = sibs lv i := congrFun hs i
      rw [a, b]; unfold Specie.Machines.StateRail.orderL; ring
    have inhi : colW 8049 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 133 + lv) = Specie.Machines.StateRail.orderR (bits lv) (Specie.Machines.SigState.xnode PZ kpx leaf sibs bits idx lv) (sibs lv) := by
      funext i
      show col (8049 + i.val) _ _ _ _ = _
      rw [in_hi _ _ i.isLt, p56, hbit lv hlv]
      have a0 : colW 8006 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 133 + lv) i = Specie.Machines.SigState.xnode PZ kpx leaf sibs bits idx lv i := congrFun hnode i
      have a : col (8006 + i.val) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 133 + lv) = Specie.Machines.SigState.xnode PZ kpx leaf sibs bits idx lv i := a0
      have b : fr (g * 256 + 133 + lv) (8018 + i.val) = sibs lv i := congrFun hs i
      rw [a, b]; unfold Specie.Machines.StateRail.orderR; ring
    have tw := treeCells_eq fr (Specie.Machines.LayoutJoint.ppAll segs h n) (g * 256 + 133 + lv) kpx lv (idx lv) p60 (hid lv hlv) (hkpx lv hlv)
    have c1 : cellsW fr 8252 (g * 256 + 133 + lv) = PZ (Specie.Machines.StateRail.orderL (bits lv) (Specie.Machines.SigState.xnode PZ kpx leaf sibs bits idx lv) (sibs lv))
        (Specie.Machines.StateRail.orderR (bits lv) (Specie.Machines.SigState.xnode PZ kpx leaf sibs bits idx lv) (sibs lv)) := by
      show (fun i : Fin 12 => fr (g * 256 + 133 + lv) (8252 + i.val)) = _
      rw [hipm lv hlv, inlo, inhi]
    rw [hopm lv hlv, c1, tw]
    rfl
  intro lv
  induction lv with
  | zero =>
    intro _
    have hn0 : colW 8006 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 133 + 0) = leaf := by
      funext i
      show col (8006 + i.val) _ _ _ (g * 256 + 133 + 0) = _
      rw [show g * 256 + 133 + 0 = (g * 256 + 132) + 1 by omega, node_next _ _ i.isLt]
      have a : Specie.Machines.LayoutJoint.ppAll segs h n (g * 256 + 132) 59 = 0 := by rw [pp59_val, if_neg]; rintro ⟨-, h1, -⟩; omega
      have b : Specie.Machines.LayoutJoint.ppAll segs h n (g * 256 + 132) 61 = 1 := by rw [pp61_val, if_pos ⟨hlt _ (by omega), by omega⟩]
      rw [a, b]
      have := congrFun hL i
      simp only [zero_mul, one_mul, zero_add, add_zero, sub_self] at *
      rw [← this]
    exact ⟨hn0, opm 0 (by omega) hn0⟩
  | succ lv ih =>
    intro hlv
    have ih' := ih (by omega)
    have hn : colW 8006 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 133 + (lv + 1)) = Specie.Machines.SigState.xnode PZ kpx leaf sibs bits idx (lv + 1) := by
      funext i
      show col (8006 + i.val) _ _ _ (g * 256 + 133 + (lv + 1)) = _
      rw [show g * 256 + 133 + (lv + 1) = (g * 256 + 133 + lv) + 1 by omega, node_next _ _ i.isLt]
      have a : Specie.Machines.LayoutJoint.ppAll segs h n (g * 256 + 133 + lv) 59 = 1 := by rw [pp59_val, if_pos ⟨(by have := hlt (133 + lv) (by omega); omega), by omega, by omega⟩]
      have b : Specie.Machines.LayoutJoint.ppAll segs h n (g * 256 + 133 + lv) 61 = 0 := by rw [pp61_val, if_neg]; rintro ⟨-, h1⟩; omega
      rw [a, b]
      have e : fr (g * 256 + 133 + lv) (8467 + i.val) = Specie.Machines.SigState.xnode PZ kpx leaf sibs bits idx (lv + 1) i := congrFun ih'.2 i
      rw [e]; ring
    exact ⟨hn, opm (lv + 1) hlv hn⟩

end Specie.Block.BatchSig.Levels


set_option maxRecDepth 100000

set_option maxHeartbeats 4000000

namespace Specie.Block.BatchSig.RootAndWelds

open Specie.Poseidon2 Specie.Machines.ColBuilder Specie.Block.BatchMsg.Sponge Specie.Block.BatchMsg.SetDigest Specie.Block.BatchMsg.GroupMessage Specie.Block.BatchSig.ChainSteps Specie.Block.BatchSig.EndsFold Specie.Block.BatchSig.RootSetDigest Specie.Block.BatchSig.Levels
open Specie.Machines.SigLanes Specie.Protocol.SigVerifyInst Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Machines.LockAuth

variable {segs h n : Nat} {s : SelData} {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row}

theorem sib_cell (r i : Nat) (hi : i < 12) : frOf (witOf s) wired r (8018 + i) = s.dXM_SIB r i := by interval_cases i <;> rfl
theorem kpx_cell (r j : Nat) (hj : j < 4) : frOf (witOf s) wired r (8033 + j) = s.dXM_KPX r j := by interval_cases j <;> rfl

/-- The auth-row facts the witness record gives at one level of one group. -/
theorem auth_row (sigs : List SigWitness) (hSib : s.dXM_SIB = xmSib sigs) (hBit : s.pXM_BIT = xmBit sigs)
    (hPidx : s.dXM_PIDX = xmPidx sigs) (hKpx : s.dXM_KPX = xmKpx sigs)
    (g lv : Nat) (hlv : lv ≤ 15) (sg : SigWitness) (hg : sigs[g]? = some sg) :
    frOf (witOf s) wired (g * 256 + 133 + lv) 8030 = Specie.Machines.IndexWalk.bitOf sg.leafIndex lv
    ∧ cellsW (frOf (witOf s) wired) 8018 (g * 256 + 133 + lv) = (fun k => if h : k < 16 then sg.sibs ⟨k, h⟩ else ZERO) lv
    ∧ frOf (witOf s) wired (g * 256 + 133 + lv) 8032 = Specie.Machines.IndexWalk.idxOf sg.leafIndex lv
    ∧ (∀ j : Fin 4, frOf (witOf s) wired (g * 256 + 133 + lv) (8033 + j.val) = sg.kpx j) := by
  have hm : (g * 256 + 133 + lv) % 256 = 133 + lv := by omega
  have hsa : sigAt sigs (g * 256 + 133 + lv) = sg := by
    unfold Specie.Machines.SigLanes.sigAt Specie.Machines.SigLanes.GROUP
    rw [show (g * 256 + 133 + lv) / 256 = g by omega, List.getD_eq_getElem?_getD, hg]; rfl
  have ha : isAuth (g * 256 + 133 + lv) = true := by unfold isAuth; simp [GROUP, CHAINS, XH] <;> first | omega | (apply decide_eq_true; omega)
  have hl : level (g * 256 + 133 + lv) = lv := by unfold level GROUP CHAINS; omega
  have hlv16 : lv < 16 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : frOf (witOf s) wired (g * 256 + 133 + lv) 8030 = if s.pXM_BIT (g * 256 + 133 + lv) then 1 else 0 := rfl
    rw [e, hBit]
    unfold xmBit; rw [ha, hsa, hl]
    unfold Specie.Machines.IndexWalk.bitOf
    rcases Int.emod_two_eq_zero_or_one (sg.leafIndex / 2 ^ lv) with h0 | h1
    · simp [h0]
    · simp [h1]
  · funext i
    unfold cellsW
    rw [sib_cell _ _ i.isLt, hSib]
    unfold xmSib; rw [ha, hsa, hl]
    simp [hlv16, Specie.Gen.PubOfBlock.lb, i.isLt]
  · have e : frOf (witOf s) wired (g * 256 + 133 + lv) 8032 = s.dXM_PIDX (g * 256 + 133 + lv) := rfl
    rw [e, hPidx]
    unfold xmPidx; rw [ha, hsa, hl]
    simp [Specie.Machines.IndexWalk.idxOf]
  · intro j
    rw [kpx_cell _ _ j.isLt, hKpx]
    unfold xmKpx; rw [ha, hsa]
    simp [j.isLt]

/-- Faithfulness of the eight batch permutations on every real row. -/
structure BatchFaith (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (N : Nat) : Prop where
  c1 : ∀ r, r < N → (fun i : Fin 12 => fr r (6406 + i.val)) = PZ (cellsW fr 6203 r) (tweakCells fr pp r (dg fr r))
  c2 : ∀ r, r < N → (fun i : Fin 12 => fr r (6621 + i.val)) = PZ (cellsW fr 6406 r) (tweakCells fr pp r (dg fr r + 1))
  c3 : ∀ r, r < N → (fun i : Fin 12 => fr r (6836 + i.val)) = PZ (cellsW fr 6621 r) (tweakCells fr pp r (dg fr r + 2))
  en : ∀ r, r < N → (fun i : Fin 12 => fr r (7082 + i.val)) = PZ (colW 6874 fr pp pub r) (colW 6862 fr pp pub r)
  pk : ∀ r, r < N → (fun i : Fin 12 => fr r (7981 + i.val)) = PZ (cellsW fr 7082 r) (pkCells fr r)
  ip : ∀ r, r < N → (fun i : Fin 12 => fr r (8252 + i.val)) = PZ (colW 8037 fr pp pub r) (colW 8049 fr pp pub r)
  op : ∀ r, r < N → (fun i : Fin 12 => fr r (8467 + i.val)) = PZ (cellsW fr 8252 r) (treeCells fr pp r)
  rs : ∀ r, r < N → (fun i : Fin 12 => fr r (8694 + i.val)) = PZ (colW 8491 fr pp pub r) (cellsW fr 8467 r)

/-- For a real group, the last auth row's outer-permutation output is the signature's XMSS root. -/
theorem group_root (sigs : List SigWitness) (hD0 : s.pMB_D0 = mbD0 sigs) (hD1 : s.pMB_D1 = mbD1 sigs)
    (hA0 : s.dMB_A0 = mbA0 sigs) (hKPW : s.dMB_KPW = mbKPW sigs)
    (hSib : s.dXM_SIB = xmSib sigs) (hBit : s.pXM_BIT = xmBit sigs) (hPidx : s.dXM_PIDX = xmPidx sigs) (hKpx : s.dXM_KPX = xmKpx sigs)
    (F : BatchFaith (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (n * 256))
    (g : Nat) (hgn : g < n) (sg : SigWitness) (hg : sigs[g]? = some sg) (owner mm : Word)
    (hv : VerifyReconstructed PZ owner mm sg) :
    (fun i : Fin 12 => frOf (witOf s) wired (g * 256 + 148) (8467 + i.val)) = owner := by
  have hlt : ∀ l, l < 256 → g * 256 + l < n * 256 := fun l hl => by
    have : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hgn
    rw [Nat.succ_mul] at this; omega
  have hd : ∀ i, i < 133 → 0 ≤ sg.digits i ∧ sg.digits i ≤ 3 := hv.2.2.1
  have hE : ∀ l, l < 133 → colW 6862 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + l) = endsOf PZ sg l := fun l hl =>
    endpoint_row sigs hD0 hD1 hA0 hKPW g l hgn hl sg hg hd (F.c1 _ (hlt l (by omega))) (F.c2 _ (hlt l (by omega))) (F.c3 _ (hlt l (by omega)))
  have hends : ∀ l, l < 133 → (fun i : Fin 12 => frOf (witOf s) wired (g * 256 + l) (7082 + i.val))
      = PZ (colW 6874 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + l)) (colW 6862 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + l)) :=
    fun l hl => F.en _ (hlt l (by omega))
  have hsa : sigAt sigs (g * 256 + 132) = sg := by
    unfold Specie.Machines.SigLanes.sigAt Specie.Machines.SigLanes.GROUP
    rw [show (g * 256 + 132) / 256 = g by omega, List.getD_eq_getElem?_getD, hg]; rfl
  have hch : isChain (g * 256 + 132) = true := by unfold isChain; simp [GROUP, CHAINS] <;> first | omega | (apply decide_eq_true; omega)
  have hkp : ∀ j : Fin 5, frOf (witOf s) wired (g * 256 + 132) (6886 + j.val) = sg.kp j := by
    intro j
    rw [kpw_cell _ _ j.isLt, hKPW]
    unfold mbKPW; rw [if_pos hch, hsa, dif_pos j.isLt]
  have hL := cpk_out (pub := pub) (segs := segs) (h := h) sg g hgn hE hends (F.pk _ (hlt 132 (by omega))) hkp
  have hX := xmss_levels (fr := frOf (witOf s) wired) (pub := pub) (segs := segs) (h := h) (n := n) sg.kpx
    (PZ (efoldOf PZ sg 132) (Specie.Machines.WotsChainEndpoint.pkTweakOf sg.kp)) (fun k => if h : k < 16 then sg.sibs ⟨k, h⟩ else ZERO)
    (Specie.Machines.IndexWalk.bitOf sg.leafIndex) (Specie.Machines.IndexWalk.idxOf sg.leafIndex) g hgn hL
    (fun lv hlv => (auth_row sigs hSib hBit hPidx hKpx g lv hlv sg hg).1)
    (fun lv hlv => (auth_row sigs hSib hBit hPidx hKpx g lv hlv sg hg).2.1)
    (fun lv hlv => (auth_row sigs hSib hBit hPidx hKpx g lv hlv sg hg).2.2.1)
    (fun lv hlv => (auth_row sigs hSib hBit hPidx hKpx g lv hlv sg hg).2.2.2)
    (fun lv hlv => F.ip (g * 256 + 133 + lv) (by have := hlt (133 + lv) (by omega); omega))
    (fun lv hlv => F.op (g * 256 + 133 + lv) (by have := hlt (133 + lv) (by omega); omega))
  have h15 := (hX 15 (by omega)).2
  rw [show g * 256 + 133 + 15 = g * 256 + 148 by omega] at h15
  rw [h15]
  exact hv.2.2.2.2.2.symm

theorem ir_val148 (sigs : List SigWitness) (hIR : s.pMB_IS_REAL = isReal sigs) (g : Nat) :
    frOf (witOf s) wired (g * 256 + 148) 8005 = if g < sigs.length then 1 else 0 := by
  have e : frOf (witOf s) wired (g * 256 + 148) 8005 = if s.pMB_IS_REAL (g * 256 + 148) then 1 else 0 := rfl
  rw [e, hIR]
  unfold isReal Specie.Machines.SigLanes.GROUP
  rw [show (g * 256 + 148) / 256 = g by omega]
  by_cases hg : g < sigs.length <;> simp [hg]

/-- At the bind row the gated root-set digest is the fold of the coins' owners, one per input. -/
theorem sig_weld {Sig : Type} (Q : Specie.Protocol.Params) (height : Int) (H : Specie.Protocol.Prim) (b : Specie.Protocol.Body Sig) (sw : Sig → SigWitness)
    (hn : 1 ≤ n) (hK : (sigsOf sw b).length ≤ n)
    (hD0 : s.pMB_D0 = mbD0 (sigsOf sw b)) (hD1 : s.pMB_D1 = mbD1 (sigsOf sw b)) (hIR : s.pMB_IS_REAL = isReal (sigsOf sw b))
    (hA0 : s.dMB_A0 = mbA0 (sigsOf sw b)) (hKPW : s.dMB_KPW = mbKPW (sigsOf sw b))
    (hSib : s.dXM_SIB = xmSib (sigsOf sw b)) (hBit : s.pXM_BIT = xmBit (sigsOf sw b)) (hPidx : s.dXM_PIDX = xmPidx (sigsOf sw b)) (hKpx : s.dXM_KPX = xmKpx (sigsOf sw b))
    (F : BatchFaith (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (n * 256))
    (hauth : ∀ tx ∈ b.txs, ∀ i ∈ tx.inputs, VerifyReconstructed PZ i.coin.owner (Specie.Protocol.message Q height H tx) (sw i.sig))
    (hpub : ∀ k (hk : k < 12), pub (54 + k) = Specie.Gen.PubOfBlock.lb ((Specie.Gen.PubOfBlock.deleteOwners b).foldl PZ ZERO) k)
    (k : Nat) (hk : k < 12) (r : Nat) (hr : Specie.Machines.LayoutJoint.ppAll segs h n r 62 = 1) :
    frOf (witOf s) wired r 8005 * frOf (witOf s) wired r (8694 + k)
      + (1 - frOf (witOf s) wired r 8005) * col (8491 + k) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = pub (54 + k) := by
  have hr' : r = (n - 1) * 256 + 148 := by
    have := hr; rw [pp62_val] at this; by_contra hne; rw [if_neg hne] at this; exact absurd this (by norm_num)
  subst hr'
  set sigs := Specie.Machines.SigLanes.sigsOf sw b with hsigs
  set fr := frOf (witOf s) wired with hfr
  let ir : Nat → Int := fun g => if g < sigs.length then 1 else 0
  let m : Nat → Word := fun g => fun i : Fin 12 => fr (g * 256 + 148) (8467 + i.val)
  have hpr : ∀ g, g < sigs.length → ∃ tx ∈ b.txs, ∃ i ∈ tx.inputs, sigs[g]? = some (sw i.sig) ∧ (Specie.Block.BatchMsg.Welds.pairs b)[g]? = some (tx, i) := by
    intro g hg
    have hg' : g < (Specie.Block.BatchMsg.Welds.pairs b).length := by rw [hsigs, Specie.Block.BatchMsg.Welds.sigsOf_eq, List.length_map] at hg; exact hg
    obtain ⟨⟨tx, i⟩, hp⟩ : ∃ p, (Specie.Block.BatchMsg.Welds.pairs b)[g]? = some p := ⟨_, List.getElem?_eq_getElem hg'⟩
    have hmem := List.mem_of_getElem? hp
    unfold Specie.Block.BatchMsg.Welds.pairs at hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨tx', htx', hi'⟩ := hmem
    rw [List.mem_map] at hi'
    obtain ⟨i', hi'', heq⟩ := hi'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    refine ⟨_, htx', _, hi'', ?_, hp⟩
    rw [hsigs, Specie.Block.BatchMsg.Welds.sigsOf_eq]; simp [hp]
  have hmg : ∀ g, g < sigs.length → ∃ tx i, (Specie.Block.BatchMsg.Welds.pairs b)[g]? = some (tx, i) ∧ m g = i.coin.owner := by
    intro g hg
    obtain ⟨tx, htx, i, hi, hsg, hp⟩ := hpr g hg
    exact ⟨tx, i, hp, group_root sigs hD0 hD1 hA0 hKPW hSib hBit hPidx hKpx F g (by omega) (sw i.sig) hsg i.coin.owner _ (hauth tx htx i hi)⟩
  have hlist : (List.range sigs.length).map m = (Specie.Block.BatchMsg.Welds.pairs b).map (fun p => p.2.coin.owner) := by
    apply List.ext_getElem
    · simp [hsigs, Specie.Block.BatchMsg.Welds.sigsOf_eq]
    · intro g h1 h2
      simp only [List.getElem_map, List.getElem_range]
      obtain ⟨tx, i, hp, hm⟩ := hmg g (by simpa using h1)
      rw [List.getElem?_eq_getElem (by simpa [hsigs, Specie.Block.BatchMsg.Welds.sigsOf_eq] using h1)] at hp
      simp only [Option.some.injEq] at hp
      rw [hm, hp]
  have hrsd : ∀ g, g < n → (fun i : Fin 12 => fr (g * 256 + 148) (8694 + i.val))
      = PZ (rsdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 148)) (m g) := by
    intro g hg
    have hlt : g * 256 + 148 < n * 256 := by
      have : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hg
      rw [Nat.succ_mul] at this; omega
    exact F.rs _ hlt
  have hirv : ∀ g, g < n → fr (g * 256 + 148) 8005 = ir g := fun g _ => ir_val148 sigs hIR g
  have hbv : ∀ g, g < n → ir g = 0 ∨ ir g = 1 := fun g _ => by
    by_cases h : g < sigs.length <;> simp [ir, h]
  have W := rsd_weld ir m hn hirv hbv hrsd k hk
  rw [W, hpub k hk]
  have F2 := Specie.Block.BatchMsg.Welds.foldMsg_real m sigs.length n hK
  have : foldMsg ir m n = foldMsg (fun g => if g < sigs.length then 1 else 0) m n := rfl
  rw [this, F2, hlist]
  have hdo : Specie.Gen.PubOfBlock.deleteOwners b = (Specie.Block.BatchMsg.Welds.pairs b).map (fun p => p.2.coin.owner) := by
    unfold Specie.Gen.PubOfBlock.deleteOwners Specie.Block.BatchMsg.Welds.pairs
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro tx _
    simp [List.map_map, Function.comp_def]
  rw [hdo]
  simp [Specie.Gen.PubOfBlock.lb, hk]

end Specie.Block.BatchSig.RootAndWelds

