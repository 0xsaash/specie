import Specie.Gen.PubOfBlock
import Specie.Machines.FieldCollision
import Specie.Block.ConsRows
import Specie.Machines.Merkle

/-!
Proves that a block's public values are canonical (`Specie.Gen.PubOfBlock.PubCanon`).
Canonical means every limb of every public word lies in the field, below 2130706433. The proof
combines range facts on the block with the premises that name the remaining values, and builds on
limb-level canonicity of the hash, commitment and Merkle-root words.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.PubCanonProof

open Specie.Protocol Specie.Gen.PubOfBlock Specie.Poseidon2 Specie.Machines.FieldCollision Specie.Machines.LockAuth

variable {Sig : Type}

/-- A word is canonical on every limb (`lb` reads 0 past the width). -/
def CW (W : Word) : Prop := ∀ i, 0 ≤ lb W i ∧ lb W i < 2130706433

theorem cw_of_canon (W : Word) (h : ∀ i, Canon (W i)) : CW W := by
  intro i
  unfold lb
  split_ifs with hi
  · exact h ⟨i, hi⟩
  · exact ⟨le_refl _, by norm_num⟩

theorem cw_zero : CW ZERO := cw_of_canon _ zero_canon

theorem cw_pz (a b : Word) : CW (PZ a b) := cw_of_canon _ (pz_canon a b)

theorem cw_fold (l : List Word) : CW (l.foldl PZ ZERO) :=
  cw_of_canon _ (fun i => foldl_canon l ZERO zero_canon i)

theorem cw_foldP (H : Prim) (hHP : ∀ x y, H.P x y = PZ x y) (l : List Word) : CW (l.foldl H.P ZERO) := by
  have : H.P = PZ := funext fun x => funext fun y => hHP x y
  rw [this]; exact cw_fold l

theorem cw_commit (H : Prim) (hHP : ∀ x y, H.P x y = PZ x y) (c : Coin) : CW (commit H c) := by
  unfold commit; simp only [hHP]; exact cw_pz _ _

theorem sub_succ_eq (P : Word → Word → Word) (st : Nat → Word) (D base : Nat) :
    Specie.Machines.Merkle.sub P st (D + 1) base = P (Specie.Machines.Merkle.sub P st D base) (Specie.Machines.Merkle.sub P st D (base + 2 ^ D)) := by
  rw [Specie.Machines.Merkle.sub]

theorem cw_merkle (st : Nat → Word) : CW (Specie.Machines.Merkle.merkle PZ 30 st) := by
  unfold Specie.Machines.Merkle.merkle
  rw [show (30 : Nat) = 29 + 1 from rfl, sub_succ_eq]
  exact cw_pz _ _

theorem lo16_range (x : Int) : 0 ≤ lo16 x ∧ lo16 x < 65536 := by
  unfold lo16; exact ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩

theorem hi16_range (x : Int) (h0 : 0 ≤ x) (h1 : x < 65536 * 2130706433) : 0 ≤ hi16 x ∧ hi16 x < 2130706433 := by
  unfold hi16; constructor <;> omega

theorem hi16_u32 (x : Int) (h0 : 0 ≤ x) (h1 : x ≤ 4294967295) : 0 ≤ hi16 x ∧ hi16 x ≤ 65535 := by
  unfold hi16; constructor <;> omega

theorem lo16_u32 (x : Int) : 0 ≤ lo16 x ∧ lo16 x ≤ 65535 := by
  have := lo16_range x; omega

theorem sum_map_le {α : Type} (f : α → Int) (c : α → Nat) (M : Int) (hM : 0 ≤ M) :
    ∀ l : List α, (∀ x ∈ l, 0 ≤ f x ∧ f x ≤ M * (c x : Int)) → 0 ≤ (l.map f).sum ∧ (l.map f).sum ≤ M * ((l.map c).sum : Nat) := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x l ih =>
    intro hl
    have h1 := hl x (by simp)
    have h2 := ih (fun y hy => hl y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.cast_add, mul_add]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem pubCanon_of (H : Prim) (parent hdr : Header) (b : Body Sig) (A : PubAux)
    (hHP : ∀ x y, H.P x y = PZ x y)
    (hr0 : CW parent.stateRoot) (hr1 : CW hdr.stateRoot)
    (hem : 0 ≤ H.emission hdr.height ∧ H.emission hdr.height < 65536 * 2130706433)
    (hamt : ∀ tx ∈ b.txs, (∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295)
      ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295)
      ∧ (0 ≤ lockAmount tx.kind ∧ lockAmount tx.kind ≤ 4294967295))
    (hcnt : (b.txs.map (fun tx => tx.inputs.length + tx.outputs.length + 1)).sum ≤ 16382)
    (hmat : ∀ m ∈ b.matured, CW m.1)
    (hh : 0 ≤ hdr.height ∧ hdr.height ≤ 4294967295)
    (hbf : 0 ≤ hdr.baseFee ∧ hdr.baseFee ≤ 4294967295) (hpbf : 0 ≤ parent.baseFee ∧ parent.baseFee ≤ 4294967295)
    (hpl : 0 ≤ H.payloadLen b.words ∧ H.payloadLen b.words < 2130706433)
    (hld : 0 ≤ H.blockLoad b.coinbase.length (totalInputs b) (totalOutputs b) (countKind b 2) (countKind b 3) b.releases.length
      ∧ H.blockLoad b.coinbase.length (totalInputs b) (totalOutputs b) (countKind b 2) (countKind b 3) b.releases.length < 2130706433)
    (hA1 : CW A.msgDigest) (hA2 : CW A.feeDigest) (hA3 : CW A.bridgeOpDigest)
    (hA4 : 0 ≤ A.parentPayloadLen ∧ A.parentPayloadLen < 2130706433) (hA5 : 0 ≤ A.parentLoad ∧ A.parentLoad < 2130706433)
    (hA6 : ∀ i, 0 ≤ A.network i ∧ A.network i < 2130706433) :
    PubCanon (pubValsOf H parent hdr b A) := by
  have hcm : ∀ tx ∈ b.txs, 0 ≤ lockAmount tx.kind ∧ lockAmount tx.kind ≤ 4294967295 := fun tx ht => (hamt tx ht).2.2
  have bigp : (65535 : Int) * 8191 < 2130706433 := by norm_num
  have hper : ∀ (f : Tx Sig → Int), (∀ tx ∈ b.txs, 0 ≤ f tx ∧ f tx ≤ 65535 * ((tx.inputs.length + tx.outputs.length + 1 : Nat) : Int)) →
      0 ≤ (b.txs.map f).sum ∧ (b.txs.map f).sum < 2130706433 := by
    intro f hf
    have := sum_map_le f (fun tx => tx.inputs.length + tx.outputs.length + 1) 65535 (by norm_num) b.txs hf
    have h2 : (65535 : Int) * (((b.txs.map (fun tx => tx.inputs.length + tx.outputs.length + 1)).sum : Nat) : Int) ≤ 65535 * 16382 := by
      have : (((b.txs.map (fun tx => tx.inputs.length + tx.outputs.length + 1)).sum : Nat) : Int) ≤ 16382 := by exact_mod_cast hcnt
      linarith
    constructor <;> linarith [this.1, this.2]
  have inLo := hper (fun tx => (tx.inputs.map (fun i => lo16 i.coin.amount)).sum) (fun tx ht => by
    beta_reduce; push_cast
    have := Specie.Block.ConsRows.sum_bound (fun i : Input Sig => lo16 i.coin.amount) 65535 (by norm_num) tx.inputs (fun x hx => lo16_u32 _)
    refine ⟨this.1, ?_⟩
    have h0 : (0 : Int) ≤ tx.inputs.length := by positivity
    nlinarith [this.2, h0, (Nat.cast_nonneg tx.outputs.length : (0 : Int) ≤ tx.outputs.length)])
  have inHi := hper (fun tx => (tx.inputs.map (fun i => hi16 i.coin.amount)).sum) (fun tx ht => by
    beta_reduce; push_cast
    have := Specie.Block.ConsRows.sum_bound (fun i : Input Sig => hi16 i.coin.amount) 65535 (by norm_num) tx.inputs (fun x hx => hi16_u32 _ (((hamt tx ht).1 x hx).1) (((hamt tx ht).1 x hx).2))
    refine ⟨this.1, ?_⟩
    nlinarith [this.2, (Nat.cast_nonneg tx.outputs.length : (0 : Int) ≤ tx.outputs.length)])
  have outLo := hper (fun tx => (tx.outputs.map (fun o => lo16 o.coin.amount)).sum + lo16 (lockAmount tx.kind)) (fun tx ht => by
    beta_reduce; push_cast
    have := Specie.Block.ConsRows.sum_bound (fun o : Output => lo16 o.coin.amount) 65535 (by norm_num) tx.outputs (fun x hx => lo16_u32 _)
    have hl := lo16_u32 (lockAmount tx.kind)
    constructor
    · linarith [this.1, hl.1]
    · push_cast
      nlinarith [this.2, hl.2, (Nat.cast_nonneg tx.inputs.length : (0 : Int) ≤ tx.inputs.length)])
  have outHi := hper (fun tx => (tx.outputs.map (fun o => hi16 o.coin.amount)).sum + hi16 (lockAmount tx.kind)) (fun tx ht => by
    beta_reduce; push_cast
    have := Specie.Block.ConsRows.sum_bound (fun o : Output => hi16 o.coin.amount) 65535 (by norm_num) tx.outputs (fun x hx => hi16_u32 _ (((hamt tx ht).2.1 x hx).1) (((hamt tx ht).2.1 x hx).2))
    have hl := hi16_u32 _ (hcm tx ht).1 (hcm tx ht).2
    constructor
    · linarith [this.1, hl.1]
    · push_cast
      nlinarith [this.2, hl.2, (Nat.cast_nonneg tx.inputs.length : (0 : Int) ≤ tx.inputs.length)])
  refine ⟨hr0, hr1, ?_, ?_, ?_, inLo, inHi, outLo, outHi, cw_foldP H hHP _, cw_foldP H hHP _, ?_, hA1, ?_, hA2, ?_, ?_, ?_, hA3, ?_, ?_, ?_, ?_, hpl, hld, ?_, hA4, hA5, hA6⟩
  · have := lo16_range (H.emission hdr.height)
    exact ⟨this.1, by have := this.2; show lo16 _ < _; omega⟩
  · exact hi16_range _ hem.1 hem.2
  · show CW (match b.coinbase with | c :: _ => commit H c | [] => ZERO)
    cases b.coinbase with
    | nil => exact cw_zero
    | cons c _ => exact cw_commit H hHP c
  · show CW (firstSpentCin H b)
    unfold firstSpentCin
    cases b.txs.findSome? (fun tx => tx.inputs.head?) with
    | none => exact cw_zero
    | some i => exact cw_commit H hHP _
  · intro i
    have e : (pubValsOf H parent hdr b A).baseFee i = if i = 0 then lo16 hdr.baseFee else if i = 1 then hi16 hdr.baseFee else 0 := rfl
    rw [e]
    split_ifs
    · have := lo16_range hdr.baseFee; exact ⟨this.1, by omega⟩
    · have := hi16_u32 _ hbf.1 hbf.2; exact ⟨this.1, by omega⟩
    · exact ⟨le_refl _, by norm_num⟩
  · show CW (match b.matured with | m :: _ => m.1 | [] => ZERO)
    cases hm : b.matured with
    | nil => exact cw_zero
    | cons m _ => exact hmat m (by simp [hm])
  · show 0 ≤ lo16 hdr.height ∧ lo16 hdr.height < 2130706433
    have := lo16_range hdr.height; exact ⟨this.1, by omega⟩
  · show 0 ≤ hi16 hdr.height ∧ hi16 hdr.height < 2130706433
    have := hi16_u32 _ hh.1 hh.2; exact ⟨this.1, by omega⟩
  · show CW (match b.coinbase with | _ :: c :: _ => commit H c | _ => ZERO)
    cases hc : b.coinbase with
    | nil => exact cw_zero
    | cons c1 rest =>
      cases rest with
      | nil => exact cw_zero
      | cons c _ => exact cw_commit H hHP c
  · show 0 ≤ (if 2 ≤ b.coinbase.length then (1 : Int) else 0) ∧ (if 2 ≤ b.coinbase.length then (1 : Int) else 0) < 2130706433
    split_ifs <;> norm_num
  · show CW (match b.matured with | _ :: m :: _ => m.1 | _ => ZERO)
    cases hm : b.matured with
    | nil => exact cw_zero
    | cons m1 rest =>
      cases rest with
      | nil => exact cw_zero
      | cons m _ => exact hmat m (by simp [hm])
  · show 0 ≤ (if 2 ≤ b.matured.length then (1 : Int) else 0) ∧ (if 2 ≤ b.matured.length then (1 : Int) else 0) < 2130706433
    split_ifs <;> norm_num
  · intro i
    have e : (pubValsOf H parent hdr b A).parentBaseFee i = if i = 0 then lo16 parent.baseFee else if i = 1 then hi16 parent.baseFee else 0 := rfl
    rw [e]
    split_ifs
    · have := lo16_range parent.baseFee; exact ⟨this.1, by omega⟩
    · have := hi16_u32 _ hpbf.1 hpbf.2; exact ⟨this.1, by omega⟩
    · exact ⟨le_refl _, by norm_num⟩

end Specie.Block.PubCanonProof
