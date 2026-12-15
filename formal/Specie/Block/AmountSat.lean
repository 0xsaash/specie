import Specie.Machines.DigestMR
import Specie.Machines.GateLedger
import Specie.Machines.CoinCorr

/-!
Shows that the two Amount gates hold on the constructed block trace.

At a non-register segment start the AIR requires the two amount limbs (INO[0], INO[1]) to equal
the sums of their 16 range bits, so each limb must be below 2^16. The trace builder defines those
bits, so each gate reduces to a bound on the limb. INO[0] is amount % 2^16 for any amount;
INO[1] is amount / 2^16 and is below 2^16 exactly when the amount is below 2^32.
The 32-bit bound on every coin amount in the body supplies that last fact.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.AmountSat

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.CoinCorr

theorem forall₂_and {α β : Type} {R S : α → β → Prop} {l1 : List α} {l2 : List β}
    (h1 : List.Forall₂ R l1 l2) (h2 : List.Forall₂ S l1 l2) : List.Forall₂ (fun a b => R a b ∧ S a b) l1 l2 := by
  induction h1 with
  | nil => exact List.Forall₂.nil
  | cons hr _ ih =>
    cases h2 with
    | cons hs h2' => exact List.Forall₂.cons ⟨hr, hs⟩ (ih h2')

/-- Every segment's coin amount, off the register segments, is a number in [0, 2^32). -/
def AmtR (oc : Option (Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word)) (a : OpSpec) : Prop :=
  match oc with
  | none => True
  | some (aw, _, _) => a.op ≠ 5 → ∃ amt, aw = amountWord amt ∧ 0 ≤ amt ∧ amt ≤ 4294967295

theorem amtR_tx (k : Nat) (tx : Tx Sig) (H : Prim) (hin : ∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295)
    (hout : ∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295)
    (hlock : ∀ a cid mc, tx.kind = .lock a cid mc → 0 ≤ a ∧ a ≤ 4294967295) :
    List.Forall₂ AmtR
      (tx.inputs.map (fun i => some (amountWord i.coin.amount, i.coin.owner, i.coin.salt))
        ++ (tx.outputs.map (fun o => some (amountWord o.coin.amount, o.coin.owner, o.coin.salt))
        ++ (match tx.kind with
            | .spend => []
            | .lock a cid mc => [some (amountWord a, mc, cid.chainId)]
            | .register cid _ => [some (cid, cid, Specie.Machines.LockAuth.ZERO)])))
      (txSpecs H k tx) := by
  unfold txSpecs
  simp only [List.append_assoc]
  refine List.rel_append ?_ (List.rel_append ?_ ?_)
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 (fun i hi => ?_)
    exact fun _ => ⟨_, rfl, (hin i hi).1, (hin i hi).2⟩
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 (fun o ho => ?_)
    exact fun _ => ⟨_, rfl, (hout o ho).1, (hout o ho).2⟩
  · cases hk : tx.kind with
    | spend => exact List.Forall₂.nil
    | lock a cid mc => exact List.Forall₂.cons (fun _ => ⟨a, rfl, (hlock a cid mc hk).1, (hlock a cid mc hk).2⟩) List.Forall₂.nil
    | register cid p => exact List.Forall₂.cons (fun h => absurd rfl h) List.Forall₂.nil

theorem amtR_all (H : Prim) (b : Body Sig) (hcb : ∀ c ∈ b.coinbase, 0 ≤ c.amount ∧ c.amount ≤ 4294967295)
    (htx : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx →
      (∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295) ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295)
      ∧ (∀ a cid mc, tx.kind = .lock a cid mc → 0 ≤ a ∧ a ≤ 4294967295))
    (hrel : ∀ r ∈ b.releases, 0 ≤ (releaseCoin H r).amount ∧ (releaseCoin H r).amount ≤ 4294967295) :
    List.Forall₂ AmtR (commitCoins H b) (segSpecsOf H b) := by
  unfold commitCoins segSpecsOf opSpecs
  simp only [List.append_assoc]
  refine List.rel_append ?_ (List.rel_append ?_ (List.rel_append ?_ ?_))
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 (fun c hc => ?_)
    exact fun _ => ⟨_, rfl, (hcb c hc).1, (hcb c hc).2⟩
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 (fun m _ => ?_)
    simp [AmtR]
  · refine forall₂_flatMap _ _ _ (fun k hk => ?_)
    cases hkk : b.txs[k]? with
    | none => exact List.Forall₂.nil
    | some tx =>
      obtain ⟨h1, h2, h3⟩ := htx k tx hkk
      exact amtR_tx (k + 1) tx H h1 h2 h3
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 (fun r hr => ?_)
    exact fun _ => ⟨_, rfl, (hrel r hr).1, (hrel r hr).2⟩

theorem forall₂_getElem_left {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β} (hf : List.Forall₂ R l1 l2) :
    ∀ (j : Nat) (x : α), l1[j]? = some x → ∃ a, l2[j]? = some a ∧ R x a := by
  induction hf with
  | nil => intro j x hx; simp at hx
  | cons hr _ ih =>
    intro j x hx
    cases j with
    | zero => simp at hx; subst hx; exact ⟨_, by simp, hr⟩
    | succ j => obtain ⟨a, ha, hra⟩ := ih j x (by simpa using hx); exact ⟨a, by simpa using ha, hra⟩

open Specie.Machines.DigestSpend in
/-- The INO amount limbs at a segment start are two 16-bit numbers, off register segments. -/
theorem ino_amount_lanes {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : Specie.Gen.WitnessBool.SelData}
    {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}
    (F : RecFacts H b T segs h n s wired pub rest)
    (hR : List.Forall₂ AmtR (commitCoins H b) (segSpecsOf H b))
    (hmatR : ∀ (j : Nat) (a : OpSpec), (segSpecsOf H b)[j]? = some a → a.op = 2 →
      0 ≤ rest (j * h) 0 ∧ rest (j * h) 0 < 65536 ∧ 0 ≤ rest (j * h) 1 ∧ rest (j * h) 1 < 65536)
    (j : Nat) (hnreg : ∀ a, (segSpecsOf H b)[j]? = some a → a.op ≠ 5) :
    (0 ≤ (Specie.Gen.WitnessBool.witOf s).INO (j * h) 0 ∧ (Specie.Gen.WitnessBool.witOf s).INO (j * h) 0 < 65536) ∧ (0 ≤ (Specie.Gen.WitnessBool.witOf s).INO (j * h) 1 ∧ (Specie.Gen.WitnessBool.witOf s).INO (j * h) 1 < 65536) := by
  have hh := F.hh
  have hm0 : j * h % h = 0 := Nat.mul_mod_left j h
  have hd0 : j * h / h = j := Nat.mul_div_cancel j (by omega)
  have e0 := F.hI (j * h) 0 (by omega)
  have e1 := F.hI (j * h) 1 (by omega)
  rw [e0, e1]
  cases hc : (commitCoins H b)[j]? with
  | none => simp [inoOf, hd0, hm0, hc]
  | some oc =>
    obtain ⟨a, ha, hra⟩ := forall₂_getElem_left hR j oc hc
    have hnr := hnreg a ha
    cases oc with
    | none =>
      have h2 : a.op = 2 := by
        obtain ⟨oc', hc', hcr⟩ := Specie.Machines.CoinCorr.corr_at H b j a ha
        rw [hc] at hc'; cases hc'; simpa [Specie.Machines.CoinCorr.CR] using hcr
      obtain ⟨a1, a2, a3, a4⟩ := hmatR j a ha h2
      simp [inoOf, hd0, hm0, hc, a1, a2, a3, a4]
    | some t3 =>
      obtain ⟨aw, ow, sl⟩ := t3
      obtain ⟨amt, hamt, h0, h1⟩ := hra hnr
      subst hamt
      simp only [inoOf, hd0, hm0, hc]
      simp [wlimb, amountWord, w, lo16, hi16]
      omega

theorem col_unb4376 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4376 fr pp pub r = fr r 4376 := Specie.Machines.HbOf.col_unbuilt _ _ _ _ _ (by omega) (by decide +kernel)

/-- Algebraic core of both gates: a bit-sum limb under a selector is below 2^16. -/
theorem gate_alg (p0 R x : Int) (hp : p0 = 0 ∨ p0 = 1) (hR : R = 0 ∨ R = 1) (hx : p0 = 1 → R = 0 → 0 ≤ x ∧ x < 65536) :
    p0 * (1 - R) * (x - ((((((((((((((((0 + ((p0 * (1 - R)) * ((x / 1) % 2)) * 1) + ((p0 * (1 - R)) * ((x / 2) % 2)) * 2) + ((p0 * (1 - R)) * ((x / 4) % 2)) * 4) + ((p0 * (1 - R)) * ((x / 8) % 2)) * 8) + ((p0 * (1 - R)) * ((x / 16) % 2)) * 16) + ((p0 * (1 - R)) * ((x / 32) % 2)) * 32) + ((p0 * (1 - R)) * ((x / 64) % 2)) * 64) + ((p0 * (1 - R)) * ((x / 128) % 2)) * 128) + ((p0 * (1 - R)) * ((x / 256) % 2)) * 256) + ((p0 * (1 - R)) * ((x / 512) % 2)) * 512) + ((p0 * (1 - R)) * ((x / 1024) % 2)) * 1024) + ((p0 * (1 - R)) * ((x / 2048) % 2)) * 2048) + ((p0 * (1 - R)) * ((x / 4096) % 2)) * 4096) + ((p0 * (1 - R)) * ((x / 8192) % 2)) * 8192) + ((p0 * (1 - R)) * ((x / 16384) % 2)) * 16384) + ((p0 * (1 - R)) * ((x / 32768) % 2)) * 32768)) = 0 := by
  rcases hp with rfl | rfl
  · simp
  · rcases hR with rfl | rfl
    · obtain ⟨h0, h1⟩ := hx rfl rfl
      have : x - ((((((((((((((((0 + ((1 * (1 - 0)) * ((x / 1) % 2)) * 1) + ((1 * (1 - 0)) * ((x / 2) % 2)) * 2) + ((1 * (1 - 0)) * ((x / 4) % 2)) * 4) + ((1 * (1 - 0)) * ((x / 8) % 2)) * 8) + ((1 * (1 - 0)) * ((x / 16) % 2)) * 16) + ((1 * (1 - 0)) * ((x / 32) % 2)) * 32) + ((1 * (1 - 0)) * ((x / 64) % 2)) * 64) + ((1 * (1 - 0)) * ((x / 128) % 2)) * 128) + ((1 * (1 - 0)) * ((x / 256) % 2)) * 256) + ((1 * (1 - 0)) * ((x / 512) % 2)) * 512) + ((1 * (1 - 0)) * ((x / 1024) % 2)) * 1024) + ((1 * (1 - 0)) * ((x / 2048) % 2)) * 2048) + ((1 * (1 - 0)) * ((x / 4096) % 2)) * 4096) + ((1 * (1 - 0)) * ((x / 8192) % 2)) * 8192) + ((1 * (1 - 0)) * ((x / 16384) % 2)) * 16384) + ((1 * (1 - 0)) * ((x / 32768) % 2)) * 32768) = 0 := by omega
      simp only [sub_zero, one_mul, mul_one] at this ⊢
      rw [this]
    · simp

theorem amt_col_0_0 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2887 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 0 / 1) % 2) := rfl

theorem amt_col_0_1 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2888 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 0 / 2) % 2) := rfl

theorem amt_col_0_2 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2889 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 0 / 4) % 2) := rfl

theorem amt_col_0_3 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2890 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 0 / 8) % 2) := rfl

theorem amt_col_0_4 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2891 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 0 / 16) % 2) := rfl

theorem amt_col_0_5 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2892 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 0 / 32) % 2) := rfl

theorem amt_col_0_6 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2893 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 0 / 64) % 2) := rfl

theorem amt_col_0_7 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2894 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 0 / 128) % 2) := rfl

theorem amt_col_0_8 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2895 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 0 / 256) % 2) := rfl

theorem amt_col_0_9 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2896 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 0 / 512) % 2) := rfl

theorem amt_col_0_10 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2897 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 0 / 1024) % 2) := rfl

theorem amt_col_0_11 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2898 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 0 / 2048) % 2) := rfl

theorem amt_col_0_12 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2899 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 0 / 4096) % 2) := rfl

theorem amt_col_0_13 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2900 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 0 / 8192) % 2) := rfl

theorem amt_col_0_14 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2901 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 0 / 16384) % 2) := rfl

theorem amt_col_0_15 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2902 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 0 / 32768) % 2) := rfl

theorem amt_col_1_0 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2903 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 1 / 1) % 2) := rfl

theorem amt_col_1_1 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2904 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 1 / 2) % 2) := rfl

theorem amt_col_1_2 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2905 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 1 / 4) % 2) := rfl

theorem amt_col_1_3 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2906 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 1 / 8) % 2) := rfl

theorem amt_col_1_4 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2907 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 1 / 16) % 2) := rfl

theorem amt_col_1_5 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2908 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 1 / 32) % 2) := rfl

theorem amt_col_1_6 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2909 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 1 / 64) % 2) := rfl

theorem amt_col_1_7 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2910 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 1 / 128) % 2) := rfl

theorem amt_col_1_8 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2911 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 1 / 256) % 2) := rfl

theorem amt_col_1_9 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2912 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 1 / 512) % 2) := rfl

theorem amt_col_1_10 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2913 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 1 / 1024) % 2) := rfl

theorem amt_col_1_11 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2914 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 1 / 2048) % 2) := rfl

theorem amt_col_1_12 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2915 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 1 / 4096) % 2) := rfl

theorem amt_col_1_13 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2916 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 1 / 8192) % 2) := rfl

theorem amt_col_1_14 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2917 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 1 / 16384) % 2) := rfl

theorem amt_col_1_15 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2918 fr pp pub r = pp r 0 * (1 - fr r 4376) * ((fr r 1 / 32768) % 2) := rfl

theorem amt_col_lane0 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) : Specie.Machines.ColBuilder.col 0 fr pp pub r = fr r 0 := rfl

theorem amt_col_lane1 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) : Specie.Machines.ColBuilder.col 1 fr pp pub r = fr r 1 := rfl

/-- Both Amount gates are satisfied on the constructed trace. -/
theorem amount_sat {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : Specie.Gen.WitnessBool.SelData}
    {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}
    (F : Specie.Machines.DigestSpend.RecFacts H b T segs h n s wired pub rest)
    (hR : List.Forall₂ AmtR (commitCoins H b) (segSpecsOf H b))
    (hmatR : ∀ (j : Nat) (a : OpSpec), (segSpecsOf H b)[j]? = some a → a.op = 2 →
      0 ≤ rest (j * h) 0 ∧ rest (j * h) 0 < 65536 ∧ 0 ≤ rest (j * h) 1 ∧ rest (j * h) 1 < 65536) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Machines.GateLedger.residual_amount_gates := by
  have hh := F.hh
  have key : ∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 0 = 1 → (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 4376 = 0 →
      (0 ≤ (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 0 ∧ (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 0 < 65536) ∧ (0 ≤ (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 1 ∧ (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 1 < 65536) := by
    intro r hp0 h4376
    rw [Specie.Machines.EnvOf.pp_0] at hp0
    have hc : r < segs * h ∧ r % h = 0 := by
      by_contra hn; simp [hn] at hp0
    obtain ⟨hlt, hm⟩ := hc
    obtain ⟨j, rfl⟩ : ∃ j, r = j * h := ⟨r / h, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)).symm⟩
    have hnreg : ∀ a, (segSpecsOf H b)[j]? = some a → a.op ≠ 5 := by
      intro a ha h5
      have hot := Specie.Machines.DigestSpend.ot_seg (H := H) (b := b) (h := h) j 0 (by omega) a ha
      obtain ⟨-, -, -, -, hG, -⟩ := F.hp
      have hot' : otOf (segSpecsOf H b) h (j * h + 0) = some 5 := by rw [hot, h5]
      have h1 : (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (j * h) 4376 = 1 := by
        rw [Specie.Machines.CommitAtWitness.frOf_flag76]
        show (if s.pSREGW (j * h) then (1 : Int) else 0) = _
        rw [hG]
        have : otOf (segSpecsOf H b) h (j * h) = some 5 := by simpa using hot'
        simp [this]
      omega
    have := ino_amount_lanes F hR hmatR j hnreg
    rw [Specie.Machines.CommitAtWitness.frOf_ino _ _ _ 0 (by omega) (by omega), Specie.Machines.CommitAtWitness.frOf_ino _ _ _ 1 (by omega) (by omega)]
    exact this
  have hp0 : ∀ r, (Specie.Machines.LayoutJoint.ppAll segs h n) r 0 = 0 ∨ (Specie.Machines.LayoutJoint.ppAll segs h n) r 0 = 1 := fun r => by rw [Specie.Machines.EnvOf.pp_0]; split_ifs <;> simp
  have hr4 : ∀ r, (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 4376 = 0 ∨ (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 4376 = 1 := fun r => by
    rw [Specie.Machines.CommitAtWitness.frOf_flag76]
    show (if s.pSREGW r then (1 : Int) else 0) = 0 ∨ (if s.pSREGW r then (1 : Int) else 0) = 1
    split_ifs <;> simp
  intro g hg
  simp only [Specie.Machines.GateLedger.residual_amount_gates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · intro r hr
    have mc : ∀ c, (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c = Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r := fun c => rfl
    simp only [Specie.Extracted.Amount.ogc0, mc]
    rw [amt_col_0_0, amt_col_0_1, amt_col_0_2, amt_col_0_3, amt_col_0_4, amt_col_0_5, amt_col_0_6, amt_col_0_7, amt_col_0_8, amt_col_0_9, amt_col_0_10, amt_col_0_11, amt_col_0_12, amt_col_0_13, amt_col_0_14, amt_col_0_15]
    have e0 := amt_col_lane0 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
    rw [col_unb4376, e0]
    have hpp : (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).pp r 0 = (Specie.Machines.LayoutJoint.ppAll segs h n) r 0 := rfl
    rw [hpp]
    have hk := key r
    have hP := hp0 r
    have hRr := hr4 r
    generalize (Specie.Machines.LayoutJoint.ppAll segs h n) r 0 = p0 at *
    generalize (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 4376 = R at *
    generalize (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 0 = x at *
    rcases hP with p | p <;> rcases hRr with u | u
    · subst p; simp
    · subst p; simp
    · subst p; subst u
      obtain ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩ := hk rfl rfl
      simp only [sub_zero, one_mul, mul_one]
      omega
    · subst u; simp

  · intro r hr
    have mc : ∀ c, (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c = Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r := fun c => rfl
    simp only [Specie.Extracted.Amount.ogc1, mc]
    rw [amt_col_1_0, amt_col_1_1, amt_col_1_2, amt_col_1_3, amt_col_1_4, amt_col_1_5, amt_col_1_6, amt_col_1_7, amt_col_1_8, amt_col_1_9, amt_col_1_10, amt_col_1_11, amt_col_1_12, amt_col_1_13, amt_col_1_14, amt_col_1_15]
    have e1 := amt_col_lane1 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
    rw [col_unb4376, e1]
    have hpp : (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).pp r 0 = (Specie.Machines.LayoutJoint.ppAll segs h n) r 0 := rfl
    rw [hpp]
    have hk := key r
    have hP := hp0 r
    have hRr := hr4 r
    generalize (Specie.Machines.LayoutJoint.ppAll segs h n) r 0 = p0 at *
    generalize (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 4376 = R at *
    generalize (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) r 1 = x at *
    rcases hP with p | p <;> rcases hRr with u | u
    · subst p; simp
    · subst p; simp
    · subst p; subst u
      obtain ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩ := hk rfl rfl
      simp only [sub_zero, one_mul, mul_one]
      omega
    · subst u; simp


end Specie.Block.AmountSat
