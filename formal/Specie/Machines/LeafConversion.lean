import Specie.Machines.FieldCollision
import Specie.Protocol.ExecLink
import Specie.Block.BlockComposition
import Mathlib.Tactic

/-!
Converts Specie.Protocol.ExecLink.LeafCollision into a field-level compression collision.
LeafCollision says that at some position the trace's op leaf and the wire's op leaf are equal
outputs of the compression P on different inputs. About thirty theorems take its negation as a
hypothesis. Here it yields a CompressionCollisionAt on named preimages, so the hypothesis follows
from an assumption about the compression alone, given canonicality of the four inputs.
Trace side (derived from AIR gates): the op type needs booleanity of its seven selectors; the
other limbs are canonical cells. Wire side (explicit hypotheses, none discharged here): (a) tx
count below p - 1; (b) slots below 2^30, from the decoder's index-range check rather than the
circular ValidTx.slots_in_range; (c) canonical matured words, which needs a body-to-ring equality
whose in-corpus supplier itself depends on no_leaf_collision. Proved conditional on these.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.LeafConversion

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.FieldCollision Specie.Protocol
open Specie.Layout Specie.Protocol.ExecLink

variable {t : Trace} {P : Word → Word → Word}

/-- The op-type sum lies in [0, 16], hence is canonical, given selector booleanity. -/
theorem opType_canon {segs h : Nat} (B : Specie.Machines.LiftCore.Bools t) (L : Layout segs h t.pp)
    (r : Nat) (hr : r < t.T) : Canon (Specie.Machines.OpDigest.opType t r) := by
  have h1 := B.b 2955 (by decide) r hr
  have h2 := B.b 4608 (by decide) r hr
  have h3 := B.b 2969 (by decide) r hr
  have h4 := B.b 4374 (by decide) r hr
  have h5 := B.b 4375 (by decide) r hr
  have h6 := B.b 4376 (by decide) r hr
  have h7 : t.pp r 6 = 0 ∨ t.pp r 6 = 1 := by
    rw [L.scb]; split <;> simp
  simp only [Specie.Machines.OpDigest.opType, Canon]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6 <;>
    rcases h7 with h7 | h7 <;> rw [h1, h2, h3, h4, h5, h6, h7] <;> constructor <;> norm_num

/-- The trace's leaf left input is canonical in every limb. -/
theorem opWord_canon {segs h : Nat} (C : Specie.Machines.LiftCore.CanonCells t) (B : Specie.Machines.LiftCore.Bools t)
    (L : Layout segs h t.pp) (r : Nat) (hr : r < t.T) : ∀ i, Canon (Specie.Machines.OpDigest.opWord t r i) := by
  intro i
  simp only [Specie.Machines.OpDigest.opWord]
  split
  · exact opType_canon B L r hr
  · split
    · exact C.main r 4373
    · split
      · exact C.main r 5389
      · split
        · exact C.main r 5390
        · split
          · exact C.main r 6056
          · split
            · exact C.main r 6057
            · exact ⟨le_refl 0, by norm_num⟩

/-- The wire's leaf left input is canonical, given the range bounds on txi and slot. -/
theorem specWord_canon {s : OpSpec} (hop : s.op ≤ 5) (htxi : s.txi < 2130706433)
    (hslot : s.slot < 1073741824) (hgross : s.gross < 4294967296) : ∀ i, Canon (specWord s i) := by
  intro i
  simp only [specWord, w, Canon]
  split
  · exact ⟨by positivity, by exact_mod_cast lt_of_le_of_lt hop (by norm_num)⟩
  · split
    · exact ⟨by positivity, by exact_mod_cast htxi⟩
    · split
      · refine ⟨by positivity, ?_⟩
        have : s.slot % 65536 < 65536 := Nat.mod_lt _ (by norm_num)
        exact_mod_cast lt_trans this (by norm_num)
      · split
        · refine ⟨by positivity, ?_⟩
          have : s.slot / 65536 < 16384 := Nat.div_lt_of_lt_mul (by omega)
          exact_mod_cast lt_trans this (by norm_num)
        · split
          · exact ⟨by positivity, by exact_mod_cast lt_trans (Nat.mod_lt s.gross (by decide : 0 < 65536)) (by decide : 65536 < 2130706433)⟩
          · split
            · exact ⟨by positivity, by exact_mod_cast (show s.gross / 65536 < 2130706433 by omega)⟩
            · exact ⟨le_refl 0, by norm_num⟩

/-- Every spec's op is a literal at most 5. -/
theorem opSpecs_op_le {H : Prim} {b : Body Sig} : ∀ s ∈ opSpecs H b, s.op ≤ 5 := by
  intro s hs
  simp only [opSpecs, List.mem_append, List.mem_map, List.mem_flatMap] at hs
  rcases hs with (⟨m, _, rfl⟩ | ⟨k, _, hk⟩) | ⟨r, _, rfl⟩
  · norm_num
  · revert hk
    cases h : b.txs[k]? with
    | none => intro hk; simp at hk
    | some tx =>
      intro hk
      simp only [txSpecs, List.mem_append, List.mem_map] at hk
      rcases hk with (⟨inp, _, rfl⟩ | ⟨o, _, rfl⟩) | hb
      · norm_num
      · norm_num
      · cases hkind : tx.kind <;> rw [hkind] at hb <;> simp at hb <;>
          (try rcases hb with rfl) <;> norm_num
  · norm_num

theorem opSpecs_gross_lt {H : Prim} {b : Body Sig} (bounds : ∀ r ∈ b.releases, r.gross ≤ 4294967295) :
    ∀ s ∈ opSpecs H b, s.gross < 4294967296 := by
  intro s hs
  simp only [opSpecs, List.mem_append, List.mem_map, List.mem_flatMap] at hs
  rcases hs with (⟨m, _, rfl⟩ | ⟨k, _, hk⟩) | ⟨r, hr, rfl⟩
  · norm_num
  · revert hk
    cases h : b.txs[k]? with
    | none => intro hk; simp at hk
    | some tx =>
      intro hk
      simp only [txSpecs, List.mem_append, List.mem_map] at hk
      rcases hk with (⟨inp, _, rfl⟩ | ⟨o, _, rfl⟩) | hb
      · norm_num
      · norm_num
      · cases hkind : tx.kind <;> rw [hkind] at hb <;> simp at hb <;>
          (try rcases hb with rfl) <;> norm_num
  · change r.gross.toNat < 4294967296
    have := bounds r hr
    omega

/-- Every spec's txi is below p, given the tx-count bound (a). -/
theorem opSpecs_txi_lt {H : Prim} {b : Body Sig} (htx : b.txs.length < 2130706432) :
    ∀ s ∈ opSpecs H b, s.txi < 2130706433 := by
  intro s hs
  simp only [opSpecs, List.mem_append, List.mem_map, List.mem_flatMap] at hs
  rcases hs with (⟨m, _, rfl⟩ | ⟨k, hk, hks⟩) | ⟨r, _, rfl⟩
  · norm_num
  · have hkl : k < b.txs.length := by simpa using hk
    revert hks
    cases h : b.txs[k]? with
    | none => intro hks; simp at hks
    | some tx =>
      intro hks
      simp only [txSpecs, List.mem_append, List.mem_map] at hks
      rcases hks with (⟨inp, _, rfl⟩ | ⟨o, _, rfl⟩) | hb
      · simp only; omega
      · simp only; omega
      · cases hkind : tx.kind <;> rw [hkind] at hb <;> simp at hb <;>
          (try rcases hb with rfl) <;> simp only <;> omega
  · simp only; omega

/-- Every spec's right operand is canonical, given canonical matured words (c). -/
theorem opSpecs_right_canon {H : Prim} {b : Body Sig} (hP : H.P = PZ)
    (hmat : ∀ m ∈ b.matured, ∀ i, Canon (m.1 i)) :
    ∀ s ∈ opSpecs H b, ∀ i, Canon (s.right i) := by
  intro s hs
  simp only [opSpecs, List.mem_append, List.mem_map, List.mem_flatMap] at hs
  rcases hs with (⟨m, hm, rfl⟩ | ⟨k, _, hks⟩) | ⟨r, _, rfl⟩
  · exact hmat m hm
  · revert hks
    cases h : b.txs[k]? with
    | none => intro hks; simp at hks
    | some tx =>
      intro hks
      simp only [txSpecs, List.mem_append, List.mem_map] at hks
      rcases hks with (⟨inp, _, rfl⟩ | ⟨o, _, rfl⟩) | hb
      · intro i; simp only [commit, hP]; exact pz_canon _ _ i
      · intro i; simp only [commit, hP]; exact pz_canon _ _ i
      · cases hkind : tx.kind <;> rw [hkind] at hb <;> simp at hb
        · rcases hb with ⟨_, _, rfl⟩ | _ <;> intro i <;> simp only [hP] <;> exact pz_canon _ _ i
        · rcases hb with ⟨_, rfl⟩ | _ <;> intro i <;> simp only [hP] <;> exact pz_canon _ _ i
  · intro i; simp only [hP]; exact pz_canon _ _ i

/-- Matured words are canonical given the body-to-ring equality hmat; that premise stays open. -/
theorem matured_word_canon {H : Prim} {b : Body Sig} {coins : Specie.Block.BlockComposition.RingCoins}
    {ring : RingModel.RingM} {ht : Int} (hP : H.P = PZ)
    (inv : Specie.Block.BlockComposition.RingInv H coins ring)
    (d : Nat) (hmat : b.matured.map (·.1) = RingModel.ringPopM d ring ht) :
    ∀ m ∈ b.matured, ∀ i, Canon (m.1 i) := by
  intro m hm i
  have hmem : m.1 ∈ RingModel.ringPopM d ring ht := by
    rw [← hmat]; exact List.mem_map_of_mem hm
  obtain ⟨he, _, _⟩ := inv.shape (RingModel.slotOf d ht)
  simp only [RingModel.ringPopM, he, List.mem_map] at hmem
  obtain ⟨c, _, hc⟩ := hmem
  rw [← hc]
  simp only [commit, hP]
  exact pz_canon _ _ i

/-- The gated op rows are below t.T. -/
theorem opRows_lt (r : Nat) (hr : r ≤ t.T) : ∀ q ∈ opRows t r, q < t.T := by
  induction r with
  | zero => intro q hq; simp [opRows] at hq
  | succ k ih =>
    intro q hq
    simp only [opRows, List.mem_append] at hq
    rcases hq with hq | hq
    · exact ih (by omega) q hq
    · by_cases hg : Specie.Machines.OpDigest.opGate t k = 0
      · simp [hg] at hq
      · simp only [if_neg hg, List.mem_singleton] at hq; omega

/-- A LeafCollision yields a compression collision between the trace's and the wire's op words. -/
theorem leaf_compression_collision {segs h : Nat} {H : Prim} {b : Body Sig}
    (C : Specie.Machines.LiftCore.CanonCells t) (B : Specie.Machines.LiftCore.Bools t) (L : Layout segs h t.pp)
    (hPZ : P = PZ) (hP : H.P = P) (hT : 1 ≤ t.T)
    (htx : b.txs.length < 2130706432)
    (hslots : ∀ s ∈ opSpecs H b, s.slot < 1073741824)
    (hgross : ∀ r ∈ b.releases, r.gross ≤ 4294967295)
    (hmat : ∀ m ∈ b.matured, ∀ i, Canon (m.1 i))
    (hc : LeafCollision t P H b) :
    ∃ i, ∃ h1 : i < (opRows t (t.T - 1)).length, ∃ h2 : i < (opSpecs H b).length,
      CompressionCollisionAt
        (Specie.Machines.OpDigest.opWord t (opRows t (t.T - 1))[i]) (word t (opRows t (t.T - 1))[i] 1018)
        (specWord (opSpecs H b)[i]) (opSpecs H b)[i].right := by
  obtain ⟨i, h1, h2, hne, heq⟩ := hc
  subst hPZ
  refine ⟨i, h1, h2, ?_⟩
  have hrow : (opRows t (t.T - 1))[i] < t.T :=
    opRows_lt (t.T - 1) (by omega) _ (List.getElem_mem h1)
  have hmem : (opSpecs H b)[i] ∈ opSpecs H b := List.getElem_mem h2
  exact pair_collision (opWord_canon C B L _ hrow) (fun j => C.main _ _)
    (specWord_canon (opSpecs_op_le _ hmem) (opSpecs_txi_lt htx _ hmem) (hslots _ hmem) (opSpecs_gross_lt hgross _ hmem))
    (opSpecs_right_canon (by rw [hP]) hmat _ hmem) hne heq

/-- This block's op leaves exhibit no compression collision at any common index. -/
def NoLeafFieldCollision (t : Trace) (H : Prim) (b : Body Sig) : Prop :=
  ¬ ∃ i, ∃ h1 : i < (opRows t (t.T - 1)).length, ∃ h2 : i < (opSpecs H b).length,
      CompressionCollisionAt
        (Specie.Machines.OpDigest.opWord t (opRows t (t.T - 1))[i]) (word t (opRows t (t.T - 1))[i] 1018)
        (specWord (opSpecs H b)[i]) (opSpecs H b)[i].right

/-- No field-level collision event implies no LeafCollision, given obligations (a), (b), (c). -/
theorem no_leaf_collision_of_no_field_event {segs h : Nat} {H : Prim} {b : Body Sig}
    (C : Specie.Machines.LiftCore.CanonCells t) (B : Specie.Machines.LiftCore.Bools t) (L : Layout segs h t.pp)
    (hPZ : P = PZ) (hP : H.P = P) (hT : 1 ≤ t.T)
    (htx : b.txs.length < 2130706432)
    (hslots : ∀ s ∈ opSpecs H b, s.slot < 1073741824)
    (hgross : ∀ r ∈ b.releases, r.gross ≤ 4294967295)
    (hmat : ∀ m ∈ b.matured, ∀ i, Canon (m.1 i))
    (hno : NoLeafFieldCollision t H b) :
    ¬ LeafCollision t P H b := fun hc =>
  hno (leaf_compression_collision C B L hPZ hP hT htx hslots hgross hmat hc)

/-- Op words and right operands match the wire specs component-wise, from no field-level collision. -/
theorem op_components_of_no_field_event {segs h : Nat} {H : Prim} {b : Body Sig}
    (C : Specie.Machines.LiftCore.CanonCells t) (B : Specie.Machines.LiftCore.Bools t) (L : Layout segs h t.pp)
    (hPZ : P = PZ) (hP : H.P = P) (hT : 1 ≤ t.T)
    (htx : b.txs.length < 2130706432)
    (hslots : ∀ s ∈ opSpecs H b, s.slot < 1073741824)
    (hgross : ∀ r ∈ b.releases, r.gross ≤ 4294967295)
    (hmat : ∀ m ∈ b.matured, ∀ i, Canon (m.1 i))
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b)
    (hno : NoLeafFieldCollision t H b) :
    (opRows t (t.T - 1)).length = (opSpecs H b).length
    ∧ ∀ i (h1 : i < (opRows t (t.T - 1)).length) (h2 : i < (opSpecs H b).length),
        Specie.Machines.OpDigest.opWord t (opRows t (t.T - 1))[i] = specWord (opSpecs H b)[i]
        ∧ word t (opRows t (t.T - 1))[i] 1018 = (opSpecs H b)[i].right :=
  op_components H hP b hlink
    (no_leaf_collision_of_no_field_event C B L hPZ hP hT htx hslots hgross hmat hno)

end Specie.Machines.LeafConversion
