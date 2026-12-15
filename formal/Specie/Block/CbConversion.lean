import Specie.Machines.CommitConversion
import Specie.Machines.CoinbaseLink
import Mathlib.Tactic

/-!
Field-level conversion of the coinbase collision alternatives.
The coinbase ring assumptions compare words with integer distinctness, but the hash reduces
limbs mod p, so two words differing by p in one limb are distinct data with identical field
inputs. This module restates each coinbase collision event (pair, commit, hash, empty, overflow,
salt hit) as a genuine compression collision at the field level, so excluding it is meaningful.
The height word is not canonical (its limb can exceed p); the salt-hit conversion needs no bound
on it because its sparse-hit disjunct covers the case where the field images collapse.
CbRanges states the decoder obligations on the coinbase: amount bound, canonical owner, and a
canonical salt that the decoder constructs rather than reads from the wire.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Block.CbConversion

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.FieldCollision Specie.Protocol
open Specie.Machines.CoinbaseLink

variable {t : Trace} {P : Word → Word → Word} {H : Prim} {Sig : Type}


/-- A canonical limb that is nonzero has a nonzero field image. -/
theorem field_ne_zero_of_canon {x : Int} (hx : Canon x) (hne : x ≠ 0) : ((x : Int) : K) ≠ 0 := by
  intro h
  exact hne (int_of_canon_inj hx ⟨by norm_num, by norm_num⟩ (by simpa using h))

/-- Equal compressions with a field difference at one left lane give a compression collision. -/
theorem pair_collision_of_field_ne {a b c d : Word} {i : Nat} (hi : i < 12)
    (hne : ofWord a i ≠ ofWord c i) (heq : PZ a b = PZ c d) : CompressionCollisionAt a b c d := by
  refine ⟨⟨i, by omega, by simpa [packW, hi] using hne⟩, ?_⟩
  intro k hk
  have h := congrFun heq ⟨k, hk⟩
  simp only [PZ, compress] at h
  exact ZMod.val_injective _ (by exact_mod_cast h)

/-- Against the sparse height word, either the sparse case holds or the collision is genuine. -/
theorem heightWord_field_event {a b : Word} (ha : ∀ i, Canon (a i))
    (hx : HashCollision PZ a b (heightWord t) ZERO) :
    CompressionCollisionAt a b (heightWord t) ZERO ∨ (∀ i : Fin 12, 2 ≤ i.val → a i = 0) := by
  by_cases hsp : ∀ i : Fin 12, 2 ≤ i.val → a i = 0
  · exact Or.inr hsp
  · left
    push_neg at hsp
    obtain ⟨i, hi2, hiz⟩ := hsp
    refine pair_collision_of_field_ne i.isLt ?_ hx.2
    have hz : heightWord t i = 0 := by
      simp only [heightWord]; rw [if_neg (by omega)]
    simp only [ofWord, dif_pos i.isLt, hz]
    simpa using field_ne_zero_of_canon (ha i) hiz


/-- A salt hit is a sparse word or a genuine field compression collision, with no height bound. -/
theorem saltHit_field_events {c : Coin} (hPZ : P = PZ) (hP : H.P = P) (hs : SaltHit t P c) :
    CompressionCollisionAt (PZ (amountWord c.amount) c.owner) c.salt (heightWord t) ZERO
      ∨ ∀ i : Fin 12, 2 ≤ i.val → PZ (amountWord c.amount) c.owner i = 0 := by
  subst hPZ
  rcases hs with hhc | hsp
  · exact heightWord_field_event (fun i => pz_canon _ _ i) hhc
  · exact Or.inr hsp


/-- The coinbase pair collision converts to a field-level event unconditionally. -/
theorem cbPairCollision_field_events {b : Body Sig}
    (C : Specie.Machines.LiftCore.CanonCells t) (hPZ : P = PZ) (hP : H.P = P)
    (hc : CbPairCollision t P H b) :
    ∃ c0 c1 : Coin, b.coinbase = [c0, c1] ∧ t.pub_ 144 = 1
      ∧ CompressionCollisionAt (commit H c0) (commit H c1)
          (fun i : Fin 12 => t.pub_ (26 + i)) (fun i : Fin 12 => t.pub_ (132 + i)) := by
  obtain ⟨c0, c1, hcb, h144, heq, hne⟩ := hc
  subst hPZ
  refine ⟨c0, c1, hcb, h144, ?_⟩
  have hcan : ∀ c : Coin, ∀ i, Canon (commit H c i) := by
    intro c i; simp only [commit, hP]; exact pz_canon _ _ i
  exact pair_collision (hcan c0) (hcan c1) (fun i => C.pub _) (fun i => C.pub _) hne heq


/-- Decoder obligations on the coinbase: amount bound, canonical owner, canonical salt. -/
structure CbRanges {Sig : Type} (b : Body Sig) : Prop where
  cb_amount : ∀ (k : Nat) (c : Coin), b.coinbase[k]? = some c → 0 ≤ c.amount ∧ c.amount ≤ 4294967295
  cb_owner : ∀ (k : Nat) (c : Coin), b.coinbase[k]? = some c → ∀ i, Canon (c.owner i)
  cb_salt : ∀ (k : Nat) (c : Coin), b.coinbase[k]? = some c → ∀ i, Canon (c.salt i)

/-- A coinbase commit collision converts to an outer salt-layer or inner amount/owner collision. -/
theorem cbCommitCollision_field_events {h segs : Nat} {b : Body Sig}
    (C : Specie.Machines.LiftCore.CanonCells t) (hPZ : P = PZ) (hP : H.P = P)
    (R : CbRanges b) (hh : 2 ≤ h) (hTh : segs * h ≤ t.T)
    (hc : CbCommitCollision t P H h segs b) :
    ∃ (j : Nat) (k : Nat) (c : Coin),
      (j + 1) * h ≤ segs * h ∧ j * h + 1 < t.T ∧ b.coinbase[k]? = some c
      ∧ Specie.Machines.CommitConversion.OuterOrInner (word t (j * h) 0) (word t (j * h) 12) (word t (j * h + 1) 12)
          (amountWord c.amount) c.owner c.salt PZ := by
  obtain ⟨j, k, c, hj, hcb, heq, hne⟩ := hc
  subst hPZ
  refine ⟨j, k, c, hj, ?_, hcb, ?_⟩
  · have : j * h + h ≤ segs * h := by simpa [Nat.succ_mul] using hj
    omega
  have hPZ' : H.P = PZ := hP
  have hA : ∀ i, Canon (word t (j * h) 0 i) := fun i => C.main _ _
  have hB : ∀ i, Canon (word t (j * h) 12 i) := fun i => C.main _ _
  have hS : ∀ i, Canon (word t (j * h + 1) 12 i) := fun i => C.main _ _
  have hAm := R.cb_amount k c hcb
  have haw : ∀ i, Canon (amountWord c.amount i) :=
    Specie.Machines.CommitConversion.amountWord_canon hAm.1 hAm.2
  have how := R.cb_owner k c hcb
  have hsa := R.cb_salt k c hcb
  have houter : PZ (PZ (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)
      = PZ (PZ (amountWord c.amount) c.owner) c.salt := by
    rw [heq]; simp only [commit, hPZ']
  by_cases hinput : word t (j * h) 0 = amountWord c.amount ∧ word t (j * h) 12 = c.owner
  · obtain ⟨hA0, hB0⟩ := hinput
    have hSne : word t (j * h + 1) 12 ≠ c.salt := by
      rcases hne with h1 | h2 | h3 | h4
      · exact absurd (by rw [hPZ', hA0, hB0]) h1
      · exact absurd hB0 h2
      · exact absurd hA0 h3
      · exact h4
    exact Or.inl (pair_collision (fun i => pz_canon _ _ i) hS (fun i => pz_canon _ _ i) hsa
      (Or.inr hSne) houter)
  · have hne' : word t (j * h) 0 ≠ amountWord c.amount ∨ word t (j * h) 12 ≠ c.owner := by
      by_contra hc2; push_neg at hc2; exact hinput ⟨hc2.1, hc2.2⟩
    by_cases hin : PZ (word t (j * h) 0) (word t (j * h) 12) = PZ (amountWord c.amount) c.owner
    · exact Or.inr (pair_collision hA hB haw how hne' hin)
    · exact Or.inl (pair_collision (fun i => pz_canon _ _ i) hS (fun i => pz_canon _ _ i) hsa
        (Or.inl hin) houter)


/-- No coinbase segment and wire coin pair exhibits the two-level field collision. -/
def NoCbCommitFieldCollision (t : Trace) (H : Prim) (h segs : Nat) (b : Body Sig) : Prop :=
  ¬ ∃ (j : Nat) (k : Nat) (c : Coin),
      (j + 1) * h ≤ segs * h ∧ j * h + 1 < t.T ∧ b.coinbase[k]? = some c
      ∧ Specie.Machines.CommitConversion.OuterOrInner (word t (j * h) 0) (word t (j * h) 12) (word t (j * h + 1) 12)
          (amountWord c.amount) c.owner c.salt PZ

/-- Field-level exclusion plus the coinbase decoder obligations rule out a commit collision. -/
theorem no_cb_commit_collision_of_cb_ranges {h segs : Nat} {b : Body Sig}
    (C : Specie.Machines.LiftCore.CanonCells t) (hPZ : P = PZ) (hP : H.P = P)
    (R : CbRanges b) (hh : 2 ≤ h) (hTh : segs * h ≤ t.T)
    (hno : NoCbCommitFieldCollision t H h segs b) :
    ¬ CbCommitCollision t P H h segs b := by
  intro hc
  exact hno (cbCommitCollision_field_events C hPZ hP R hh hTh hc)


/-- Four canonical words with integer distinctness and equal compressions collide in the field. -/
theorem hashCollision_field_event {a b c d : Word}
    (ha : ∀ i, Canon (a i)) (hb : ∀ i, Canon (b i)) (hc : ∀ i, Canon (c i)) (hd : ∀ i, Canon (d i))
    (hx : HashCollision PZ a b c d) : CompressionCollisionAt a b c d :=
  pair_collision ha hb hc hd hx.1 hx.2

/-- Both lanes of a commitment list are canonical: each is a commitment or ZERO. -/
theorem lane_canon_map (H : Prim) (hP : H.P = PZ) (l : List Coin) :
    (∀ i, Canon (RingModel.lane0 (l.map (commit H)) i))
    ∧ (∀ i, Canon (RingModel.lane1 (l.map (commit H)) i)) := by
  have hcan : ∀ c : Coin, ∀ i, Canon (commit H c i) := by
    intro c i; simp only [commit, hP]; exact pz_canon _ _ i
  rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;>
    simp only [List.map_cons, List.map_nil, RingModel.lane0, RingModel.lane1] <;>
    exact ⟨fun i => by first | exact zero_canon i | exact hcan _ i,
           fun i => by first | exact zero_canon i | exact hcan _ i⟩

/-- Both lanes of the trace coinbase list are canonical: each is a public input or ZERO. -/
theorem lane_canon_trace (C : Specie.Machines.LiftCore.CanonCells t) :
    (∀ i, Canon (RingModel.lane0 (Specie.Machines.CoinbaseLink.traceCb t) i))
    ∧ (∀ i, Canon (RingModel.lane1 (Specie.Machines.CoinbaseLink.traceCb t) i)) := by
  unfold Specie.Machines.CoinbaseLink.traceCb
  split_ifs <;>
    simp only [RingModel.lane0, RingModel.lane1] <;>
    exact ⟨fun i => by first | exact zero_canon i | exact C.pub _,
           fun i => by first | exact zero_canon i | exact C.pub _⟩

/-- Field-level form of the coinbase hash event. -/
def CbFieldEvent (t : Trace) (H : Prim) (b : Body Sig) : Prop :=
  CompressionCollisionAt
    (RingModel.lane0 (b.coinbase.map (commit H))) (RingModel.lane1 (b.coinbase.map (commit H)))
    (RingModel.lane0 (Specie.Machines.CoinbaseLink.traceCb t)) (RingModel.lane1 (Specie.Machines.CoinbaseLink.traceCb t))
  ∨ (∃ c ∈ b.coinbase, commit H c = ZERO)
  ∨ (∃ w ∈ Specie.Machines.CoinbaseLink.traceCb t, w = ZERO)

/-- The coinbase hash event converts to a field event, given the coinbase decoder obligations. -/
theorem cbHashEvent_field_events {b : Body Sig}
    (C : Specie.Machines.LiftCore.CanonCells t) (hPZ : P = PZ) (hP : H.P = P)
    (R : CbRanges b) (hx : CbHashEvent t P H b) : CbFieldEvent t H b := by
  subst hPZ
  obtain ⟨hw0, hw1⟩ := lane_canon_map H hP b.coinbase
  obtain ⟨hy0, hy1⟩ := lane_canon_trace (t := t) C
  rcases hx with hcol | hz | hz
  · exact Or.inl (hashCollision_field_event hw0 hw1 hy0 hy1 hcol)
  · exact Or.inr (Or.inl hz)
  · exact Or.inr (Or.inr hz)

/-- A ring leaf of commitments is canonical. -/
theorem leafOf_canon (hP : H.P = PZ) (l : List Coin) :
    ∀ i, Canon (RingModel.leafOf PZ (l.map (commit H)) i) := by
  intro i; rw [RingModel.leafOf_lanes]; exact pz_canon _ _ i

/-- Field-level form of coinbase overflow: the coinbase has more coins than ring lanes. -/
def CbOverflowFieldEvent (t : Trace) (H : Prim) (b : Body Sig) : Prop :=
  RingModel.ringLanes < b.coinbase.length

/-- The overflow event converts to its field form trivially, as they are the same statement. -/
theorem cbOverflowEvent_field_events {b : Body Sig}
    (C : Specie.Machines.LiftCore.CanonCells t) (hPZ : P = PZ) (hP : H.P = P)
    (hx : CbOverflowEvent t P H b) : CbOverflowFieldEvent t H b := hx

/-- A compression output equal to the zero word is a zero preimage at that pair. -/
theorem zeroPreimage_of_pz_zero {a b : Word} (h : PZ a b = ZERO) : ZeroPreimageAt a b := by
  intro i hi
  have hv : (permute (packW (ofWord a) (ofWord b)) i).val = 0 := by
    have := congrFun h ⟨i, hi⟩
    simp only [PZ, compress, ZERO] at this
    exact_mod_cast this
  exact ZMod.val_injective _ (by simpa using hv)

theorem cbEmptyEvent_field_events {b : Body Sig} (hPZ : P = PZ)
    (hw26 : (fun i : Fin 12 => t.pub_ (26 + i)) = PZ (PZ (word t 0 0) (word t 0 12)) (word t 1 12))
    (hx : CbEmptyEvent t P H b) : b.coinbase = [] := hx

end Specie.Block.CbConversion



