import Specie.Block.LockExecBinding
import Specie.Machines.BridgeOpFold
import Specie.Machines.BridgeLockAgg
import Specie.Machines.FieldCollision
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Body-free binding of a lock segment's operation to the bridge aggregate.
The aggregate folds the same operation as the trace: same transaction-index field of the op word and
the same pair, where the pair is `P aWord mint` and the mint commits the credited opening whose
chain id is the credited registry entry's key. `A.txIndex` is a transaction index, `j` a segment
index; the relation is between `A.txIndex` and the op word's own index field, never `j`.
Three collision layers are named: outer fold, op/pair, and the innermost pair (equal pair hashes
do not give equal preimages). Each converts to a field-level compression collision.
The capstone `lock_segment_attested` combines amount bound, op-list position and aggregate binding.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.LockBridgeBinding

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Machines.LockAuth Specie.Protocol Specie.Machines.BridgeLockAgg Specie.AuthModP Specie.Machines.LiftCore Specie.Layout

variable {t : Trace} {P : Word → Word → Word}

/-- Block and aggregate op digests agree while the folded operations differ. -/
def AggPairCollision (P : Word → Word → Word) (t : Trace) (r0 : Nat) (A : LockAgg) : Prop :=
  (P ZERO (P (Specie.Machines.OpDigest.opWord t r0) (word t r0 1018)) = P ZERO (P (aggOpWord A.txIndex) A.pair)
      ∧ P (Specie.Machines.OpDigest.opWord t r0) (word t r0 1018) ≠ P (aggOpWord A.txIndex) A.pair)
  ∨ (P (Specie.Machines.OpDigest.opWord t r0) (word t r0 1018) = P (aggOpWord A.txIndex) A.pair
      ∧ (Specie.Machines.OpDigest.opWord t r0 ≠ aggOpWord A.txIndex ∨ word t r0 1018 ≠ A.pair))

/-- The aggregate folds the same op word and pair as the trace, or a collision. -/
theorem aggregate_processes_this_op
    (Bd : Specie.Machines.BridgeOpFold.BdSat t) (Fb : Specie.Machines.BridgeOpFold.BdPermFaithful t P)
    (Fo : Specie.Machines.OpDigest.OpPermFaithful t P) (A : LockAgg) (m : Trace) (W : LockAggWelds A m P t)
    (r0 : Nat) (hr0 : r0 + 1 < t.T) (hg : Specie.Machines.BridgeOpFold.bdGate t r0 ≠ 0)
    (hK1 : ∀ r, r < t.T → Specie.Machines.BridgeOpFold.bdGate t r ≠ 0 → r = r0) :
    (Specie.Machines.OpDigest.opWord t r0 = aggOpWord A.txIndex ∧ word t r0 1018 = A.pair)
      ∨ AggPairCollision P t r0 A := by
  have hdig := Specie.Machines.BridgeOpFold.bdacc_single Bd Fb Fo r0 hr0 hg hK1
  have hagg := agg_digest W
  have h1 : P ZERO (P (Specie.Machines.OpDigest.opWord t r0) (word t r0 1018))
      = P ZERO (P (aggOpWord A.txIndex) A.pair) := by rw [← hdig, hagg]
  by_cases c1 : P (Specie.Machines.OpDigest.opWord t r0) (word t r0 1018) = P (aggOpWord A.txIndex) A.pair
  · by_cases c2 : Specie.Machines.OpDigest.opWord t r0 = aggOpWord A.txIndex ∧ word t r0 1018 = A.pair
    · exact Or.inl c2
    · exact Or.inr (Or.inr ⟨c1, by tauto⟩)
  · exact Or.inr (Or.inl ⟨h1, c1⟩)

/-- The aggregate binds this segment's tx index, pair, mint and credited chain, or collides. -/
theorem lock_aggregate_binding
    (Bd : Specie.Machines.BridgeOpFold.BdSat t) (Fb : Specie.Machines.BridgeOpFold.BdPermFaithful t P)
    (Fo : Specie.Machines.OpDigest.OpPermFaithful t P) (A : LockAgg) (m : Trace) (W : LockAggWelds A m P t)
    (Q : Params) (H : Prim) (hP : H.P = P) (hmint : Q.DOM_BRIDGE_MINT = 1112362580)
    (r0 : Nat) (hr0 : r0 + 1 < t.T) (hg : Specie.Machines.BridgeOpFold.bdGate t r0 ≠ 0)
    (hK1 : ∀ r, r < t.T → Specie.Machines.BridgeOpFold.bdGate t r ≠ 0 → r = r0) :
    (t.main r0 c_TXIDX = A.txIndex
        ∧ word t r0 1018 = P A.aWord A.mint
        ∧ A.mint = mintCommit Q H (creditedOpening m)
        ∧ (creditedOpening m).chainId = A.creditedChain)
      ∨ AggPairCollision P t r0 A := by
  rcases aggregate_processes_this_op Bd Fb Fo A m W r0 hr0 hg hK1 with ⟨hw, hpair⟩ | hc
  · obtain ⟨hmintc, hcred⟩ := agg_mint W Q H hP hmint
    refine Or.inl ⟨?_, by rw [hpair, W.pair_perm], hmintc, hcred⟩
    have := congrFun hw ⟨1, by omega⟩
    simpa [Specie.Machines.OpDigest.opWord, aggOpWord] using this
  · exact Or.inr hc


/-- The lock pair's preimages differ while their compressions agree. -/
def LockPairCollision (P : Word → Word → Word) (t : Trace) (j h : Nat) (A : LockAgg) : Prop :=
  P (word t (j * h) 0) (word t (j * h) 12) = P A.aWord A.mint
    ∧ (word t (j * h) 0 ≠ A.aWord ∨ word t (j * h) 12 ≠ A.mint)

/-- The pair hash gives equal preimages (amount word and mint), or a collision. -/
theorem lock_preimages_or_collision {segs h : Nat} (L : Layout segs h t.pp)
    (Fr : Specie.Machines.StateRail.RailPermFaithful t P) (Rs : Specie.Machines.StateRail.RailSat t) (Od : Specie.Machines.OpDigest.OdSat t) (h3 : 3 ≤ h)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T)
    (Sop : Specie.Block.LockExecBinding.LockOpRow t (j * h + 1))
    {A : LockAgg} (hpair : word t (j * h + 1) 1018 = P A.aWord A.mint) :
    (word t (j * h) 0 = A.aWord ∧ word t (j * h) 12 = A.mint) ∨ LockPairCollision P t j h A := by
  have htrace := Specie.Block.LockExecBinding.lock_pair_is_rightb L Fr Rs Od h3 j hj hT Sop
  have heq : P (word t (j * h) 0) (word t (j * h) 12) = P A.aWord A.mint := by rw [← htrace, hpair]
  by_cases c : word t (j * h) 0 = A.aWord ∧ word t (j * h) 12 = A.mint
  · exact Or.inl c
  · exact Or.inr ⟨heq, by tauto⟩

/-- A lock-pair collision yields a field-level compression collision. -/
theorem lockPair_field_collision {j h : Nat} {A : LockAgg} (hPZ : P = Specie.Poseidon2.PZ)
    (C : Specie.Machines.LiftCore.CanonCells t) {m : Trace} (W : LockAggWelds A m P t)
    (Q : Params) (H : Prim) (hP : H.P = P) (hmint : Q.DOM_BRIDGE_MINT = 1112362580)
    (hc : LockPairCollision P t j h A) :
    Specie.Machines.FieldCollision.CompressionCollisionAt
      (word t (j * h) 0) (word t (j * h) 12) A.aWord A.mint := by
  have hm : ∀ i, Specie.Machines.FieldCollision.Canon (A.mint i) := by
    rw [(agg_mint W Q H hP hmint).1]
    intro i; rw [mintCommit, hP, hPZ]; exact Specie.Machines.FieldCollision.pz_canon _ _ i
  subst hPZ
  exact Specie.Machines.FieldCollision.pair_collision (fun i => C.main _ _) (fun i => C.main _ _)
    (fun i => W.aWord_canon i) hm hc.2 hc.1


/-- `aggOpWord`'s limbs are canonical exactly when the transaction index is. -/
theorem aggOpWord_canon {txi : Int} (h : Specie.Machines.FieldCollision.Canon txi) :
    ∀ i, Specie.Machines.FieldCollision.Canon (aggOpWord txi i) := by
  intro i
  simp only [aggOpWord]
  split
  · exact ⟨by norm_num, by norm_num⟩
  · split
    · exact h
    · exact ⟨le_refl 0, by norm_num⟩

/-- An outer-fold collision yields a field-level compression collision, with no new premises. -/
theorem aggOuter_field_collision {r0 : Nat} {A : LockAgg} (hPZ : P = Specie.Poseidon2.PZ)
    (hc : P ZERO (P (Specie.Machines.OpDigest.opWord t r0) (word t r0 1018)) = P ZERO (P (aggOpWord A.txIndex) A.pair)
          ∧ P (Specie.Machines.OpDigest.opWord t r0) (word t r0 1018) ≠ P (aggOpWord A.txIndex) A.pair) :
    Specie.Machines.FieldCollision.CompressionCollisionAt ZERO (P (Specie.Machines.OpDigest.opWord t r0) (word t r0 1018))
      ZERO (P (aggOpWord A.txIndex) A.pair) := by
  subst hPZ
  exact Specie.Machines.FieldCollision.pair_collision Specie.Machines.FieldCollision.zero_canon
    (fun i => Specie.Machines.FieldCollision.pz_canon _ _ i) Specie.Machines.FieldCollision.zero_canon
    (fun i => Specie.Machines.FieldCollision.pz_canon _ _ i) (Or.inr hc.2) hc.1

/-- An op/pair collision yields a field-level compression collision. -/
theorem aggOpPair_field_collision {r0 : Nat} {A : LockAgg} (hPZ : P = Specie.Poseidon2.PZ)
    (C : Specie.Machines.LiftCore.CanonCells t)
    (hop : ∀ i, Specie.Machines.FieldCollision.Canon (Specie.Machines.OpDigest.opWord t r0 i))
    {m : Trace} (W : LockAggWelds A m P t)
    (hc : P (Specie.Machines.OpDigest.opWord t r0) (word t r0 1018) = P (aggOpWord A.txIndex) A.pair
          ∧ (Specie.Machines.OpDigest.opWord t r0 ≠ aggOpWord A.txIndex ∨ word t r0 1018 ≠ A.pair)) :
    Specie.Machines.FieldCollision.CompressionCollisionAt
      (Specie.Machines.OpDigest.opWord t r0) (word t r0 1018) (aggOpWord A.txIndex) A.pair := by
  subst hPZ
  exact Specie.Machines.FieldCollision.pair_collision hop (fun i => C.main _ _) (aggOpWord_canon W.txIndex_canon)
    (fun i => by rw [W.pair_perm]; exact Specie.Machines.FieldCollision.pz_canon _ _ i) hc.2 hc.1


/-- What the proof attests about lock segment j: amount bound, op position, aggregate binding. -/
theorem lock_segment_attested {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}
    (M : ModPremises t segs h E P) (Ec : Specie.Machines.TxEconomics.EconSat t)
    (Cn : Canon t) (Mg : Specie.Machines.MaturationGates.MatGates t)
    (L : Layout segs h t.pp) (Fr : Specie.Machines.StateRail.RailPermFaithful t P) (Rs : Specie.Machines.StateRail.RailSat t)
    (Od : Specie.Machines.OpDigest.OdSat t) (Fo : Specie.Machines.OpDigest.OpPermFaithful t P) (h3 : 3 ≤ h)
    (Bd : Specie.Machines.BridgeOpFold.BdSat t) (Fb : Specie.Machines.BridgeOpFold.BdPermFaithful t P)
    (A : LockAgg) (m : Trace) (W : LockAggWelds A m P t)
    (Q : Params) (H : Prim) (hP : H.P = P) (hmint : Q.DOM_BRIDGE_MINT = 1112362580)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T)
    (S : Specie.Block.LockAttested.LockSegment t j h) (Sop : Specie.Block.LockExecBinding.LockOpRow t (j * h + 1))
    (hlast : j * h + 2 ≤ t.T - 1) (hTpos : 0 < t.T) (hr0 : j * h + 2 < t.T)
    (hg : Specie.Machines.BridgeOpFold.bdGate t (j * h + 1) ≠ 0)
    (hK1 : ∀ r, r < t.T → Specie.Machines.BridgeOpFold.bdGate t r ≠ 0 → r = j * h + 1) :
    (21000 ≤ Specie.Block.LockAttested.traceAmount t (j * h)
      ∧ Specie.Block.LockAttested.traceAmount t (j * h) ≤ 4294967295
      ∧ word t (j * h) 0 = amountWord (Specie.Block.LockAttested.traceAmount t (j * h)))
    ∧ (Specie.Machines.OpDigest.opList t P (t.T - 1))[(Specie.Machines.OpDigest.opList t P (j * h + 1)).length]?
        = some (P (Specie.Machines.OpDigest.opWord t (j * h + 1)) (P (word t (j * h) 0) (word t (j * h) 12)))
    ∧ (fun i : Fin 12 => t.pub_ (42 + i)) = (Specie.Machines.OpDigest.opList t P (t.T - 1)).foldl P ZERO
    ∧ ((t.main (j * h + 1) c_TXIDX = A.txIndex
          ∧ A.aWord = amountWord (Specie.Block.LockAttested.traceAmount t (j * h))
          ∧ word t (j * h) 12 = A.mint
          ∧ A.mint = mintCommit Q H (creditedOpening m)
          ∧ (creditedOpening m).chainId = A.creditedChain)
        ∨ AggPairCollision P t (j * h + 1) A ∨ LockPairCollision P t j h A) := by
  obtain ⟨hpos, hpi⟩ :=
    Specie.Block.LockExecBinding.lock_contributes_at_position L Fr Rs Od Fo h3 j hj hT Sop hlast hTpos
  have hamt := Specie.Block.LockAttested.lock_amount_attested M Ec Cn Mg j hj S
  refine ⟨hamt, hpos, hpi, ?_⟩
  rcases lock_aggregate_binding Bd Fb Fo A m W Q H hP hmint (j * h + 1) hr0 hg hK1 with
    ⟨htxi, hpair, hmc, hcred⟩ | hagg
  ·
    rcases lock_preimages_or_collision L Fr Rs Od h3 j hj hT Sop hpair with ⟨ha, hm⟩ | hlp
    · exact Or.inl ⟨htxi, by rw [← ha, hamt.2.2], hm, hmc, hcred⟩
    · exact Or.inr (Or.inr hlp)
  · exact Or.inr (Or.inl hagg)

end Specie.Block.LockBridgeBinding
