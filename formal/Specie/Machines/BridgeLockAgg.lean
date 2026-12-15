import Specie.Machines.MintCommit24
import Specie.Machines.MintPermLift
import Specie.Machines.BridgeOpFold

/-!
The lock aggregate as the fold sees it: the composed lock component's public data and the
copy-constraint welds and component AIRs that tie it together.
Every field of `LockAggWelds` names one `connect` or one component AIR; none is a conclusion:
  - the mint commitment component (trace, gates, perm faithfulness) and two welds tying its
    chain id to the credited registry leaf and its output to the lock pair's mint;
  - the lock pair `h2([a_lo, a_hi, 0^10] || mint)`;
  - the bridge op fold, op type pinned 3, slot limbs pinned 0, pair welded to the lock pair's;
  - the digest welds: `bd_in` is zero and `bd_out` is the block's bridge op digest.
The credited registry leaf is represented by its chain id alone; balance and anchor welds belong
to the bridge-state semantics.
-/

set_option linter.unusedVariables false

namespace Specie.Machines.BridgeLockAgg
open Specie.Trace Specie.Machines.LockAuth Specie.Protocol

/-- The op word the bridge op fold hashes for a lock's op-3 leaf: `[3, tx_index, 0, 0, 0^8]`. -/
def aggOpWord (txi : Int) : Word := fun i => if i.val = 0 then 3 else if i.val = 1 then txi else 0

/-- The composed lock component's public data. -/
structure LockAgg where
  creditedChain : Word
  aWord : Word
  mint : Word
  pair : Word
  txIndex : Int
  bdIn : Word
  bdOut : Word

/-- Premise: the lock aggregate's welds and component AIRs, each field one circuit fact. -/
structure LockAggWelds (A : LockAgg) (m : Trace) (P : Word → Word → Word) (t : Trace) : Prop where
  mint_canon : Specie.Machines.LiftCore.CanonCells m
  mint_sat : Specie.Machines.MintCommit24.MintSatModP m
  mint_perm_blocks : Specie.Machines.MintPermLift.MintPermBlocks m
  hPZ : P = Specie.Poseidon2.PZ
  mint_rows : 0 < m.T
  mint_chain : Specie.Machines.MintCommit24.pubWord m 0 = A.creditedChain
  mint_out : Specie.Machines.MintCommit24.pubWord m 37 = A.mint
  pair_perm : A.pair = P A.aWord A.mint
  op_fold : A.bdOut = P A.bdIn (P (aggOpWord A.txIndex) A.pair)
  bd_in_zero : A.bdIn = ZERO
  bd_out_weld : A.bdOut = fun i : Fin 12 => t.pub_ (120 + i)
  aWord_canon : ∀ i : Fin 12, 0 ≤ A.aWord i ∧ A.aWord i < 2130706433
  txIndex_canon : 0 ≤ A.txIndex ∧ A.txIndex < 2130706433

/-- The opening the aggregate's mint component commits, i.e. the credited opening. -/
def creditedOpening (m : Trace) : MintOpening := Specie.Machines.MintCommit24.pubOpening m

/-- The block's bridge op digest unfolds to `h2(ZERO, h2(op word, pair))`. -/
theorem agg_digest {A : LockAgg} {m t : Trace} {P : Word → Word → Word} (W : LockAggWelds A m P t) :
    (fun i : Fin 12 => t.pub_ (120 + i)) = P ZERO (P (aggOpWord A.txIndex) A.pair) := by
  rw [← W.bd_out_weld, W.op_fold, W.bd_in_zero]

/-- The mint AIR's perm faithfulness, derived from its blocks' equations. -/
theorem mint_perm {A : LockAgg} {m t : Trace} {P : Word → Word → Word} (W : LockAggWelds A m P t) :
    Specie.Machines.MintCommit24.MintPermFaithful m P := by
  rw [W.hPZ]; exact Specie.Machines.MintPermLift.mint_perm_of_blocks W.mint_canon W.mint_perm_blocks

/-- The aggregate's mint is `mintCommit` of the credited opening, with the credited leaf's key. -/
theorem agg_mint {A : LockAgg} {m t : Trace} {P : Word → Word → Word} (W : LockAggWelds A m P t)
    (Q : Params) (H : Prim) (hP : H.P = P) (hdom : Q.DOM_BRIDGE_MINT = 1112362580) :
    A.mint = mintCommit Q H (creditedOpening m) ∧ (creditedOpening m).chainId = A.creditedChain :=
  ⟨by rw [← W.mint_out]; exact Specie.Machines.MintCommit24.mint_pis Q H hP hdom (Specie.Machines.MintCommit24.mint_sat_of_modp W.mint_canon W.mint_sat) (mint_perm W) W.mint_rows, W.mint_chain⟩

end Specie.Machines.BridgeLockAgg
