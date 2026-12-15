import Specie.Machines.PermFaithful
import Specie.Gen.GenPermConnect
import Specie.Machines.MintCommit24
import Mathlib.Tactic

/-!
Perm faithfulness of the mint AIR, derived.
`MintCommit24.MintPermFaithful` says the three permutation blocks of `mint_commitment24`
compute the protocol compression. Here it is derived from what the component's verified STARK
gives, the blocks' equations mod p on canonical cells, via `PermFaithful.perm_block_faithful`,
with P the concrete Poseidon2 compression `Poseidon2.PZ`.
The blocks are based at columns 37, 252, 467, with outputs at 228, 443, 658:
  block 0: [DOM_BRIDGE_MINT, TID, 0^10] ‖ CID -> token word; block 1: tw ‖ DEST -> inner;
  block 2: inner ‖ NONCE -> C.
That these equations are the AIR's own is checked by an executable model in the prover tests.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.MintPermLift

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.PermFaithful Specie.Gen.GenPerm

/-- What the verified mint STARK gives: each block satisfies the production compression-block equations. -/
structure MintPermBlocks (m : Trace) : Prop where
  tw : ∀ r, r < m.T →
    Specie.Gen.GenPermRaw.RawPermBlock (cellK m r) 37
      (packW (ofWord (Specie.Machines.MintCommit24.domWord 1112362580 (m.main r 12))) (ofWord (word m r 0)))
  inner : ∀ r, r < m.T →
    Specie.Gen.GenPermRaw.RawPermBlock (cellK m r) 252 (packW (ofWord (word m r 228)) (ofWord (word m r 13)))
  outer : ∀ r, r < m.T →
    Specie.Gen.GenPermRaw.RawPermBlock (cellK m r) 467 (packW (ofWord (word m r 443)) (ofWord (word m r 25)))


/-- The mint AIR's permutation faithfulness follows from its block equations. -/
theorem mint_perm_of_blocks {m : Trace} (C : Specie.Machines.LiftCore.CanonCells m) (B : MintPermBlocks m) :
    Specie.Machines.MintCommit24.MintPermFaithful m PZ where
  tw := fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.tw r hr))
  inner := fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.inner r hr))
  outer := fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.outer r hr))

end Specie.Machines.MintPermLift
