/-!
Structural facts about the two-block fixture chain, re-derived by the Lean kernel from its bytes.
The fixture file carries a chain produced by one prover run; this file checks, by `decide`, that:
canonical lengths hold; each header's `hashPrev` window is the preceding block's exported
identifier; genesis has no parent; all headers carry the same prescribed `nBits`; all carry the
same state root; each ring-root window is that block's own root, pairwise distinct; and both
mined identifiers are below the `2^232` target, with unmined genesis as negative control.
Not shown: that exported identifiers equal the headers' own PoW hashes, which is not practically
evaluable here, so nothing says a header meets its target.
Run on the concatenation, fixture first:
  cat formal/instances/RefChainChainFixture.lean formal/instances/RefChainChainCheck.lean > f.lean
-/

set_option maxRecDepth 100000

namespace Specie.RefChainChainCheck

open Specie.RefChainChainFixture


theorem header_lens :
    genesisHeader.length = 292 ∧ b1Header.length = 292 ∧ b2Header.length = 292 := by decide

theorem body_lens :
    genesisBody.length = 17 ∧ b1Body.length = 73 ∧ b2Body.length = 73 := by decide

theorem id_lens : genesisId.length = 32 ∧ b1Id.length = 32 ∧ b2Id.length = 32 := by decide

theorem root_lens :
    stateRoot.length = 48 ∧ ringRootGenesis.length = 48
      ∧ ringRootB1.length = 48 ∧ ringRootB2.length = 48 := by decide


/-- The parent-identifier window of a 292-byte header. -/
def parentOf (h : List Nat) : List Nat := (h.drop 4).take 32

theorem genesis_has_no_parent : parentOf genesisHeader = List.replicate 32 0 := by decide

theorem b1_parent_is_genesis : parentOf b1Header = genesisId := by decide

theorem b2_parent_is_b1 : parentOf b2Header = b1Id := by decide


def nbitsOf (h : List Nat) : List Nat := (h.drop 72).take 4

theorem nbits_is_the_prescribed_difficulty :
    nbitsOf genesisHeader = [0, 0, 1, 30]
      ∧ nbitsOf b1Header = [0, 0, 1, 30]
      ∧ nbitsOf b2Header = [0, 0, 1, 30] := by decide

/-- The fixture's nBits value equals the aggregate model's 16-bit-limb difficulty. -/
theorem nbits_limbs_match_the_model :
    (b1Header.getD 72 1) + 256 * (b1Header.getD 73 1) = 0
      ∧ (b1Header.getD 74 0) + 256 * (b1Header.getD 75 0) = 7681 := by decide


/-- Sufficient test that an identifier is below 2^232, the fixture's target. -/
def topThreeBytesZero (idb : List Nat) : Bool :=
  (idb.getD 31 1 == 0) && (idb.getD 30 1 == 0) && (idb.getD 29 1 == 0)

theorem both_mined_blocks_meet_the_fixture_target :
    topThreeBytesZero b1Id = true ∧ topThreeBytesZero b2Id = true := by decide

theorem genesis_was_not_mined :
    topThreeBytesZero genesisId = false ∧ genesisId.length = 32 := by decide


def stateOf (h : List Nat) : List Nat := (h.drop 80).take 48

theorem state_root_unchanged :
    stateOf genesisHeader = stateRoot ∧ stateOf b1Header = stateRoot
      ∧ stateOf b2Header = stateRoot := by decide


def ringOf (h : List Nat) : List Nat := (h.drop 140).take 48

theorem ring_roots_are_each_blocks_own :
    ringOf genesisHeader = ringRootGenesis ∧ ringOf b1Header = ringRootB1
      ∧ ringOf b2Header = ringRootB2 := by decide

theorem ring_roots_pairwise_distinct :
    ringRootGenesis ≠ ringRootB1 ∧ ringRootB1 ≠ ringRootB2
      ∧ ringRootGenesis ≠ ringRootB2 := by decide


theorem fixture_chain_is_linked_and_structural :
    (genesisHeader.length = 292 ∧ b1Header.length = 292 ∧ b2Header.length = 292)
      ∧ parentOf genesisHeader = List.replicate 32 0
      ∧ parentOf b1Header = genesisId
      ∧ parentOf b2Header = b1Id
      ∧ stateOf b1Header = stateOf b2Header
      ∧ ringOf b1Header ≠ ringOf b2Header
      ∧ nbitsOf b1Header = nbitsOf b2Header
      ∧ topThreeBytesZero b1Id = true
      ∧ topThreeBytesZero b2Id = true :=
  ⟨header_lens, genesis_has_no_parent, b1_parent_is_genesis, b2_parent_is_b1,
   by rw [state_root_unchanged.2.1, state_root_unchanged.2.2],
   by rw [ring_roots_are_each_blocks_own.2.1, ring_roots_are_each_blocks_own.2.2]
      exact ring_roots_pairwise_distinct.2.1,
   by rw [nbits_is_the_prescribed_difficulty.2.1, nbits_is_the_prescribed_difficulty.2.2],
   both_mined_blocks_meet_the_fixture_target.1, both_mined_blocks_meet_the_fixture_target.2⟩

end Specie.RefChainChainCheck
