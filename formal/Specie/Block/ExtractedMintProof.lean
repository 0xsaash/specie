import Specie.Gen.ExtractedMint

/-!
Proves the chain-id binding of the mint-commitment AIR used for bridge-in, from its extracted gate.
The generated module Specie.Gen.ExtractedMint is produced from `MintCommitment24Air::eval`.
`mintCidBound` ties the chain_id of the mint commitment to a public input, so a mint cannot
be made against a different chain than the one committed. Columns: CID[0] is column 0 and
PI_CID[0] is public input 0.
-/

set_option linter.unusedVariables false
namespace Specie.Extracted.Mint

/-- The extracted gate forces the mint commitment's chain_id to equal public input 0. -/
theorem extracted_mint_cid_bound
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (h : mintCidBound l n lp np pub_ FIRST LAST TRANS = 0) :
    l 0 = pub_ 0 := by
  rw [mintCidBound_eq] at h
  omega

end Specie.Extracted.Mint
