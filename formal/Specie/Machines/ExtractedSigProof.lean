import Specie.Gen.ExtractedSig
import Mathlib.Tactic.Ring
import Specie.Gen.AirColumnSymbols

/-!
Owner binding for signatures: the reproduced signature root-set digest equals the coin owner.
The extracted owner welds (gc36..gc47) of the composed signature AIR bind the reproduced XMSS
root-set digest (permutation output, columns 7915..7926) to the owner digest public inputs
(54..65). On the bind row (lp 62 = 1) of a real spend, the signature's root-set is therefore
the coin's owner digest, so a forged signature folding to a different root is unprovable.
That the WOTS/XMSS fold permutations (omitted here) compute the signature's root is the standing
Poseidon2 premise, the same shape as the ring and salt seams.
-/

set_option linter.unusedVariables false

namespace Specie.Extracted.Sig

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

/-- On the bind row of a real spend, the reproduced root-set digest equals the owner digest. -/
theorem extracted_owner_bind
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hbind : lp 62 = 1) (hreal : l c_MB_IS_REAL = 1)
    (h36 : ogc36 l n lp np pub_ FIRST LAST TRANS = 0)
    (h37 : ogc37 l n lp np pub_ FIRST LAST TRANS = 0)
    (h38 : ogc38 l n lp np pub_ FIRST LAST TRANS = 0)
    (h39 : ogc39 l n lp np pub_ FIRST LAST TRANS = 0)
    (h40 : ogc40 l n lp np pub_ FIRST LAST TRANS = 0)
    (h41 : ogc41 l n lp np pub_ FIRST LAST TRANS = 0)
    (h42 : ogc42 l n lp np pub_ FIRST LAST TRANS = 0)
    (h43 : ogc43 l n lp np pub_ FIRST LAST TRANS = 0)
    (h44 : ogc44 l n lp np pub_ FIRST LAST TRANS = 0)
    (h45 : ogc45 l n lp np pub_ FIRST LAST TRANS = 0)
    (h46 : ogc46 l n lp np pub_ FIRST LAST TRANS = 0)
    (h47 : ogc47 l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_XM_RSDP_191 = pub_ 54 ∧ l c_XM_RSDP_192 = pub_ 55 ∧ l c_XM_RSDP_193 = pub_ 56 ∧ l c_XM_RSDP_194 = pub_ 57 ∧ l c_XM_RSDP_195 = pub_ 58 ∧ l c_XM_RSDP_196 = pub_ 59 ∧ l c_XM_RSDP_197 = pub_ 60 ∧ l c_XM_RSDP_198 = pub_ 61 ∧ l c_XM_RSDP_199 = pub_ 62 ∧ l c_XM_RSDP_200 = pub_ 63 ∧ l c_XM_RSDP_201 = pub_ 64 ∧ l c_XM_RSDP_202 = pub_ 65 := by
  simp only [ogc36, ogc37, ogc38, ogc39, ogc40, ogc41, ogc42, ogc43, ogc44, ogc45, ogc46, ogc47, hbind, hreal] at h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47
  omega

end Specie.Extracted.Sig
