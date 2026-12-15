-- AUTO-GENERATED from BlockAir::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- bridge_release gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.BridgeRelease

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1018) - ((((l 4375) * (l 2634)) + (((l 4374) + (l 4376)) * (l 48))) + ((((1) - (l 4375)) - ((l 4374) + (l 4376))) * (l 263))))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/block_tx24_bridge_release_gate_identities.tsv
/-- identity-pinned gate `ogc0`: resolved by exact expression; `ogc0_at` records today's position. -/
def ogc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1018) - ((((l 4375) * (l 2634)) + (((l 4374) + (l 4376)) * (l 48))) + ((((1) - (l 4375)) - ((l 4374) + (l 4376))) * (l 263))))
theorem ogc0_at : ogc0 = gc0 := rfl
-- 1 identity-pinned gates.
/-- The op-4 leaf right-input mux `RIGHTB = SRELW·pair + (SLOCKW+SREGW)·ONODE + (1−SRELW−SLOCKW−SREGW)·oo` (RIGHTB=1018): on a release row the folded op-leaf's right-input is the RELPAIR pair `h2(RC, nf)` (RC = the domain-separated released coin), not the plain commitment, extracted from eval. -/
abbrev releaseRightIsPair : Row → Row → Row → Row → Row → Int → Int → Int → Int := ogc0
theorem releaseRightIsPair_eq (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) :
  releaseRightIsPair l n lp np pub_ FIRST LAST TRANS = ((l 1018) - ((((l 4375) * (l 2634)) + (((l 4374) + (l 4376)) * (l 48))) + ((((1) - (l 4375)) - ((l 4374) + (l 4376))) * (l 263)))) := rfl

end Specie.Extracted.BridgeRelease
