-- Generator for formal/Specie/Machines/WitnessComplete.lean: completeness with a computed assignment.
--
-- `Specie.Machines.OwedOf.completeness_of_free` concludes `∃ t, ModPremises t` for an arbitrary free
-- assignment `fr`, with conditions attached. This instantiates it at
-- `fr := Specie.Machines.WitnessOf.frOf w wired`, which supplies every column the builder reads:
-- 228 from `PermComplete` and 135 from a named record `w`. Three of its conditions are discharged
-- from `WitnessCond`: `free01` from `Bits w` (65 named values), `hpart` and `hrel` from `OpFacts w`.
-- The statement therefore quantifies over a 33-block record, not over an assignment. Field types are
-- transcribed from `Owed` by the generator, so they cannot drift.
--
-- Two forms, emitted by one function so their hypotheses agree: `completeness_of_witness` leaves the
-- public row arbitrary; `completeness_of_block` fixes it to `Specie.Gen.PubOfBlock.pubOf V`.
-- Still assumed: `hbits`, `hb`, `hm3443`, `PubWelds`, the residual gates, 15 non-gate `Owed` fields.
import Specie.Machines.OwedOf
import Specie.Machines.WitnessCond
import Specie.Gen.PubOfBlock
import Specie.Gen.WitnessBool

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.WitnessComplete

open Specie.AirCol
open Specie.Trace Specie.Layout Specie.Machines.LiftCore Specie.Machines.LockAuth
open Specie.Lift Specie.AuthModP Specie.Machines.ConstructProbe
open Specie.Machines.WitnessInput Specie.Machines.WitnessCond

/-- **COMPLETENESS OVER A NAMED RECORD.** The free assignment is computed, not quantified:
    228 columns from `PermComplete` and 135 from `w`. `free01`, `hpart` and `hrel` are
    discharged from `Bits w` and `OpFacts w`. The public row is still ARBITRARY here -- the
    block-level form below is the one that says which block the trace is about. -/
theorem completeness_of_witness (T segs h n : Nat)
    (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St)
    (bits : Bits w) (ops : OpFacts w)
    (pub : Specie.Machines.ColBuilder.Row)
    (hT : Specie.Machines.WrapOf.LinkClear T n)
    (hbits : ∀ r c, c ∈ Specie.Machines.BitSat.bitCols → c ≠ 5422 →
      Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨
      Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1)
    (hm3443 : ∀ r, Specie.Machines.ColBuilder.c3443 (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨
      Specie.Machines.ColBuilder.c3443 (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1)
    -- the two hold guards `HoldGuardsOf` declares. This theorem's `w` is ARBITRARY, so the
    -- one-hot and SCB2 facts that discharge them are not available here; a caller holding a
    -- `SelData` supplies them from `Specie.Machines.BridgeSelOneHot`.
    (hgd1 : ∀ r, (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 1) * (((((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4374) + (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4375)) + (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4376)) = 0 ∨ (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 1) * (((((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4374) + (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4375)) + (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4376)) = 1)
    (hgd2 : ∀ r, (((((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 1) - (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 32)) - (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4824)) * (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 2953) = 0 ∨ (((((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 1) - (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 32)) - (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4824)) * (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 2953) = 1)
    (hb : ∀ c, c ∈ boolColsList → ∀ r,
      Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨
      Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1)
    (welds : Specie.Machines.PubWeldSat.PubWelds (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub))
    (SR : Specie.Machines.SelDataSat.SelRec (Specie.Machines.WitnessOf.frOf w wired) (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub))
    (R : Specie.Machines.GateLedger.Residuals (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub))
    (canon_main : ∀ r c, 0 ≤ (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c ∧ (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c < 2130706433)
    (canon_pub : ∀ i, 0 ≤ (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).pub_ i ∧ (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).pub_ i < 2130706433)
    (hpos : 0 < segs * h)
    (hpad : segs * h < (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).T)
    (h19 : 19 ≤ h)
    (h32 : h ≤ 32)
    (hT18 : (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).T ≤ 262144)
    (deriv : Specie.Machines.DerivedRanges.DerivGates (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub))
    (mat_gates : Specie.Machines.MaturationGates.MatGates (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub))
    (acc_gates : Specie.Machines.AccumulatorRanges.AccGates (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub))
    (sec_acc_gates : Specie.Machines.AccumulatorRanges.SecAccGates (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub))
    (auth_path_idx : SatModP (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Extracted.AuthPath.ogc1)
    (lane_mod : Specie.Machines.MsgLaneLift.LaneMod (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub))
    (expand_perm_block : Specie.Machines.ExpandLiftRaw.ExpandPermBlock (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub))
    (rail_perm_blocks : Specie.Machines.BlockPermLift.RailPermBlocks (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub))
    (block_perm_blocks : Specie.Machines.BlockPermLift.BlockPermBlocks (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub))
    (block_perm_blocks2 : Specie.Machines.BlockPermLift.BlockPermBlocks2 (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub))
    :
    ∃ t : Trace, Specie.AuthModP.ModPremises t segs h
      Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ :=
  Specie.Machines.OwedOf.completeness_of_free T segs h n (Specie.Machines.WitnessOf.frOf w wired) pub hT
    (free01_of w wired bits) hbits hm3443 hgd1 hgd2
    (hpart_of w wired ops) (hrel_of w wired ops) hb welds SR R canon_main canon_pub
    hpos hpad h19 h32 hT18 deriv mat_gates acc_gates sec_acc_gates auth_path_idx lane_mod expand_perm_block rail_perm_blocks block_perm_blocks block_perm_blocks2

/-- **COMPLETENESS FOR THE PUBLIC INPUTS OF A BLOCK.** Identical to the above but for the public
    row: it is `pubOf V` where `hV` pins `V` to `pubValsOf H parent hdr b A`, so the trace this
    produces has THIS block's public half rather than one a construction was free to choose.
    `canon_pub` is discharged from `PubCanon V` -- the same condition, checkable against the
    block's values instead of slot by slot.

    `hV` SPECIALISES the statement; it is not used in the derivation. Dropping it would give the
    strictly more general claim about any canonical `V`, and the block would appear nowhere -- which
    is the point: what `hV` buys is a subject, not a step.

    It discharges no weld. Every welded column is builder-DEFINED or a permutation output and none
    is a witness input, so `welds` stays owed; what it gains is a subject. -/
theorem completeness_of_block (T segs h n : Nat)
    (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St)
    (bits : Bits w) (ops : OpFacts w)
    {Sig : Type} (H : Specie.Protocol.Prim)
    (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (V : Specie.Gen.PubOfBlock.PubVals)
    (hV : V = Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A)
    (hT : Specie.Machines.WrapOf.LinkClear T n)
    (hbits : ∀ r c, c ∈ Specie.Machines.BitSat.bitCols → c ≠ 5422 →
      Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V) r = 0 ∨
      Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V) r = 1)
    (hm3443 : ∀ r, Specie.Machines.ColBuilder.c3443 (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V) r = 0 ∨
      Specie.Machines.ColBuilder.c3443 (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V) r = 1)
    -- the two hold guards `HoldGuardsOf` declares. This theorem's `w` is ARBITRARY, so the
    -- one-hot and SCB2 facts that discharge them are not available here; a caller holding a
    -- `SelData` supplies them from `Specie.Machines.BridgeSelOneHot`.
    (hgd1 : ∀ r, (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).pp r 1) * (((((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).main r 4374) + (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).main r 4375)) + (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).main r 4376)) = 0 ∨ (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).pp r 1) * (((((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).main r 4374) + (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).main r 4375)) + (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).main r 4376)) = 1)
    (hgd2 : ∀ r, (((((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).pp r 1) - (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).pp r 32)) - (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).main r 4824)) * (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).main r 2953) = 0 ∨ (((((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).pp r 1) - (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).pp r 32)) - (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).main r 4824)) * (((traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).main r 2953) = 1)
    (hb : ∀ c, c ∈ boolColsList → ∀ r,
      Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V) r = 0 ∨
      Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V) r = 1)
    (welds : Specie.Machines.PubWeldSat.PubWelds (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (SR : Specie.Machines.SelDataSat.SelRec (Specie.Machines.WitnessOf.frOf w wired) (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (R : Specie.Machines.GateLedger.Residuals (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (canon_main : ∀ r c, 0 ≤ (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)).main r c ∧ (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)).main r c < 2130706433)
    (pcanon : Specie.Gen.PubOfBlock.PubCanon V)
    (hpos : 0 < segs * h)
    (hpad : segs * h < (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)).T)
    (h19 : 19 ≤ h)
    (h32 : h ≤ 32)
    (hT18 : (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)).T ≤ 262144)
    (deriv : Specie.Machines.DerivedRanges.DerivGates (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (mat_gates : Specie.Machines.MaturationGates.MatGates (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (acc_gates : Specie.Machines.AccumulatorRanges.AccGates (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (sec_acc_gates : Specie.Machines.AccumulatorRanges.SecAccGates (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (auth_path_idx : SatModP (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)) Specie.Extracted.AuthPath.ogc1)
    (lane_mod : Specie.Machines.MsgLaneLift.LaneMod (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (expand_perm_block : Specie.Machines.ExpandLiftRaw.ExpandPermBlock (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (rail_perm_blocks : Specie.Machines.BlockPermLift.RailPermBlocks (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (block_perm_blocks : Specie.Machines.BlockPermLift.BlockPermBlocks (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (block_perm_blocks2 : Specie.Machines.BlockPermLift.BlockPermBlocks2 (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    :
    Specie.AuthModP.ModPremises (traceOfFree T (Specie.Machines.WitnessOf.frOf w wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)) segs h
      Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ :=
  Specie.Machines.OwedOf.completeness_of_free_at T segs h n (Specie.Machines.WitnessOf.frOf w wired) (Specie.Gen.PubOfBlock.pubOf V) hT
    (free01_of w wired bits) hbits hm3443 hgd1 hgd2
    (hpart_of w wired ops) (hrel_of w wired ops) hb welds SR R canon_main (fun i => Specie.Gen.PubOfBlock.canon_of V pcanon i)
    hpos hpad h19 h32 hT18 deriv mat_gates acc_gates sec_acc_gates auth_path_idx lane_mod expand_perm_block rail_perm_blocks block_perm_blocks block_perm_blocks2

/-- **COMPLETENESS OVER A PREDICATE RECORD AND A BLOCK.** `completeness_of_block` with its last two
    record assumptions removed: `bits` (65 booleanity conditions) and `ops` (the op partition and
    `SRELW * (1 - INS) = 0`) are discharged from `Specie.Gen.WitnessBool.bits_of` and
    `Specie.Gen.WitnessBool.opFacts_of_selData`, so what the caller supplies is a record of PREDICATES plus the
    statement that its six op predicates read the row's op type.

    The remaining hypotheses are the ones that are genuinely about the trace rather than about the
    shape of the witness: the residual gates, the welds, canonicity, and the `Owed` bundles. -/
theorem completeness_of_block_sel (T segs h n : Nat)
    (s : Specie.Gen.WitnessBool.SelData) (ot : Specie.Machines.WitnessOps.OpAt)
    (hop : Specie.Gen.WitnessBool.opPreds ot s)
    (wired : Nat → Nat → Specie.Poseidon2.St)
    {Sig : Type} (H : Specie.Protocol.Prim)
    (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (V : Specie.Gen.PubOfBlock.PubVals)
    (hV : V = Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A)
    (hT : Specie.Machines.WrapOf.LinkClear T n)
    (hbits : ∀ r c, c ∈ Specie.Machines.BitSat.bitCols → c ≠ 5422 →
      Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V) r = 0 ∨
      Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V) r = 1)
    (hm3443 : ∀ r, Specie.Machines.ColBuilder.c3443 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V) r = 0 ∨
      Specie.Machines.ColBuilder.c3443 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V) r = 1)
    -- the two hold guards `HoldGuardsOf` declares. This theorem's `w` is ARBITRARY, so the
    -- one-hot and SCB2 facts that discharge them are not available here; a caller holding a
    -- `SelData` supplies them from `Specie.Machines.BridgeSelOneHot`.
    (hgd1 : ∀ r, (((traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).pp r 1) * (((((traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).main r 4374) + (((traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).main r 4375)) + (((traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).main r 4376)) = 0 ∨ (((traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).pp r 1) * (((((traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).main r 4374) + (((traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).main r 4375)) + (((traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).main r 4376)) = 1)
    (hgd2 : ∀ r, (((((traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).pp r 1) - (((traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).pp r 32)) - (((traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).main r 4824)) * (((traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).main r 2953) = 0 ∨ (((((traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).pp r 1) - (((traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).pp r 32)) - (((traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).main r 4824)) * (((traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V))).main r 2953) = 1)
    (hb : ∀ c, c ∈ boolColsList → ∀ r,
      Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V) r = 0 ∨
      Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V) r = 1)
    (welds : Specie.Machines.PubWeldSat.PubWelds (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (SR : Specie.Machines.SelDataSat.SelRec (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (R : Specie.Machines.GateLedger.Residuals (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (canon_main : ∀ r c, 0 ≤ (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)).main r c ∧ (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)).main r c < 2130706433)
    (pcanon : Specie.Gen.PubOfBlock.PubCanon V)
    (hpos : 0 < segs * h)
    (hpad : segs * h < (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)).T)
    (h19 : 19 ≤ h)
    (h32 : h ≤ 32)
    (hT18 : (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)).T ≤ 262144)
    (deriv : Specie.Machines.DerivedRanges.DerivGates (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (mat_gates : Specie.Machines.MaturationGates.MatGates (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (acc_gates : Specie.Machines.AccumulatorRanges.AccGates (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (sec_acc_gates : Specie.Machines.AccumulatorRanges.SecAccGates (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (auth_path_idx : SatModP (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)) Specie.Extracted.AuthPath.ogc1)
    (lane_mod : Specie.Machines.MsgLaneLift.LaneMod (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (expand_perm_block : Specie.Machines.ExpandLiftRaw.ExpandPermBlock (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (rail_perm_blocks : Specie.Machines.BlockPermLift.RailPermBlocks (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (block_perm_blocks : Specie.Machines.BlockPermLift.BlockPermBlocks (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    (block_perm_blocks2 : Specie.Machines.BlockPermLift.BlockPermBlocks2 (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)))
    :
    Specie.AuthModP.ModPremises (traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (Specie.Gen.PubOfBlock.pubOf V)) segs h
      Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ :=
  Specie.Machines.OwedOf.completeness_of_free_at T segs h n (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Gen.PubOfBlock.pubOf V) hT
    (free01_of (Specie.Gen.WitnessBool.witOf s) wired (Specie.Gen.WitnessBool.bits_of s)) hbits hm3443 hgd1 hgd2
    (hpart_of (Specie.Gen.WitnessBool.witOf s) wired (Specie.Gen.WitnessBool.opFacts_of_selData ot s hop)) (hrel_of (Specie.Gen.WitnessBool.witOf s) wired (Specie.Gen.WitnessBool.opFacts_of_selData ot s hop)) hb welds SR R canon_main (fun i => Specie.Gen.PubOfBlock.canon_of V pcanon i)
    hpos hpad h19 h32 hT18 deriv mat_gates acc_gates sec_acc_gates auth_path_idx lane_mod expand_perm_block rail_perm_blocks block_perm_blocks block_perm_blocks2


end Specie.Machines.WitnessComplete
