import Specie.Machines.ModPremisesOf
import Specie.Machines.ConstructProbe
import Specie.Machines.AnchorsOf
import Specie.Machines.BitsOf
import Specie.Machines.EnvOf
import Specie.Machines.WrapOf
import Specie.Machines.HoldGuardsOf

/-!
Completeness for the block AIR: a trace satisfying `ModPremises` exists, with the trace exhibited.
The upstream modules quantify over any trace meeting their obligations (the soundness shape).
Here the trace is `traceOfFree`, whose main half is the column builder over a free assignment,
so the builder obligation holds by `rfl`. The remaining conditions concern the choice of free
assignment and preprocessed rows and stay hypotheses, as do the residual gate obligations and the
non-gate fields listed in `GateLedger.Residuals` and `ModPremisesOf.Owed`.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace Specie.Machines.Completeness

open Specie.AirCol
open Specie.Trace Specie.Layout Specie.Machines.LiftCore Specie.Machines.LockAuth
open Specie.Lift Specie.AuthModP Specie.Machines.ConstructProbe

/-- `ModPremises` of the constructed trace, given conditions on the free assignment. -/
theorem modPremises_of_construction
    (T segs h : Nat) (E : Word → Specie.Machines.MsgLane.Lanes) (P : Word → Word → Word)
    (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (anchors : Specie.Machines.AnchorSat.AnchorsZero (traceOfFree T fr pp pub))
    (bits : Specie.Machines.BitSat.BitsBool (traceOfFree T fr pp pub))
    (guards : Specie.Machines.PubWeldSat.GuardsBool (traceOfFree T fr pp pub))
    (welds : Specie.Machines.PubWeldSat.PubWelds (traceOfFree T fr pp pub))
    (env : Specie.Machines.ColBuilder.Env fr (traceOfFree T fr pp pub).pp)
    (wrapQuiet : Specie.Machines.DefBridge.WrapQuiet (traceOfFree T fr pp pub))
    (holdGuards : Specie.Machines.HoldSat.HoldGuards (traceOfFree T fr pp pub))
    (SR : Specie.Machines.SelDataSat.SelRec fr (traceOfFree T fr pp pub))
    (R : Specie.Machines.GateLedger.Residuals (traceOfFree T fr pp pub))
    (O : Specie.Machines.ModPremisesOf.Owed (traceOfFree T fr pp pub) segs h E P) :
    Specie.AuthModP.ModPremises (traceOfFree T fr pp pub) segs h E P :=
  Specie.Machines.ModPremisesOf.modPremises_of (traceOfFree T fr pp pub) segs h E P (fr := fr)
    { anchors := anchors, bits := bits, guards := guards, welds := welds
      built := fun _ _ => rfl
      env := env, wrapQuiet := wrapQuiet, holdGuards := holdGuards, selRec := SR }
    R O

/-- A trace satisfying `ModPremises` exists, with the witness exhibited. -/
theorem modPremises_satisfiable
    (T segs h : Nat) (E : Word → Specie.Machines.MsgLane.Lanes) (P : Word → Word → Word)
    (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (anchors : Specie.Machines.AnchorSat.AnchorsZero (traceOfFree T fr pp pub))
    (bits : Specie.Machines.BitSat.BitsBool (traceOfFree T fr pp pub))
    (guards : Specie.Machines.PubWeldSat.GuardsBool (traceOfFree T fr pp pub))
    (welds : Specie.Machines.PubWeldSat.PubWelds (traceOfFree T fr pp pub))
    (env : Specie.Machines.ColBuilder.Env fr (traceOfFree T fr pp pub).pp)
    (wrapQuiet : Specie.Machines.DefBridge.WrapQuiet (traceOfFree T fr pp pub))
    (holdGuards : Specie.Machines.HoldSat.HoldGuards (traceOfFree T fr pp pub))
    (SR : Specie.Machines.SelDataSat.SelRec fr (traceOfFree T fr pp pub))
    (R : Specie.Machines.GateLedger.Residuals (traceOfFree T fr pp pub))
    (O : Specie.Machines.ModPremisesOf.Owed (traceOfFree T fr pp pub) segs h E P) :
    ∃ t : Trace, Specie.AuthModP.ModPremises t segs h E P :=
  ⟨traceOfFree T fr pp pub,
   modPremises_of_construction T segs h E P fr pp pub anchors bits guards welds env wrapQuiet
     holdGuards SR R O⟩

/-- Discharges the construction conditions at the named constructed trace. -/
theorem modPremises_at_free
    (T segs h n : Nat) (E : Word → Specie.Machines.MsgLane.Lanes) (P : Word → Word → Word)
    (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hT : Specie.Machines.WrapOf.LinkClear T n)
    (free01 : ∀ r d, d ∈ Specie.Machines.ColBuilder.freeBitCols → fr r d = 0 ∨ fr r d = 1)
    (hbits : ∀ r c, c ∈ Specie.Machines.BitSat.bitCols → c ≠ 5422 →
      Specie.Machines.ColBuilder.col c fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ Specie.Machines.ColBuilder.col c fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1)
    (hm3443 : ∀ r, Specie.Machines.ColBuilder.c3443 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨
      Specie.Machines.ColBuilder.c3443 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1)
    -- the two hold guards `HoldGuardsOf` cannot prove for an ARBITRARY `fr`: with no witness
    -- record in scope those cells are unconstrained. Both are DISCHARGED for a trace built from
    -- a `SelData` -- `Specie.Machines.BridgeSelOneHot.holdGuard_bridge_sum` and `.holdGuard_scb2` -- so a
    -- construction supplies them rather than assuming them.
    -- a SUM of 0/1 cells, which can be 2 -- needs the summed selectors ONE-HOT. DISCHARGED at the construction by `Specie.Machines.BridgeSelOneHot.holdGuard_bridge_sum`, from `Specie.Gen.WitnessBool.opPreds`: it pins SLOCKW/SRELW/SREGW to `ot r = some 3/4/5` and `ot r` is one value, so at most one fires.
    (hgd1 : ∀ r, (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 1) * (((((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4374) + (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4375)) + (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4376)) = 0 ∨ (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 1) * (((((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4374) + (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4375)) + (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4376)) = 1)
    -- a SUBTRACTION chain, -1 at `pp 1 = 1, pp 32 = 1, SCB2C1 = 1`. DISCHARGED at the construction by `Specie.Machines.BridgeSelOneHot.holdGuard_scb2`: `c4824` is `pp 1 * SCB2`, so it is gated by `pp 1`, and `pp 32` fires only at row 1 where `SCB2` is 0 -- segment 1 owns the second coinbase and `1 / h = 0` once `2 <= h` (`scb2_row1_zero`).
    (hgd2 : ∀ r, (((((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 1) - (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 32)) - (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4824)) * (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 2953) = 0 ∨ (((((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 1) - (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 32)) - (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4824)) * (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 2953) = 1)
    (hpart : ∀ r, fr r 2954 + fr r 2955 + fr r 4374 + fr r 4376 + fr r 2969 = fr r 2953)
    (hrel : ∀ r, fr r 4375 * (1 - fr r 2955) = 0)
    (welds : Specie.Machines.PubWeldSat.PubWelds
      (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub))
    (SR : Specie.Machines.SelDataSat.SelRec fr (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub))
    (R : Specie.Machines.GateLedger.Residuals
      (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub))
    (O : Specie.Machines.ModPremisesOf.Owed
      (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub) segs h E P) :
    Specie.AuthModP.ModPremises (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub) segs h E P :=
  modPremises_of_construction T segs h E P fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub
    (Specie.Machines.AnchorsOf.anchorsZero_traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
    (Specie.Machines.BitsOf.bitsBool_traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub
      (Specie.Machines.EnvOf.env_ppAll segs h n fr free01 hpart hrel (fun r => Specie.Machines.PlaceSat.hscb_of SR r)) hbits)
    (Specie.Machines.EnvOf.guardsBool_ppAll segs h n T fr pub)
    welds
    (Specie.Machines.EnvOf.env_ppAll segs h n fr free01 hpart hrel (fun r => Specie.Machines.PlaceSat.hscb_of SR r))
    (Specie.Machines.WrapOf.wrapQuiet_traceOfFree segs h n T fr pub hT)
    (Specie.Machines.HoldGuardsOf.holdGuards_traceOfFree segs h n T fr pub
      (Specie.Machines.EnvOf.env_ppAll segs h n fr free01 hpart hrel (fun r => Specie.Machines.PlaceSat.hscb_of SR r)) hm3443 hgd1 hgd2)
    SR R O


-- The `welds` hypothesis is a genuine fixpoint between public inputs and derived columns,
-- not an oversight; it must be proved, not arranged away.
/-- Existential form of `modPremises_at_free`, with fewer construction conditions assumed. -/
theorem modPremises_satisfiable_of_free
    (T segs h n : Nat) (E : Word → Specie.Machines.MsgLane.Lanes) (P : Word → Word → Word)
    (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hT : Specie.Machines.WrapOf.LinkClear T n)
    (free01 : ∀ r d, d ∈ Specie.Machines.ColBuilder.freeBitCols → fr r d = 0 ∨ fr r d = 1)
    (hbits : ∀ r c, c ∈ Specie.Machines.BitSat.bitCols → c ≠ 5422 →
      Specie.Machines.ColBuilder.col c fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ Specie.Machines.ColBuilder.col c fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1)
    (hm3443 : ∀ r, Specie.Machines.ColBuilder.c3443 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨
      Specie.Machines.ColBuilder.c3443 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1)
    -- the two hold guards `HoldGuardsOf` cannot prove for an ARBITRARY `fr`: with no witness
    -- record in scope those cells are unconstrained. Both are DISCHARGED for a trace built from
    -- a `SelData` -- `Specie.Machines.BridgeSelOneHot.holdGuard_bridge_sum` and `.holdGuard_scb2` -- so a
    -- construction supplies them rather than assuming them.
    -- a SUM of 0/1 cells, which can be 2 -- needs the summed selectors ONE-HOT. DISCHARGED at the construction by `Specie.Machines.BridgeSelOneHot.holdGuard_bridge_sum`, from `Specie.Gen.WitnessBool.opPreds`: it pins SLOCKW/SRELW/SREGW to `ot r = some 3/4/5` and `ot r` is one value, so at most one fires.
    (hgd1 : ∀ r, (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 1) * (((((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4374) + (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4375)) + (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4376)) = 0 ∨ (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 1) * (((((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4374) + (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4375)) + (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4376)) = 1)
    -- a SUBTRACTION chain, -1 at `pp 1 = 1, pp 32 = 1, SCB2C1 = 1`. DISCHARGED at the construction by `Specie.Machines.BridgeSelOneHot.holdGuard_scb2`: `c4824` is `pp 1 * SCB2`, so it is gated by `pp 1`, and `pp 32` fires only at row 1 where `SCB2` is 0 -- segment 1 owns the second coinbase and `1 / h = 0` once `2 <= h` (`scb2_row1_zero`).
    (hgd2 : ∀ r, (((((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 1) - (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 32)) - (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4824)) * (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 2953) = 0 ∨ (((((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 1) - (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 32)) - (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4824)) * (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 2953) = 1)
    (hpart : ∀ r, fr r 2954 + fr r 2955 + fr r 4374 + fr r 4376 + fr r 2969 = fr r 2953)
    (hrel : ∀ r, fr r 4375 * (1 - fr r 2955) = 0)
    (welds : Specie.Machines.PubWeldSat.PubWelds
      (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub))
    (SR : Specie.Machines.SelDataSat.SelRec fr (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub))
    (R : Specie.Machines.GateLedger.Residuals
      (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub))
    (O : Specie.Machines.ModPremisesOf.Owed
      (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub) segs h E P) :
    ∃ t : Trace, Specie.AuthModP.ModPremises t segs h E P :=
  ⟨(traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub), modPremises_at_free T segs h n E P fr pub hT free01 hbits hm3443 hgd1 hgd2 hpart hrel welds SR R O⟩

/-- The ledger's `Discharged` bundle for the constructed trace. -/
theorem discharged_of_free (T segs h n : Nat)
    (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hT : Specie.Machines.WrapOf.LinkClear T n)
    (free01 : ∀ r d, d ∈ Specie.Machines.ColBuilder.freeBitCols → fr r d = 0 ∨ fr r d = 1)
    (hbits : ∀ r c, c ∈ Specie.Machines.BitSat.bitCols → c ≠ 5422 →
      Specie.Machines.ColBuilder.col c fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ Specie.Machines.ColBuilder.col c fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1)
    (hm3443 : ∀ r, Specie.Machines.ColBuilder.c3443 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨
      Specie.Machines.ColBuilder.c3443 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1)
    -- the two hold guards `HoldGuardsOf` cannot prove for an ARBITRARY `fr`: with no witness
    -- record in scope those cells are unconstrained. Both are DISCHARGED for a trace built from
    -- a `SelData` -- `Specie.Machines.BridgeSelOneHot.holdGuard_bridge_sum` and `.holdGuard_scb2` -- so a
    -- construction supplies them rather than assuming them.
    -- a SUM of 0/1 cells, which can be 2 -- needs the summed selectors ONE-HOT. DISCHARGED at the construction by `Specie.Machines.BridgeSelOneHot.holdGuard_bridge_sum`, from `Specie.Gen.WitnessBool.opPreds`: it pins SLOCKW/SRELW/SREGW to `ot r = some 3/4/5` and `ot r` is one value, so at most one fires.
    (hgd1 : ∀ r, (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 1) * (((((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4374) + (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4375)) + (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4376)) = 0 ∨ (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 1) * (((((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4374) + (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4375)) + (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4376)) = 1)
    -- a SUBTRACTION chain, -1 at `pp 1 = 1, pp 32 = 1, SCB2C1 = 1`. DISCHARGED at the construction by `Specie.Machines.BridgeSelOneHot.holdGuard_scb2`: `c4824` is `pp 1 * SCB2`, so it is gated by `pp 1`, and `pp 32` fires only at row 1 where `SCB2` is 0 -- segment 1 owns the second coinbase and `1 / h = 0` once `2 <= h` (`scb2_row1_zero`).
    (hgd2 : ∀ r, (((((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 1) - (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 32)) - (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4824)) * (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 2953) = 0 ∨ (((((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 1) - (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).pp r 32)) - (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 4824)) * (((traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)).main r 2953) = 1)
    (hpart : ∀ r, fr r 2954 + fr r 2955 + fr r 4374 + fr r 4376 + fr r 2969 = fr r 2953)
    (hrel : ∀ r, fr r 4375 * (1 - fr r 2955) = 0)
    (welds : Specie.Machines.PubWeldSat.PubWelds
      (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub))
    (SR : Specie.Machines.SelDataSat.SelRec fr (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub)) :
    Specie.Machines.GateLedger.Discharged fr
      (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub) :=
  { anchors := Specie.Machines.AnchorsOf.anchorsZero_traceOfFree T fr
      (Specie.Machines.LayoutJoint.ppAll segs h n) pub
    bits := Specie.Machines.BitsOf.bitsBool_traceOfFree T fr
      (Specie.Machines.LayoutJoint.ppAll segs h n) pub
      (Specie.Machines.EnvOf.env_ppAll segs h n fr free01 hpart hrel (fun r => Specie.Machines.PlaceSat.hscb_of SR r)) hbits
    guards := Specie.Machines.EnvOf.guardsBool_ppAll segs h n T fr pub
    welds := welds
    built := fun _ _ => rfl
    env := Specie.Machines.EnvOf.env_ppAll segs h n fr free01 hpart hrel (fun r => Specie.Machines.PlaceSat.hscb_of SR r)
    wrapQuiet := Specie.Machines.WrapOf.wrapQuiet_traceOfFree segs h n T fr pub hT
    holdGuards := Specie.Machines.HoldGuardsOf.holdGuards_traceOfFree segs h n T fr pub
      (Specie.Machines.EnvOf.env_ppAll segs h n fr free01 hpart hrel (fun r => Specie.Machines.PlaceSat.hscb_of SR r)) hm3443 hgd1 hgd2
    selRec := SR }

end Specie.Machines.Completeness
