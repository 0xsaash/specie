import Specie.Machines.BridgeModel
import Mathlib.Tactic

/-!
VK-envelope eligibility rule (rule:bridgeregister.2): which registrations the node admits.

Production checks three things in order when applying a registration: the envelope version is
supported, the chain id is new, and the burn covers `REGISTRATION_FEE`. `EnvelopeOk` is the first:
limb 0 of the config word names the launch envelope version and limbs 2..11 are zero (limb 1, the
staleness window, is a free per-chain parameter). The verifier descriptors play no part; the chain's
verifier is bound separately through the release VK commitment folded into the chain id.
Also here: a decidable mirror `EnvelopeOkB` with an iff, the pinned FRI profile constants, and the
`RegisterAcceptedM` acceptance predicate.
-/

set_option linter.unusedVariables false
set_option autoImplicit false

namespace Specie.Block.BridgeEnvelope

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.BridgeModel


/-- The launch VK envelope version, which fixes the verifier artifact and profile. -/
def ENVELOPE_VERSION_V1 : Int := 1

/-- The production FRI soundness floor for the blowup exponent. -/
def PROD_LOG_BLOWUP : Int := 1
/-- The production FRI soundness floor for the query count. -/
def PROD_NUM_QUERIES : Int := 216
/-- The production FRI soundness floor for grinding bits. -/
def PROD_POW_BITS : Int := 16

/-- The envelope profile a registration is judged against: its version. -/
structure EnvelopeParams where
  ENVELOPE_VERSION : Int

/-- The envelope profile admitted at launch. -/
def launchEnvelope : EnvelopeParams := { ENVELOPE_VERSION := ENVELOPE_VERSION_V1 }


-- spec: rule:bridgeregister
/-- Config word names the admitted envelope version in limb 0 and has zero reserved limbs. -/
def EnvelopeOk (E : EnvelopeParams) (p : RegParams) : Prop :=
  limb p.config 0 = E.ENVELOPE_VERSION
  ∧ ∀ i, 2 ≤ i → i < 12 → limb p.config i = 0

/-- `EnvelopeOk` from its two conjuncts given separately. -/
theorem envelopeOk_of_canonical (E : EnvelopeParams) (p : RegParams)
    (hv : limb p.config 0 = E.ENVELOPE_VERSION) (hz : ∀ i, 2 ≤ i → i < 12 → limb p.config i = 0) :
    EnvelopeOk E p := ⟨hv, hz⟩


/-- Reading a limb at a `Fin 12` index is the word applied there. -/
theorem limb_val (x : Word) (i : Fin 12) : limb x i.val = x i := by
  simp [limb, dif_pos i.isLt]

/-- Decidable equality of two words, limb by limb. -/
def wEqB (x y : Word) : Bool := (List.range 12).all (fun i => decide (limb x i = limb y i))

theorem wEqB_iff {x y : Word} : wEqB x y = true ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi := (List.all_eq_true.mp h) i.val (List.mem_range.mpr i.isLt)
    rw [decide_eq_true_eq, limb_val, limb_val] at hi
    exact hi
  · intro h; subst h; simp [wEqB]

/-- Boolean decision procedure for `EnvelopeOk`. -/
def EnvelopeOkB (E : EnvelopeParams) (p : RegParams) : Bool :=
  decide (limb p.config 0 = E.ENVELOPE_VERSION)
  && (List.range 12).all (fun i => decide (i < 2) || decide (limb p.config i = 0))

/-- `EnvelopeOkB` is true exactly when `EnvelopeOk` holds. -/
theorem envelopeOkB_iff {E : EnvelopeParams} {p : RegParams} : EnvelopeOkB E p = true ↔ EnvelopeOk E p := by
  simp only [EnvelopeOkB, EnvelopeOk, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, List.mem_range]
  constructor
  · rintro ⟨hv, hz⟩
    refine ⟨hv, fun i hi2 hi12 => ?_⟩
    rcases hz i hi12 with hlt | heq
    · omega
    · exact heq
  · rintro ⟨hv, hz⟩
    refine ⟨hv, fun i hi => ?_⟩
    by_cases h : i < 2
    · exact Or.inl h
    · exact Or.inr (hz i (by omega) hi)

-- spec: rule:bridgeregister
-- The fee conjunct is `≤`: production rejects `fee_burned < REGISTRATION_FEE`, while consensus
-- binds the fee exactly, so this predicate is implied by both.
/-- Registration acceptance: chain id fold, envelope, new chain, and fee covered. -/
def RegisterAcceptedM (Q : Params) (E : EnvelopeParams) (H : Prim)
    (r : RegistryM) (cid : Word) (p : RegParams) (feeBurned : Int) : Prop :=
  cid = chainIdFold Q H p ∧ EnvelopeOk E p ∧ ¬ Registered r cid ∧ Q.REGISTRATION_FEE ≤ feeBurned

end Specie.Block.BridgeEnvelope
