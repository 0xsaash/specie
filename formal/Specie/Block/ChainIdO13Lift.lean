import Specie.Gen.ExtractedChainIdO13
import Specie.Block.BridgeEnvelope
import Specie.Machines.Poseidon2Spec
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
The chain-id AIR's config-word pins enforce the registration envelope rule.

`EnvelopeOk` states the native acceptance rule for a registration's parameters. This module shows
that the eleven gates extracted from `ChainIdFold24Air::eval`, which pin the config word of the
public inputs, imply `EnvelopeOk launchEnvelope` for the parameters read off those inputs, and
that the rule implies the gates (completeness).

Gates vanish modulo p = 2130706433, so the premises are `g % P = 0`; integer equality is recovered
from canonical bounds on the public inputs (`hpub`, asked only at the pinned indices).
Not established: that the baked verifying key commits to this AIR, or that the parameters read
off the public inputs are those of the registration on the wire. The release verifying-key
commitment and the staleness window are free per-chain parameters and are deliberately not pinned.
-/

set_option linter.unusedVariables false
set_option autoImplicit false

namespace Specie.Block.ChainIdO13Lift

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.BridgeModel Specie.Block.BridgeEnvelope
open Specie.Extracted.ChainIdO13

/-- The KoalaBear modulus the AIR's gates vanish modulo (one definition, in
`Specie.Poseidon2.p`, coerced). -/
def P : Int := Specie.Poseidon2.p

/-- The 12-limb word at public-input offset `off`. -/
def wordAt (pub_ : Row) (off : Nat) : Word := fun i => pub_ (off + i.val)


/-- The five registered parameter words read off the public inputs, in `param_words()` order. -/
def paramsAt (pub_ : Row) : RegParams :=
  { burnContract := wordAt pub_ 0, anchorGenesis := wordAt pub_ 12, recoveryRule := wordAt pub_ 24,
    releaseVkCommit := wordAt pub_ 36, config := wordAt pub_ 48 }

theorem limb_wordAt (pub_ : Row) (off i : Nat) (hi : i < 12) :
    limb (wordAt pub_ off) i = pub_ (off + i) := by
  simp [limb, wordAt, dif_pos hi]

/-- The modulus numeral; stated so arithmetic tactics that abstract the coercion can be
given the value (`omega` otherwise keeps `P` as an atom). -/
theorem P_eq : P = (2130706433 : Int) := rfl

/-- Two canonical integers congruent modulo P are equal. -/
theorem pinned {x c : Int} (hx : 0 ≤ x ∧ x < P) (hc : 0 ≤ c ∧ c < P) (h : (x - c) % P = 0) : x = c := by
  simp only [P_eq] at *
  omega

/-- Two words agree when their twelve limbs do. -/
theorem word_ext {x y : Word} (h : ∀ i, i < 12 → limb x i = limb y i) : x = y := by
  funext i
  have hi := h i.val i.isLt
  simpa [limb, dif_pos i.isLt] using hi

/-- The public inputs the gates pin are canonical; input 49 (staleness window) is left free. -/
def O13Canon (pub_ : Row) : Prop := ∀ i, (i = 48 ∨ (50 ≤ i ∧ i < 60)) → 0 ≤ pub_ i ∧ pub_ i < P

/-- The eleven extracted gates, as modular facts, imply the launch envelope rule. -/
theorem envelopeOk_of_o13_gates
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hpub : O13Canon pub_)
    (h0 : ogc0 l n lp np pub_ FIRST LAST TRANS % P = 0)
    (h1 : ogc1 l n lp np pub_ FIRST LAST TRANS % P = 0)
    (h2 : ogc2 l n lp np pub_ FIRST LAST TRANS % P = 0)
    (h3 : ogc3 l n lp np pub_ FIRST LAST TRANS % P = 0)
    (h4 : ogc4 l n lp np pub_ FIRST LAST TRANS % P = 0)
    (h5 : ogc5 l n lp np pub_ FIRST LAST TRANS % P = 0)
    (h6 : ogc6 l n lp np pub_ FIRST LAST TRANS % P = 0)
    (h7 : ogc7 l n lp np pub_ FIRST LAST TRANS % P = 0)
    (h8 : ogc8 l n lp np pub_ FIRST LAST TRANS % P = 0)
    (h9 : ogc9 l n lp np pub_ FIRST LAST TRANS % P = 0)
    (h10 : ogc10 l n lp np pub_ FIRST LAST TRANS % P = 0) :
    EnvelopeOk launchEnvelope (paramsAt pub_) := by
  have z : (0 : Int) ≤ 0 ∧ (0 : Int) < P := by simp only [P_eq]; omega
  have one : (0 : Int) ≤ 1 ∧ (1 : Int) < P := by simp only [P_eq]; omega
  simp only [ogc0, ogc1, ogc2, ogc3, ogc4, ogc5, ogc6, ogc7, ogc8, ogc9, ogc10] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have e48 : pub_ 48 = 1 := pinned (hpub 48 (Or.inl rfl)) one h0
  have e50 : pub_ 50 = 0 := pinned (hpub 50 (Or.inr ⟨by omega, by omega⟩)) z h1
  have e51 : pub_ 51 = 0 := pinned (hpub 51 (Or.inr ⟨by omega, by omega⟩)) z h2
  have e52 : pub_ 52 = 0 := pinned (hpub 52 (Or.inr ⟨by omega, by omega⟩)) z h3
  have e53 : pub_ 53 = 0 := pinned (hpub 53 (Or.inr ⟨by omega, by omega⟩)) z h4
  have e54 : pub_ 54 = 0 := pinned (hpub 54 (Or.inr ⟨by omega, by omega⟩)) z h5
  have e55 : pub_ 55 = 0 := pinned (hpub 55 (Or.inr ⟨by omega, by omega⟩)) z h6
  have e56 : pub_ 56 = 0 := pinned (hpub 56 (Or.inr ⟨by omega, by omega⟩)) z h7
  have e57 : pub_ 57 = 0 := pinned (hpub 57 (Or.inr ⟨by omega, by omega⟩)) z h8
  have e58 : pub_ 58 = 0 := pinned (hpub 58 (Or.inr ⟨by omega, by omega⟩)) z h9
  have e59 : pub_ 59 = 0 := pinned (hpub 59 (Or.inr ⟨by omega, by omega⟩)) z h10
  refine envelopeOk_of_canonical _ _ ?_ ?_
  · show limb (wordAt pub_ 48) 0 = launchEnvelope.ENVELOPE_VERSION
    rw [limb_wordAt _ 48 0 (by omega)]
    simpa [launchEnvelope, ENVELOPE_VERSION_V1] using e48
  · intro i hi2 hi12
    show limb (wordAt pub_ 48) i = 0
    rw [limb_wordAt _ 48 i hi12]
    interval_cases i <;> simpa using
      (by first | exact e50 | exact e51 | exact e52 | exact e53 | exact e54
                | exact e55 | exact e56 | exact e57 | exact e58 | exact e59)

/-- The eleven pins hold, as one proposition over the public inputs. -/
def O13SatPub (pub_ : Row) : Prop :=
  ∀ l n lp np : Row, ∀ FIRST LAST TRANS : Int,
    ogc0 l n lp np pub_ FIRST LAST TRANS % P = 0 ∧ ogc1 l n lp np pub_ FIRST LAST TRANS % P = 0 ∧
    ogc2 l n lp np pub_ FIRST LAST TRANS % P = 0 ∧ ogc3 l n lp np pub_ FIRST LAST TRANS % P = 0 ∧
    ogc4 l n lp np pub_ FIRST LAST TRANS % P = 0 ∧ ogc5 l n lp np pub_ FIRST LAST TRANS % P = 0 ∧
    ogc6 l n lp np pub_ FIRST LAST TRANS % P = 0 ∧ ogc7 l n lp np pub_ FIRST LAST TRANS % P = 0 ∧
    ogc8 l n lp np pub_ FIRST LAST TRANS % P = 0 ∧ ogc9 l n lp np pub_ FIRST LAST TRANS % P = 0 ∧
    ogc10 l n lp np pub_ FIRST LAST TRANS % P = 0

/-- The packaged form of the envelope rule, from all pins holding. -/
theorem envelopeOk_of_o13SatPub (pub_ : Row) (hpub : O13Canon pub_) (h : O13SatPub pub_) :
    EnvelopeOk launchEnvelope (paramsAt pub_) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    h (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 0 0
  exact envelopeOk_of_o13_gates _ _ _ _ _ 0 0 0 hpub h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

/-- Completeness: an accepted envelope makes every pin gate vanish. -/
theorem o13SatPub_of_envelopeOk (pub_ : Row) (h : EnvelopeOk launchEnvelope (paramsAt pub_)) :
    O13SatPub pub_ := by
  obtain ⟨hv, hz⟩ := h
  rw [show (paramsAt pub_).config = wordAt pub_ 48 from rfl] at hv hz
  rw [limb_wordAt _ 48 0 (by omega)] at hv
  simp only [launchEnvelope, ENVELOPE_VERSION_V1] at hv
  norm_num at hv
  have ez : ∀ k, 2 ≤ k → k < 12 → pub_ (48 + k) = 0 := by
    intro k h2 h12
    have hk := hz k h2 h12
    rwa [limb_wordAt _ 48 k h12] at hk
  have e50 := ez 2 (by omega) (by omega); have e51 := ez 3 (by omega) (by omega)
  have e52 := ez 4 (by omega) (by omega); have e53 := ez 5 (by omega) (by omega)
  have e54 := ez 6 (by omega) (by omega); have e55 := ez 7 (by omega) (by omega)
  have e56 := ez 8 (by omega) (by omega); have e57 := ez 9 (by omega) (by omega)
  have e58 := ez 10 (by omega) (by omega); have e59 := ez 11 (by omega) (by omega)
  norm_num at e50 e51 e52 e53 e54 e55 e56 e57 e58 e59
  intro l n lp np FIRST LAST TRANS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ogc0, ogc1, ogc2, ogc3, ogc4, ogc5, ogc6, ogc7, ogc8, ogc9, ogc10]
  · simp [hv]
  · simp [e50]
  · simp [e51]
  · simp [e52]
  · simp [e53]
  · simp [e54]
  · simp [e55]
  · simp [e56]
  · simp [e57]
  · simp [e58]
  · simp [e59]

end Specie.Block.ChainIdO13Lift
