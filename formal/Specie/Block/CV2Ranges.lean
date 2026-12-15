import Specie.Block.CV2PayloadInst
import Specie.Block.CollisionIntegration
import Mathlib.Tactic

/-!
Range facts the concrete payload encoders need, assembled from existing bundles.

The encoders apply u32le, u64le and a one-byte count prefix, which reduce silently outside their
ranges. This module collects every range fact the coinbase and release encoders consume (EncRanges)
and derives it from the coinbase and release wire gates, the release amount bounds, the slot bound
and the coinbase count bound. Three facts have no supplier yet and are named in EncRangesResidual:
the release chain limbs, the witness parameter-word limbs, and the witness byte lengths.

It establishes no production correspondence; parser refinement is a separate project.
-/

set_option autoImplicit false

namespace Specie.CV2.Ranges

open Specie.CV2 Specie.CV2.Inst Specie.Protocol Specie.Machines.LockAuth Specie.Machines.FieldCollision

/-- The three encoder range facts that nothing else supplies, each tied to a production check. -/
structure EncRangesResidual {Sig : Type} (d : Decoded Sig) : Prop where
  release_chain : ∀ r ∈ d.releases, ∀ i, Canon (r.chain i)
  witness_params : ∀ W ∈ d.witnesses, Specie.Block.ChainIdConversion.RegParamsCanon W.paramWords
  witness_lens : ∀ W ∈ d.witnesses,
    W.proofBytes.length < 4294967296 ∧ W.vkBytes.length < 4294967296

/-- Every range fact the coinbase and release leaf encoders consume. -/
structure EncRanges {Sig : Type} (d : Decoded Sig) : Prop where
  cb_amount : ∀ p ∈ d.coinbase, 0 ≤ p.1 ∧ p.1 ≤ 4294967295
  cb_owner : ∀ p ∈ d.coinbase, LimbsU32 p.2
  rel_chain : ∀ r ∈ d.releases, LimbsU32 r.chain
  rel_dest : ∀ r ∈ d.releases, LimbsU32 r.dest
  rel_nf : ∀ r ∈ d.releases, LimbsU32 r.nf
  rel_net : ∀ r ∈ d.releases, 0 ≤ r.net ∧ r.net ≤ 4294967295
  param_words : ∀ W ∈ d.witnesses, ∀ w ∈ Specie.Block.ChainIdConversion.paramList W.paramWords, LimbsU32 w
  wit_lens : ∀ W ∈ d.witnesses,
    W.proofBytes.length < 4294967296 ∧ W.vkBytes.length < 4294967296
  rel_slot : ∀ r ∈ d.releases, r.slot < 4294967296
  cb_count : d.coinbase.length ≤ 255

/-- Assembles EncRanges from the existing gates plus the residual facts. -/
theorem encRanges_of_sources {Sig : Type} {Q : Params} {d : Decoded Sig}
    (hcb : Specie.Block.CollisionIntegration.CbWireGate d.coinbase)
    (hrel : Specie.Block.CollisionIntegration.RelWireGate d.releases)
    (hnet : ∀ r ∈ d.releases, Q.FLOOR ≤ r.net ∧ r.net ≤ Q.A_MAX)
    (hfloor0 : 0 ≤ Q.FLOOR) (hamax : Q.A_MAX = 4294967295)
    (hslot : ∀ r ∈ d.releases, r.slot < 1073741824)
    (hcbn : d.coinbase.length ≤ Q.MAXCB) (hmaxcb : Q.MAXCB = 2)
    (R : EncRangesResidual d) : EncRanges d where
  cb_amount := fun p hp => (hcb p hp).1
  cb_owner := fun p hp => limbsU32_of_canon (hcb p hp).2
  rel_chain := fun r hr => limbsU32_of_canon (R.release_chain r hr)
  rel_dest := fun r hr => limbsU32_of_canon (hrel r hr).2
  rel_nf := fun r hr => limbsU32_of_canon (hrel r hr).1
  rel_net := fun r hr => by
    obtain ⟨h1, h2⟩ := hnet r hr
    rw [hamax] at h2
    exact ⟨le_trans hfloor0 h1, h2⟩
  param_words := fun W hW w hw => limbsU32_of_canon (fun i => R.witness_params W hW w hw i)
  wit_lens := fun W hW => R.witness_lens W hW
  rel_slot := fun r hr => by have := hslot r hr; omega
  cb_count := by rw [hmaxcb] at hcbn; omega


/-- A coinbase owner word reads back limb by limb from its 48 bytes. -/
theorem coinbase_owner_faithful {Sig : Type} {d : Decoded Sig} (E : EncRanges d)
    {p : Int × Word} (hp : p ∈ d.coinbase) (i : Fin 12) :
    limbDec (wordBytes p.2) i.val = (p.2 i).toNat :=
  wordBytes_faithful (E.cb_owner p hp) i

/-- Release chain, dest and nf words each read back limb by limb. -/
theorem release_words_faithful {Sig : Type} {d : Decoded Sig} (E : EncRanges d)
    {r : Release} (hr : r ∈ d.releases) (i : Fin 12) :
    limbDec (wordBytes r.chain) i.val = (r.chain i).toNat
    ∧ limbDec (wordBytes r.dest) i.val = (r.dest i).toNat
    ∧ limbDec (wordBytes r.nf) i.val = (r.nf i).toNat :=
  ⟨wordBytes_faithful (E.rel_chain r hr) i, wordBytes_faithful (E.rel_dest r hr) i,
   wordBytes_faithful (E.rel_nf r hr) i⟩

/-- Distinct coinbase owner words encode to distinct 48-byte strings. -/
theorem coinbase_owner_inj {Sig : Type} {d : Decoded Sig} (E : EncRanges d)
    {p q : Int × Word} (hp : p ∈ d.coinbase) (hq : q ∈ d.coinbase)
    (h : wordBytes p.2 = wordBytes q.2) : p.2 = q.2 :=
  wordBytes_inj (E.cb_owner p hp) (E.cb_owner q hq) h

end Specie.CV2.Ranges
