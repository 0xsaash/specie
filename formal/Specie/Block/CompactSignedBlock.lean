import Specie.Block.CompactBlockPrefix
import Specie.Block.CompactVerifiedSignatures

/-!
Proves completeness of the signed compact AIR for a whole block: a standalone wide block trace
of segment height 32, together with verifying signatures for all of its wire inputs, yields a
compact matrix that satisfies the full schedule and the compact constraints. The reconstructed
wide matrix preserves every block cell. It also shows that on a valid body the two compact
release amount limbs reconstruct the decoded gross amount.
-/

namespace Specie.Block.CompactSignedBlock

open Specie.Protocol Specie.Protocol.ExecLink Specie.Protocol.SigVerifyInst Specie.Poseidon2
open Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Machines.SegGrammar
open Specie.Machines.LayoutJoint Specie.Machines.LockAuth Specie.Machines.SigState
open Specie.Gen.WitnessBool Specie.Gen.PubOfBlock
open CompactSoundness CompactDigestBinding CompactDeleteOrder CompactBlockWitness CompactLane3Witness CompactSignature
open CompactSpongeWitness (inputRow)
open CompactSignaturePreservation (BlockAssertions)
open BatchMsg.Welds (pairs)
open CompactOwnerInputs (groups data)

open CompactPacking CompactLane3Operands Specie.Gen.GenPermRaw

/-- The gross amount at each release segment, taken from the placed release list. -/
def wireGross (b : Body Sig) (i : Fin b.releases.length) : UInt64 :=
  UInt64.ofNat b.releases[i].gross.toNat

theorem wireGross_eq {b : Body Sig} (i : Fin b.releases.length)
    (bounds : 0 ≤ b.releases[i].gross ∧ b.releases[i].gross ≤ 4294967295) :
    ((wireGross b i).toNat : Int) = b.releases[i].gross := by
  simp only [wireGross, UInt64.toNat_ofNat]
  change ((b.releases[i].gross.toNat % 18446744073709551616 : Nat) : Int) = _
  omega

/-- On a valid body the two compact release limbs reconstruct the decoded gross amount. -/
theorem release_gross_of_valid (b : Body Sig) (i : Fin b.releases.length)
    (V : ValidBlock Q H sv hid dec pow pop step root bridge broot accepted ctx st hdr b st' ring' bridge')
    (amax : Q.A_MAX = 4294967295) (n : Fin T) (h pl ld sel segs count : Nat)
    (rest : SelData) (wired : Nat → Nat → St) (pub : Nat → Int) (extra : Matrix T)
    (segment : n.val / h = releaseStart H b + i.val) :
    let w := wideWitness H b h pl ld sel rest wired pub (wireGross b) segs count extra
    ((w n 6056).val : Int) + 65536 * (w n 6057).val = b.releases[i].gross := by
  intro w
  have limits := V.release_amounts _ (List.getElem_mem i.isLt)
  have exactGross := wireGross_eq i ⟨limits.1, amax ▸ limits.2.1⟩
  have upper : b.releases[i].gross ≤ 4294967295 := amax ▸ limits.2.1
  have small : (wireGross b i).toNat < 2^32 := by
    exact_mod_cast (show ((wireGross b i).toNat : Int) < 4294967296 by rw [exactGross]; omega)
  have limbs := CompactBlockWitness.release_amount H b h pl ld sel rest wired pub
    (wireGross b) segs count extra n i segment small
  change ((w n 6056).val + 65536 * (w n 6057).val : Nat) = _ at limbs
  omega

/-- A wide block plus verifying input signatures packs into a satisfying signed compact matrix. -/
theorem pack_from_block_and_signatures (Q : Params) (height : Int) (H : Prim) (b : Body Sig)
    (h pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → St) (pub : Nat → Int)
    (segs : Nat) (count : Nat) (sw : Sig → SigWitness)
    (block : Matrix T) (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (room : segs*h ≤ T)
    (positive : 0 < count) (groupRoom : count*256 ≤ T) (capacity : totalInputs b ≤ count) :
    let gross := wireGross b
    let sig := fun i => (Specie.Machines.SigLanes.sigsOf sw b).getD i Specie.Machines.SigLanes.dummySig
    let mask := fun i => decide (i < totalInputs b)
    let g := groups count mask sig
    let sigData := data sig
    let recData := { rest with dMSG := Specie.Machines.SigLanes.msgLaneTx Q height H b (segSpecsOf H b) h }
    let fixed := classFixed (T:=T) segs h g.count
    let seed : Matrix T := fun r => inputRow (block r) g.count sigData r.val
    let pi := fun j => (pub j : K)
    let extra := CompactSpongeWitness.completed seed fixed g
    let w := wideWitness H b h pl ld sel recData wired pub gross segs g.count extra
    (∀ n, BlockAssertions (rowInputs true block fixed pi n)) →
    (∀ n s, RawPermBlock (block n) (CompactWide.position s) (CompactWide.input (block n) (fixed n) pi s)) →
    (∀ n j, ScheduleScalar j → block n (wideColumn j) = laneScalars
      (scalarRow (wideTrace H b h pl ld sel recData wired (ppAll segs h g.count) pub T) n.val)
      (grossAt (releaseStart H b) gross (n.val/h)) j) →
    (∀ tx ∈ b.txs, ∀ inp ∈ tx.inputs, VerifyReconstructed PZ inp.coin.owner (message Q height H tx) (sw inp.sig)) →
    ∃ compact : Matrix T,
      (∀ n, CompactSchedule.FullGates (compact n) (fixed n) (fixed (CompactWide.nextRow n)) pi) ∧
      CompactSat compact fixed pi ∧ CompactWide.matrix compact fixed pi = w ∧
      (∀ r j, j < 6203 → CompactWide.matrix compact fixed pi r j = block r j) := by
  intro gross sig mask g sigData recData fixed seed pi extra w blockOK perms schedule verified
  have keep : ∀ r j, j < 6203 → extra r j = block r j :=
    CompactOwnerInputs.block_prefix block fixed count mask sig
  have eqBlock : ∀ r j, j < 6203 → w r j = block r j :=
    prefix_of_block H b h pl ld sel recData wired pub gross segs g.count extra block keep schedule perms
  have ok := (CompactBlockPrefix.assertions_iff fixed pi eqBlock).mpr blockOK
  obtain ⟨compact,gates,sat,recover⟩ :=
    CompactVerifiedSignatures.pack_from_verified_signatures Q height H b h pl ld sel rest wired pub gross
      segs count sw block hs hcb hh fits room positive groupRoom capacity ok verified
  exact ⟨compact,gates,sat,recover,fun r j h => recover ▸ eqBlock r j h⟩

end Specie.Block.CompactSignedBlock
