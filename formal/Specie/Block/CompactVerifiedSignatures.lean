import Specie.Block.CompactXmssOwner

namespace Specie.Block.CompactVerifiedSignatures

open Specie.Protocol Specie.Protocol.ExecLink Specie.Protocol.SigVerifyInst Specie.Poseidon2
open Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Machines.SegGrammar
open Specie.Machines.LayoutJoint Specie.Machines.LockAuth Specie.Machines.SigState
open Specie.Gen.WitnessBool Specie.Gen.PubOfBlock
open CompactSoundness CompactDigestBinding CompactDeleteOrder CompactBlockWitness CompactLane3Witness CompactSignature
open CompactSpongeWitness (inputRow)
open CompactSignaturePreservation (BlockAssertions)
open BatchMsg.Welds (pairs)
open CompactOwnerInputs (groups data)

theorem pack_from_verified_signatures (Q : Params) (height : Int) (H : Prim) (b : Body Sig)
    (h pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → St) (pub : Nat → Int)
    (gross : Fin b.releases.length → UInt64) (segs : Nat) (count : Nat) (sw : Sig → SigWitness)
    (blockSeed : Matrix T) (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (room : segs*h ≤ T)
    (positive : 0 < count) (groupRoom : count*256 ≤ T) (capacity : totalInputs b ≤ count) :
    let sig := fun i => (Specie.Machines.SigLanes.sigsOf sw b).getD i Specie.Machines.SigLanes.dummySig
    let mask := fun i => decide (i < totalInputs b)
    let g := groups count mask sig
    let sigData := data sig
    let recData := { rest with dMSG := Specie.Machines.SigLanes.msgLaneTx Q height H b (segSpecsOf H b) h }
    let fixed := classFixed (T:=T) segs h g.count
    let seed : Matrix T := fun r => inputRow (blockSeed r) g.count sigData r.val
    let pi := fun j => (pub j : K)
    let extra := CompactSpongeWitness.completed seed fixed g
    let w := wideWitness H b h pl ld sel recData wired pub gross segs g.count extra
    (∀ n, BlockAssertions (rowInputs true w fixed pi n)) →
    (∀ tx ∈ b.txs, ∀ inp ∈ tx.inputs, VerifyReconstructed PZ inp.coin.owner (message Q height H tx) (sw inp.sig)) →
    ∃ compact : Matrix T,
      (∀ n, CompactSchedule.FullGates (compact n) (fixed n) (fixed (CompactWide.nextRow n)) pi) ∧
      CompactSat compact fixed pi ∧ CompactWide.matrix compact fixed pi = w := by
  intro sig mask g sigData recData fixed seed pi extra w block verified
  apply CompactSignedMessage.pack_from_verified_messages Q height H b h pl ld sel rest wired pub gross segs g sw sigData blockSeed
    hs hcb hh fits room positive groupRoom capacity block verified
  intro i tx inp pick
  have membership := List.mem_of_getElem? pick
  obtain ⟨tx',ht,inside⟩ := List.mem_flatMap.mp membership
  obtain ⟨inp',hi,e⟩ := List.mem_map.mp inside
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have v := verified _ ht _ hi
  have len : (pairs b).length = totalInputs b := by simp [pairs,totalInputs,List.length_flatMap]
  have ix : i < g.count := by
    have := (List.getElem?_eq_some_iff.mp pick).1
    change i < count
    omega
  have pickSig : sig i = sw inp'.sig := by
    dsimp only [sig]
    rw [BatchMsg.Welds.sigsOf_eq,List.getD_eq_getElem?_getD,List.getElem?_map,pick]
    rfl
  have valid : VerifyReconstructed PZ inp'.coin.owner (message Q height H tx') (sig i) := by rwa [pickSig]
  have owner := CompactXmssOwner.group_owner blockSeed count mask sig segs h i ix groupRoom valid
  change groupWord extra .owner i = inp'.coin.owner at owner
  apply owner.trans (CompactInputWords.fieldWord_eq _ _).symm
  intro j
  rw [←owner]
  unfold groupWord
  exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (ZMod.val_lt _)⟩

end Specie.Block.CompactVerifiedSignatures
