import Specie.Block.CompactAuthPath

/-!
Compact block AIR: spend authorization at each deletion.
Proves that at every active deletion row, the signature recovered from its paired real
signature group verifies the executed owner and transaction message, unless the explicit
word folds of the deletion rows and the signature groups collide.
-/

namespace Specie.Block.CompactSpendSignature

open Specie.Poseidon2 Specie.Machines.LockAuth Specie.Machines.SigState Specie.Protocol.SigVerifyInst
open CompactSoundness CompactSignature

open Specie.Machines.MsgConnection Specie.Machines.MsgLane Specie.Machines.FoldPair

/-- A reconstructed signature verifies on native message words, or the two word folds collide. -/
theorem native_or_word_collision {s : SigWitness} (E : Word → Lanes) (seed : Word)
    (wf : WellFormed s) (verified : VerifyReconstructed PZ root msg s)
    (binds : msg = txMessage E PZ seed) :
    NativeVerify PZ E root seed s ∨ FoldsCollide PZ ZERO (s.words.map single) ((txWords E seed).map single) := by
  have length : s.words.length = (txWords E seed).length := by rw [verified.2.1]; simp [txWords]
  have folds := verified.1.trans (binds.trans (tx_fold E PZ seed))
  rcases eq_or_collision_map PZ ZERO single single_inj _ _ length folds with words|collision
  · exact Or.inl (native_of_reconstructed wf verified words)
  · exact Or.inr collision

/-- Each active deletion's paired group signature verifies its owner and transaction message. -/
theorem verifies_at_deletion (a : Matrix T) (pi : Nat → K) (segs h groups : Nat)
    (positive : 0 < groups) (fits : groups*256 ≤ T) :
    let fixed := classFixed (T:=T) segs h groups
    let block := CompactLedger.trace (CompactWide.matrix a fixed pi) fixed pi
    let batch := batchTrace a fixed pi
    let ds := delRows block (T-1)
    let gs := groupRows batch T
    CompactSat a fixed pi →
    ¬ (foldCollision (ds.map (ownerAt block)) (gs.map (rootAt batch)) ∨
       foldCollision (ds.map (fun r => word block r 3948)) (gs.map (msgOfGroup batch))) →
    ∀ i (hd : i < ds.length), ∃ base, gs[i]? = some (base+148) ∧
      WellFormed (witnessAt batch base) ∧
      VerifyReconstructed PZ (ownerAt block ds[i]) (word block ds[i] 3948) (witnessAt batch base) := by
  intro fixed block batch ds gs sat nc i hd
  have B := classLayout (a:=a) (pi:=pi) segs h groups positive fits
  have A := CompactSignatureLayout.auth a pi segs h groups fits
  obtain ⟨len,paired⟩ := position_paired_of_compact sat B nc
  have hg : i < gs.length := len ▸ hd
  obtain ⟨owner,msg⟩ := paired i hd hg
  have canon : Specie.Machines.LiftCore.CanonCells batch := CompactLedger.canonical _ _ _
  obtain ⟨base,row,verified⟩ := verify_of_trace canon.prime (CompactAuthPath.sound sat B A) A B (scalar_gates sat).2
    (Specie.Machines.SigPermLiftRaw.ap_perm_of_blocks canon (CompactSignatureBlocks.sig sat)) rfl
    canon (CompactSignatureLayout.laneCanon a pi segs h groups)
    (CompactWotsGates.endpoint sat) (CompactWotsGates.checksum sat) (CompactWotsGates.packing sat)
    (CompactWotsGates.sponge sat) (CompactWotsGates.ends sat) (CompactWotsGates.key sat)
    (CompactSignatureBlocks.wots sat) (fun _ ix => CompactSignatureLayout.group a pi segs h groups fits ix)
    (fun _ ix => CompactSignatureLayout.sponge a pi segs h groups fits ix)
    (fun _ ix _ jx => CompactSignatureLayout.word a pi segs h groups fits ix jx)
    (fun _ ix _ kx => CompactSignatureLayout.chainIndex a pi segs h groups fits ix kx) i hg
  obtain ⟨g,bound,atRow⟩ := Specie.Machines.IndexWalk.group_of_position (scalar_gates sat).2 B i hg
  have start : base = g*256 := Nat.add_right_cancel (row.symm.trans atRow)
  refine ⟨base,?_,?_,?_⟩
  · rw [List.getElem?_eq_getElem hg]
    exact congrArg some row
  · rw [start]
    exact wellFormed_witnessAt canon.prime (CompactSignatureLayout.laneCanon a pi segs h groups)
      (CompactWotsGates.endpoint sat) (CompactWotsGates.packing sat)
      (fun _ jx => CompactSignatureLayout.word a pi segs h groups fits bound jx)
  · rw [owner,msg]
    exact verified

end Specie.Block.CompactSpendSignature
