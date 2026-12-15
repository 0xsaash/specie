import Specie.Block.CompactDeleteOrder
import Specie.Block.OwnerEq
import Specie.Block.BatchMsg

/-!
Compact block AIR: the owner and message words read at deletion rows match the block body.
Proves that each deletion reads the owner of the input at the same position in the body and
the signed message of that input's transaction, both as canonical field representatives.
With these, the compact witness packs from the body itself: the signature checks for each wire
input use its own coin owner and its own transaction message.
-/

namespace Specie.Block.CompactInputWords

open Specie.Protocol Specie.Protocol.ExecLink Specie.Poseidon2
open Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Machines.SegGrammar
open Specie.Machines.LayoutJoint Specie.Machines.LockAuth Specie.Machines.SigState
open Specie.Gen.WitnessBool Specie.Gen.PubOfBlock
open CompactSoundness CompactDigestBinding CompactDeleteOrder CompactBlockWitness CompactLane3Witness CompactSignature

def fieldWord (w : Word) : Word := fun i => ((w i : K).val : Int)

/-- Trace words contain the canonical field representatives of the model's integer limbs. -/
theorem fieldWord_eq (w : Word) (canonical : ∀ i, 0 ≤ w i ∧ w i < (p : Int)) :
    fieldWord w = w := by
  funext i
  exact (ZMod.val_intCast (n := p) (w i)).trans (Int.emod_eq_of_lt (canonical i).1 (canonical i).2)

private theorem owner_columns : ∀ i : Fin 12, wideColumn (12+i.val) = 12+i.val := by decide
private theorem message_columns : ∀ i : Fin 12, wideColumn (230+i.val) = 1520+i.val := by decide

private theorem raw_owner (w : Specie.Machines.WitnessInput.Wit) (wired : Nat → Nat → St) (r : Nat) :
    ∀ i : Fin 12, frOf w wired r (12+i.val) = w.INO r (12+i.val) := by
  intro i; fin_cases i <;> rfl

section
variable {T : Nat} (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (segs groups : Nat) (extra : Matrix T)
local notation "ops" => segSpecsOf H b
local notation "w" => wideWitness H b h pl ld sel rest wired pub gross segs groups extra
local notation "fixed" => classFixed (T:=T) segs h groups
local notation "pi" => (fun j => (pub j : K))
local notation "ledger" => CompactLedger.trace w fixed pi

private theorem owner_cell (hh : 6 ≤ h) (room : segs*h ≤ T) (j : Nat) (hj : j < segs)
    (sp : OpSpec) (op : ops[j]? = some sp) (del : sp.op = 0)
    (amt : Int) (ow sl : Word) (coin : (commitCoins H b)[j]? = some (some (amountWord amt,ow,sl))) :
    ownerAt ledger (j*h) = fieldWord ow := by
  let r : Fin T := ⟨j*h,lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hj (by omega)) room⟩
  let wit := witOf (selDataOfBlock' H b h ops pl ld sel rest)
  let free := frOf wit wired
  have div : j*h/h = j := Nat.mul_div_cancel _ (by omega)
  have f76 : free (j*h) 4376 = 0 := by
    rw [show free (j*h) 4376 = wit.SREGW (j*h) from at_4376 ..]
    change (if decide (otOf ops h (j*h) = some 5) then (1:Int) else 0) = 0
    simp [otOf,div,op,del]
  have low (i : Nat) (hi : i < 2) : free (j*h) i = lb (amountWord amt) i := by
    have read : free (j*h) i = wit.INO (j*h) i := by interval_cases i <;> rfl
    rw [read]
    change inoOf H b h rest.dINO (j*h) i = _
    simp [inoOf,Nat.mul_mod_left,div,coin,show i < 12 by omega,wlimb,lb]
  have high (i : Nat) (hi : i < 12) : free (j*h) (12+i) = lb ow i := by
    rw [show free (j*h) (12+i) = _ from raw_owner wit wired (j*h) ⟨i,hi⟩]
    change inoOf H b h rest.dINO (j*h) (12+i) = _
    simp [inoOf,Nat.mul_mod_left,div,coin,show ¬12+i < 12 by omega,show 12+i < 24 by omega,wlimb,lb]
  have cell := (Specie.Machines.DigestTail.row0_lock segs h groups j free pub (by omega) hj f76
    (amountWord amt) ow (Specie.Machines.DigestMR.amountWord_hz amt) (low 0 (by decide)) (low 1 (by decide)) high).2
  funext i
  have fromBuilder := scalar_from_builder H b h pl ld sel rest wired pub gross segs groups extra r (12+i.val) (by omega)
  rw [owner_columns i] at fromBuilder
  have raw : (wideTrace H b h pl ld sel rest wired (ppAll segs h groups) pub T).main r.val (12+i.val) = ow i := by
    change Specie.Machines.ColBuilder.col (12+i.val) free (ppAll segs h groups) pub (j*h) = _
    simpa only [lb,dite_eq_left i.isLt] using cell i.val i.isLt
  have read : w r (12+i.val) = (ow i : K) := fromBuilder.trans (congrArg (fun z : Int => (z : K)) raw)
  change ((CompactLedger.extend w r.val (12+i.val)).val : Int) = _
  simpa [CompactLedger.extend,r.isLt,fieldWord] using congrArg (fun z : K => (z.val : Int)) read

private theorem selected_map {α : Type} (ss : List OpSpec) (f : Nat → α) :
    (deletionSegments ss).map f =
      (List.range ss.length).flatMap (fun j => if OwnWeld.isDel ss[j]? then [f j] else []) := by
  unfold deletionSegments
  induction List.range ss.length with
  | nil => rfl
  | cons j js ih =>
    cases e : ss[j]? with
    | none => simp [e,OwnWeld.isDel,ih]
    | some a => by_cases hit : a.op = 0 <;> simp [e,OwnWeld.isDel,hit,ih]

/-- Every deletion reads the owner of the input at the same position in the body. -/
theorem owner_inputs (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (room : segs*h ≤ T) :
    ((deletionSegments ops).map (fun j => ownerAt ledger (j*h))) = (deleteOwners b).map fieldWord := by
  rw [selected_map,←OwnerEq.ownerLeaves_eq H b]
  let zs := (segSpecsOf H b).zip (commitCoins H b)
  have lengths := (Specie.Machines.CoinCorr.corr_all H b).length_eq
  have len : zs.length = (segSpecsOf H b).length := by simp [zs,List.length_zip,lengths]
  unfold OwnWeld.ownerLeaves
  rw [List.map_flatMap,←len]
  apply Specie.Machines.BdWeld.range_flatMap_eq zs
  intro j hj
  have bound : j < (segSpecsOf H b).length := by omega
  have op := List.getElem?_eq_getElem (l := segSpecsOf H b) bound
  have pair : zs[j] = ((segSpecsOf H b)[j],(commitCoins H b)[j]'(by omega)) := List.getElem_zip ..
  rw [pair,op]
  by_cases hit : (segSpecsOf H b)[j].op = 0
  · obtain ⟨oc,cc,rel⟩ := Specie.Machines.CoinCorr.corr_at H b j _ op
    cases oc with
    | none => simp [Specie.Machines.CoinCorr.CR] at rel; omega
    | some triple =>
      obtain ⟨aw,ow,sl⟩ := triple
      rcases rel with ⟨_,⟨amt,rfl⟩,_⟩ | ⟨eq,_⟩ | ⟨eq,_⟩ | ⟨eq,_⟩ <;> try omega
      have c := owner_cell H b h pl ld sel rest wired pub gross segs groups extra hh room j (by omega) _ op hit amt ow sl cc
      rw [List.getElem?_eq_getElem (by omega)] at cc
      simp [OwnWeld.isDel,OwnWeld.ownerStep,hit,Option.some.inj cc,c]
  · simp [OwnWeld.isDel,OwnWeld.ownerStep,hit]

/-- Each active deletion reads its transaction's message from the record's message lane. -/
theorem message_inputs (Q : Params) (height : Int)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (room : segs*h ≤ T)
    (lane : rest.dMSG = Specie.Machines.SigLanes.msgLaneTx Q height H b ops h)
    (block : ∀ n, CompactSignaturePreservation.BlockAssertions (rowInputs true w fixed pi n)) :
    ((deletionSegments ops).map (fun j => word ledger (j*h) 3948)) =
      (b.txs.flatMap fun tx => tx.inputs.map fun _ => message Q height H tx).map fieldWord := by
  let dm := Specie.Machines.SigLanes.msgLaneTx Q height H b ops h
  have rows := deletion_rows H b h pl ld sel rest wired pub gross segs groups extra hs hcb hh fits room
  have bs := CompactAuthSeam.blkSat_of_block block
  rw [←BatchMsg.BlockLeaves.leaves_block Q height H b h (by omega),selected_map]
  unfold MsgWeld.msgLeaves
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro j hj
  by_cases hit : OwnWeld.isDel ops[j]? = true
  · have member : j ∈ deletionSegments ops := by
      obtain ⟨sp,e⟩ : ∃ sp, ops[j]? = some sp := ⟨(segSpecsOf H b)[j]'(List.mem_range.mp hj),List.getElem?_eq_getElem _⟩
      simp only [e,OwnWeld.isDel_some] at hit
      apply List.mem_filter.mpr
      exact ⟨hj,by rw [e]; simp [hit]⟩
    have active : j*h ∈ delRows ledger (T-1) := by rw [rows]; exact List.mem_map.mpr ⟨j,member,rfl⟩
    obtain ⟨bound,on⟩ := delRows_elem (T-1) _ active
    let r : Fin T := ⟨j*h,by omega⟩
    have replay := delete_msg_is_txmsg bs (j*h) r.isLt on
    simp only [hit,ite_true,List.map_cons,List.map_nil,List.cons.injEq,and_true]
    rw [←replay]
    funext i
    have fromBuilder := scalar_from_builder H b h pl ld sel rest wired pub gross segs groups extra r (230+i.val) (by omega)
    rw [message_columns i] at fromBuilder
    have raw : (wideTrace H b h pl ld sel rest wired (ppAll segs h groups) pub T).main r.val (1520+i.val) = dm (j*h) i.val := by
      rw [MsgWeld.msg_cell (hk := i.isLt)]
      exact congrFun (congrFun lane (j*h)) i.val
    have read := fromBuilder.trans (congrArg (fun z : Int => (z : K)) raw)
    change ((CompactLedger.extend w r.val (1520+i.val)).val : Int) = _
    simpa [CompactLedger.extend,r.isLt,fieldWord] using congrArg (fun z : K => (z.val : Int)) read
  · simp [hit]
end

open CompactWordWitness (Groups)
open CompactSpongeWitness (SignatureData inputRow)
open CompactSignaturePreservation (BlockAssertions)
open BatchMsg.Welds (pairs)

/-- Packs the compact witness with the message lane built from the body's transactions. -/
theorem pack_from_body_words (Q : Params) (height : Int) (H : Prim) (b : Body Sig)
    (h pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → St) (pub : Nat → Int)
    (gross : Fin b.releases.length → UInt64) (segs : Nat) (settings : Groups) (data : SignatureData)
    (blockSeed : Matrix T) (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (room : segs*h ≤ T)
    (positive : 0 < settings.count) (groupRoom : settings.count*256 ≤ T) (capacity : totalInputs b ≤ settings.count) :
    let recData := { rest with dMSG := Specie.Machines.SigLanes.msgLaneTx Q height H b (segSpecsOf H b) h }
    let g := groupsForBody b settings
    let fixed := classFixed (T:=T) segs h g.count
    let seed : Matrix T := fun r => inputRow (blockSeed r) g.count data r.val
    let pi := fun j => (pub j : K)
    let extra := CompactSpongeWitness.completed seed fixed g
    let w := wideWitness H b h pl ld sel recData wired pub gross segs g.count extra
    (∀ n, BlockAssertions (rowInputs true w fixed pi n)) →
    (∀ i tx inp, (pairs b)[i]? = some (tx,inp) →
      groupWord extra .owner i = fieldWord inp.coin.owner ∧
      groupWord extra .message i = fieldWord (message Q height H tx)) →
    ∃ compact : Matrix T,
      (∀ n, CompactSchedule.FullGates (compact n) (fixed n) (fixed (CompactWide.nextRow n)) pi) ∧
      CompactSat compact fixed pi ∧ CompactWide.matrix compact fixed pi = w := by
  intro recData g fixed seed pi extra w block sigs
  apply pack_from_wire_inputs H b h pl ld sel recData wired pub gross segs settings data blockSeed
    hs hcb hh fits room positive groupRoom capacity block
  intro s i j ij
  let js := deletionSegments (segSpecsOf H b)
  have owners := owner_inputs H b h pl ld sel recData wired pub gross segs g.count extra hh fits room
  have messages := message_inputs H b h pl ld sel recData wired pub gross segs g.count extra Q height hs hcb hh fits room rfl block
  have ownPairs : deleteOwners b = (pairs b).map (fun p => p.2.coin.owner) := by
    simp [deleteOwners,pairs,List.map_flatMap,List.map_map,Function.comp_def]
  rw [ownPairs,List.map_map] at owners
  rw [BatchMsg.Welds.leaves_eq,List.map_map] at messages
  have lengths : js.length = (pairs b).length := by simpa [js] using congrArg List.length owners
  have bound : i < (pairs b).length := (List.getElem?_eq_some_iff.mp ij).1.trans_le lengths.le
  obtain ⟨tx,inp,e⟩ : ∃ tx inp, (pairs b)[i]? = some (tx,inp) :=
    ⟨_,_,List.getElem?_eq_getElem bound⟩
  have sig := sigs i tx inp e
  cases s with
  | owner =>
    have eq := congrArg (fun xs : List Word => xs[i]?) owners
    simp only [List.getElem?_map,ij,e,Option.map_some,Option.some.injEq,Function.comp_apply] at eq
    exact sig.1.trans eq.symm
  | message =>
    have eq := congrArg (fun xs : List Word => xs[i]?) messages
    simp only [List.getElem?_map,ij,e,Option.map_some,Option.some.injEq,Function.comp_apply] at eq
    exact sig.2.trans eq.symm

end Specie.Block.CompactInputWords
