import Specie.Block.CompactInputWords
import Specie.Protocol.SigVerifyInst

/-!
Connects the signed message of each signature group in the compact trace to verified signatures.
A group's emitted message is the Poseidon2 fold of its sixteen packed words in signing order.
Packing each signature's base-four WOTS digits into those words and supplying groups in body
order, a verified signature makes the group's message equal the transaction's signing message.
With the owner comparison against the same group's XMSS root, the block packs into a satisfying
compact matrix.
-/

namespace Specie.Block.CompactSignedMessage

open Specie.Poseidon2 Specie.Machines.LockAuth Specie.Machines.PermFaithful
open CompactSoundness CompactDigestWitness CompactSignature CompactSignatureConstruction CompactPermProjection
open CompactWordWitness (Groups Words)
open Specie.Machines.MsgLane (single)

private def word (a : Matrix T) (r : Fin T) (j : Nat) : Word :=
  fun i => ((a r (6203+(j+i.val))).val : Int)

private theorem absorb (src fixed : Matrix T) (r : Fin T) :
    let a := fillWide src fixed
    word a r 1336 = PZ (word a r 1133) (single ((a r (6203+1131)).val : Int)) := by
  intro a
  let e := rowInputs true a fixed (fun _ => 0) r
  have window : Window e 4010 := by
    intro k hk
    have limits := of_decide_eq_true hk
    have bound : 2638 ≤ k ∧ k-2638 < 2640 := by omega
    have site : CompactSignatureWiring.isPermutation k = true := by
      simp [CompactSignatureWiring.isPermutation,CompactSignatureWiring.sites]; omega
    have eq := permutation_equations src fixed (fun _ => 0) r ⟨k-2638,bound.2⟩
    simpa only [Nat.add_sub_of_le bound.1] using eq (by simpa only [Nat.add_sub_of_le bound.1] using site)
  have read (j : Nat) : cell e j = a r (6203+j) := by
    change CompactWide.read (a r) (3759+j) = _
    simp [CompactWide.read,show ¬3759+j < 1903 by omega,show ¬3759+j < 2118 by omega,
      show ¬3759+j < 2333 by omega,show ¬3759+j < 2548 by omega]
  have target := CompactChangeWord.withInput
    (Specie.Gen.GenPermConnect.raw_to_perm (spongeBlock_of_window e window))
    (y := packW (ofWord (word a r 1133)) (ofWord (single ((a r (6203+1131)).val : Int)))) (by
      intro j hj
      by_cases small : j < 12
      · simp [scalarInput,packW,small,ofWord,read,word]
      · by_cases eq : j = 12
        · subst j; simp [scalarInput,packW,ofWord,single,read]
        · simp [scalarInput,packW,small,ofWord,show j-12<12 by omega,single,eq,show j-12≠0 by omega])
  funext i
  have out := perm_block_faithful target i.val (by omega)
  rw [read] at out
  exact congrArg (fun z : K => (z.val : Int)) out

def inputs (w : Words) (n : Nat) : List Word :=
  (List.range n).map fun i => single ((w ⟨i%16,by omega⟩).val : Int)

set_option maxRecDepth 8192 in
/-- A group's emitted message is the fold of its sixteen packed words; other groups do not enter. -/
theorem group_message (seed : Matrix T) (g : Groups) (segs h p : Nat)
    (room : g.count*256 ≤ T) (realGroup : p < g.count) :
    let fixed := classFixed (T:=T) segs h g.count
    let a := CompactSpongeWitness.completed seed fixed g
    CompactDeleteOrder.groupWord a .message p = (inputs (g.words p) 16).foldl PZ ZERO := by
  intro fixed a
  let row (n : Nat) (hn : n ≤ 128) : Fin T := ⟨p*256+n,by omega⟩
  have enabled (n : Nat) (hn : n < 128) :
      fixed (row n (by omega)) 52 = if n%8 = 7 then 1 else 0 := by
    simp (config := {decide := true}) [fixed,classFixed,Specie.Machines.LayoutJoint.ppAll,row,
      show p*256+n < g.count*256 by omega,Nat.mod_eq_of_lt (show n<256 by omega),hn]
  have nx (n : Nat) (hn : n < 128) :
      CompactWide.nextRow (row n (by omega)) = row (n+1) (by omega) := by
    apply Fin.ext
    change (p*256+n+1)%T = p*256+(n+1)
    rw [Nat.mod_eq_of_lt (show p*256+n+1<T by omega)]; omega
  have invariant (n : Nat) (hn : n ≤ 128) :
      word a (row n hn) 1133 = (inputs (g.words p) (n/8)).foldl PZ ZERO := by
    induction n with
    | zero =>
      funext i
      change ((a (row 0 hn) (6203+(1133+i.val))).val : Int) = 0
      rw [show a (row 0 hn) _ = 0 from CompactSpongeWitness.first_word seed fixed g _ (by simp [row]) i]
      rfl
    | succ n ih =>
      have lt : n < 128 := by omega
      let r := row n (by omega)
      have step (i : Fin 12) :
          a (CompactWide.nextRow r) (6203+(1133+i.val)) =
          if fixed r 52 = 1 then a r (6203+(1336+i.val)) else a r (6203+(1133+i.val)) :=
        CompactSpongeWitness.next_word seed fixed g r
        (by dsimp [r,row]; omega) (by dsimp [r,row]; omega) i
      simp only [r,nx n lt,enabled n lt] at step
      have old := ih (by omega)
      by_cases endWord : n%8 = 7
      · have state : word a (row (n+1) hn) 1133 = word a r 1336 := by
          funext i; exact congrArg (fun z : K => (z.val : Int)) (by simpa [endWord,r] using step i)
        have packed := CompactWordWitness.packed_word_end (CompactSpongeWitness.seedOf seed fixed g) fixed g r
          (by dsimp [r,row]; omega) (by dsimp [r,row]; omega) (by dsimp [r,row]; omega)
        have input : a r (6203+1131) = ((g.words p ⟨n/8,by omega⟩).val : K) := by
          simpa [r,row,Nat.mod_eq_of_lt (show n < 256 by omega),show (p*256+n)/256 = p by omega] using packed
        have eval : word a r 1336 = PZ (word a r 1133) (single ((a r (6203+1131)).val : Int)) := absorb _ fixed r
        rw [state,eval,input,show word a r 1133 = _ from old,show (n+1)/8=n/8+1 by omega]
        simp [inputs,List.range_succ,List.foldl_append,Nat.mod_eq_of_lt (show n/8<16 by omega)]
        have bound := (g.words p ⟨n/8,by omega⟩).isLt
        rw [Int.emod_eq_of_lt (by positivity) (by change _ < 2130706433; omega)]
      · rw [show (n+1)/8=n/8 by omega,←old]
        funext i; exact congrArg (fun z : K => (z.val : Int)) (by simpa [endWord,show (0:K)≠1 by decide] using step i)
  have last := invariant 128 (by decide)
  rw [←last]
  funext i
  have transfer := CompactSpongeWitness.next_word seed fixed g (row 127 (by decide))
    (by dsimp [row]; omega) (by dsimp [row]; omega) i
  simp only [nx 127 (by decide),enabled 127 (by decide)] at transfer
  change ((CompactLedger.extend a (p*256+127) _).val : Int) = _
  simp only [CompactLedger.extend,dite_eq_left (show p*256+127<T by omega),CompactDigestBinding.itemCol]
  exact congrArg (fun z : K => (z.val : Int)) (by simpa only [ite_true,↓reduceIte] using transfer.symm)

open Specie.Protocol.SigVerifyInst Specie.Machines.WotsPacking

/-- Pack the eight base-four signature digits at each of the sixteen word positions. -/
def signatureWords (s : SigWitness) : Words := fun j =>
  ⟨(pk s.digits (8*j.val) 8).toNat % 65536,by omega⟩

theorem signature_words {s : SigWitness} (v : VerifyReconstructed PZ root msg s) :
    (List.range 16).map (fun i => ((signatureWords s ⟨i%16,by omega⟩).val : Int)) = s.words := by
  rw [v.2.1]
  apply List.map_congr_left
  intro j hj
  have bound := List.mem_range.mp hj
  have ⟨lo,hi⟩ := pk_bounds (d := s.digits) (wb := 8*j) 8
    (fun i hi => v.2.2.1 _ (by omega))
  change pk s.digits (8*j) 8 ≤ 65535 at hi
  simp [signatureWords,Nat.mod_eq_of_lt bound,
    Nat.mod_eq_of_lt (show (pk s.digits (8*j) 8).toNat < 65536 by omega),Int.toNat_of_nonneg lo]

private theorem signed_inputs {s : SigWitness} (v : VerifyReconstructed PZ root msg s) :
    inputs (signatureWords s) 16 = s.words.map single := by
  rw [←signature_words v]
  simp [inputs,List.map_map,Function.comp_def]

/-- Every WOTS chain, checksum chains included, uses the digit of the verified signature. -/
theorem signature_digits {s : SigWitness} (v : VerifyReconstructed PZ root msg s) (i : Fin 133) :
    ((CompactWordWitness.digits (signatureWords s) i).val : Int) = s.digits i.val := by
  rw [CompactWordWitness.digits_spec,signature_words v,verify_digits_extracted v i.val i.isLt]

/-- Supply each group's words from its signature, in body order. -/
def signedGroups (settings : Groups) (sw : Sig → SigWitness) (b : Specie.Protocol.Body Sig) : Groups :=
  {settings with words := fun i => signatureWords ((Specie.Machines.SigLanes.sigsOf sw b).getD i Specie.Machines.SigLanes.dummySig)}

open Specie.Protocol Specie.Protocol.ExecLink Specie.Machines.WitnessSel Specie.Machines.WitnessOf
open Specie.Machines.SegGrammar Specie.Machines.LayoutJoint Specie.Machines.SigState
open Specie.Gen.WitnessBool Specie.Gen.PubOfBlock
open CompactInputWords CompactDeleteOrder CompactBlockWitness CompactLane3Witness
open CompactSpongeWitness (SignatureData inputRow)
open CompactSignaturePreservation (BlockAssertions)
open BatchMsg.Welds (pairs)

/-- Pack a block whose input signatures verify, binding each group's message to its input. -/
theorem pack_from_verified_messages (Q : Params) (height : Int) (H : Prim) (b : Body Sig)
    (h pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → St) (pub : Nat → Int)
    (gross : Fin b.releases.length → UInt64) (segs : Nat) (settings : Groups) (sw : Sig → SigWitness) (data : SignatureData)
    (blockSeed : Matrix T) (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (room : segs*h ≤ T)
    (positive : 0 < settings.count) (groupRoom : settings.count*256 ≤ T) (capacity : totalInputs b ≤ settings.count) :
    let sigSettings := signedGroups settings sw b
    let recData := { rest with dMSG := Specie.Machines.SigLanes.msgLaneTx Q height H b (segSpecsOf H b) h }
    let g := groupsForBody b sigSettings
    let fixed := classFixed (T:=T) segs h g.count
    let seed : Matrix T := fun r => inputRow (blockSeed r) g.count data r.val
    let pi := fun j => (pub j : K)
    let extra := CompactSpongeWitness.completed seed fixed g
    let w := wideWitness H b h pl ld sel recData wired pub gross segs g.count extra
    (∀ n, BlockAssertions (rowInputs true w fixed pi n)) →
    (∀ tx ∈ b.txs, ∀ inp ∈ tx.inputs, VerifyReconstructed PZ inp.coin.owner (message Q height H tx) (sw inp.sig)) →
    (∀ i tx inp, (pairs b)[i]? = some (tx,inp) →
      groupWord extra .owner i = fieldWord inp.coin.owner) →
    ∃ compact : Matrix T,
      (∀ n, CompactSchedule.FullGates (compact n) (fixed n) (fixed (CompactWide.nextRow n)) pi) ∧
      CompactSat compact fixed pi ∧ CompactWide.matrix compact fixed pi = w := by
  intro sigSettings recData g fixed seed pi extra w block verified owners
  apply pack_from_body_words Q height H b h pl ld sel rest wired pub gross segs sigSettings data blockSeed
    hs hcb hh fits room positive groupRoom capacity block
  intro i tx inp pick
  refine ⟨owners i tx inp pick, ?_⟩
  have membership := List.mem_of_getElem? pick
  obtain ⟨tx',ht,inside⟩ := List.mem_flatMap.mp membership
  obtain ⟨inp',hi,e⟩ := List.mem_map.mp inside
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have v := verified _ ht _ hi
  have len : (pairs b).length = totalInputs b := by simp [pairs,totalInputs,List.length_flatMap]
  have ix : i < g.count := by
    have := (List.getElem?_eq_some_iff.mp pick).1
    change i < settings.count
    omega
  have sig : (Specie.Machines.SigLanes.sigsOf sw b).getD i Specie.Machines.SigLanes.dummySig = sw inp'.sig := by
    rw [BatchMsg.Welds.sigsOf_eq,List.getD_eq_getElem?_getD,List.getElem?_map,pick]
    rfl
  have words : g.words i = signatureWords (sw inp'.sig) := congrArg signatureWords sig
  have out := group_message seed g segs h i groupRoom ix
  change groupWord extra .message i = _ at out
  rw [words,signed_inputs v,v.1] at out
  apply out.trans (fieldWord_eq _ _).symm
  intro j
  rw [←out]
  unfold groupWord
  exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (ZMod.val_lt _)⟩

end Specie.Block.CompactSignedMessage
