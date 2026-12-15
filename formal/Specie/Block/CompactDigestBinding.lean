import Specie.Block.CompactSpongeWitness

/-!
Compact block AIR: binding the signature component's two digests to the block's deletions.
Each real signature group contributes its XMSS root and its message sponge output to two
ordered Poseidon2 folds. Proves that the final accumulator words are exactly those folds, that
each final public-input comparison is equivalent to equality with the matching fold over the
block's deletion rows, and that both public binds follow when the signature builder uses the
same ordered owners and messages as the deletion rows.
-/

namespace Specie.Block.CompactDigestBinding

open Specie.Poseidon2 Specie.Machines.LockAuth Specie.Machines.PermFaithful
open CompactSoundness CompactDigestWitness CompactSignature CompactSignatureConstruction CompactPermProjection

/-- Row within a group carrying its XMSS root (148) or its message sponge output (127). -/
def offset : Side → Nat | .owner => 148 | .message => 127
def itemCol : Side → Nat | .owner => 2264 | .message => 1336

private def wordAt (a : Matrix T) (r col : Nat) : Word :=
  fun i => ((CompactLedger.extend a r (6203+(col+i.val))).val : Int)

def groupItems (a : Matrix T) (s : Side) (active : Nat → Bool) (n : Nat) : List Word :=
  ((List.range n).filter active).map fun g => wordAt a (g*256+offset s) (itemCol s)

private theorem wordAt_fin (a : Matrix T) (r : Fin T) (j : Nat) (i : Fin 12) :
    wordAt a r.val j i = ((a r (6203+(j+i.val))).val : Int) := by
  simp [wordAt,CompactLedger.extend,r.isLt]

private theorem fold_step (a : Matrix T) (s : Side) (active : Nat → Bool) (n : Nat) :
    (groupItems a s active (n+1)).foldl PZ ZERO =
      if active n then PZ ((groupItems a s active n).foldl PZ ZERO) (wordAt a (n*256+offset s) (itemCol s))
      else (groupItems a s active n).foldl PZ ZERO := by
  cases h : active n <;> simp [groupItems,List.range_succ,List.filter_append,List.foldl_append,h]

private theorem window (src fixed : Matrix T) (pi : Nat → K) (r : Fin T) (s : Side) :
    Window (rowInputs true (fillWide src fixed) fixed pi r) (match s with | .owner => 5014 | .message => 4225) := by
  intro k hk
  have limits := of_decide_eq_true hk
  have bound : 2638 ≤ k ∧ k-2638 < 2640 := by cases s <;> simp_all <;> omega
  have target : CompactSignatureWiring.isPermutation k = true := by
    cases s <;> simp only at limits <;> simp [CompactSignatureWiring.isPermutation,CompactSignatureWiring.sites] <;> omega
  have eq := permutation_equations src fixed pi r ⟨k-2638,bound.2⟩
  simpa only [Nat.add_sub_of_le bound.1] using eq (by simpa only [Nat.add_sub_of_le bound.1] using target)

private theorem fold_output (src fixed : Matrix T) (r : Fin T) (s : Side) :
    let a := fillWide src fixed
    wordAt a r.val (output s) = PZ (wordAt a r.val (acc s)) (wordAt a r.val (itemCol s)) := by
  intro a
  let e := rowInputs true a fixed (fun _ => 0) r
  let base := match s with | .owner => 2300 | .message => 1372
  have raw : Specie.Gen.GenPermRaw.RawPermBlock (cell e) base (input e (acc s) (itemCol s)) := by
    cases s with
    | owner => exact rootBlock_of_window _ (window src fixed _ r .owner)
    | message => exact messageBlock_of_window _ (window src fixed _ r .message)
  have read (j : Nat) : cell e j = a r (6203+j) := by
    change CompactWide.read (a r) (3759+j) = _
    simp [CompactWide.read,show ¬3759+j < 1903 by omega,show ¬3759+j < 2118 by omega,
      show ¬3759+j < 2333 by omega,show ¬3759+j < 2548 by omega]
  have target := CompactChangeWord.withInput (Specie.Gen.GenPermConnect.raw_to_perm raw)
    (y := packW (ofWord (wordAt a r.val (acc s))) (ofWord (wordAt a r.val (itemCol s)))) (by
      intro j hj
      by_cases small : j < 12
      · simp [input,packW,small,ofWord,read,wordAt_fin]
      · simp [input,packW,small,ofWord,show j-12<12 by omega,read,wordAt_fin])
  funext i
  have out := perm_block_faithful target i.val (by omega)
  rw [read,show base+119+3*24 = output s by cases s <;> rfl] at out
  exact (wordAt_fin a r (output s) i).trans (congrArg (fun z : K => (z.val : Int)) out)

private theorem update_word (raw fixed : Matrix T) (active : Nat → Bool) (r : Fin T) (s : Side) :
    let a := witness raw fixed active
    (fun i : Fin 12 => ((updated a r s i).val : Int)) =
      if active (r.val/256) then PZ (wordAt a r.val (acc s)) (wordAt a r.val (itemCol s))
      else wordAt a r.val (acc s) := by
  intro a
  rw [←show wordAt a r.val (output s) = _ from fold_output (source raw fixed active) fixed r s]
  funext i
  cases h : active (r.val/256) <;> simp [updated,a,read_flag,flag,h,selected,wordAt_fin]

private def before (s : Side) (n : Nat) := (n + (255-offset s))/256

private theorem enabled_at (segs h count : Nat) (r : Fin T) (s : Side) (inside : r.val < count*256) :
    classFixed segs h count r (enabled s) = if r.val%256 = offset s then 1 else 0 := by
  by_cases hit : r.val%256 = offset s
  · cases s <;> simp (config := {decide := true}) [offset] at hit ⊢ <;>
      simp (config := {decide := true}) [classFixed,Specie.Machines.LayoutJoint.ppAll,inside,hit]
  · cases s <;> simp (config := {decide := true}) [offset] at hit ⊢ <;>
      simp (config := {decide := true}) [classFixed,Specie.Machines.LayoutJoint.ppAll,inside,hit]

private theorem before_fold (raw : Matrix T) (active : Nat → Bool) (segs h count : Nat)
    (room : count*256 ≤ T) (s : Side) (n : Nat) (inside : n < count*256) :
    let fixed := classFixed (T:=T) segs h count
    let a := witness raw fixed active
    wordAt a n (acc s) = (groupItems a s active (before s n)).foldl PZ ZERO := by
  intro fixed a
  induction n with
  | zero =>
    have pos : 0 < T := by omega
    let r : Fin T := ⟨0,pos⟩
    have start : before s 0 = 0 := by cases s <;> decide
    rw [start]
    funext i
    change wordAt a r.val (acc s) i = 0
    rw [wordAt_fin,show a r _ = _ from read_acc raw fixed active r s i]
    cases s <;> simp [r,stateAt,limb]
  | succ n ih =>
    let r : Fin T := ⟨n,by omega⟩
    have lt : r.val+1 < T := by dsimp [r]; omega
    have nr : (CompactWide.nextRow r).val = n+1 := Nat.mod_eq_of_lt lt
    have en := enabled_at segs h count r s (by dsimp [r]; omega)
    change fixed r (enabled s) = if n%256 = offset s then 1 else 0 at en
    have old := ih (by omega)
    by_cases atEnd : n%256 = offset s
    · have nb : before s n = n/256 := by cases s <;> simp [offset,before] at * <;> omega
      have nb' : before s (n+1) = n/256+1 := by cases s <;> simp [offset,before] at * <;> omega
      have ix : n/256*256 + offset s = n := by omega
      rw [nb] at old
      rw [nb',fold_step,←old,ix]
      rw [←show (fun i : Fin 12 => ((updated a r s i).val : Int)) = _ from update_word raw fixed active r s]
      funext i
      rw [←nr,wordAt_fin,show a (CompactWide.nextRow r) _ = _ from next_acc raw fixed active r lt s i]
      simp [en,atEnd,a]
    · have nb : before s (n+1) = before s n := by cases s <;> simp [before,offset] at * <;> omega
      rw [nb,←old]
      funext i
      rw [←nr,wordAt_fin,show a (CompactWide.nextRow r) _ = _ from next_acc raw fixed active r lt s i]
      have off : fixed r (enabled s) ≠ 1 := by rw [en,ite_eq_right atEnd]; decide
      rw [ite_eq_right off]
      exact (wordAt_fin a r (acc s) i).symm

/-- Each final word is the ordered fold of the real groups' XMSS roots or messages. -/
theorem final_fold (raw : Matrix T) (active : Nat → Bool) (segs h count : Nat)
    (positive : 0 < count) (room : count*256 ≤ T) (s : Side) :
    let fixed := classFixed (T:=T) segs h count
    let a := witness raw fixed active
    let r := finalRow s count positive room
    (fun i : Fin 12 => ((updated a r s i).val : Int)) = (groupItems a s active count).foldl PZ ZERO := by
  intro fixed a r
  have ix : r.val = (count-1)*256 + offset s := by cases s <;> rfl
  have grp : r.val/256 = count-1 := by cases s <;> simp [offset] at ix <;> omega
  have nb : before s r.val = count-1 := by cases s <;> simp [before,offset] at * <;> omega
  have inside : r.val < count*256 := by omega
  have old := before_fold raw active segs h count room s r.val inside
  rw [nb] at old
  rw [show (fun i : Fin 12 => ((updated a r s i).val : Int)) = _ from update_word raw fixed active r s,grp]
  conv_rhs => rw [show count = (count-1)+1 by omega,fold_step]
  rw [←show r.val = _ from ix]
  simpa only [a,fixed] using congrArg (fun z => if active (count-1) then PZ z (wordAt a r.val (itemCol s)) else z) old

open Specie.Machines.SigState CompactSignaturePreservation

/-- Block-side fold inputs, in order, at the active deletion rows before the last row. -/
def deleteItems (wide fixed : Matrix T) (pi : Nat → K) (s : Side) : List Word :=
  let t := CompactLedger.trace wide fixed pi
  let rows := delRows t (T-1)
  match s with
  | .owner => rows.map (ownerAt t)
  | .message => rows.map (fun r => word t r 3948)

/-- Before packing, each final public-input comparison is equivalent to equality of two folds. -/
theorem binding_iff (raw wide : Matrix T) (active : Nat → Bool) (pi : Nat → K) (segs h count : Nat)
    (positive : 0 < count) (room : count*256 ≤ T) (s : Side) :
    let fixed := classFixed (T:=T) segs h count
    let a := witness raw fixed active
    CompactLedger.WidePermutations wide fixed pi →
    (∀ n, BlockAssertions (rowInputs true wide fixed pi n)) →
    ((∀ i : Fin 12, updated a (finalRow s count positive room) s i = pi (digest s+i)) ↔
      (groupItems a s active count).foldl PZ ZERO = (deleteItems wide fixed pi s).foldl PZ ZERO) := by
  intro fixed a perm block
  have batch := final_fold raw active segs h count positive room s
  have both := CompactLedger.delete_digests_of_block perm block (by omega)
  have ledger : (fun i : Fin 12 => ((pi (digest s+i)).val : Int)) =
      (deleteItems wide fixed pi s).foldl PZ ZERO := by
    cases s with
    | owner => exact both.1
    | message => exact both.2
  rw [←ledger,←show (fun i : Fin 12 => ((updated a (finalRow s count positive room) s i).val : Int)) = _ from batch]
  constructor
  · intro eq; funext i; rw [eq i]
  · intro eq i
    exact ZMod.val_injective _ (Int.ofNat_inj.mp (congrFun eq i))

open Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Gen.WitnessBool
open CompactSpongeWitness (SignatureData inputRow)
open CompactBlockWitness
open CompactWordWitness (Groups)

/-- Both public binds hold when the signature builder uses the deletion rows' owners and messages. -/
theorem pack_from_ordered_inputs (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (segs : Nat) (g : Groups) (data : SignatureData) (blockSeed : Matrix T)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (room : segs*h ≤ T)
    (positive : 0 < g.count) (groupRoom : g.count*256 ≤ T) :
    let fixed := classFixed (T:=T) segs h g.count
    let seed : Matrix T := fun r => inputRow (blockSeed r) g.count data r.val
    let pi := fun j => (pub j : K)
    let extra := CompactSpongeWitness.completed seed fixed g
    let w := wideWitness H b h pl ld sel rest wired pub gross segs g.count extra
    (∀ n, BlockAssertions (rowInputs true w fixed pi n)) →
    (∀ s, groupItems extra s g.active g.count = deleteItems w fixed pi s) →
    ∃ compact : Matrix T,
      (∀ n, CompactSchedule.FullGates (compact n) (fixed n) (fixed (CompactWide.nextRow n)) pi) ∧
      CompactSat compact fixed pi ∧ CompactWide.matrix compact fixed pi = w := by
  intro fixed seed pi extra w block same
  apply CompactSpongeWitness.pack_from_signature_witness H b h pl ld sel rest wired pub gross segs g data blockSeed
    hs hcb hh fits room positive groupRoom block
  intro s
  have perm : CompactLedger.WidePermutations w fixed pi := fun n site => CompactWide.blocks _ _ _ site
  apply (binding_iff _ w g.active pi segs h g.count positive groupRoom s perm block).2
  exact congrArg (List.foldl PZ ZERO) (same s)

end Specie.Block.CompactDigestBinding
