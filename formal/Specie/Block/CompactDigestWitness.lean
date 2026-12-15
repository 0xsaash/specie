import Specie.Block.CompactSignatureConstruction
import Specie.Block.CompactSignature

/-!
Builds the signature digest witness of the compact trace and proves it satisfies the fold rows.
Two twelve-limb accumulators (owner roots, then messages) advance only on the two designated rows
of each signature group, and at the final group's bind rows they must equal the public digests.
These are the only external comparisons in the two folds. The final theorem shows that a block
witness satisfying its assertions, with matching public digests and zero on every other
signature equation, packs into a compact matrix that satisfies the compact constraints.
-/

namespace Specie.Block.CompactDigestWitness

open Specie.Poseidon2 CompactSoundness CompactSignature CompactSignatureConstruction
open CompactSignatureWiring CompactRetainedProgram Specie.Machines.LayoutJoint

/-- Two twelve-limb accumulators, in the order root set, message set. -/
abbrev State := Vector K 12 × Vector K 12

def limb (st : State) (s : Side) (i : Fin 12) := (match s with
  | .owner => st.1 | .message => st.2)[i]

def flag (active : Nat → Bool) (r : Nat) : K := if active (r/256) then 1 else 0

def setup (seed : Nat → K) (bit : K) (st : State) (j : Nat) : K :=
  if j = 6203+1802 then bit
  else if h : 6203+2288 ≤ j ∧ j < 6203+2288+12 then st.1[j-(6203+2288)]' (by omega)
  else if h : 6203+1360 ≤ j ∧ j < 6203+1360+12 then st.2[j-(6203+1360)]' (by omega)
  else seed j

def suffix (src fixed : Nat → K) :=
  signatureArray (fun c => src (6203+(c-3759))) fixed

def selected (bit old out : K) := bit*out+(1-bit)*old

/-- Advances the accumulators only on a group's two designated rows. -/
def advance (st : State) (bit : K) (fixed : Nat → K) (row : Array K) : State :=
  let word (s : Side) := Vector.ofFn fun i : Fin 12 =>
    if fixed (enabled s) = 1 then selected bit (limb st s i) (row[output s+i]?.getD 0)
    else limb st s i
  (word .owner,word .message)

def stateAt (seed fixed : Matrix T) (active : Nat → Bool) : Nat → State
  | 0 => (Vector.replicate 12 0,Vector.replicate 12 0)
  | r+1 =>
    let st := stateAt seed fixed active r
    if h : r < T then
      let n : Fin T := ⟨r,h⟩
      let b := flag active r
      advance st b (fixed n) (suffix (setup (seed n) b st) (fixed n))
    else st

def source (seed fixed : Matrix T) (active : Nat → Bool) : Matrix T := fun n =>
  setup (seed n) (flag active n.val) (stateAt seed fixed active n.val)

abbrev witness (seed fixed : Matrix T) (active : Nat → Bool) :=
  fillWide (source seed fixed active) fixed

private theorem keepAcc (s : Side) : ∀ i : Fin 12, slotFor (3759+(acc s+i)) = none := by
  cases s <;> decide +kernel

theorem read_acc (seed fixed : Matrix T) (active : Nat → Bool) (r : Fin T) (s : Side) (i : Fin 12) :
    witness seed fixed active r (6203+(acc s+i)) = limb (stateAt seed fixed active r.val) s i := by
  unfold witness
  rw [fillWide_other _ _ _ _ (keepAcc s i)]
  have hi := i.isLt
  cases s <;> simp [source,setup,acc,limb,show ¬6203+(2288+i.val) = 8005 by omega,
    show ¬6203+(1360+i.val) = 8005 by omega,show 8491 ≤ 6203+(2288+i.val) by omega,
    show 6203+(2288+i.val) < 8503 by omega,show ¬8491 ≤ 6203+(1360+i.val) by omega,
    show 7563 ≤ 6203+(1360+i.val) by omega,show 6203+(1360+i.val) < 7575 by omega,
    show 6203+(2288+i.val)-8491 = i.val by omega,show 6203+(1360+i.val)-7563 = i.val by omega]

theorem read_flag (seed fixed : Matrix T) (active : Nat → Bool) (r : Fin T) :
    witness seed fixed active r (6203+1802) = flag active r.val := by
  unfold witness
  rw [fillWide_other _ _ _ _ (by decide : slotFor (3759+1802) = none)]
  simp [source,setup]

/-- The executable signature row and the packing witness agree at every signature column. -/
theorem suffix_value (seed fixed : Matrix T) (active : Nat → Bool) (r : Fin T) (j : Nat) (bound : j < 2515) :
    (suffix (source seed fixed active r) (fixed r))[j]?.getD 0 = witness seed fixed active r (6203+j) := by
  rw [suffix,signatureArray_get _ _ ⟨_,bound⟩]
  simp [fillWide,show ¬6203+j < 6203 by omega]

def updated (a : Matrix T) (r : Fin T) (s : Side) (i : Fin 12) :=
  selected (a r (6203+1802)) (a r (6203+(acc s+i))) (a r (6203+(output s+i)))

theorem next_acc (seed fixed : Matrix T) (active : Nat → Bool) (r : Fin T)
    (lt : r.val+1 < T) (s : Side) (i : Fin 12) :
    let a := witness seed fixed active
    a (CompactWide.nextRow r) (6203+(acc s+i)) =
      if fixed r (enabled s) = 1 then updated a r s i else a r (6203+(acc s+i)) := by
  have next : (CompactWide.nextRow r).val = r.val+1 := Nat.mod_eq_of_lt lt
  simp only [read_acc,next,stateAt,dite_eq_left r.isLt,updated,read_flag]
  have bound : output s+i.val < 2515 := by cases s <;> simp [output] <;> omega
  have out := suffix_value seed fixed active r _ bound
  cases s <;> simp only [limb,advance] <;> simp_all [source]

def bindRow (groups : Nat) (s : Side) := (groups-1)*256 + match s with
  | .owner => 148 | .message => 127

private theorem enabled_bit (r : Fin T) (s : Side) :
    classFixed segs h groups r (enabled s) = 0 ∨ classFixed segs h groups r (enabled s) = 1 := by
  cases s <;> simp (config := {decide := true}) [classFixed,ppAll] <;> tauto

private theorem binding (r : Fin T) (s : Side) :
    classFixed segs h groups r (bindCol s) = if r.val = bindRow groups s then 1 else 0 := by
  cases s <;> simp (config := {decide := true}) [classFixed,ppAll,bindRow] <;> split <;> simp_all

/-- At the final group's two bind rows, the updated words equal the public digests. -/
def PublicDigests (a : Matrix T) (pi : Nat → K) (groups : Nat) : Prop :=
  ∀ (s : Side) (r : Fin T), r.val = bindRow groups s → ∀ i : Fin 12,
    updated a r s i = pi (digest s+i)

theorem fold_equation (seed : Matrix T) (active : Nat → Bool) (pi : Nat → K) (segs h groups : Nat)
    (r : Fin T) (s : Side) (p : Phase) (i : Fin 12) :
    let fixed := classFixed (T:=T) segs h groups
    let a := witness seed fixed active
    (p = .bind → PublicDigests a pi groups) →
    nodeValue (rowInputs true a fixed pi r) (root (slot s p i)) = 0 := by
  intro fixed a pub
  rw [wide_equation]
  cases p with
  | seed =>
    simp only [equation]
    split
    · rename_i first
      rw [show a r _ = _ from read_acc seed fixed active r s i,first]; cases s <;> simp [stateAt,limb]
    · simp
  | advance =>
    change (if r.val+1 < T then (1:K) else 0) *
      (fixed r (enabled s) * (a (CompactWide.nextRow r) (6203+(acc s+i)) - updated a r s i)) = 0
    by_cases lt : r.val+1 < T
    · rw [show a (CompactWide.nextRow r) _ = _ from next_acc seed fixed active r lt s i]
      rcases enabled_bit (segs:=segs) (h:=h) (groups:=groups) r s with z|u
      · change fixed r (enabled s) = 0 at z; simp (config := {decide := true}) [z,a]
      · change fixed r (enabled s) = 1 at u; simp [u,a]
    · simp [lt]
  | hold =>
    change (if r.val+1 < T then (1:K) else 0) *
      ((1-fixed r (enabled s)) * (a (CompactWide.nextRow r) (6203+(acc s+i)) - a r (6203+(acc s+i)))) = 0
    by_cases lt : r.val+1 < T
    · rw [show a (CompactWide.nextRow r) _ = _ from next_acc seed fixed active r lt s i]
      rcases enabled_bit (segs:=segs) (h:=h) (groups:=groups) r s with z|u
      · change fixed r (enabled s) = 0 at z; simp (config := {decide := true}) [z,a]
      · change fixed r (enabled s) = 1 at u; simp [u,a]
    · simp [lt]
  | bind =>
    change fixed r (bindCol s) * (updated a r s i - pi (digest s+i)) = 0
    rw [show fixed r (bindCol s) = _ from binding (segs:=segs) (h:=h) (groups:=groups) r s]
    split
    · rename_i atRow
      rw [pub rfl s r atRow i]; simp
    · simp

theorem flag_equations (seed : Matrix T) (active : Nat → Bool) (pi : Nat → K) (segs h groups : Nat)
    (r : Fin T) :
    let fixed := classFixed (T:=T) segs h groups
    let e := rowInputs true (witness seed fixed active) fixed pi r
    nodeValue e (root 3942) = 0 ∧ nodeValue e (root 3943) = 0 := by
  intro fixed e
  obtain ⟨bit,link⟩ := wide_flags (a:=witness seed fixed active) (pi:=pi) r
  change nodeValue e _ = _ at bit link
  rw [bit,link,read_flag,read_flag]
  constructor
  · cases hb : active (r.val/256) <;> simp [flag,hb]
  · by_cases lt : r.val+1 < T
    · have next : (CompactWide.nextRow r).val = r.val+1 := Nat.mod_eq_of_lt lt
      have gate : fixed r 55 = if r.val < groups*256 ∧ r.val%256 ≠ 255 then 1 else 0 := by
        simp (config := {decide := true}) [fixed,classFixed,ppAll]
      rw [ite_eq_left lt,gate]; split
      · rename_i on
        have eq : (r.val+1)/256 = r.val/256 := by omega
        simp [flag,next,eq]
      · simp
    · simp [lt]

private def foldSlots := [Side.owner,.message].flatMap fun s =>
  [Phase.seed,.advance,.hold,.bind].flatMap fun p =>
    (List.finRange 12).map fun i : Fin 12 => slot s p i

private theorem member_slot {k : Nat} (mem : k ∈ foldSlots) :
    ∃ (s : Side) (p : Phase) (i : Fin 12), slot s p i = k := by
  unfold foldSlots at mem
  simp only [List.mem_flatMap,List.mem_map] at mem
  obtain ⟨s,_,p,_,i,_,eq⟩ := mem
  exact ⟨s,p,i,eq⟩

def isDigestSlot (k : Nat) := k == 3942 || k == 3943 || foldSlots.contains k

def OtherSignature (e : Inputs) : Prop := ∀ j : Fin 2640,
  isPermutation (2638+j.val) = false → isDigestSlot (2638+j.val) = false →
  nodeValue e (root (2638+j.val)) = 0

set_option maxRecDepth 8192 in
theorem other_count : ((List.range 2640).filter fun j =>
    !isPermutation (2638+j) && !isDigestSlot (2638+j)).length = 177 := by decide +kernel

/-- The bind row of a final comparison, as an actual row when the group layout fits. -/
def finalRow (s : Side) (groups : Nat) (positive : 0 < groups) (fits : groups*256 ≤ T) : Fin T :=
  ⟨bindRow groups s,by cases s <;> simp [bindRow] <;> omega⟩

/-- On the bind row the emitted equation is exactly the comparison with the public limb. -/
theorem final_bind_iff (a : Matrix T) (pi : Nat → K) (segs h groups : Nat)
    (positive : 0 < groups) (fits : groups*256 ≤ T) (s : Side) (i : Fin 12) :
    let r := finalRow s groups positive fits
    let fixed := classFixed (T:=T) segs h groups
    nodeValue (rowInputs true a fixed pi r) (root (slot s .bind i)) = 0 ↔
      updated a r s i = pi (digest s+i) := by
  intro r fixed
  rw [wide_equation]
  change fixed r (bindCol s) * (updated a r s i - pi (digest s+i)) = 0 ↔ _
  have atRow : r.val = bindRow groups s := rfl
  rw [show fixed r (bindCol s) = _ from binding (segs:=segs) (h:=h) (groups:=groups) r s,
    ite_eq_left atRow,one_mul,sub_eq_zero]

theorem remaining_of_digests (seed : Matrix T) (active : Nat → Bool) (pi : Nat → K)
    (segs h groups : Nat) (positive : 0 < groups) (fits : groups*256 ≤ T) :
    let fixed := classFixed (T:=T) segs h groups
    let a := witness seed fixed active
    (∀ s (i : Fin 12), updated a (finalRow s groups positive fits) s i = pi (digest s+i)) →
    (∀ r, OtherSignature (rowInputs true a fixed pi r)) →
    ∀ r, RemainingSignature (rowInputs true a fixed pi r) := by
  intro fixed a dig other r j outside
  let k := 2638+j.val
  by_cases covered : isDigestSlot k = true
  · have pub : PublicDigests a pi groups := by
      intro s m atRow i
      have eq : m = finalRow s groups positive fits := Fin.ext atRow
      rw [eq]; exact dig s i
    change nodeValue _ (root k) = 0
    simp only [isDigestSlot,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at covered
    rcases covered with (first|second)|fold
    · rw [first]; exact (flag_equations seed active pi segs h groups r).1
    · rw [second]; exact (flag_equations seed active pi segs h groups r).2
    · obtain ⟨s,p,i,eq⟩ := member_slot fold
      rw [← eq]; exact fold_equation seed active pi segs h groups r s p i (fun _ => pub)
  · exact other r j outside (by simpa using covered)

open Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Gen.WitnessBool
open CompactBlockWitness CompactSignaturePreservation

/-- A satisfying block witness with matching public digests packs into a satisfying compact matrix. -/
theorem pack_from_digest_witness (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (segs groups : Nat) (seed : Matrix T) (active : Nat → Bool)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (room : segs*h ≤ T)
    (positive : 0 < groups) (groupRoom : groups*256 ≤ T) :
    let fixed := classFixed (T:=T) segs h groups
    let pi := fun j => (pub j : K)
    let extra := witness seed fixed active
    let w := wideWitness H b h pl ld sel rest wired pub gross segs groups extra
    (∀ n, BlockAssertions (rowInputs true w fixed pi n)) →
    (∀ s (i : Fin 12), updated extra (finalRow s groups positive groupRoom) s i = pi (digest s+i)) →
    (∀ n, OtherSignature (rowInputs true extra fixed pi n)) →
    ∃ compact : Matrix T,
      (∀ n, CompactSchedule.FullGates (compact n) (fixed n) (fixed (CompactWide.nextRow n)) pi) ∧
      CompactSat compact fixed pi ∧ CompactWide.matrix compact fixed pi = w := by
  intro fixed pi extra w block dig other
  apply pack_from_seed H b h pl ld sel rest wired pub gross segs groups (source seed fixed active)
    hs hcb hh fits room block
  exact remaining_of_digests seed active pi segs h groups positive groupRoom dig other

end Specie.Block.CompactDigestWitness
