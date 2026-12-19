import Specie.Block.CompactLedger
import Specie.Block.CompactPermProjection
import Specie.Machines.BatchMsgFold

/-!
Reads the batch-signature component out of the K=32 compact trace. Positions inside that
component do not depend on the width of the block AIR before it. Proves that the compact
trace's retained equations give the signature and message-digest gates and the two set-fold
permutations, and that, unless one of the two folds has a collision on the exhibited lists,
the block's deletion rows and the real signature groups pair up one to one, with matching
owner/root and transaction/message words at each position.
-/
namespace Specie.Block.CompactSignature
open Specie.Poseidon2 Specie.Trace Specie.AirCol Specie.Machines.SigState
open Specie.Machines.LiftCore CompactSoundness

private abbrev compactBase : Nat := 3759
-- MB_IS_REAL sits at offset 1802 of the signature component; this base selects the column
-- numbering the imported signature theorems use.
private abbrev ledgerBase : Nat := c_MB_IS_REAL - 1802

/-- Standalone signature view sharing fixed columns and public inputs; only the suffix is populated. -/
def batchTrace (a fixed : Matrix T) (pi : Nat → K) : Trace :=
  CompactLedger.trace (fun n j => if ledgerBase ≤ j then a n (compactBase + (j-ledgerBase)) else 0) fixed pi

inductive Side where | owner | message
inductive Phase where | seed | advance | hold | bind
def acc : Side → Nat | .owner => 2288 | .message => 1360
def output : Side → Nat | .owner => 2491 | .message => 1563
def enabled : Side → Nat | .owner => 58 | .message => 53
def bindCol : Side → Nat | .owner => 62 | .message => 54
def digest : Side → Nat | .owner => 54 | .message => 78
def slot (s : Side) (p : Phase) (i : Nat) :=
  (match s with | .owner => 5232+4*i | .message => 4450+7*i) +
  (match p with | .seed => 0 | .advance => 1 | .hold => 2 | .bind => 3)

private def l (j : Nat) : Pattern := .op (.main false (compactBase+j))
private def n (j : Nat) : Pattern := .op (.main true (compactBase+j))
private def pp (j : Nat) : Pattern := .op (.fixed false j)
private def one : Pattern := .op (.lit 1)
private def realBit := (l 1802).mul ((l 1802).sub one)
private def realLink := (Pattern.op .transition).mul ((pp 55).mul ((n 1802).sub (l 1802)))
private def pattern (s : Side) (p : Phase) (i : Nat) : Pattern :=
  let a := acc s + i
  let sel := pp (enabled s)
  let real := l 1802
  let v := (real.mul (l (output s + i))).add ((one.sub real).mul (l a))
  match p with
  | .seed => (Pattern.op .first).mul (l a)
  | .advance => (Pattern.op .transition).mul (sel.mul ((n a).sub v))
  | .hold => (Pattern.op .transition).mul ((one.sub sel).mul ((n a).sub (l a)))
  | .bind => (pp (bindCol s)).mul (v.sub (.op (.pub (digest s + i))))

set_option maxRecDepth 16384 in
private theorem positions (s : Side) (p : Phase) : ∀ i : Fin 12, (pattern s p i).atRoot (slot s p i) = true := by
  cases s <;> cases p <;> decide +kernel
set_option maxRecDepth 16384 in
private theorem real_positions : realBit.atRoot 3944 = true ∧ realLink.atRoot 3945 = true := by decide +kernel

variable {T : Nat} {a fixed : Matrix T} {pi : Nat → K}

def equation {A : Type} [Ring A] (s : Side) (p : Phase) (i : Nat)
    (cur next fx pub : Nat → A) (first trans : A) :=
  let j := acc s + i
  let sel := fx (enabled s)
  let real := cur 1802
  let v := real * cur (output s + i) + (1-real) * cur j
  match p with
  | .seed => first * cur j
  | .advance => trans * (sel * (next j-v))
  | .hold => trans * ((1-sel) * (next j-cur j))
  | .bind => fx (bindCol s) * (v-pub (digest s+i))

/-- Value of the emitted digest equation on a wide witness, including the cyclic successor read. -/
theorem wide_equation (r : Fin T) (s : Side) (p : Phase) (i : Fin 12) :
    nodeValue (rowInputs true a fixed pi r) (CompactRetainedProgram.root (slot s p i)) =
    equation s p i (fun j => a r (6203+j)) (fun j => a (CompactWide.nextRow r) (6203+j))
      (fixed r) pi (if r.val = 0 then 1 else 0) (if r.val+1 < T then 1 else 0) := by
  have pos := positions s p i
  have ev := Pattern.value (Bool.and_eq_true_iff.mp pos).2 (rowInputs true a fixed pi r)
  have read (m : Fin T) (j : Nat) : CompactWide.read (a m) (3759+j) = a m (6203+j) := by
    simp [CompactWide.read,show ¬3759+j < 1903 by omega,show ¬3759+j < 2118 by omega,
      show ¬3759+j < 2333 by omega,show ¬3759+j < 2548 by omega]
  have flag (m : Fin T) : CompactWide.read (a m) 5561 = a m 8005 := read m 1802
  have keep (j : Nat) : 3759 ≤ compactBase+j := Nat.le_add_right _ _
  cases p <;> simpa [equation,pattern,l,n,pp,one,Pattern.eval,evalOp,rowInputs,keep,compactBase,read,flag] using ev

theorem wide_flags (r : Fin T) :
    let e := rowInputs true a fixed pi r
    let x := a r (6203+1802)
    nodeValue e (CompactRetainedProgram.root 3944) = x*(x-1) ∧
    nodeValue e (CompactRetainedProgram.root 3945) =
      (if r.val+1 < T then 1 else 0) * (fixed r 55 * (a (CompactWide.nextRow r) (6203+1802)-x)) := by
  have p := real_positions
  have f := fun {q : Pattern} {k} (h : q.atRoot k = true) =>
    Pattern.value (Bool.and_eq_true_iff.mp h).2 (rowInputs true a fixed pi r)
  simpa (config := {decide := true}) [realBit,realLink,one,l,n,pp,Pattern.eval,evalOp,rowInputs,
    CompactWide.read,compactBase] using And.intro (f p.1) (f p.2)

private theorem field_eq (h : CompactSat a fixed pi) (r : Fin T) (s : Side) (p : Phase) (i : Fin 12) :
    equation s p i (fun j => a r (compactBase+j)) (fun j => a (CompactWide.nextRow r) (compactBase+j))
      (fixed r) pi (if r.val = 0 then 1 else 0) (if r.val+1 < T then 1 else 0) = 0 := by
  have z := Pattern.zero (positions s p i) (h.retained r)
  have retained (j : Nat) : 3759 ≤ compactBase+j := Nat.le_add_right _ _
  cases p <;> simpa [equation,pattern,l,n,pp,one,Pattern.eval,evalOp,rowInputs,retained] using z

private theorem field_real (h : CompactSat a fixed pi) (r : Fin T) :
    a r (compactBase+1802) * (a r (compactBase+1802)-1) = 0 ∧
    (if r.val+1 < T then 1 else 0) * (fixed r 55 *
      (a (CompactWide.nextRow r) (compactBase+1802)-a r (compactBase+1802))) = 0 := by
  have z := And.intro (Pattern.zero real_positions.1 (h.retained r)) (Pattern.zero real_positions.2 (h.retained r))
  simpa (config := {decide := true}) [realBit,realLink,one,l,n,pp,Pattern.eval,evalOp,rowInputs,compactBase] using z

private theorem main_cast (r : Fin T) (j : Nat) :
    (((batchTrace a fixed pi).main r.val (ledgerBase+j) : Int) : K) = a r (compactBase+j) := by
  unfold batchTrace
  rw [CompactLedger.main_cast]
  simp

private theorem fixed_cast (r : Fin T) (j : Nat) :
    (((batchTrace a fixed pi).pp r.val j : Int) : K) = fixed r j := by
  simp [batchTrace,CompactLedger.trace,CompactLedger.extend,r.isLt]

private def gate (s : Side) (p : Phase) (i : Nat) : Gate := fun c n f _ pub first _ trans =>
  equation s p i (fun j => c (ledgerBase+j)) (fun j => n (ledgerBase+j)) f pub first trans

private theorem sat_mod (h : CompactSat a fixed pi) (s : Side) (p : Phase) (i : Fin 12) :
    Specie.Lift.SatModP (batchTrace a fixed pi) (gate s p i) := by
  intro r hr
  let t := batchTrace a fixed pi
  let k : Fin T := ⟨r,hr⟩
  apply Int.emod_eq_zero_of_dvd
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ Specie.Poseidon2.p).mp
  have cur : ∀ j, ((t.main r (ledgerBase+j) : Int) : K) = a k (compactBase+j) := main_cast k
  have nxt : ∀ j, ((t.main (nextRow T r) (ledgerBase+j) : Int) : K) =
      a (CompactWide.nextRow k) (compactBase+j) := main_cast (CompactWide.nextRow k)
  have f : ∀ j, ((t.pp r j : Int) : K) = fixed k j := fixed_cast k
  have pu (j : Nat) : ((t.pub_ j : Int) : K) = pi j := by simp [t,batchTrace,CompactLedger.trace]
  change ((equation s p i (fun j => t.main r (ledgerBase+j)) (fun j => t.main (nextRow T r) (ledgerBase+j))
    (t.pp r) t.pub_ (first r) (Specie.Trace.trans T r) : Int) : K) = 0
  have z := field_eq h k s p i
  cases p <;> simpa only [equation,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_one,Specie.Trace.first,
    Specie.Trace.trans,Int.cast_ite,Int.cast_zero,cur,nxt,f,pu] using z

private theorem real01 (h : CompactSat a fixed pi) (r : Fin T) :
    (batchTrace a fixed pi).main r.val (ledgerBase+1802) = 0 ∨
    (batchTrace a fixed pi).main r.val (ledgerBase+1802) = 1 := by
  let : Fact (Nat.Prime Specie.Poseidon2.p) := ⟨Specie.Machines.MsgLane.koala_prime⟩
  have b : a r (compactBase+1802) = 0 ∨ a r (compactBase+1802) = 1 := by
    simpa only [mul_eq_zero,sub_eq_zero] using (field_real h r).1
  have rep (j : Nat) : (batchTrace a fixed pi).main r.val (ledgerBase+j) = ((a r (compactBase+j)).val : Int) := by
    change ((CompactLedger.extend _ r.val (ledgerBase+j)).val : Int) = _
    simp only [CompactLedger.extend,dite_eq_left r.isLt, Nat.le_add_right, ite_true,Nat.add_sub_cancel_left]
  rw [rep]
  rcases b with z|o
  · left; rw [z]; rfl
  · right; rw [o]; rfl

private theorem fx_range (r j : Nat) :
    0 ≤ (batchTrace a fixed pi).pp r j ∧ (batchTrace a fixed pi).pp r j < 2130706433 := by
  change 0 ≤ ((CompactLedger.extend fixed r j).val : Int) ∧ ((CompactLedger.extend fixed r j).val : Int) < 2130706433
  exact ⟨Int.natCast_nonneg _,by exact_mod_cast (CompactLedger.extend fixed r j).val_lt⟩

private theorem difference {x y : Int} (hx : 0 ≤ x ∧ x < 2130706433) (hy : 0 ≤ y ∧ y < 2130706433) :
    Liftable (x-y) := bounded_liftable _ (by omega)

private theorem sat_gate (h : CompactSat a fixed pi) (s : Side) (p : Phase) (i : Fin 12) :
    Sat (batchTrace a fixed pi) (gate s p i) := by
  intro r hr
  let t := batchTrace a fixed pi
  have C : CanonCells t := CompactLedger.canonical _ _ _
  have bound {x : Int} (b : 0 ≤ x ∧ x < 2130706433) : Liftable x := bounded_liftable _ (by omega)
  have bit {x : Int} (b : x = 0 ∨ x = 1) : Liftable x := bounded_liftable _ (by omega)
  have f (j : Nat) : 0 ≤ t.pp r j ∧ t.pp r j < 2130706433 := fx_range r j
  let j := ledgerBase+(acc s+i)
  let o := ledgerBase+(output s+i)
  let v := t.main r (ledgerBase+1802) * t.main r o + (1-t.main r (ledgerBase+1802)) * t.main r j
  have vb : 0 ≤ v ∧ v < 2130706433 := by
    rcases real01 h ⟨r,hr⟩ with z|one
    · change t.main r (ledgerBase+1802) = 0 at z
      simpa [v,z] using C.main r j
    · change t.main r (ledgerBase+1802) = 1 at one
      simpa [v,one] using C.main r o
  have tr := bit (trans_01 T r)
  have hold : Liftable (1-t.pp r (enabled s)) := bounded_liftable _ (by have := f (enabled s); omega)
  apply (show Liftable _ from ?_) (sat_mod h s p i r hr)
  cases p with
  | seed => exact mul_liftable C.prime (bit (first_01 r)) (bound (C.main r j))
  | advance => exact mul_liftable C.prime tr (mul_liftable C.prime (bound (f _)) (difference (C.main _ j) vb))
  | hold => exact mul_liftable C.prime tr (mul_liftable C.prime hold (difference (C.main _ j) (C.main r j)))
  | bind => exact mul_liftable C.prime (bound (f _)) (difference vb (C.pub _))

private theorem glink (h : CompactSat a fixed pi) :
    Sat (batchTrace a fixed pi) Specie.Extracted.BatchMsg.ogc48 := by
  intro r hr
  let t := batchTrace a fixed pi
  let k : Fin T := ⟨r,hr⟩
  let j := ledgerBase+1802
  have C : CanonCells t := CompactLedger.canonical _ _ _
  have fx : Liftable (t.pp r 55) := bounded_liftable _ (by have := fx_range (a:=a) (fixed:=fixed) (pi:=pi) r 55; dsimp [t]; omega)
  have tr : Liftable (trans T r) := bounded_liftable _ (by have := trans_01 T r; omega)
  apply mul_liftable C.prime tr (mul_liftable C.prime fx (difference (C.main (nextRow T r) j) (C.main r j)))
  apply Int.emod_eq_zero_of_dvd
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ Specie.Poseidon2.p).mp
  have now : ((t.main r j : Int) : K) = a k (compactBase+1802) := main_cast k _
  have later : ((t.main (nextRow T r) j : Int) : K) = a (CompactWide.nextRow k) (compactBase+1802) :=
    main_cast (CompactWide.nextRow k) _
  simpa only [Int.cast_mul,Int.cast_sub,Specie.Trace.trans,Int.cast_ite,Int.cast_one,Int.cast_zero,now,later,
    show ((t.pp r 55 : Int) : K) = fixed k 55 from fixed_cast k _] using (field_real h k).2

/-- The root- and message-fold scalar gates follow from the compact trace's retained equations. -/
theorem scalar_gates (h : CompactSat a fixed pi) : SigSat (batchTrace a fixed pi) ∧ MsdSat (batchTrace a fixed pi) := by
  have all (s : Side) (p : Phase) : SatAll (batchTrace a fixed pi)
      ((List.finRange 12).map (fun (i : Fin 12) => gate s p i)) := by
    intro g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact sat_gate h s p i
  refine ⟨⟨all .owner .seed, all .owner .hold, all .owner .advance, all .owner .bind⟩,
    ⟨all .message .seed, all .message .hold, all .message .advance, all .message .bind, glink h, ?_⟩⟩
  intro r hr
  let v := (batchTrace a fixed pi).main r (ledgerBase+1802)
  change v * (v-1) = 0
  rcases real01 h ⟨r,hr⟩ with z|one
  · change v = 0 at z
    simp [z]
  · change v = 1 at one
    simp [one]

open Specie.Machines.LockAuth

open Specie.Machines.PermFaithful Specie.Machines.LayoutJoint CompactPermProjection

private def localTrace (a fixed : Matrix T) (pi : Nat → K) :=
  CompactLedger.trace (fun n j => a n (3759+j)) fixed pi

private theorem cells_local (r : Fin T) :
    cell (rowInputs false a fixed pi r) = cellK (localTrace a fixed pi) r.val := by
  funext j
  change a r (3759+j) = _
  exact (CompactLedger.main_cast (fun n k => a n (3759+k)) fixed pi r j).symm

private theorem word_local (r : Fin T) (off : Nat) :
    word (batchTrace a fixed pi) r.val (ledgerBase+off) = word (localTrace a fixed pi) r.val off := by
  funext i
  simp only [word,batchTrace,localTrace,CompactLedger.trace,CompactLedger.extend,dite_eq_left r.isLt,
    Nat.add_assoc, Nat.le_add_right,ite_true,Nat.add_sub_cancel_left]

private theorem fold_word (r : Fin T) (off l u : Nat)
    (raw : let e := rowInputs false a fixed pi r
           Specie.Gen.GenPermRaw.RawPermBlock (cell e) off (input e l u)) :
    word (batchTrace a fixed pi) r.val (ledgerBase+(off+191)) =
    PZ (word (batchTrace a fixed pi) r.val (ledgerBase+l)) (word (batchTrace a fixed pi) r.val (ledgerBase+u)) := by
  rw [word_local r,word_local r,word_local r]
  let e := rowInputs false a fixed pi r
  change Specie.Gen.GenPermRaw.RawPermBlock (cell e) off (input e l u) at raw
  have B := Specie.Gen.GenPermConnect.raw_to_perm raw
  rw [cells_local r] at B
  apply block_word (CompactLedger.canonical _ _ _)
  apply CompactChangeWord.withInput B
  intro i hi
  by_cases lo : i < 12
  · simp [input,packW,ofWord,lo,word]
    exact congrFun (cells_local (a:=a) (fixed:=fixed) (pi:=pi) r) (l+i)
  · have hi' : i-12 < 12 := by omega
    simp [input,packW,ofWord,lo,hi',word]
    exact congrFun (cells_local (a:=a) (fixed:=fixed) (pi:=pi) r) (u+(i-12))

/-- Fixed columns of the model's composed K=32 trace, reduced into the base field. -/
def classFixed (segs h groups : Nat) (r : Fin T) (j : Nat) : K := (ppAll segs h groups r.val j : K)

theorem classLayout (segs h groups : Nat) (hn : 0 < groups) (fits : groups*256 ≤ T) :
    BatchLayout (batchTrace a (classFixed segs h groups) pi) groups := by
  have last : (groups-1)*256+256 = groups*256 := by omega
  refine ⟨hn,fits,?_,?_,?_,?_,?_⟩ <;> intro r <;>
    by_cases inside : r < T
  all_goals first
    | (simp only [batchTrace,CompactLedger.trace,CompactLedger.extend,dite_eq_left inside,classFixed,ppAll];
       simp (config := {decide := true}) only [↓reduceIte]; split <;> rfl)
    | (simp [batchTrace,CompactLedger.trace,CompactLedger.extend,inside]; omega)

/-- The two set-fold permutations act on their own 24 wired input limbs. -/
theorem fold_permutations (h : CompactSat a fixed pi) :
    RsdPermFaithful (batchTrace a fixed pi) PZ ∧ MsdPermFaithful (batchTrace a fixed pi) PZ := by
  constructor
  · intro r hr
    let row : Fin T := ⟨r,hr⟩
    exact fold_word row 2300 2288 2264 (rootBlock _ (h.retained row))
  · intro r hr
    let row : Fin T := ⟨r,hr⟩
    exact fold_word row 1372 1360 1336 (messageBlock _ (h.retained row))

/-- Two distinct word lists with the same fold digest from the zero word. -/
def foldCollision (xs ys : List Word) : Prop :=
  xs ≠ ys ∧ xs.foldl PZ ZERO = ys.foldl PZ ZERO

/-- Absent a fold collision, deletion rows and signature groups pair up with matching words. -/
theorem position_paired_of_compact (h : CompactSat a fixed pi) {groups : Nat}
    (layout : BatchLayout (batchTrace a fixed pi) groups) :
    let t := CompactLedger.trace (CompactWide.matrix a fixed pi) fixed pi
    let b := batchTrace a fixed pi
    let ds := delRows t (T-1)
    let gs := groupRows b T
    ¬ (foldCollision (ds.map (ownerAt t)) (gs.map (rootAt b)) ∨
       foldCollision (ds.map (fun r => word t r 3948)) (gs.map (msgOfGroup b))) →
    ds.length = gs.length ∧ ∀ i (hd : i < ds.length) (hg : i < gs.length),
      ownerAt t ds[i] = rootAt b gs[i] ∧ word t ds[i] 3948 = msgOfGroup b gs[i] := by
  intro t b ds gs hnc
  have ht : 0 < T := by
    have pos := layout.n_pos
    have rows : groups * 256 ≤ T := layout.rows
    omega
  obtain ⟨roots,msgs⟩ := fold_permutations h
  obtain ⟨ho,hm⟩ := CompactLedger.delete_digests_of_compact h ht
  obtain ⟨hs,hmSat⟩ := scalar_gates h
  have hr := owner_digest_is_root_set roots hs (sigLayout_derived hmSat layout)
  have hb := (batchMsgs_derived msgs hmSat layout).fold
  have owners : ds.map (ownerAt t) = gs.map (rootAt b) := by
    by_contra ne
    exact hnc (Or.inl ⟨ne, ho.symm.trans hr⟩)
  have messages : ds.map (fun r => word t r 3948) = gs.map (msgOfGroup b) := by
    by_contra ne
    exact hnc (Or.inr ⟨ne, hm.symm.trans hb⟩)
  obtain ⟨hl,ow⟩ := map_eq_pointwise owners
  obtain ⟨_,ms⟩ := map_eq_pointwise messages
  exact ⟨hl,fun i hd hg => ⟨ow i hd hg,ms i hd hg⟩⟩

end Specie.Block.CompactSignature
