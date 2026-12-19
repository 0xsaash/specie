import Specie.Block.CompactWotsWitness

/-!
Witness construction for the WOTS chain endpoints of the compact signature lanes. Defines how the
endpoint-fold accumulator carries from chain to chain and group to group, and proves that the
completed matrix encodes each group's supplied digit and keeps earlier WOTS scalar columns intact.
-/

namespace Specie.Block.CompactEndsWitness

open Specie.Poseidon2 CompactSoundness CompactRetainedProgram CompactSignature
open CompactDigestWitness CompactPathWitness CompactSignatureConstruction CompactSignatureWiring
open CompactWotsWitness (digitAt prepare wotsSeed isEndpointSlot)
open CompactNodeWitness (isNodeSlot nodeSeed)
open Specie.Machines.LayoutJoint

structure Groups where
  count : Nat
  active : Nat → Bool
  address : Nat → Address
  digits : Nat → Fin 133 → Fin 4
  wotsKey : Nat → Fin 5 → K

def keyAt (g : Groups) (r : Nat) (i : Fin 5) : K :=
  if r < g.count*256 ∧ r%256 < 133 then g.wotsKey (r/256) i else 0

def setupEnds (seed : Nat → K) (left : Vector K 12) (g : Groups) (r j : Nat) : K :=
  if h : 6874 ≤ j ∧ j < 6886 then left[j-6874]'(by omega)
  else if h : 6886 ≤ j ∧ j < 6891 then keyAt g r ⟨j-6886,by omega⟩
  else seed j

structure State where
  inner : CompactNodeWitness.RowState
  left : Vector K 12

def initial : State := ⟨CompactNodeWitness.initial,Vector.replicate 12 0⟩

/-- Endpoint-fold accumulator: carried through padding and reset to zero for the next group. -/
def nextLeft (g : Groups) (r : Nat) (left : Vector K 12) (row : Array K) : Vector K 12 :=
  if r%256 = 255 then Vector.replicate 12 0
  else if r < g.count*256 ∧ r%256 < 133 then
    let base := if r%256 = 0 then 659 else 879
    Vector.ofFn fun i : Fin 12 => row[base+i.val]?.getD 0
  else left

def advanceEnds (st : State) (g : Groups) (r : Nat) (fixed : Nat → K) (row : Array K) : State :=
  ⟨CompactNodeWitness.advanceRow st.inner (flag g.active r) fixed row,nextLeft g r st.left row⟩

def rowSource (seed fixed : Nat → K) (g : Groups) (r : Nat) (st : State) : Nat → K :=
  let prepared := prepare (setupEnds seed st.left g r) fixed (digitAt g.count g.digits r)
  CompactNodeWitness.rowSource prepared g.count g.active g.address r st.inner

def states (seed fixed : Matrix T) (g : Groups) : Nat → State
  | 0 => initial
  | r+1 =>
    let st := states seed fixed g r
    if h : r < T then
      let n : Fin T := ⟨r,h⟩
      advanceEnds st g r (fixed n) (suffix (rowSource (seed n) (fixed n) g r st) (fixed n))
    else st

def seedOf (seed fixed : Matrix T) (g : Groups) : Matrix T := fun r =>
  setupEnds (seed r) (states seed fixed g r.val).left g r.val

private theorem setup_congr {a b : Nat → K} (left : Vector K 12) (g : Groups) (r : Nat)
    (same : ∀ j, (j < 6874 ∨ 6891 ≤ j) → a j = b j) :
    setupEnds a left g r = setupEnds b left g r := by
  funext j
  unfold setupEnds
  split
  · rfl
  · split
    · rfl
    · exact same j (by omega)

theorem seed_independent {a b : Matrix T} (fixed : Matrix T) (g : Groups)
    (same : ∀ r j, (j < 6874 ∨ 6891 ≤ j) → a r j = b r j) :
    seedOf a fixed g = seedOf b fixed g := by
  have eqState (r : Nat) : states a fixed g r = states b fixed g r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      simp only [states,ih]
      split
      · rename_i h
        simp only [rowSource,setup_congr _ _ _ (same ⟨r,h⟩)]
      · rfl
  funext r
  simp only [seedOf,eqState,setup_congr _ _ _ (same r)]

private abbrev wots (seed fixed : Matrix T) (g : Groups) :=
  wotsSeed (seedOf seed fixed g) fixed g.count g.digits

abbrev completed (seed fixed : Matrix T) (g : Groups) :=
  witness (pathSeed (nodeSeed (wots seed fixed g) fixed g.count g.active g.address) g.count g.address) fixed g.active

private theorem inner_eq (seed fixed : Matrix T) (g : Groups) (r : Nat) :
    CompactNodeWitness.states (wots seed fixed g) fixed g.count g.active g.address r =
      (states seed fixed g r).inner := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [CompactNodeWitness.states,states]
    split <;> simp only [ih,rowSource,wots,wotsSeed,seedOf,advanceEnds]

theorem computed (seed fixed : Matrix T) (g : Groups) (r : Fin T) (j : Nat) (bound : j < 2515) :
    let row := suffix (rowSource (seed r) (fixed r) g r.val (states seed fixed g r.val)) (fixed r)
    row[j]?.getD 0 = completed seed fixed g r (6203+j) := by
  have eq := CompactNodeWitness.produced (wots seed fixed g) fixed g.count g.active g.address r j bound
  simpa only [inner_eq,rowSource,wots,wotsSeed,seedOf] using eq

/-- The two bit columns of the completed matrix encode the group's supplied digit. -/
theorem digit_value (seed fixed : Matrix T) (g : Groups) (r : Fin T) :
    let a := completed seed fixed g
    a r (6203+657) + a r (6203+658)*2 = ((digitAt g.count g.digits r.val).val : K) := by
  intro a
  let d := digitAt g.count g.digits r.val
  have bit (j : Nat) (keep : slotFor (3759+j) = none) (lo : j < 1360) :
      a r (6203+j) = wots seed fixed g r (6203+j) := by
    unfold a completed witness
    rw [fillWide_other _ _ _ _ keep,CompactNodeWitness.source_prefix _ _ _ _ _ _ _ (by omega)]
  rw [bit 657 (by decide +kernel) (by decide),bit 658 (by decide +kernel) (by decide)]
  change ((d.val%2 : Nat) : K) + ((d.val/2 : Nat) : K)*2 = (d.val : K)
  simpa using congrArg (fun n : Nat => (n : K)) (show d.val%2 + d.val/2*2 = d.val by omega)

/-- WOTS scalar columns not yet assigned survive the earlier signature construction stages. -/
theorem scalar_after_key (seed fixed : Matrix T) (g : Groups) (r : Fin T) (j : Nat)
    (lo : 688 ≤ j) (hi : j < 1360) (keep : slotFor (3759+j) = none) :
    completed seed fixed g r (6203+j) = seed r (6203+j) := by
  unfold completed witness
  rw [fillWide_other _ _ _ _ keep,CompactNodeWitness.source_prefix _ _ _ _ _ _ _ (by omega)]
  unfold wots wotsSeed prepare CompactWotsWitness.endpointRow CompactWotsWitness.buildEndpoint
  rw [dite_eq_right (by omega : ¬(6862 ≤ 6203+j ∧ 6203+j < 6874))]
  simp [CompactWotsWitness.bits,seedOf,setupEnds,show 6203+j ≠ 6860 by omega,
    show 6203+j ≠ 6861 by omega,show ¬(6874 ≤ 6203+j ∧ 6203+j < 6886) by omega,
    show ¬(6886 ≤ 6203+j ∧ 6203+j < 6891) by omega]

private theorem read_free (seed fixed : Matrix T) (g : Groups) (r : Fin T) (j : Nat)
    (lo : 671 ≤ j) (hi : j < 688) :
    completed seed fixed g r (6203+j) = seedOf seed fixed g r (6203+j) := by
  have all : ∀ i : Fin 17, slotFor (3759+(671+i.val)) = none := by decide +kernel
  have keep : slotFor (3759+j) = none := by
    simpa only [show 671+(j-671) = j by omega] using all ⟨j-671,by omega⟩
  unfold completed witness
  rw [fillWide_other _ _ _ _ keep,CompactNodeWitness.source_prefix _ _ _ _ _ _ _ (by omega)]
  unfold wots wotsSeed prepare CompactWotsWitness.endpointRow CompactWotsWitness.buildEndpoint
  rw [dite_eq_right (by omega : ¬(6862 ≤ 6203+j ∧ 6203+j < 6874))]
  simp [CompactWotsWitness.bits,show 6203+j ≠ 6860 by omega,show 6203+j ≠ 6861 by omega]

private theorem read_left (seed fixed : Matrix T) (g : Groups) (r : Fin T) (i : Fin 12) :
    completed seed fixed g r (6203+(671+i.val)) = (states seed fixed g r.val).left[i] := by
  rw [read_free _ _ _ _ _ (by omega) (by omega)]
  simp [seedOf,setupEnds,show 6874 ≤ 6203+(671+i.val) ∧ 6203+(671+i.val) < 6886 by omega,
    show 6203+(671+i.val)-6874 = i.val by omega]

theorem read_key (seed fixed : Matrix T) (g : Groups) (r : Fin T) (i : Fin 5) :
    completed seed fixed g r (6203+(683+i.val)) = keyAt g r.val i := by
  rw [read_free _ _ _ _ _ (by omega) (by omega)]
  simp [seedOf,setupEnds,show ¬(6874 ≤ 6203+(683+i.val) ∧ 6203+(683+i.val) < 6886) by omega,
    show 6886 ≤ 6203+(683+i.val) ∧ 6203+(683+i.val) < 6891 by omega,
    show 6203+(683+i.val)-6886 = i.val by omega]

theorem signature_next (a fixed : Matrix T) (pi : Nat → K) (r : Fin T) (j : Nat) :
    (Pattern.op (.main true (3759+j))).eval (rowInputs true a fixed pi r) = a (CompactWide.nextRow r) (6203+j) :=
  CompactNodeWitness.signature_main a fixed pi (CompactWide.nextRow r) j

private inductive Rule where | key (i : Fin 5) | first (i : Fin 12) | advance (i : Fin 12)
private def slot : Rule → Nat
  | .key i => 3946+i.val | .first i => 3951+5*i.val | .advance i => 3952+5*i.val

private def pat (s : Rule) : Pattern :=
  let m := fun o j => Pattern.op (.main o (3759+j))
  let p := fun j => Pattern.op (.fixed false j)
  let t := Pattern.op .transition
  match s with
  | .key i => t.mul (((p 44).add (p 45)).mul ((m true (683+i.val)).sub (m false (683+i.val))))
  | .first i => t.mul ((p 44).mul ((m true (671+i.val)).sub (m false (659+i.val))))
  | .advance i => t.mul ((p 45).mul ((m true (671+i.val)).sub (m false (879+i.val))))

set_option maxRecDepth 8192 in
private theorem positions (s : Rule) : (pat s).atRoot (slot s) = true := by
  cases s <;> rename_i i <;> revert i <;> decide +kernel

theorem next_left (seed fixed : Matrix T) (g : Groups) (fits : g.count*256 ≤ T) (r : Fin T)
    (on : r.val < g.count*256 ∧ r.val%256 < 132) (i : Fin 12) :
    let a := completed seed fixed g
    a (CompactWide.nextRow r) (6203+(671+i.val)) =
    a r (6203+((if r.val%256 = 0 then 659 else 879)+i.val)) := by
  intro a
  have lt : r.val+1 < T := by omega
  have n : (CompactWide.nextRow r).val = r.val+1 := Nat.mod_eq_of_lt lt
  have bound : (if r.val%256 = 0 then 659 else 879)+i.val < 2515 := by split <;> omega
  rw [show a (CompactWide.nextRow r) _ = _ from read_left seed fixed g (CompactWide.nextRow r) i,
    ← show _ = a r _ from computed seed fixed g r _ bound]
  simp [n,states,advanceEnds,nextLeft,show r.val%256 ≠ 255 by omega,
    show r.val < g.count*256 ∧ r.val%256 < 133 by omega]

private theorem next_key (g : Groups) (fits : g.count*256 ≤ T) (r : Fin T)
    (on : r.val < g.count*256 ∧ r.val%256 < 132) (i : Fin 5) :
    keyAt g (CompactWide.nextRow r).val i = keyAt g r.val i := by
  have n : (CompactWide.nextRow r).val = r.val+1 := Nat.mod_eq_of_lt (by omega)
  simp [keyAt,n,show (r.val+1)/256 = r.val/256 by omega,
    show r.val < g.count*256 ∧ r.val%256 < 133 by omega,
    show r.val+1 < g.count*256 ∧ (r.val+1)%256 < 133 by omega]

private theorem equation (seed : Matrix T) (g : Groups) (segs h : Nat) (fits : g.count*256 ≤ T)
    (pi : Nat → K) (r : Fin T) (s : Rule) :
    let fixed := classFixed (T:=T) segs h g.count
    let a := completed seed fixed g
    nodeValue (rowInputs true a fixed pi r) (root (slot s)) = 0 := by
  intro fixed a
  let e := rowInputs true a fixed pi r
  change nodeValue e _ = 0
  rw [Pattern.value (Bool.and_eq_true_iff.mp (positions s)).2 e]
  have first : fixed r 44 = if r.val < g.count*256 ∧ r.val%256 = 0 then 1 else 0 := by
    simp (config := {decide := true}) [fixed,classFixed,ppAll]
  have adv : fixed r 45 = if r.val < g.count*256 ∧ 1 ≤ r.val%256 ∧ r.val%256 ≤ 131 then 1 else 0 := by
    simp (config := {decide := true}) [fixed,classFixed,ppAll]
  let cur := fun j => (Pattern.op (.main false (3759+j))).eval e
  let nxt := fun j => (Pattern.op (.main true (3759+j))).eval e
  let tr := (Pattern.op .transition).eval e
  have c (j : Nat) : cur j = a r (6203+j) := CompactNodeWitness.signature_main _ _ _ _ _
  have n (j : Nat) : nxt j = a (CompactWide.nextRow r) (6203+j) := signature_next _ _ _ _ _
  cases s with
  | key i =>
    change tr * ((fixed r 44 + fixed r 45) * (nxt (683+i.val) - cur (683+i.val))) = 0
    rw [n,c,show a (CompactWide.nextRow r) _ = _ from read_key seed fixed g _ i,
      show a r _ = _ from read_key seed fixed g r i]
    by_cases on : r.val < g.count*256 ∧ r.val%256 < 132
    · rw [next_key g fits r on]; simp
    · simp [first,adv,show ¬(r.val < g.count*256 ∧ r.val%256 = 0) by omega,
        show ¬(r.val < g.count*256 ∧ 1 ≤ r.val%256 ∧ r.val%256 ≤ 131) by omega]
  | first i =>
    change tr * (fixed r 44 * (nxt (671+i.val) - cur (659+i.val))) = 0
    rw [n,c,first]; split
    · rename_i on
      rw [show a (CompactWide.nextRow r) _ = _ from next_left seed fixed g fits r (by omega) i]
      simp [on.2,a]
    · simp
  | advance i =>
    change tr * (fixed r 45 * (nxt (671+i.val) - cur (879+i.val))) = 0
    rw [n,c,adv]; split
    · rename_i on
      rw [show a (CompactWide.nextRow r) _ = _ from next_left seed fixed g fits r (by omega) i]
      simp [show r.val%256 ≠ 0 by omega,a]
    · simp

private def slots := (List.finRange 5).map (fun i => slot (.key i)) ++
  (List.finRange 12).flatMap (fun i => [slot (.first i),slot (.advance i)])

def isEndsSlot (k : Nat) := slots.contains k

def Remaining (e : Inputs) : Prop := ∀ j : Fin 2640,
  isPermutation (2640+j.val) = false → isDigestSlot (2640+j.val) = false →
  isPathSlot (2640+j.val) = false → isNodeSlot (2640+j.val) = false →
  isEndpointSlot (2640+j.val) = false → isEndsSlot (2640+j.val) = false →
  nodeValue e (root (2640+j.val)) = 0

set_option maxRecDepth 8192 in
theorem remaining_count : ((List.range 2640).filter fun j =>
    !isPermutation (2640+j) && !isDigestSlot (2640+j) && !isPathSlot (2640+j) &&
    !isNodeSlot (2640+j) && !isEndpointSlot (2640+j) && !isEndsSlot (2640+j)).length = 78 := by decide +kernel

theorem ends_slots_zero (seed : Matrix T) (g : Groups) (segs h : Nat) (fits : g.count*256 ≤ T)
    (pi : Nat → K) (r : Fin T) (k : Nat) (covered : isEndsSlot k = true) :
    let fixed := classFixed (T:=T) segs h g.count
    nodeValue (rowInputs true (completed seed fixed g) fixed pi r) (root k) = 0 := by
  simp only [isEndsSlot,slots,List.contains_iff_mem,List.mem_append,List.mem_map,List.mem_flatMap,
    List.mem_cons,List.mem_nil_iff,or_false] at covered
  rcases covered with ⟨i,_,rfl⟩ | ⟨i,_,eq|eq⟩
  · exact equation seed g segs h fits pi r (.key i)
  · subst k; exact equation seed g segs h fits pi r (.first i)
  · subst k; exact equation seed g segs h fits pi r (.advance i)

open Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Gen.WitnessBool
open CompactBlockWitness CompactSignaturePreservation

theorem pack_from_ends_witness (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (segs : Nat) (g : Groups) (seed : Matrix T)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (room : segs*h ≤ T)
    (positive : 0 < g.count) (groupRoom : g.count*256 ≤ T) :
    let fixed := classFixed (T:=T) segs h g.count
    let pi := fun j => (pub j : K)
    let extra := completed seed fixed g
    let w := wideWitness H b h pl ld sel rest wired pub gross segs g.count extra
    (∀ n, BlockAssertions (rowInputs true w fixed pi n)) →
    (∀ s (i : Fin 12), updated extra (finalRow s g.count positive groupRoom) s i = pi (digest s+i)) →
    (∀ n, Remaining (rowInputs true extra fixed pi n)) →
    ∃ compact : Matrix T,
      (∀ n, CompactSchedule.FullGates (compact n) (fixed n) (fixed (CompactWide.nextRow n)) pi) ∧
      CompactSat compact fixed pi ∧ CompactWide.matrix compact fixed pi = w := by
  intro fixed pi extra w block dig other
  apply CompactWotsWitness.pack_from_wots_witness H b h pl ld sel rest wired pub gross segs g.count
    (seedOf seed fixed g) g.active g.address g.digits hs hcb hh fits room positive groupRoom block dig
  intro r j nonperm nondigest nonpath nonnode nonendpoint
  cases flag : isEndsSlot (2640+j.val) with
  | false => exact other r j nonperm nondigest nonpath nonnode nonendpoint flag
  | true => exact ends_slots_zero seed g segs h groupRoom pi r _ flag

end Specie.Block.CompactEndsWitness
