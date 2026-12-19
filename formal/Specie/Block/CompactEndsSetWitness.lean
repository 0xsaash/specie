import Specie.Block.CompactEndsWitness

/-!
Witness construction for the ends-set digest word of the compact signature layout.
Extends the ends witness with a running 12-limb word: it is seeded into the signature suffix
of each row, replaced at the last chain of a real group, and carried unchanged otherwise,
including through padding groups. Proves that the constructed rows agree with the packed
witness, that every ends-set assertion slot evaluates to zero, and that, with the remaining
assertions, the wide witness packs into a satisfying compact matrix.
-/

namespace Specie.Block.CompactEndsSetWitness

open Specie.Poseidon2 CompactSoundness CompactRetainedProgram CompactSignature
open CompactDigestWitness CompactPathWitness CompactSignatureConstruction CompactSignatureWiring
open CompactEndsWitness (Groups isEndsSlot)
open CompactWotsWitness (isEndpointSlot)
open CompactNodeWitness (isNodeSlot)
open Specie.Machines.LayoutJoint

/-- Place the entering ends-set digest word in its fixed signature offsets. -/
def setupSet (seed : Nat → K) (word : Vector K 12) (j : Nat) : K :=
  if h : 7106 ≤ j ∧ j < 7118 then word[j-7106]'(by omega) else seed j

/-- The next ends-set word: replaced at a real group's last chain, otherwise carried. -/
def advanceSet (word : Vector K 12) (bit : K) (fixed : Nat → K) (row : Array K) : Vector K 12 :=
  if fixed 46 = 1 then Vector.ofFn fun i : Fin 12 =>
    selected bit word[i] (row[1106+i.val]?.getD 0)
  else word

structure State where
  ends : CompactEndsWitness.State
  word : Vector K 12

def initial : State := ⟨CompactEndsWitness.initial,Vector.replicate 12 0⟩

def advanceState (st : State) (g : Groups) (r : Nat) (fx : Nat → K) (row : Array K) : State :=
  ⟨CompactEndsWitness.advanceEnds st.ends g r fx row,advanceSet st.word (flag g.active r) fx row⟩

def states (seed fixed : Matrix T) (g : Groups) : Nat → State
  | 0 => initial
  | r+1 =>
    let st := states seed fixed g r
    if h : r < T then
      let n : Fin T := ⟨r,h⟩
      let src := CompactEndsWitness.rowSource (setupSet (seed n) st.word) (fixed n) g r st.ends
      advanceState st g r (fixed n) (suffix src (fixed n))
    else st

def seedOf (seed fixed : Matrix T) (g : Groups) : Matrix T := fun r =>
  setupSet (seed r) (states seed fixed g r.val).word

private theorem setup_eq {a b : Nat → K} (word : Vector K 12)
    (same : ∀ j, (j < 7106 ∨ 7118 ≤ j) → a j = b j) :
    setupSet a word = setupSet b word := by
  funext j
  unfold setupSet
  split
  · rfl
  · exact same j (by omega)

theorem seed_independent {a b : Matrix T} (fixed : Matrix T) (g : Groups)
    (same : ∀ r j, (j < 7106 ∨ 7118 ≤ j) → a r j = b r j) :
    seedOf a fixed g = seedOf b fixed g := by
  have eqState (r : Nat) : states a fixed g r = states b fixed g r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      simp only [states,ih]
      split
      · rename_i h
        simp only [setup_eq _ (same ⟨r,h⟩)]
      · rfl
  funext r
  simp only [seedOf,eqState,setup_eq _ (same r)]

abbrev completed (seed fixed : Matrix T) (g : Groups) :=
  CompactEndsWitness.completed (seedOf seed fixed g) fixed g

private theorem ends_eq (seed fixed : Matrix T) (g : Groups) (r : Nat) :
    CompactEndsWitness.states (seedOf seed fixed g) fixed g r = (states seed fixed g r).ends := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [states,CompactEndsWitness.states]
    split <;> simp only [ih,seedOf,advanceState]

/-- The row the accumulator runner consumes agrees with the packed witness on its signature suffix. -/
theorem computed (seed fixed : Matrix T) (g : Groups) (r : Fin T) (j : Nat) (bound : j < 2515) :
    let st := states seed fixed g r.val
    let src := CompactEndsWitness.rowSource (setupSet (seed r) st.word) (fixed r) g r.val st.ends
    (suffix src (fixed r))[j]?.getD 0 = completed seed fixed g r (6203+j) := by
  simpa only [ends_eq,seedOf] using CompactEndsWitness.computed (seedOf seed fixed g) fixed g r j bound

private theorem read_word (seed fixed : Matrix T) (g : Groups) (r : Fin T) (i : Fin 12) :
    completed seed fixed g r (6203+(903+i.val)) = (states seed fixed g r.val).word[i] := by
  have keep : ∀ i : Fin 12, slotFor (3759+(903+i.val)) = none := by decide +kernel
  rw [show completed seed fixed g r _ = _ from CompactEndsWitness.scalar_after_key (seedOf seed fixed g) fixed g r _ (by omega) (by omega) (keep i)]
  simp [seedOf,setupSet,show 7106 ≤ 6203+(903+i.val) ∧ 6203+(903+i.val) < 7118 by omega,
    show 6203+(903+i.val)-7106 = i.val by omega]

private theorem next_word (seed fixed : Matrix T) (g : Groups) (r : Fin T)
    (lt : r.val+1 < T) (i : Fin 12) :
    let a := completed seed fixed g
    a (CompactWide.nextRow r) (6203+(903+i.val)) =
    if fixed r 46 = 1 then selected (flag g.active r.val) (a r (6203+(903+i.val))) (a r (6203+(1106+i.val)))
    else a r (6203+(903+i.val)) := by
  intro a
  have n : (CompactWide.nextRow r).val = r.val+1 := Nat.mod_eq_of_lt lt
  have out := CompactEndsWitness.computed (seedOf seed fixed g) fixed g r (1106+i.val) (by omega)
  simp only [ends_eq,seedOf] at out
  rw [show a (CompactWide.nextRow r) _ = _ from read_word seed fixed g _ i,
    show a r (6203+(903+i.val)) = _ from read_word seed fixed g _ i,
    ← show _ = a r (6203+(1106+i.val)) from out]
  simp only [n,states,dite_eq_left r.isLt,advanceState,advanceSet]
  split <;> simp

/-- A padding group preserves every entering limb, even on its scheduled update row. -/
theorem padding_carries (seed fixed : Matrix T) (g : Groups) (r : Fin T) (lt : r.val+1 < T)
    (padding : g.active (r.val/256) = false) (i : Fin 12) :
    let a := completed seed fixed g
    a (CompactWide.nextRow r) (6203+(903+i.val)) = a r (6203+(903+i.val)) := by
  intro a
  simpa [flag,padding,selected] using next_word seed fixed g r lt i

private inductive Rule where | seed | advance | hold
private def slot (s : Rule) (i : Nat) : Nat :=
  (match s with | .seed => 3953 | .advance => 3954 | .hold => 3955) + 5*i

private def pat (s : Rule) (i : Nat) : Pattern :=
  let m := fun o j => Pattern.op (.main o (3759+j))
  let en := Pattern.op (.fixed false 46)
  let bit := m false 1802
  let one := Pattern.op (.lit 1)
  let old := m false (903+i)
  let nxt := m true (903+i)
  let chosen := (bit.mul (m false (1106+i))).add ((one.sub bit).mul old)
  match s with
  | .seed => (Pattern.op .first).mul old
  | .advance => (Pattern.op .transition).mul (en.mul (nxt.sub chosen))
  | .hold => (Pattern.op .transition).mul ((one.sub en).mul (nxt.sub old))

set_option maxRecDepth 8192 in
private theorem positions (s : Rule) : ∀ i : Fin 12, (pat s i).atRoot (slot s i) = true := by
  cases s <;> decide +kernel

private theorem equation (seed : Matrix T) (g : Groups) (segs h : Nat)
    (pi : Nat → K) (r : Fin T) (s : Rule) (i : Fin 12) :
    let fixed := classFixed (T:=T) segs h g.count
    let a := completed seed fixed g
    nodeValue (rowInputs true a fixed pi r) (root (slot s i)) = 0 := by
  intro fixed a
  let e := rowInputs true a fixed pi r
  change nodeValue e _ = 0
  rw [Pattern.value (Bool.and_eq_true_iff.mp (positions s i)).2 e]
  let cur := fun j => (Pattern.op (.main false (3759+j))).eval e
  let nxt := fun j => (Pattern.op (.main true (3759+j))).eval e
  have c (j : Nat) : cur j = a r (6203+j) := CompactNodeWitness.signature_main _ _ _ _ _
  have n (j : Nat) : nxt j = a (CompactWide.nextRow r) (6203+j) :=
    CompactEndsWitness.signature_next a fixed pi r j
  let tr := if r.val+1 < T then (1:K) else 0
  have en : fixed r 46 = 0 ∨ fixed r 46 = 1 := by
    simp (config := {decide := true}) [fixed,classFixed,ppAll]; tauto
  cases s with
  | seed =>
    change (if r.val = 0 then (1:K) else 0) * cur (903+i.val) = 0
    rw [c,show a r _ = _ from read_word seed fixed g r i]
    split <;> simp_all [states,initial]
  | advance =>
    change tr * (fixed r 46 * (nxt (903+i.val) - selected (cur 1802) (cur (903+i.val)) (cur (1106+i.val)))) = 0
    rw [n,c,c,c,show a r (6203+1802) = _ from CompactDigestWitness.read_flag _ _ g.active r]
    by_cases lt : r.val+1 < T
    · rw [show a (CompactWide.nextRow r) _ = _ from next_word seed fixed g r lt i]
      rcases en with z|z <;> simp (config := {decide := true}) [z,a]
    · simp [tr,lt]
  | hold =>
    change tr * ((1-fixed r 46) * (nxt (903+i.val) - cur (903+i.val))) = 0
    rw [n,c]
    by_cases lt : r.val+1 < T
    · rw [show a (CompactWide.nextRow r) _ = _ from next_word seed fixed g r lt i]
      rcases en with z|z <;> simp (config := {decide := true}) [z,a]
    · simp [tr,lt]

private def slots := (List.finRange 12).flatMap fun (i : Fin 12) =>
  [slot .seed i,slot .advance i,slot .hold i]

def isEndsSetSlot (k : Nat) := slots.contains k

def Remaining (e : Inputs) : Prop := ∀ j : Fin 2640,
  isPermutation (2640+j.val) = false → isDigestSlot (2640+j.val) = false →
  isPathSlot (2640+j.val) = false → isNodeSlot (2640+j.val) = false →
  isEndpointSlot (2640+j.val) = false → isEndsSlot (2640+j.val) = false → isEndsSetSlot (2640+j.val) = false →
  nodeValue e (root (2640+j.val)) = 0

set_option maxRecDepth 8192 in
theorem remaining_count : ((List.range 2640).filter fun j =>
    !isPermutation (2640+j) && !isDigestSlot (2640+j) && !isPathSlot (2640+j) &&
    !isNodeSlot (2640+j) && !isEndpointSlot (2640+j) && !isEndsSlot (2640+j) && !isEndsSetSlot (2640+j)).length = 42 := by decide +kernel

/-- Every ends-set assertion slot evaluates to zero on the completed witness. -/
theorem ends_set_slots_zero (seed : Matrix T) (g : Groups) (segs h : Nat)
    (pi : Nat → K) (r : Fin T) (k : Nat) (covered : isEndsSetSlot k = true) :
    let fixed := classFixed (T:=T) segs h g.count
    nodeValue (rowInputs true (completed seed fixed g) fixed pi r) (root k) = 0 := by
  simp only [isEndsSetSlot,slots,List.contains_iff_mem,List.mem_flatMap,List.mem_cons,List.mem_nil_iff,
    or_false] at covered
  obtain ⟨i,_,eq|eq|eq⟩ := covered
  · subst k; exact equation seed g segs h pi r .seed i
  · subst k; exact equation seed g segs h pi r .advance i
  · subst k; exact equation seed g segs h pi r .hold i

open Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Gen.WitnessBool
open CompactBlockWitness CompactSignaturePreservation

/-- Under the stated assertions, the wide block witness packs into a satisfying compact matrix. -/
theorem pack_from_ends_set_witness (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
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
  apply CompactEndsWitness.pack_from_ends_witness H b h pl ld sel rest wired pub gross segs g
    (seedOf seed fixed g) hs hcb hh fits room positive groupRoom block dig
  intro r j nonperm nondigest nonpath nonnode nonendpoint nonends
  cases flag : isEndsSetSlot (2640+j.val) with
  | false => exact other r j nonperm nondigest nonpath nonnode nonendpoint nonends flag
  | true => exact ends_set_slots_zero seed g segs h pi r _ flag

end Specie.Block.CompactEndsSetWitness
