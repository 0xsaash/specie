import Specie.Block.CompactSignatureWiring
import Specie.Block.CompactSignaturePreservation

/-!
Compact block AIR: constructing the signature suffix of a row from a seed.
Each row evaluates the retained local DAG once; a physical cell is read from the seed only when
the AIR does not define it as a permutation cell, and otherwise its defining expression supplies
it. Proves that the construction depends only on cells outside the eleven permutation windows,
that the selected WOTS chain word is fixed by the chain inputs, that all permutation equations
hold on the filled witness, and that only the remaining signature assertions must be supplied.
-/

namespace Specie.Block.CompactSignatureConstruction

open Specie.Poseidon2 CompactSoundness CompactRetainedProgram CompactSignatureWiring
open CompactSignaturePreservation CompactBlockWitness

private def supplied (seed v : Nat → K) (j : Nat) : K :=
  match slotFor j with
  | none => seed j
  | some k => v (root k-2)

private def stepValue (seed fixed v : Nat → K) : Op → K
  | .main false j => supplied seed v j
  | .fixed false j => fixed j
  | .lit x => x
  | .neg a => -v a
  | .add a b => v a + v b
  | .sub a b => v a - v b
  | .mul a b => v a * v b
  | _ => 0

private def ops := (Array.range air.nodes.size).map instruction
private def read (a : Array K) (i : Nat) := a[i]?.getD 0
private def step (seed fixed : Nat → K) (vs : Array K) (i : Nat) :=
  vs.push (stepValue seed fixed (read vs) (ops[i]?.getD default))
private def values (seed fixed : Nat → K) (n : Nat) :=
  (List.range n).foldl (step seed fixed) #[]

private theorem values_succ (seed fixed : Nat → K) (n : Nat) :
    values seed fixed (n+1) = step seed fixed (values seed fixed n) n := by
  simp [values,List.range_succ]

private theorem size_values (seed fixed : Nat → K) (n : Nat) : (values seed fixed n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [values_succ,step,ih]

private theorem read_prefix (seed fixed : Nat → K) {i n : Nat} (hi : i < n) :
    read (values seed fixed n) i = read (values seed fixed (i+1)) i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i = n
    · subst i; rfl
    · have lt : i < (values seed fixed n).size := by rw [size_values]; omega
      rw [values_succ]
      simpa only [step,read,Array.getElem?_push,ite_eq_right (Nat.ne_of_lt lt)] using ih (by omega)

/-- Evaluates the local DAG once per row, overwriting only the eleven permutation windows. -/
def fillRow (seed fixed : Nat → K) : Nat → K :=
  let v := values seed fixed air.nodes.size
  supplied seed (read v)

/-- Materializes the signature suffix, sharing the evaluated DAG across columns. -/
def signatureArray (seed fixed : Nat → K) : Array K :=
  let v := values seed fixed air.nodes.size
  (Array.range 2515).map fun j => supplied seed (read v) (3759+j)

theorem signatureArray_get (seed fixed : Nat → K) (j : Fin 2515) :
    (signatureArray seed fixed)[j.val]? = some (fillRow seed fixed (3759+j.val)) := by
  simp [signatureArray,fillRow,j.isLt]

theorem fillRow_other (seed fixed : Nat → K) (j : Nat) (keep : slotFor j = none) :
    fillRow seed fixed j = seed j := by simp [fillRow,supplied,keep]

private theorem supplied_congr {a b : Nat → K}
    (same : ∀ j, slotFor j = none → a j = b j) (v : Nat → K) (j : Nat) :
    supplied a v j = supplied b v j := by
  cases h : slotFor j with
  | none => simpa [supplied,h] using same j h
  | some k => simp [supplied,h]

private theorem stepValue_congr {a b : Nat → K} (fixed : Nat → K)
    (same : ∀ j, slotFor j = none → a j = b j) (v : Nat → K) (op : Op) :
    stepValue a fixed v op = stepValue b fixed v op := by
  cases op with
  | main o c => cases o <;> first | exact supplied_congr same _ _ | rfl
  | fixed o c => cases o <;> rfl
  | _ => rfl

private theorem step_congr {a b : Nat → K} (fixed : Nat → K)
    (same : ∀ j, slotFor j = none → a j = b j) (vs : Array K) (i : Nat) :
    step a fixed vs i = step b fixed vs i := by
  unfold step
  rw [stepValue_congr fixed same]

private theorem values_congr {a b : Nat → K} (fixed : Nat → K)
    (same : ∀ j, slotFor j = none → a j = b j) (n : Nat) :
    values a fixed n = values b fixed n := by
  have eqStep : step a fixed = step b fixed := funext fun vs => funext (step_congr fixed same vs)
  exact congrArg (fun f => (List.range n).foldl f (#[] : Array K)) eqStep

/-- The construction depends only on the supplied cells outside the windows. -/
theorem fillRow_independent {a b : Nat → K} (fixed : Nat → K)
    (same : ∀ j, slotFor j = none → a j = b j) : fillRow a fixed = fillRow b fixed := by
  funext j
  unfold fillRow
  rw [values_congr fixed same air.nodes.size]
  exact supplied_congr same _ _

/-- Compact column of the chain word after 3-d steps; digit three selects the signed input itself. -/
def chainBase (d : Fin 4) : Nat := match d.val with
  | 0 => 4392 | 1 => 4177 | 2 => 3962 | _ => 3759

private def chainLimit := root 3284 + 1

/-- Seed cells needed for the first three chain permutations: input limbs, digit bits, WOTS key. -/
def chainInput (j : Nat) := j < 3771 ∨ (4416 ≤ j ∧ j < 4418) ∨ (4442 ≤ j ∧ j < 4447)

private instance (j : Nat) : Decidable (chainInput j) := by unfold chainInput; infer_instance

private def inputsOK : Op → Bool
  | .main false j => (slotFor j).isSome || decide (chainInput j)
  | _ => true

private def prefixTest (i : Nat) := if i < chainLimit then inputsOK (instruction i) else true

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private theorem prefixChecked : CompactSignatureSupport.scan prefixTest 0 15 = true := by
  iterate 7 (all_goals apply CompactSignatureSupport.scan_join)
  all_goals as_aux_lemma => decide +kernel

private theorem prefixOp (i : Nat) (hi : i < chainLimit) : inputsOK (instruction i) = true := by
  have h := CompactSignatureSupport.scan_at 15 0 i prefixChecked (Nat.zero_le _)
    (Nat.lt_of_lt_of_le hi (by decide +kernel))
  simpa [prefixTest,hi] using h

private theorem chain_step {a b : Nat → K} (same : ∀ j, chainInput j → a j = b j)
    (fixed v : Nat → K) (op : Op) (ok : inputsOK op = true) :
    stepValue a fixed v op = stepValue b fixed v op := by
  cases op with
  | main o j =>
    cases o with
    | true => rfl
    | false =>
      change supplied a v j = supplied b v j
      cases h : slotFor j with
      | some k => simp [supplied,h]
      | none =>
        have yes : chainInput j := by simpa [inputsOK,h] using ok
        simpa [supplied,h] using same j yes
  | fixed o j => cases o <;> rfl
  | _ => rfl

private theorem step_at {a b : Nat → K} (same : ∀ j, chainInput j → a j = b j) (fixed : Nat → K)
    (v : Array K) (i : Nat) (hi : i < chainLimit) : step a fixed v i = step b fixed v i := by
  have lt : i < air.nodes.size := Nat.lt_of_lt_of_le hi (by decide +kernel)
  have at_i : ops[i]? = some (instruction i) := by simp [ops,lt]
  simp only [step,at_i,Option.getD_some,chain_step same fixed (read v) _ (prefixOp i hi)]

private theorem fold_prefix {A : Type} (f g : A → Nat → A) (xs : List Nat) (v : A)
    (same : ∀ i ∈ xs, ∀ w, f w i = g w i) : xs.foldl f v = xs.foldl g v := by
  induction xs generalizing v with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.foldl_cons]
    rw [same head (by simp)]
    exact ih _ (fun j hj => same j (List.mem_cons_of_mem _ hj))

private theorem chain_values {a b : Nat → K} (same : ∀ j, chainInput j → a j = b j) (fixed : Nat → K) :
    values a fixed chainLimit = values b fixed chainLimit := by
  unfold values
  apply fold_prefix
  intro i hi v
  exact step_at same fixed v i (List.mem_range.mp hi)

private theorem read_until {seed fixed : Nat → K} {i n m : Nat} (hn : i < n) (hm : i < m) :
    read (values seed fixed n) i = read (values seed fixed m) i :=
  (read_prefix seed fixed hn).trans (read_prefix seed fixed hm).symm

private def selectedOK (d : Fin 4) (i : Fin 12) := match slotFor (chainBase d+i.val) with
  | none => decide (chainInput (chainBase d+i.val))
  | some k => decide (root k-2 < chainLimit)

private theorem outputsChecked : ∀ d i, selectedOK d i = true := by decide +kernel

def chainWord (seed fixed : Nat → K) (d : Fin 4) : Vector K 12 :=
  let v := values seed fixed chainLimit
  Vector.ofFn fun i : Fin 12 => supplied seed (read v) (chainBase d+i.val)

/-- Completing later windows and row state leaves the selected chain output unchanged. -/
theorem chainWord_eq {a b : Nat → K} (same : ∀ j, chainInput j → a j = b j) (fixed : Nat → K)
    (d : Fin 4) (i : Fin 12) :
    (chainWord a fixed d)[i] = fillRow b fixed (chainBase d+i.val) := by
  have ok := outputsChecked d i
  have get (f : Fin 12 → K) (j : Fin 12) : (Vector.ofFn f)[j] = f j := by simp
  simp only [chainWord,get,fillRow]
  cases h : slotFor (chainBase d+i.val) with
  | none =>
    have inp : chainInput (chainBase d+i.val) := by simpa [selectedOK,h] using ok
    simpa [supplied,h] using same _ inp
  | some k =>
    have lt : root k-2 < chainLimit := by simpa [selectedOK,h] using ok
    rw [chain_values same fixed]
    simp only [supplied,h]
    exact read_until lt (Nat.lt_of_lt_of_le lt (by decide +kernel : chainLimit ≤ air.nodes.size))

private abbrev allValues (seed fixed : Nat → K) : Nat → K :=
  read (values seed fixed air.nodes.size)

private theorem computed {seed fixed : Nat → K} {i : Nat} (hi : i < air.nodes.size) :
    allValues seed fixed i = stepValue seed fixed (read (values seed fixed i)) (instruction i) := by
  have at_i : ops[i]? = some (instruction i) := by simp [ops,hi]
  rw [allValues,read_prefix seed fixed hi,values_succ]
  simp only [step,read,at_i,Option.getD_some,Array.getElem?_push,size_values,ite_true]

private theorem back_value {seed fixed : Nat → K} {i j : Nat} (hi : i < air.nodes.size) (lt : j < i) :
    allValues seed fixed j = read (values seed fixed i) j :=
  (read_prefix seed fixed (Nat.lt_trans lt hi)).trans (read_prefix seed fixed lt).symm

private theorem agrees_op {seed fixed : Nat → K} {e : Inputs} {i : Nat} {op : Op}
    (hi : i < air.nodes.size) (ok : validAt i op = true)
    (cur : ∀ (j : {j // CompactWide.Retained j}), 3759 ≤ j.val → j.val < 6274 →
      e.main false j = fillRow seed fixed j.val) (fx : e.fixed false = fixed)
    (ih : ∀ j, j < i → localNode j = true → nodeValue e j = allValues seed fixed j) :
    evalOp e (nodeValue e) op = stepValue seed fixed (read (values seed fixed i)) op := by
  have ref {j : Nat} (h : j < i ∧ localNode j = true) :=
    (ih j h.1 h.2).trans (back_value hi h.1)
  cases op with
  | main o j =>
    cases o with
    | true => cases ok
    | false =>
      obtain ⟨bounds,wiring⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨lo,upper⟩ : 3759 ≤ j ∧ j < 6274 := by simpa using bounds
      rw [show evalOp e (nodeValue e) (.main false j) = e.main false ⟨j,Or.inr lo⟩ by simp [evalOp,lo],
        cur _ lo upper]
      change supplied seed (allValues seed fixed) j = supplied seed _ j
      cases h : slotFor j with
      | none => simp [supplied,h]
      | some k =>
        simp only [supplied,h]
        apply back_value hi
        rw [h] at wiring
        exact (valid_back.mp wiring).1
  | fixed o j => cases o <;> first | exact congrFun fx j | cases ok
  | lit => rfl
  | neg a =>
    exact congrArg Neg.neg (ref (valid_back.mp ok))
  | add a b | mul a b | sub a b =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
    simp only [evalOp,stepValue,ref (valid_back.mp x),ref (valid_back.mp y)]
  | pub | first | last | transition | consumer => cases ok

private theorem safe_refs {op : Op} {i : Nat} (ok : validAt i op = true) : earlierRefs i op := by
  cases op <;> simp_all [validAt,earlierRefs,valid_back]

private theorem agrees {seed fixed : Nat → K} {e : Inputs}
    (cur : ∀ (j : {j // CompactWide.Retained j}), 3759 ≤ j.val → j.val < 6274 →
      e.main false j = fillRow seed fixed j.val) (fx : e.fixed false = fixed)
    (i : Nat) (hi : i < air.nodes.size) (allow : localNode i = true) :
    nodeValue e i = allValues seed fixed i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have ok := valid_node hi allow
    have refs := safe_refs ok
    exact (node_eq e hi rfl refs).trans ((agrees_op hi ok cur fx
      (fun j lt hj => ih j lt (Nat.lt_trans lt hi) hj)).trans (computed hi).symm)

private theorem zero_on_row {seed fixed : Nat → K} {e : Inputs}
    (cur : ∀ (j : {j // CompactWide.Retained j}), 3759 ≤ j.val → j.val < 6274 →
      e.main false j = fillRow seed fixed j.val) (fx : e.fixed false = fixed)
    (j : Fin 2640) (target : isPermutation (2640+j.val) = true) :
    nodeValue e (root (2640+j.val)) = 0 := by
  let k := 2640+j.val
  let i := root k
  obtain ⟨lower,bound,localOk,sub,cell⟩ := site_equation j target
  change 2 ≤ i at lower
  change i < air.nodes.size at bound
  change localNode i = true at localOk
  change instruction i = .sub (i-2) (i-1) at sub
  change definesCell k i = true at cell
  have subOk := valid_node bound localOk
  simp only [sub,validAt,Bool.and_eq_true,valid_back] at subOk
  obtain ⟨⟨lt,localL⟩,⟨rt,localR⟩⟩ := subOk
  have rhsOk := valid_node (Nat.lt_trans rt bound) localR
  unfold definesCell at cell
  split at cell
  · rename_i c op
    have slot : slotFor c = some k := beq_iff_eq.mp cell
    have range : 3759 ≤ c ∧ c < 6274 := by
      rw [op] at rhsOk
      simpa using (Bool.and_eq_true_iff.mp rhsOk).1
    change nodeValue e i = 0
    rw [node_eq e bound sub (by exact ⟨lt,rt⟩)]
    change nodeValue e (i-2) - nodeValue e (i-1) = 0
    rw [node_eq e (Nat.lt_trans rt bound) op (by trivial)]
    simp only [evalOp,dite_eq_left (Or.inr range.1 : CompactWide.Retained c)]
    rw [cur _ range.1 range.2,agrees cur fx _ (Nat.lt_trans lt bound) localL]
    simp [fillRow,supplied,slot,i]
  · contradiction

/-- Filled matrix in wide coordinates; block columns and non-window cells keep their source values. -/
def fillWide (source fixed : Matrix T) : Matrix T := fun n =>
  let filled := fillRow (fun j => source n (6203+(j-3759))) (fixed n)
  fun j => if j < 6203 then source n j else filled (3759+(j-6203))

theorem fillWide_block (source fixed : Matrix T) (n : Fin T) (j : Nat) (hj : j < 6203) :
    fillWide source fixed n j = source n j := by simp [fillWide,hj]

theorem fillWide_other (source fixed : Matrix T) (n : Fin T) (j : Nat) (keep : slotFor (3759+j) = none) :
    fillWide source fixed n (6203+j) = source n (6203+j) := by
  simp [fillWide,show ¬6203+j < 6203 by omega,fillRow_other _ _ _ keep]

theorem permutation_equations (source fixed : Matrix T) (pi : Nat → K) (n : Fin T) (j : Fin 2640)
    (target : isPermutation (2640+j.val) = true) :
    nodeValue (rowInputs true (fillWide source fixed) fixed pi n) (root (2640+j.val)) = 0 := by
  apply zero_on_row (seed := fun c => source n (6203+(c-3759))) (fixed := fixed n) _ rfl j target
  intro c lo _
  change CompactWide.read (fillWide source fixed n) c.val = _
  unfold CompactWide.read
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_left lo]
  simp [fillWide,show ¬6203+(c.val-3759) < 6203 by omega,Nat.add_sub_of_le lo]

def RemainingSignature (e : Inputs) : Prop :=
  ∀ j : Fin 2640, isPermutation (2640+j.val) = false → nodeValue e (root (2640+j.val)) = 0

open Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Machines.LayoutJoint
open Specie.Gen.WitnessBool

/-- Only the 275 remaining signature assertions need supplying; all eleven sites come for free. -/
theorem pack_from_seed (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (segs groups : Nat) (seed : Matrix T)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (room : segs*h ≤ T) :
    let fixed := fun (n : Fin T) (j : Nat) => (ppAll segs h groups n.val j : K)
    let pi := fun j => (pub j : K)
    let extra := fillWide seed fixed
    let w := wideWitness H b h pl ld sel rest wired pub gross segs groups extra
    (∀ n, BlockAssertions (rowInputs true w fixed pi n)) →
    (∀ n, RemainingSignature (rowInputs true extra fixed pi n)) →
    ∃ compact : Matrix T,
      (∀ n, CompactSchedule.FullGates (compact n) (fixed n) (fixed (CompactWide.nextRow n)) pi) ∧
      CompactSat compact fixed pi ∧ CompactWide.matrix compact fixed pi = w := by
  intro fixed pi extra w block remaining
  apply pack_from_parts H b h pl ld sel rest wired pub gross segs groups extra hs hcb hh fits room block
  intro n j
  cases flag : isPermutation (2640+j.val) with
  | false => exact remaining n j flag
  | true => exact permutation_equations seed fixed pi n j flag

end Specie.Block.CompactSignatureConstruction
