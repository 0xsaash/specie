import Specie.Block.CompactSchedule
import Specie.Block.CompactRetainedProgram

/-!
Compact-to-wide satisfaction for the depth-30 K=32 block and signature AIR with economics and
derived emission. Every compact trace satisfying the retained equations has a satisfying wide
trace at the same height, fixed columns and public inputs, and on scheduled rows the transport
also runs back. Shared-output assertions use the producer identified before column renumbering;
the other retained assertions use a common arithmetic DAG, compared with both emitted AIRs by
`compact_transports_retained_assertions`.
-/

namespace Specie.Block.CompactSoundness
open Specie.Poseidon2 Specie.Gen.GenPermRaw
open CompactConsumers (Family producer base wideBase)
open CompactWide (nextRow Retained)

abbrev Matrix (T : Nat) := Fin T → Nat → K

structure Inputs where
  main : Bool → {j // Retained j} → K
  fixed : Bool → Nat → K
  publicInput : Nat → K
  first : K
  last : K
  transition : K
  consumer : Family → Fin 24 → K

open Specie.Block.CompactRetainedProgram

def evalOp (e : Inputs) (v : Nat → K) : Op → K
  | .main o j => if h : j < 2548 ∨ 3759 ≤ j then e.main o ⟨j,h⟩ else 0
  | .fixed o j => e.fixed o j | .pub j => e.publicInput j | .lit j => j
  | .first => e.first | .last => e.last | .transition => e.transition
  | .neg a => -v a | .add a b => v a + v b | .sub a b => v a - v b | .mul a b => v a * v b
  | .consumer f i => if h : i < 24 then e.consumer (consumerFamily f) ⟨i,h⟩ else 0

private def ops := (Array.range air.nodes.size).map instruction
private def roots := (Array.range air.roots.size).map root
private def readValue (v : Array K) (i : Nat) := v[i]?.getD 0
private def pushNode (e : Inputs) (vs : Array K) (i : Nat) :=
  vs.push (evalOp e (readValue vs) (ops[i]?.getD default))
private def values (e : Inputs) (n : Nat) := (List.range n).foldl (pushNode e) #[]

private theorem values_succ : values e (n+1) = pushNode e (values e n) n := by
  simp [values,List.range_succ]

private theorem values_size : (values e n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [values_succ,pushNode,ih]

/-- The value of node `i` once its operands have been evaluated. -/
def nodeValue (e : Inputs) (i : Nat) := readValue (values e (i+1)) i

private theorem earlier (e : Inputs) {i n : Nat} (h : i < n) :
    readValue (values e n) i = nodeValue e i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : i = n
    · subst i; rfl
    · have lt : i < (values e n).size := by rw [values_size]; omega
      rw [values_succ]
      simpa only [pushNode,readValue,Array.getElem?_push,ite_eq_right (Nat.ne_of_lt lt)] using (ih (by omega))

def earlierRefs (i : Nat) : Op → Prop
  | .neg a => a < i
  | .add a b | .mul a b | .sub a b => a < i ∧ b < i
  | _ => True

/-- Resolves an instruction in a certificate through its backward references. -/
theorem node_eq (e : Inputs) {i : Nat} {op : Op} (hi : i < air.nodes.size)
    (decoded : instruction i = op) (valid : earlierRefs i op) :
    nodeValue e i = evalOp e (nodeValue e) op := by
  have at_i : ops[i]? = some op := by simp [ops,hi,decoded]
  unfold nodeValue
  rw [values_succ]
  simp only [pushNode,at_i,Option.getD_some]
  rw [show readValue ((values e i).push (evalOp e (readValue (values e i)) op)) i =
      evalOp e (readValue (values e i)) op by simp only [readValue,Array.getElem?_push,values_size,↓reduceIte,Option.getD_some]]
  change evalOp e (readValue (values e i)) op = evalOp e (nodeValue e) op
  cases op <;> simp_all [evalOp,earlierRefs,earlier]

/-- Executable check: evaluates each DAG node once and every emitted root. -/
def checkRetained (e : Inputs) : Bool :=
  let vs := values e air.nodes.size
  roots.all fun i => readValue vs i == 0

def RetainedSat (e : Inputs) : Prop := checkRetained e = true

theorem asserted_eq_zero (h : RetainedSat e) {k i : Nat} (hk : k < air.roots.size)
    (id : root k = i) (hi : i < air.nodes.size) : nodeValue e i = 0 := by
  have mem : i ∈ roots := by
    subst i
    exact Array.mem_map.mpr ⟨k,by simpa using hk,rfl⟩
  have all : (readValue (values e air.nodes.size) i == 0) = true := Array.all_eq_true_iff_forall_mem.mp h i mem
  rwa [beq_iff_eq,earlier e hi] at all

/-- Assembles the executable retained-AIR check from the values of its roots. -/
theorem retained_of_assertions {e : Inputs}
    (bounds : ∀ k, k < air.roots.size → root k < air.nodes.size)
    (zero : ∀ k, k < air.roots.size → nodeValue e (root k) = 0) : RetainedSat e := by
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro i hi
  obtain ⟨k,hk,rfl⟩ := Array.mem_map.mp hi
  have inside : k < air.roots.size := by simpa using hk
  rw [beq_iff_eq,earlier e (bounds k inside)]
  exact zero k inside

/-- Evaluates a range of assertion slots, rejecting out-of-range requests. -/
def checkRange (e : Inputs) (start count : Nat) : Bool :=
  if start+count ≤ air.roots.size then
    let vs := values e air.nodes.size
    (Array.range count).all fun j => readValue vs (root (start+j)) == 0
  else false

theorem checkRange_iff {e : Inputs} {start count : Nat} (fits : start+count ≤ air.roots.size)
    (bounds : ∀ k, k < air.roots.size → root k < air.nodes.size) :
    checkRange e start count = true ↔ ∀ i : Fin count, nodeValue e (root (start+i.val)) = 0 := by
  simp only [checkRange,ite_eq_left fits,Array.all_eq_true_iff_forall_mem]
  constructor
  · intro h i
    have eq := h i.val (by simp)
    rwa [beq_iff_eq,earlier e (bounds _ (by omega))] at eq
  · intro h j hj
    have lt : j < count := by simpa using hj
    rw [beq_iff_eq,earlier e (bounds _ (by omega))]
    exact h ⟨j,lt⟩

def rowInputs (wide : Bool) (a fixed : Matrix T) (pi : Nat → K) (n : Fin T) : Inputs :=
  let k := nextRow n
  let cells := fun m => if wide then CompactWide.read (a m) else a m
  let last : K := if n.val+1 = T then 1 else 0
  let trans : K := if n.val+1 < T then 1 else 0
  { main := fun succ j => cells (if succ then k else n) j.val
    fixed := fun succ => fixed (if succ then k else n)
    publicInput := pi
    first := if n.val = 0 then 1 else 0
    last := last
    transition := trans
    consumer := fun f i =>
      let site := producer f
      let col := if wide then wideBase site else base site
      CompactConsumers.eval (cells n) (cells k) (fixed n) (fixed k) pi trans last
        (a n (col+(191+i.val))) i.val f }

private theorem inputs_eq (compact fixed : Matrix T) (pi : Nat → K)
    (g : ∀ n, CompactSchedule.Gates (compact n) (fixed n) (fixed (nextRow n)) pi)
    (n : Fin T) :
    rowInputs true (CompactWide.matrix compact fixed pi) fixed pi n = rowInputs false compact fixed pi n := by
  obtain ⟨_, retained, consumers⟩ := CompactSchedule.matrix_agreement compact fixed pi g
  dsimp only [rowInputs, ite_true, Bool.false_eq_true, ite_false]
  congr 1
  · funext succ j
    exact retained _ j.val j.property
  · funext f i
    exact (consumers n f _ _ i.val i.isLt).symm

/-- The compact equations the implication needs; extra booleanity and lane-count checks omitted. -/
structure CompactSat (compact fixed : Matrix T) (pi : Nat → K) : Prop where
  gates : ∀ n, CompactSchedule.Gates (compact n) (fixed n) (fixed (nextRow n)) pi
  retained : ∀ n, RetainedSat (rowInputs false compact fixed pi n)

structure WideSat (wide fixed : Matrix T) (pi : Nat → K) : Prop where
  permutations : ∀ n s, RawPermBlock (wide n) (CompactWide.position s)
    (CompactWide.input (wide n) (fixed n) pi s)
  retained : ∀ n, RetainedSat (rowInputs true wide fixed pi n)

/-- Every satisfying compact trace has a satisfying wide trace for the composed AIR. -/
theorem wide_of_compact (h : CompactSat compact fixed pi) :
    WideSat (CompactWide.matrix compact fixed pi) fixed pi where
  permutations n s := CompactWide.blocks (compact n) (fixed n) pi s
  retained n := by rw [inputs_eq compact fixed pi h.gates n]; exact h.retained n

/-- On scheduled rows the retained equations transport from the wide witness back to compact. -/
theorem compact_of_wide {compact fixed : Matrix T} {pi : Nat → K}
    (g : ∀ n, CompactSchedule.Gates (compact n) (fixed n) (fixed (nextRow n)) pi)
    (retained : ∀ n, RetainedSat (rowInputs true (CompactWide.matrix compact fixed pi) fixed pi n)) :
    CompactSat compact fixed pi where
  gates := g
  retained n := (inputs_eq compact fixed pi g n) ▸ retained n

end Specie.Block.CompactSoundness
