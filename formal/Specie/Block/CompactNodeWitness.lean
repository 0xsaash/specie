import Specie.Block.CompactPathWitness

/-!
Builds the XMSS path node witness of the compact signature trace and proves its link equations.
Each group's row 132 supplies the compressed WOTS public key and rows 133 to 147 the successive
XMSS parents; the entering node of each row is the previous row's key or parent. The supplied
node columns never influence the constructed trace, and the construction keeps the supplied WOTS
prefix. The final theorem extends the path-witness packing result: with node links discharged,
a satisfying block witness packs into a compact matrix that satisfies the compact constraints.
-/

namespace Specie.Block.CompactNodeWitness
open Specie.Poseidon2 CompactSoundness CompactRetainedProgram CompactSignature
open CompactDigestWitness CompactPathWitness CompactSignatureConstruction CompactSignatureWiring
open Specie.Machines.LayoutJoint

/-- Writes the entering node into the row before it is ordered with its sibling. -/
def setupNode (seed : Nat → K) (node : Vector K 12) (j : Nat) : K :=
  if h : 8006 ≤ j ∧ j < 8018 then node[j-8006]'(by omega) else seed j

/-- Next entering node: the WOTS key on row 132, the XMSS parent on rows 133-147, else zero. -/
def nextNode (fixed : Nat → K) (row : Array K) : Vector K 12 :=
  if fixed 61 = 1 then Vector.ofFn fun i : Fin 12 => row[1778+i.val]?.getD 0
  else if fixed 59 = 1 then Vector.ofFn fun i : Fin 12 => row[2264+i.val]?.getD 0
  else Vector.replicate 12 0

structure RowState where
  digests : State
  node : Vector K 12

def initial : RowState := ⟨(Vector.replicate 12 0,Vector.replicate 12 0),Vector.replicate 12 0⟩

def rowSource (seed : Nat → K) (groups : Nat) (active : Nat → Bool) (address : Nat → Address)
    (r : Nat) (st : RowState) :=
  setup (setupPath (setupNode seed st.node) groups address r) (flag active r) st.digests

def advanceRow (st : RowState) (bit : K) (fixed : Nat → K) (row : Array K) : RowState :=
  ⟨advance st.digests bit fixed row,nextNode fixed row⟩

def states (seed fixed : Matrix T) (groups : Nat) (active : Nat → Bool) (address : Nat → Address) : Nat → RowState
  | 0 => initial
  | r+1 =>
    let st := states seed fixed groups active address r
    if h : r < T then
      let n : Fin T := ⟨r,h⟩
      let row := suffix (rowSource (seed n) groups active address r st) (fixed n)
      advanceRow st (flag active r) (fixed n) row
    else st

def nodeSeed (seed fixed : Matrix T) (groups : Nat) (active : Nat → Bool) (address : Nat → Address) :
    Matrix T := fun r => setupNode (seed r) (states seed fixed groups active address r.val).node

private theorem setupNode_congr {a b : Nat → K} (node : Vector K 12)
    (same : ∀ j, (j < 8006 ∨ 8018 ≤ j) → a j = b j) : setupNode a node = setupNode b node := by
  funext j
  unfold setupNode
  split
  · rfl
  · exact same j (by omega)

/-- None of the twelve supplied node columns influence the constructed trace. -/
theorem nodeSeed_independent {a b : Matrix T} (fixed : Matrix T) (groups : Nat) (active : Nat → Bool)
    (address : Nat → Address) (same : ∀ r j, (j < 8006 ∨ 8018 ≤ j) → a r j = b r j) :
    nodeSeed a fixed groups active address = nodeSeed b fixed groups active address := by
  have eqState (r : Nat) : states a fixed groups active address r = states b fixed groups active address r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      simp only [states,ih]
      split
      · rename_i h
        simp only [rowSource,setupNode_congr _ (same ⟨r,h⟩)]
      · rfl
  funext r
  simp only [nodeSeed,eqState,setupNode_congr _ (same r)]

private theorem digests_agree (seed fixed : Matrix T) (groups : Nat) (active : Nat → Bool)
    (address : Nat → Address) (r : Nat) :
    stateAt (pathSeed (nodeSeed seed fixed groups active address) groups address) fixed active r =
      (states seed fixed groups active address r).digests := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [stateAt,states]
    split <;> simp only [ih,advanceRow,rowSource,pathSeed,nodeSeed]

private theorem source_agrees (seed fixed : Matrix T) (groups : Nat) (active : Nat → Bool)
    (address : Nat → Address) (r : Fin T) :
    source (pathSeed (nodeSeed seed fixed groups active address) groups address) fixed active r =
    rowSource (seed r) groups active address r.val (states seed fixed groups active address r.val) := by
  simp only [source,digests_agree,rowSource,pathSeed,nodeSeed]

/-- The node, address and digest constructions preserve the supplied WOTS prefix of the row. -/
theorem source_prefix (seed fixed : Matrix T) (groups : Nat) (active : Nat → Bool)
    (address : Nat → Address) (r : Fin T) (j : Nat) (hj : j < 7563) :
    source (pathSeed (nodeSeed seed fixed groups active address) groups address) fixed active r j = seed r j := by
  rw [source_agrees]
  simp only [rowSource,setup,ite_eq_right (by omega : j ≠ 6203+1802),
    dite_eq_right (by omega : ¬(6203+2288 ≤ j ∧ j < 6203+2288+12)),
    dite_eq_right (by omega : ¬(6203+1360 ≤ j ∧ j < 6203+1360+12))]
  unfold setupPath
  rw [ite_eq_right (by change ¬(8006 ≤ j ∧ j < 8006+55); omega)]
  simp [setupNode,show ¬8006 ≤ j by omega]

theorem produced (seed fixed : Matrix T) (groups : Nat) (active : Nat → Bool)
    (address : Nat → Address) (r : Fin T) (j : Nat) (bound : j < 2515) :
    let a := witness (pathSeed (nodeSeed seed fixed groups active address) groups address) fixed active
    let row := suffix (rowSource (seed r) groups active address r.val (states seed fixed groups active address r.val))
      (fixed r)
    row[j]?.getD 0 = a r (6203+j) := by
  rw [← source_agrees seed fixed groups active address r]
  exact suffix_value _ _ _ _ _ bound

/-- From the key row to the last authentication row, the entering node is the prior key or parent. -/
theorem next_path_node (seed fixed : Matrix T) (groups : Nat) (active : Nat → Bool)
    (address : Nat → Address) (r : Fin T) (lt : r.val+1 < T) (link : fixed r 61 = 1 ∨ fixed r 59 = 1)
    (i : Fin 12) :
    let raw := nodeSeed seed fixed groups active address
    let a := witness (pathSeed raw groups address) fixed active
    a (CompactWide.nextRow r) (6203+(1803+i.val)) =
      a r (6203+((if fixed r 61 = 1 then 1778 else 2264)+i.val)) := by
  intro raw a
  have next : (CompactWide.nextRow r).val = r.val+1 := Nat.mod_eq_of_lt lt
  rw [show a (CompactWide.nextRow r) _ = _ from path_cell raw fixed groups address active _ i.val (by omega)]
  simp only [CompactPathWitness.cell,ite_eq_left (show i.val < 24 by omega)]
  change raw (CompactWide.nextRow r) (8006+i.val) = _
  rw [←show _ = a r _ from produced seed fixed groups active address r _ (by split <;> omega)]
  simp only [raw,nodeSeed,setupNode,dite_eq_left (by omega : 8006 ≤ 8006+i.val ∧ 8006+i.val < 8018),
    Nat.add_sub_cancel_left,next,states,dite_eq_left r.isLt,advanceRow,nextNode]
  by_cases first : fixed r 61 = 1
  · simp [first]
  · simp [first,link.resolve_left first]

private inductive Link where | leaf | parent
private def selector : Link → Nat | .leaf => 61 | .parent => 59
private def start : Link → Nat | .leaf => 4984 | .parent => 4998
private def outputOff : Link → Nat | .leaf => 1778 | .parent => 2264

private def pat (s : Link) (i : Nat) : Pattern :=
  (Pattern.op (.fixed false (selector s))).mul
    ((Pattern.op (.main true (5562+i))).sub (.op (.main false (3759+(outputOff s+i)))))

set_option maxRecDepth 8192 in
private theorem positions (s : Link) : ∀ i : Fin 12, (pat s i.val).atRoot (start s+i.val) = true := by
  cases s <;> decide +kernel

theorem signature_main (a fixed : Matrix T) (pi : Nat → K) (r : Fin T) (j : Nat) :
    (Pattern.op (.main false (3759+j))).eval (rowInputs true a fixed pi r) = a r (6203+j) := by
  have keep : 3759+j < 2548 ∨ 3759 ≤ 3759+j := Or.inr (Nat.le_add_right _ _)
  change (if h : 3759+j < 2548 ∨ 3759 ≤ 3759+j then CompactWide.read (a r) (3759+j) else 0) = _
  rw [dite_eq_left keep]
  simp [CompactWide.read,show ¬3759+j < 1903 by omega,show ¬3759+j < 2118 by omega,
    show ¬3759+j < 2333 by omega,show ¬3759+j < 2548 by omega]

private theorem scheduled {segs h groups : Nat} (fits : groups*256 ≤ T) (r : Fin T) (s : Link) :
    let fixed := classFixed (T:=T) segs h groups
    fixed r (selector s) = 0 ∨
      (r.val+1 < T ∧ fixed r (selector s) = 1 ∧ (s = .parent → fixed r 61 = 0)) := by
  intro fixed
  have leaf : fixed r 61 = if r.val < groups*256 ∧ r.val%256 = 132 then 1 else 0 := by
    simp (config := {decide := true}) [fixed,classFixed,ppAll]
  have parent : fixed r 59 = if r.val < groups*256 ∧ 133 ≤ r.val%256 ∧ r.val%256 < 148 then 1 else 0 := by
    simp (config := {decide := true}) [fixed,classFixed,ppAll]
  cases s with
  | leaf =>
    simp only [selector,leaf]
    split
    · right; exact ⟨by omega,rfl,by intro eq; cases eq⟩
    · exact Or.inl rfl
  | parent =>
    simp only [selector,parent,leaf]
    split
    · right; exact ⟨by omega,rfl,by intro _; rw [ite_eq_right (by omega)]⟩
    · exact Or.inl rfl

private theorem link_equation (seed : Matrix T) (segs h groups : Nat) (fits : groups*256 ≤ T)
    (active : Nat → Bool) (address : Nat → Address) (pi : Nat → K) (r : Fin T) (s : Link) (i : Fin 12) :
    let fixed := classFixed (T:=T) segs h groups
    let input := nodeSeed seed fixed groups active address
    let a := witness (pathSeed input groups address) fixed active
    nodeValue (rowInputs true a fixed pi r) (root (start s+i.val)) = 0 := by
  intro fixed input a
  let e := rowInputs true a fixed pi r
  change nodeValue e _ = 0
  rw [Pattern.value (Bool.and_eq_true_iff.mp (positions s i)).2 e]
  change fixed r (selector s) * ((Pattern.op (.main true (5562+i.val))).eval e -
    (Pattern.op (.main false (3759+(outputOff s+i.val)))).eval e) = 0
  rcases scheduled (segs:=segs) (h:=h) fits r s with off|⟨lt,on,first⟩
  · change fixed r (selector s) = 0 at off; simp [off]
  change fixed r (selector s) = 1 at on
  change s = .parent → fixed r 61 = 0 at first
  rw [on,one_mul,sub_eq_zero,show (Pattern.op (.main true (5562+i.val))).eval e = _ from
    node_main input fixed groups address active pi r i,
    show (Pattern.op (.main false (3759+(outputOff s+i.val)))).eval e = _ from signature_main a fixed pi r _]
  have bound : outputOff s+i.val < 2515 := by cases s <;> simp [outputOff] <;> omega
  rw [← show _ = a r (6203+(outputOff s+i.val)) from produced seed fixed groups active address r _ bound]
  have next : (CompactWide.nextRow r).val = r.val+1 := Nat.mod_eq_of_lt lt
  have hi := i.isLt
  simp only [input,nodeSeed,setupNode,dite_eq_left (by omega : 8006 ≤ 8006+i.val ∧ 8006+i.val < 8018),
    Nat.add_sub_cancel_left,next,states,dite_eq_left r.isLt,advanceRow]
  cases s with
  | leaf => change fixed r 61 = 1 at on; simp [nextNode,on,outputOff]
  | parent =>
    change fixed r 59 = 1 at on
    simp (config := {decide := true}) [nextNode,on,first rfl,outputOff]

private def slots := [Link.leaf,.parent].flatMap fun s =>
  (List.finRange 12).map fun i : Fin 12 => start s+i.val

def isNodeSlot (k : Nat) := slots.contains k

def Remaining (e : Inputs) : Prop := ∀ j : Fin 2640,
  isPermutation (2638+j.val) = false → isDigestSlot (2638+j.val) = false →
  isPathSlot (2638+j.val) = false → isNodeSlot (2638+j.val) = false → nodeValue e (root (2638+j.val)) = 0

set_option maxRecDepth 8192 in
theorem remaining_count : ((List.range 2640).filter fun j =>
    !isPermutation (2638+j) && !isDigestSlot (2638+j) && !isPathSlot (2638+j) && !isNodeSlot (2638+j)).length =
    121 := by decide +kernel

/-- Every node link equation evaluates to zero on the constructed witness. -/
theorem node_slots_zero (seed : Matrix T) (segs h groups : Nat) (fits : groups*256 ≤ T)
    (active : Nat → Bool) (address : Nat → Address) (pi : Nat → K) (r : Fin T) (k : Nat)
    (covered : isNodeSlot k = true) :
    let fixed := classFixed (T:=T) segs h groups
    let a := witness (pathSeed (nodeSeed seed fixed groups active address) groups address) fixed active
    nodeValue (rowInputs true a fixed pi r) (root k) = 0 := by
  simp only [isNodeSlot,slots,List.contains_iff_mem,List.mem_flatMap,List.mem_map] at covered
  obtain ⟨s,_,i,_,rfl⟩ := covered
  exact link_equation seed segs h groups fits active address pi r s i

open Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Gen.WitnessBool
open CompactBlockWitness CompactSignaturePreservation

/-- A satisfying block witness with node links discharged packs into a satisfying compact matrix. -/
theorem pack_from_node_witness (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (segs groups : Nat) (seed : Matrix T) (active : Nat → Bool) (address : Nat → Address)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (room : segs*h ≤ T)
    (positive : 0 < groups) (groupRoom : groups*256 ≤ T) :
    let fixed := classFixed (T:=T) segs h groups
    let pi := fun j => (pub j : K)
    let extra := witness (pathSeed (nodeSeed seed fixed groups active address) groups address) fixed active
    let w := wideWitness H b h pl ld sel rest wired pub gross segs groups extra
    (∀ n, BlockAssertions (rowInputs true w fixed pi n)) →
    (∀ s (i : Fin 12), updated extra (finalRow s groups positive groupRoom) s i = pi (digest s+i)) →
    (∀ n, Remaining (rowInputs true extra fixed pi n)) →
    ∃ compact : Matrix T,
      (∀ n, CompactSchedule.FullGates (compact n) (fixed n) (fixed (CompactWide.nextRow n)) pi) ∧
      CompactSat compact fixed pi ∧ CompactWide.matrix compact fixed pi = w := by
  intro fixed pi extra w block dig other
  apply pack_from_path_witness H b h pl ld sel rest wired pub gross segs groups
    (nodeSeed seed fixed groups active address) active address hs hcb hh fits room positive groupRoom block dig
  intro r j nonperm nondigest nonpath
  cases flag : isNodeSlot (2638+j.val) with
  | false => exact other r j nonperm nondigest nonpath flag
  | true => exact node_slots_zero seed segs h groups groupRoom active address pi r _ flag

end Specie.Block.CompactNodeWitness
