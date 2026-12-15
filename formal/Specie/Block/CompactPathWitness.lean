import Specie.Block.CompactDigestWitness

/-!
Compact block AIR: witness construction for the XMSS authentication-path rows.
Rows 133 to 148 of each 256-row signature group walk the Merkle path from the leaf to the
tree root. This module fills the 55 path cells of those rows (node, sibling, direction bit,
indices, tree key and the ordered child pair) from each group's address, proves the path
equations vanish on the constructed witness, and packs the full compact witness with it.
-/

namespace Specie.Block.CompactPathWitness
open Specie.Poseidon2 CompactSoundness CompactRetainedProgram CompactSignature
open CompactDigestWitness CompactSignatureConstruction CompactSignatureWiring
open Specie.Machines.LayoutJoint

/-- Each XMSS group supplies a leaf index and the four limbs of its tree key. -/
structure Address where
  leaf : Fin 65536
  key : Fin 4 → K

def onPath (groups row : Nat) : Prop :=
  row < groups*256 ∧ 133 ≤ row%256 ∧ row%256 ≤ 148
instance (g r : Nat) : Decidable (onPath g r) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def index (groups : Nat) (address : Nat → Address) (r : Nat) : Nat :=
  if onPath groups r then (address (r/256)).leaf.val / 2^(r%256-133) else 0

def key (groups : Nat) (address : Nat → Address) (r : Nat) (i : Fin 4) : K :=
  if onPath groups r then (address (r/256)).key i else 0

private abbrev wideBase := 8006
private abbrev compactBase := 5562

/-- Path cell `j`: node and sibling first, then direction, indices, tree key and ordered pair. -/
def cell (seed : Nat → K) (groups : Nat) (address : Nat → Address) (r j : Nat) : K :=
  let ix := index groups address r
  let bit : K := (ix%2 : Nat)
  if j < 24 then seed (wideBase+j)
  else if j = 24 then bit
  else if j = 25 then (ix : K)
  else if j = 26 then (ix/2 : Nat)
  else if hk : j < 31 then key groups address r ⟨j-27,by omega⟩
  else if j < 43 then bit * seed (wideBase+12+(j-31)) + (1-bit) * seed (wideBase+(j-31))
  else bit * seed (wideBase+(j-43)) + (1-bit) * seed (wideBase+12+(j-43))

def setupPath (seed : Nat → K) (groups : Nat) (address : Nat → Address) (r j : Nat) : K :=
  if wideBase ≤ j ∧ j < wideBase+55 then cell seed groups address r (j-wideBase) else seed j

def pathSeed (seed : Matrix T) (groups : Nat) (address : Nat → Address) : Matrix T :=
  fun r => setupPath (seed r) groups address r.val

private inductive Rule where
  | bit | order (right : Bool) (i : Fin 12) | decompose | ascend | carry (i : Fin 4) | top

private def slot : Rule → Nat
  | .bit => 4529 | .order right i => 4530+2*i.val+(if right then 1 else 0)
  | .decompose => 4996 | .ascend => 4997 | .carry i => 5010+i.val | .top => 5229

private def m (o : Bool) (j : Nat) : Pattern := .op (.main o (compactBase+j))
private def pp (j : Nat) : Pattern := .op (.fixed false j)
private def pat : Rule → Pattern
  | .bit => ((pp 56).mul (m false 24)).mul ((m false 24).sub (.op (.lit 1)))
  | .order right i =>
    let node := m false i.val
    let sib := m false (12+i.val)
    let bit := m false 24
    let order := (bit.mul (if right then node else sib)).add
      (((Pattern.op (.lit 1)).sub bit).mul (if right then sib else node))
    (pp 56).mul ((m false ((if right then 43 else 31)+i.val)).sub order)
  | .decompose => (pp 56).mul ((m false 25).sub (((m false 26).mul (.op (.lit 2))).add (m false 24)))
  | .ascend => (pp 59).mul ((m true 25).sub (m false 26))
  | .carry i => (pp 59).mul ((m true (27+i.val)).sub (m false (27+i.val)))
  | .top => (pp 58).mul (m false 26)

set_option maxRecDepth 8192 in
private theorem positions (s : Rule) : (pat s).atRoot (slot s) = true := by
  cases s with
  | order b i => revert i; cases b <;> decide +kernel
  | carry i => revert i; decide +kernel
  | _ => decide +kernel

private theorem free_cells : ∀ i : Fin 55, slotFor (3759+(1803+i.val)) = none := by decide +kernel

private theorem reading (seed fixed : Matrix T) (groups : Nat) (address : Nat → Address) (active : Nat → Bool)
    (pi : Nat → K) (r : Fin T) (o : Bool) (j : Nat) (hj : j < 55) :
    let a := witness (pathSeed seed groups address) fixed active
    let n := if o then CompactWide.nextRow r else r
    (m o j).eval (rowInputs true a fixed pi r) = cell (seed n) groups address n.val j := by
  intro a n
  have keep : compactBase+j < 2548 ∨ 3759 ≤ compactBase+j := Or.inr (by dsimp [compactBase]; omega)
  change (if h : compactBase+j < 2548 ∨ 3759 ≤ compactBase+j then CompactWide.read (a n) (compactBase+j) else 0) = _
  rw [dite_eq_left keep]
  have wide : CompactWide.read (a n) (compactBase+j) = a n (6203+(1803+j)) := by
    unfold CompactWide.read compactBase
    simp [show ¬5562+j < 1903 by omega,show ¬5562+j < 2118 by omega,show ¬5562+j < 2333 by omega,
      show ¬5562+j < 2548 by omega,show 3759 ≤ 5562+j by omega,show 5562+j-3759 = 1803+j by omega]
  rw [wide]
  change fillWide _ fixed n _ = _
  rw [fillWide_other _ _ _ _ (free_cells ⟨j,hj⟩)]
  unfold source setup pathSeed setupPath
  simp (disch := omega) only [wideBase,ite_eq_right (by omega : ¬6203+(1803+j) = 6203+1802),
    dite_eq_right (by omega : ¬(6203+2288 ≤ 6203+(1803+j) ∧ 6203+(1803+j) < 6203+2288+12)),
    dite_eq_right (by omega : ¬(6203+1360 ≤ 6203+(1803+j) ∧ 6203+(1803+j) < 6203+1360+12)),
    ite_eq_left (by omega : 8006 ≤ 6203+(1803+j) ∧ 6203+(1803+j) < 8006+55),
    show 6203+(1803+j)-8006 = j by omega]

/-- Physical values of the address, siblings and ordered child limbs in the built witness. -/
theorem path_cell (seed fixed : Matrix T) (groups : Nat) (address : Nat → Address)
    (active : Nat → Bool) (r : Fin T) (j : Nat) (hj : j < 55) :
    let a := witness (pathSeed seed groups address) fixed active
    a r (6203+(1803+j)) = cell (seed r) groups address r.val j := by
  intro a
  have eq := reading seed fixed groups address active (fun _ => 0) r false j hj
  change (if _ then CompactWide.read (a r) (5562+j) else 0) = _ at eq
  simpa [CompactWide.read,show ¬5562+j < 1903 by omega,show ¬5562+j < 2118 by omega,
    show ¬5562+j < 2333 by omega,show ¬5562+j < 2548 by omega,show 3759 ≤ 5562+j by omega,
    show 5562+j-3759 = 1803+j by omega] using eq

theorem node_main (seed fixed : Matrix T) (groups : Nat) (address : Nat → Address) (active : Nat → Bool)
    (pi : Nat → K) (r : Fin T) (i : Fin 12) :
    let a := witness (pathSeed seed groups address) fixed active
    (Pattern.op (.main true (5562+i.val))).eval (rowInputs true a fixed pi r) =
      seed (CompactWide.nextRow r) (8006+i.val) := by
  simpa [m,cell,show i.val < 24 by omega] using
    reading seed fixed groups address active pi r true i.val (by omega)

private theorem split_index (ix : Nat) :
    (ix : K) = ((ix/2 : Nat) : K)*2 + ((ix%2 : Nat) : K) := by
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
    congrArg (fun n : Nat => (n : K)) (show ix = ix/2*2 + ix%2 by omega)

private theorem link_step (r : Fin T) (fits : groups*256 ≤ T)
    (link : r.val < groups*256 ∧ 133 ≤ r.val%256 ∧ r.val%256 < 148) (address : Nat → Address) :
    let n := CompactWide.nextRow r
    index groups address n.val = index groups address r.val / 2 ∧
    ∀ i, key groups address n.val i = key groups address r.val i := by
  have lt : r.val+1 < T := by omega
  have next : (CompactWide.nextRow r).val = r.val+1 := Nat.mod_eq_of_lt lt
  have group : (r.val+1)/256 = r.val/256 := by omega
  have localRow : (r.val+1)%256 = r.val%256+1 := by omega
  have level : (r.val+1)%256-133 = (r.val%256-133)+1 := by omega
  have on : onPath groups r.val := by unfold onPath; omega
  have later : onPath groups (r.val+1) := by unfold onPath; omega
  simp [index,key,next,on,later,group,level,Nat.div_div_eq_div_mul,pow_succ]

private theorem at_top (r : Fin T) (endRow : r.val < groups*256 ∧ r.val%256 = 148) (address : Nat → Address) :
    index groups address r.val / 2 = 0 := by
  have on : onPath groups r.val := by unfold onPath; omega
  simp only [index,ite_eq_left on,endRow.2,Nat.div_div_eq_div_mul]
  exact Nat.div_eq_of_lt (by exact (address (r.val/256)).leaf.isLt)

private theorem path_equation (seed : Matrix T) (active : Nat → Bool) (address : Nat → Address)
    (pi : Nat → K) (segs h groups : Nat) (fits : groups*256 ≤ T) (r : Fin T) (s : Rule) :
    let fixed := classFixed (T:=T) segs h groups
    let a := witness (pathSeed seed groups address) fixed active
    nodeValue (rowInputs true a fixed pi r) (root (slot s)) = 0 := by
  intro fixed a
  let e := rowInputs true a fixed pi r
  change nodeValue e _ = 0
  rw [Pattern.value (Bool.and_eq_true_iff.mp (positions s)).2 e]
  have read (o : Bool) (j : Nat) (bound : j < 55) :
      (m o j).eval e = cell (seed (if o then CompactWide.nextRow r else r)) groups address
        (if o then CompactWide.nextRow r else r).val j := reading seed fixed groups address active pi r o j bound
  have fx (j : Nat) : (pp j).eval e = fixed r j := rfl
  have link : fixed r 59 = if r.val < groups*256 ∧ 133 ≤ r.val%256 ∧ r.val%256 < 148 then 1 else 0 := by
    simp (config := {decide := true}) [fixed,classFixed,ppAll]
  have last : fixed r 58 = if r.val < groups*256 ∧ r.val%256 = 148 then 1 else 0 := by
    simp (config := {decide := true}) [fixed,classFixed,ppAll]
  cases s with
  | bit =>
    change (pp 56).eval e * (m false 24).eval e * ((m false 24).eval e - 1) = 0
    rw [read false 24 (by decide)]
    let ix := index groups address r.val
    change _ * ((ix%2 : Nat) : K) * (((ix%2 : Nat) : K)-1) = 0
    rcases (show ix%2 = 0 ∨ ix%2 = 1 by omega) with z|u <;> simp [*]
  | order right i =>
    have hi := i.isLt
    cases right with
    | false =>
      change _ * ((m false (31+i.val)).eval e - ((m false 24).eval e * (m false (12+i.val)).eval e +
        (1-(m false 24).eval e) * (m false i.val).eval e)) = 0
      rw [read false (31+i.val) (by omega),read false 24 (by decide),read false (12+i.val) (by omega),
        read false i.val (by omega)]
      simp [cell,show i.val < 24 by omega,show 12+i.val < 24 by omega,show ¬31+i.val < 24 by omega,
        show 31+i.val ≠ 24 by omega,show 31+i.val ≠ 25 by omega,show 31+i.val ≠ 26 by omega,
        show ¬31+i.val < 31 by omega,show 31+i.val < 43 by omega,Nat.add_assoc]
    | true =>
      change _ * ((m false (43+i.val)).eval e - ((m false 24).eval e * (m false i.val).eval e +
        (1-(m false 24).eval e) * (m false (12+i.val)).eval e)) = 0
      rw [read false (43+i.val) (by omega),read false 24 (by decide),read false i.val (by omega),
        read false (12+i.val) (by omega)]
      simp [cell,show i.val < 24 by omega,show 12+i.val < 24 by omega,show ¬43+i.val < 24 by omega,
        show 43+i.val ≠ 24 by omega,show 43+i.val ≠ 25 by omega,show 43+i.val ≠ 26 by omega,
        show ¬43+i.val < 31 by omega,show ¬43+i.val < 43 by omega,Nat.add_assoc]
  | decompose =>
    change _ * ((m false 25).eval e - ((m false 26).eval e * 2 + (m false 24).eval e)) = 0
    rw [read false 25 (by decide),read false 26 (by decide),read false 24 (by decide)]
    change _ * ((index groups address r.val : K) - _) = 0
    rw [split_index (index groups address r.val)]; simp [cell]
  | ascend =>
    change (pp 59).eval e * ((m true 25).eval e - (m false 26).eval e) = 0
    rw [fx,link,read true 25 (by decide),read false 26 (by decide)]
    split
    · rename_i on
      simp [cell,(link_step r fits on address).1]
    · simp
  | carry i =>
    change (pp 59).eval e * ((m true (27+i.val)).eval e - (m false (27+i.val)).eval e) = 0
    have hi := i.isLt
    rw [fx,link,read true _ (by omega),read false _ (by omega)]
    split
    · rename_i on
      simp [cell,(link_step r fits on address).2,show ¬27+i.val < 24 by omega,show 27+i.val ≠ 24 by omega,
        show 27+i.val ≠ 25 by omega,show 27+i.val ≠ 26 by omega,show 27+i.val < 31 by omega]
    · simp
  | top =>
    change (pp 58).eval e * (m false 26).eval e = 0
    rw [fx,last,read false 26 (by decide)]
    split
    · rename_i on
      simp [cell,at_top r on address]
    · simp

private def rules : List Rule :=
  [.bit,.decompose,.ascend,.top] ++ (List.finRange 4).map Rule.carry ++
  [false,true].flatMap fun right => (List.finRange 12).map (Rule.order right)

def isPathSlot (k : Nat) := (rules.map slot).contains k

def Remaining (e : Inputs) : Prop := ∀ j : Fin 2640,
  isPermutation (2638+j.val) = false → isDigestSlot (2638+j.val) = false →
  isPathSlot (2638+j.val) = false → nodeValue e (root (2638+j.val)) = 0

set_option maxRecDepth 8192 in
theorem remaining_count : ((List.range 2640).filter fun j =>
    !isPermutation (2638+j) && !isDigestSlot (2638+j) && !isPathSlot (2638+j)).length = 145 := by
  decide +kernel

theorem path_slots_zero (seed : Matrix T) (active : Nat → Bool) (address : Nat → Address)
    (pi : Nat → K) (segs h groups : Nat) (fits : groups*256 ≤ T) (r : Fin T) (k : Nat)
    (covered : isPathSlot k = true) :
    let fixed := classFixed (T:=T) segs h groups
    let a := witness (pathSeed seed groups address) fixed active
    nodeValue (rowInputs true a fixed pi r) (root k) = 0 := by
  obtain ⟨s,_,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp covered)
  subst k
  exact path_equation seed active address pi segs h groups fits r s

open Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Gen.WitnessBool
open CompactBlockWitness CompactSignaturePreservation

theorem pack_from_path_witness (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (segs groups : Nat) (seed : Matrix T) (active : Nat → Bool) (address : Nat → Address)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (room : segs*h ≤ T)
    (positive : 0 < groups) (groupRoom : groups*256 ≤ T) :
    let fixed := classFixed (T:=T) segs h groups
    let pi := fun j => (pub j : K)
    let extra := witness (pathSeed seed groups address) fixed active
    let w := wideWitness H b h pl ld sel rest wired pub gross segs groups extra
    (∀ n, BlockAssertions (rowInputs true w fixed pi n)) →
    (∀ s (i : Fin 12), updated extra (finalRow s groups positive groupRoom) s i = pi (digest s+i)) →
    (∀ n, Remaining (rowInputs true extra fixed pi n)) →
    ∃ compact : Matrix T,
      (∀ n, CompactSchedule.FullGates (compact n) (fixed n) (fixed (CompactWide.nextRow n)) pi) ∧
      CompactSat compact fixed pi ∧ CompactWide.matrix compact fixed pi = w := by
  intro fixed pi extra w block dig other
  apply pack_from_digest_witness H b h pl ld sel rest wired pub gross segs groups (pathSeed seed groups address)
    active hs hcb hh fits room positive groupRoom block dig
  intro r j nonperm nondigest
  cases flag : isPathSlot (2638+j.val) with
  | false => exact other r j nonperm nondigest flag
  | true => exact path_slots_zero seed active address pi segs h groups groupRoom r _ flag

end Specie.Block.CompactPathWitness
