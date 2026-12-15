import Specie.Block.CompactConsumers
import Specie.Block.CompactOmitted

/-!
Reconstructs the wide block AIR row from one compact row. The old-node hash, operation leaf and
change tag read only scalars, fixed columns and public inputs; a second pass feeds their outputs
to the dependent sites. Each logical site gets its own wide window, even on idle rows. Proves
that the block scalars and the twenty permutation windows determine every wide column, that the
consumer expressions take the same value on both layouts, and that one compact matrix and its
wide reconstruction serve every row, site and consumer of a block.
-/

namespace Specie.Block.CompactWide

set_option maxRecDepth 8192

open Specie.Poseidon2 Specie.Machines.PermComplete Specie.Gen.GenPermRaw
open CompactLane3Witness (wideColumn wideBases)
open CompactConsumers (Producer)

inductive Site where
  | dedicated (s : CompactDedicated.Site)
  | shared (s : Producer)
  | omitted

def position : Site → Nat
  | .dedicated s => (CompactDedicated.placement s).wideBase
  | .shared s => CompactConsumers.wideBase s
  | .omitted => 2228

private def atBase : Nat → Option Site
  | 72 => some (.dedicated .oldNode)
  | 287 => some (.dedicated .newNode)
  | 576 => some (.shared (.lane3 .leaf))
  | 791 => some (.shared (.lane4 .digest))
  | 1078 => some (.dedicated .previousRoot)
  | 1305 => some (.shared (.lane3 .owner))
  | 1544 => some (.shared (.lane4 .message))
  | 1774 => some (.shared (.lane3 .extra))
  | 2001 => some (.shared (.lane6 .key))
  | 2228 => some .omitted
  | 2443 => some (.shared (.lane6 .release))
  | 2672 => some (.shared (.lane3 .fee))
  | 3001 => some (.shared (.lane5 .digest))
  | 3216 => some (.shared .change)
  | 3459 => some (.shared (.lane3 .expand))
  | 3733 => some (.shared (.lane4 .wordFold))
  | 4158 => some (.shared (.lane3 .salt0))
  | 4393 => some (.shared (.lane5 .bridge))
  | 4609 => some (.shared (.lane3 .salt1))
  | 5551 => some (.shared (.lane6 .tag))
  | _ => none

private theorem layout (s : Site) : position s ∈ wideBases ∧ atBase (position s) = some s := by
  cases s with
  | dedicated s => cases s <;> exact ⟨by decide,rfl⟩
  | omitted => exact ⟨by decide,rfl⟩
  | shared s => cases s <;> first | exact ⟨by decide,rfl⟩ | (rename_i i; cases i <;> exact ⟨by decide,rfl⟩)

private theorem separated : ∀ a ∈ wideBases, ∀ b ∈ wideBases, a ≠ b → a+215 ≤ b ∨ b+215 ≤ a := by
  decide

def input (w pp pi : Nat → K) : Site → St
  | .dedicated s => fun j => w ((CompactDedicated.placement s).wideInput+j)
  | .shared s => CompactConsumers.wideOperand w pp pi s
  | .omitted => CompactOmitted.input w

private def scalarIndex (j : Nat) : Nat := j - 215 * (wideBases.filter (fun b => b+215 ≤ j)).length

set_option maxHeartbeats 4000000 in
private theorem scalar_layout : ∀ j : Fin 1903,
    baseOf wideBases (wideColumn j.val) = 0 ∧ scalarIndex (wideColumn j.val) = j.val ∧ wideColumn j.val < 6203 := by
  decide

private def seed (r : Nat → K) (j : Nat) : K :=
  if j < 6203 then r (scalarIndex j) else r (3759+(j-6203))

private def pass (r pp pi prev : Nat → K) (j : Nat) : K :=
  match atBase (baseOf wideBases j) with
  | none => seed r j
  | some s => cellsOf (input prev pp pi s) (position s) j

def row (r pp pi : Nat → K) : Nat → K :=
  pass r pp pi (pass r pp pi (seed r))

private theorem scalar_seed (r : Nat → K) (j : Nat) (hj : j < 1903) : seed r (wideColumn j) = r j := by
  have h := scalar_layout ⟨j,hj⟩
  simp [seed,h.2.1,h.2.2]

private theorem scalar_pass (r pp pi prev : Nat → K) (j : Nat) (hj : j < 1903) :
    pass r pp pi prev (wideColumn j) = r j := by
  simp [pass,(scalar_layout ⟨j,hj⟩).1,atBase,scalar_seed r j hj]

theorem scalar (r pp pi : Nat → K) (j : Nat) (hj : j < 1903) : row r pp pi (wideColumn j) = r j :=
  scalar_pass _ _ _ _ j hj

/-- The suffix after the block component is copied at its new offset. -/
theorem suffix (r pp pi : Nat → K) (j : Nat) : row r pp pi (6203+j) = r (3759+j) := by
  have bound : ∀ b ∈ wideBases, b+215 ≤ 6203 := by decide
  have none : wideBases.find? (fun b => decide (b ≤ 6203+j ∧ 6203+j < b+215)) = none := by
    apply List.find?_eq_none.mpr
    intro b hb
    have := bound b hb
    simp [show ¬(b ≤ 6203+j ∧ 6203+j < b+215) by omega]
  have absent : baseOf wideBases (6203+j) = 0 := by unfold baseOf; rw [none]; rfl
  simp [row,pass,absent,atBase,seed]

private theorem pass_block (r pp pi prev : Nat → K) (s : Site) :
    Specie.Machines.PermFaithful.PermBlock (pass r pp pi prev) (position s) (input prev pp pi s) := by
  apply permBlock_congr _ (permBlock_cellsOf _ _)
  intro j lo hi
  simp [pass,baseOf_eq (layout s).1 lo hi separated,(layout s).2]

private abbrev ScalarEq (a b : Nat → K) := ∀ j, j < 1903 → a (wideColumn j) = b (wideColumn j)

private theorem dedicated_inputs (h : ScalarEq a b) (s : CompactDedicated.Site) :
    Specie.Machines.PermFaithful.EqOn24 (input a pp pi (.dedicated s)) (input b pp pi (.dedicated s)) := by
  intro j hj
  change a ((CompactDedicated.placement s).wideInput+j) = b _
  rw [← CompactDedicated.input_column s j hj]
  apply h
  cases s <;> simp [CompactDedicated.placement] <;> omega

private theorem lane3_inputs (h : ScalarEq a b) (pp pi : Nat → K) (s : CompactLane3.Site) :
    input a pp pi (.shared (.lane3 s)) = input b pp pi (.shared (.lane3 s)) :=
  (CompactLane3Operands.operand_congr pp pi h s)

private theorem lane6_inputs (h : ScalarEq a b) (s : CompactLane6.Site)
    (po : s = .release → ∀ j, 2094 ≤ j → j < 2106 → a (72+(j-1903)) = b (72+(j-1903))) :
    input a pp pi (.shared (.lane6 s)) = input b pp pi (.shared (.lane6 s)) := by
  apply CompactLane6.operand_congr
  · intro j hj; simpa [CompactLane6.wideReads,hj] using h j hj
  · intro e j lo hi; simpa [CompactLane6.wideReads,show ¬j < 1903 by omega] using po e j lo hi

private theorem pass_agrees (s : Site) (r pp pi a b : Nat → K)
    (inputs : Specie.Machines.PermFaithful.EqOn24 (input a pp pi s) (input b pp pi s))
    (j : Nat) (lo : position s ≤ j) (hi : j < position s+215) :
    pass r pp pi a j = pass r pp pi b j := by
  have first := CompactChangeWord.withInput (pass_block r pp pi a s) inputs
  rw [permBlock_eq_cellsOf first j lo hi,permBlock_eq_cellsOf (pass_block r pp pi b s) j lo hi]

private theorem wired_inputs {first final pp pi : Nat → K} (h1 : ScalarEq first final)
    (po : ∀ j, 72 ≤ j → j < 287 → first j = final j)
    (leaf : ∀ j, 576 ≤ j → j < 791 → first j = final j)
    (tag : ∀ j, 5551 ≤ j → j < 5766 → first j = final j) (s : Site) :
    Specie.Machines.PermFaithful.EqOn24 (input first pp pi s) (input final pp pi s) := by
  cases s with
  | dedicated d => exact dedicated_inputs h1 d
  | omitted =>
    intro j hj
    change CompactOmitted.input first j = CompactOmitted.input final j
    unfold CompactOmitted.input
    split
    · apply po <;> omega
    · rfl
  | shared p =>
    cases p with
    | lane3 i => exact fun k _ => congrFun (lane3_inputs h1 pp pi i) k
    | lane4 i =>
      apply fun k _ => congrFun (CompactLane4.operand_congr (r := CompactLane4.wideReads first)
        (t := CompactLane4.wideReads final) i ?_ ?_) k
      · intro j hj; simpa [CompactLane4.wideReads,hj] using h1 j hj
      · intro _ j lo hi; simp only [CompactLane4.wideReads,ite_eq_right (show ¬j < 1903 by omega)]
        apply leaf <;> omega
    | lane5 i =>
      apply fun k _ => congrFun (CompactLane5.operand_congr (r := CompactLane4.wideReads first)
        (t := CompactLane4.wideReads final) i ?_ ?_) k
      · intro j hj; simpa [CompactLane4.wideReads,hj] using h1 j hj
      · intro _ j lo hi; simp only [CompactLane4.wideReads,ite_eq_right (show ¬j < 1903 by omega)]
        apply leaf <;> omega
    | lane6 i =>
      exact fun k _ => congrFun (lane6_inputs h1 i (fun _ j lo hi => po _ (by omega) (by omega))) k
    | change =>
      intro j hj
      change (if j < 12 then first (5742+j) else first j) = (if j < 12 then final (5742+j) else final j)
      split
      · apply tag <;> omega
      · simpa [input,CompactDedicated.placement] using dedicated_inputs (pp := pp) (pi := pi) h1 .oldNode j hj

/-- Every permutation in the reconstructed row takes its input from that same row. -/
theorem blocks (r pp pi : Nat → K) (s : Site) :
    RawPermBlock (row r pp pi) (position s) (input (row r pp pi) pp pi s) := by
  let first := pass r pp pi (seed r)
  let final := row r pp pi
  have h0 : ScalarEq (seed r) first := fun j hj => (scalar_seed r j hj).trans (scalar_pass _ _ _ _ j hj).symm
  have h1 : ScalarEq first final := fun j hj => (scalar_pass _ _ _ _ j hj).trans (scalar r pp pi j hj).symm
  have po (j : Nat) (lo : 72 ≤ j) (hi : j < 287) : first j = final j :=
    pass_agrees (.dedicated .oldNode) _ _ _ _ _ (dedicated_inputs h0 _) j lo hi
  have leaf (j : Nat) (lo : 576 ≤ j) (hi : j < 791) : first j = final j :=
    pass_agrees (.shared (.lane3 .leaf)) _ _ _ _ _ (fun k _ => congrFun (lane3_inputs h0 _ _ .leaf) k) j lo hi
  have tag (j : Nat) (lo : 5551 ≤ j) (hi : j < 5766) : first j = final j :=
    pass_agrees (.shared (.lane6 .tag)) _ _ _ _ _
      (fun k _ => congrFun (lane6_inputs h0 .tag (by intro h; cases h)) k) j lo hi
  apply PermRawComplete.perm_to_raw
  apply CompactChangeWord.withInput (pass_block r pp pi first s)
  exact wired_inputs h1 po leaf tag s

/-- Any wide solution with the same scalars has the constructed permutation cells, idle sites included. -/
theorem unique_windows (r w pp pi : Nat → K)
    (scalars : ∀ j, j < 1903 → w (wideColumn j) = r j)
    (valid : ∀ s, RawPermBlock w (position s) (input w pp pi s))
    (s : Site) (j : Nat) (lo : position s ≤ j) (hi : j < position s+215) :
    w j = row r pp pi j := by
  let final := row r pp pi
  have same : ScalarEq w final := fun i h => (scalars i h).trans (scalar r pp pi i h).symm
  have agree (t : Site)
      (ins : Specie.Machines.PermFaithful.EqOn24 (input w pp pi t) (input final pp pi t))
      (k : Nat) (lower : position t ≤ k) (upper : k < position t+215) : w k = final k := by
    have left := CompactChangeWord.withInput (Specie.Gen.GenPermConnect.raw_to_perm (valid t)) ins
    have right := Specie.Gen.GenPermConnect.raw_to_perm (blocks r pp pi t)
    exact (permBlock_eq_cellsOf left k lower upper).trans (permBlock_eq_cellsOf right k lower upper).symm
  apply agree s _ j lo hi
  apply wired_inputs same
  · exact agree (.dedicated .oldNode) (dedicated_inputs same _)
  · exact agree (.shared (.lane3 .leaf)) (fun k _ => congrFun (lane3_inputs same pp pi .leaf) k)
  · exact agree (.shared (.lane6 .tag))
      (fun k _ => congrFun (lane6_inputs same .tag (by intro h; cases h)) k)

private theorem siteAt : ∀ b ∈ wideBases, ((atBase b).map position) = some b := by decide

/-- Block scalars and permutation windows fix every wide block column, independent of the signature. -/
theorem block_prefix (r w pp pi : Nat → K)
    (scalars : ∀ j, j < 1903 → w (wideColumn j) = r j)
    (valid : ∀ s, RawPermBlock w (position s) (input w pp pi s))
    (j : Nat) (inside : j < 6203) : row r pp pi j = w j := by
  by_cases window : ∃ b ∈ wideBases, b ≤ j ∧ j < b+215
  · obtain ⟨b,hb,lo,hi⟩ := window
    have loc := siteAt b hb
    cases eq : atBase b with
    | none => simp [eq] at loc
    | some s =>
      have pos : position s = b := by simpa [eq] using loc
      exact (unique_windows r w pp pi scalars valid s j (pos ▸ lo) (pos ▸ hi)).symm
  · have outside : j ∈ (List.range 1903).map wideColumn := by
      rw [CompactLane3Witness.wideColumn_layout]
      simpa using And.intro inside window
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp outside
    exact (scalar r pp pi k (List.mem_range.mp hk)).trans (scalars k (List.mem_range.mp hk)).symm

/-- Equal scalars, a copied signature suffix and satisfied windows determine the whole wide row. -/
theorem row_eq_wide (r w pp pi : Nat → K)
    (scalars : ∀ j, j < 1903 → w (wideColumn j) = r j)
    (valid : ∀ s, RawPermBlock w (position s) (input w pp pi s))
    (sig : ∀ j, r (3759+j) = w (6203+j)) : row r pp pi = w := by
  funext j
  by_cases inside : j < 6203
  · exact block_prefix r w pp pi scalars valid j inside
  · have eq := (suffix r pp pi (j-6203)).trans (sig (j-6203))
    simpa [show 6203+(j-6203) = j by omega] using eq

/-- Compact indices with an unambiguous wide location. -/
def Retained (j : Nat) : Prop := j < 2548 ∨ 3759 ≤ j

/-- View a wide row's retained columns at their compact indices. -/
def read (w : Nat → K) (j : Nat) : K :=
  if j < 1903 then w (wideColumn j) else
  if j < 2118 then w (72+(j-1903)) else
  if j < 2333 then w (287+(j-2118)) else
  if j < 2548 then w (1078+(j-2333)) else
  if 3759 ≤ j then w (6203+(j-3759)) else 0

private theorem dedicated_cells (g : CompactDedicated.Blocks r) (pp pi : Nat → K)
    (s : CompactDedicated.Site) (d : Nat) (hd : d < 215) :
    r ((CompactDedicated.placement s).compactBase+d) =
      row r pp pi ((CompactDedicated.placement s).wideBase+d) := by
  apply CompactDedicated.agrees_with_wide g s _ _ (blocks r pp pi (.dedicated s)) d hd
  intro j hj
  rw [← CompactDedicated.input_column s j hj]
  exact (scalar r pp pi _ (by cases s <;> simp [CompactDedicated.placement] <;> omega)).symm

theorem retained (g : CompactDedicated.Blocks r) (pp pi : Nat → K) (j : Nat) (hj : Retained j) :
    read (row r pp pi) j = r j := by
  unfold read
  split
  · exact scalar _ _ _ _ (by assumption)
  split
  · have eq := dedicated_cells g pp pi .oldNode (j-1903) (by omega)
    simpa [CompactDedicated.placement,show 1903+(j-1903) = j by omega] using eq.symm
  split
  · have eq := dedicated_cells g pp pi .newNode (j-2118) (by omega)
    simpa [CompactDedicated.placement,show 2118+(j-2118) = j by omega] using eq.symm
  split
  · have eq := dedicated_cells g pp pi .previousRoot (j-2333) (by omega)
    simpa [CompactDedicated.placement,show 2333+(j-2333) = j by omega] using eq.symm
  have tail : 3759 ≤ j := hj.resolve_left (by assumption)
  simp [tail,suffix,Nat.add_sub_of_le tail]

/-- Reconstruct every physical row by the same function, using that row's fixed columns. -/
def matrix (compact fixed : Fin T → Nat → K) (pi : Nat → K) (n : Fin T) :=
  row (compact n) (fixed n) pi

theorem retained_matrix (compact fixed : Fin T → Nat → K) (pi : Nat → K)
    (g : ∀ n, CompactDedicated.Blocks (compact n)) :
    (fun (n : Fin T) (j : {j // Retained j}) => read (matrix compact fixed pi n) j.val) =
      (fun n j => compact n j.val) := by
  funext n j
  exact retained (g n) (fixed n) pi j.val j.property

/-- Each consumer expression has the same value on the compact row and its wide reconstruction. -/
theorem consumer (g : CompactLane7.JointRow r pp pn pi x live seen more) (hh : 6 ≤ x.height)
    (n : Nat → K) (f : CompactConsumers.Family) (transition last : K) (i : Nat) (hi : i < 24) :
    let s := CompactConsumers.producer f
    let w := row r pp pi
    CompactConsumers.eval r n pp pn pi transition last (r (CompactConsumers.base s + (191+i))) i f =
      CompactConsumers.eval (read w) (read (row n pn pi)) pp pn pi transition last
        (w (CompactConsumers.wideBase s + (191+i))) i f := by
  dsimp only
  rw [CompactConsumers.transport_wide g hh (row r pp pi)
    (fun j hj => (scalar _ _ _ j hj).symm) (blocks _ _ _ (.dedicated .oldNode))
    (fun s => blocks _ _ _ (.shared s)) f n transition last i hi]
  have cur (j : Nat) (hj : j < 2548) : read (row r pp pi) j = r j :=
    retained g.dedicated pp pi j (Or.inl hj)
  have succ (j : Nat) (hj : j < 1903) : read (row n pn pi) j = n j := by
    simp [read,hj,scalar _ _ _ j hj]
  cases f <;> simp (disch := omega) only [CompactConsumers.eval,cur,succ]

open Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Machines.LayoutJoint
open Specie.Gen.WitnessBool CompactLane3Witness

def nextRow (n : Fin T) : Fin T :=
  ⟨(n.val+1)%T, Nat.mod_lt _ (Nat.zero_lt_of_lt n.isLt)⟩

/-- One compact matrix and its wide reconstruction serve all rows; the last row's successor is row 0. -/
theorem matrices_of_block (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (groups T : Nat)
    (room : segs*h ≤ T) :
    let fixed := fun (n : Fin T) (j : Nat) => (ppAll segs h groups n.val j : K)
    let pi := fun j => (pub j : K)
    ∃ compact wide : Fin T → Nat → K,
      (∀ n, CompactLane7.PhysicalRow H b h pl ld sel rest wired pub gross segs groups T n (compact n)) ∧
      (∀ n s, RawPermBlock (wide n) (position s) (input (wide n) (fixed n) pi s)) ∧
      (∀ n j, Retained j → read (wide n) j = compact n j) ∧
      (∀ n f transition last i, i < 24 →
        let k := nextRow n
        let s := CompactConsumers.producer f
        CompactConsumers.eval (compact n) (compact k) (fixed n) (fixed k) pi transition last
          (compact n (CompactConsumers.base s + (191+i))) i f =
        CompactConsumers.eval (read (wide n)) (read (wide k)) (fixed n) (fixed k) pi transition last
          (wide n (CompactConsumers.wideBase s + (191+i))) i f) := by
  intro fixed pi
  obtain ⟨compact,physical⟩ := CompactLane7.rows_of_block H b h pl ld sel rest wired pub gross
    hs hcb hh fits groups T room
  refine ⟨compact,matrix compact fixed pi,physical,fun n s => blocks _ _ _ s,
    fun n j hj => retained (physical n).1.dedicated _ _ j hj,?_⟩
  intro n f transition last i hi
  exact consumer (physical n).1 hh (compact (nextRow n)) f transition last i hi

end Specie.Block.CompactWide
