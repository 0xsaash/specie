import Specie.Block.CompactLane6

/-!
The final shared lane of the compact layout: it hashes the tag from lane 6 with the salt, and its
request equals the tag request, so both permutations run on the same row. Proves that the compact
row recovers the wide change-word cells and digest ties, and chooses one compact matrix carrying
all eight permutation windows on every physical row with the scalar witness unchanged.
-/

namespace Specie.Block.CompactLane7

open Specie.Poseidon2 Specie.Gen.GenPermRaw Specie.Machines.PermComplete
open CompactLane3 (Row bit)

def operand (r : Nat → K) (j : Nat) : K := if j < 12 then r (3384+j) else r j

def Routes (r : Nat → K) : Prop :=
  ∀ j, j < 24 → r 3756 * (r (3719+j) - operand r j) = 0

def written (j : Nat) : Prop := (3408 ≤ j ∧ j < 3623) ∨ (3719 ≤ j ∧ j < 3743) ∨ j = 3756

private def install (src : Nat → K) (input : St) (j : Nat) : K :=
  if 3408 ≤ j ∧ j < 3623 then cellsOf input 3408 j else
  if 3719 ≤ j ∧ j < 3743 then input (j-3719) else
  if j = 3756 then src 3755 else src j

private theorem install_input (src : Nat → K) (input : St) (j : Nat) (hj : j < 24) :
    install src input (3719+j) = input j := by
  simp [install,show ¬(3408 ≤ 3719+j ∧ 3719+j < 3623) by omega,
    show 3719 ≤ 3719+j ∧ 3719+j < 3743 by omega]

private theorem install_frame (src : Nat → K) (input : St) (j : Nat) (hj : ¬written j) :
    install src input j = src j := by
  simp only [written,not_or] at hj
  simp [install,hj.1,hj.2.1,hj.2.2]

private theorem install_block (src : Nat → K) (input : St) :
    RawPermBlock (install src input) 3408 (fun j => install src input (3719+j)) := by
  have cells (j : Nat) (lo : 3408 ≤ j) (hi : j < 3408+215) :
      install src input j = cellsOf input 3408 j :=
    ite_eq_left (show 3408 ≤ j ∧ j < 3623 from ⟨lo,hi⟩)
  have built := permBlock_congr cells (permBlock_cellsOf input 3408)
  exact PermRawComplete.perm_to_raw (CompactChangeWord.withInput built
    (y := fun j => install src input (3719+j)) (fun j hj => (install_input src input j hj).symm))

/-- The eight physical windows and their routing equations on one row. -/
structure JointRow (r pp pn pi : Nat → K) (x : Row) (live : Prop) (seen more : Bool) : Prop where
  dedicated : CompactDedicated.Blocks r
  lanes345 : CompactLane5.JointRow r pp pi x seen
  schedule6 : CompactLane6.Schedule r pp pn x live seen more
  requests6 : CompactLane6.RequestGates r pp pn
  block6 : RawPermBlock r 3193 (fun j => r (3695+j))
  routes6 : CompactLane6.Routes r
  sharedRequest : r 3756 = r 3755
  block7 : RawPermBlock r 3408 (fun j => r (3719+j))
  routes7 : Routes r

theorem flag_eq (g : JointRow r pp pn pi x live seen more) :
    r 3756 = bit (CompactLane6.wanted x live seen more .tag) :=
  g.sharedRequest.trans ((sub_eq_zero.mp g.requests6.tag).trans g.schedule6.tag)

theorem count_boolean (g : JointRow r pp pn pi x live seen more) :
    r 3756 * (r 3756-1) = 0 := by
  rw [flag_eq g]
  by_cases on : CompactLane6.wanted x live seen more .tag <;> simp [bit,on]

theorem extendRow (g : CompactLane5.JointRow src pp pi x seen) (blocks : CompactDedicated.Blocks src)
    (s : CompactLane6.Schedule src pp pn x live seen more) (req : CompactLane6.RequestGates src pp pn)
    (b : RawPermBlock src 3193 (fun j => src (3695+j))) (route : CompactLane6.Routes src) :
    ∃ r : Nat → K, JointRow r pp pn pi x live seen more ∧
      (¬CompactLane6.wanted x live seen more .tag → ∀ j, j < 24 → r (3719+j) = 0) ∧
      (∀ j, ¬written j → r j = src j) := by
  classical
  let input : St := if CompactLane6.wanted x live seen more .tag then operand src else fun _ => 0
  let r := install src input
  have keep := install_frame src input
  have eq (j : Nat) (hj : j < 3408 ∨ (3623 ≤ j ∧ j < 3719) ∨ (3743 ≤ j ∧ j ≠ 3756)) :
      r j = src j := keep j (by unfold written; omega)
  obtain ⟨g5,rb⟩ := CompactLane6.preserve_prefix g blocks (fun j hj => eq j (by omega))
  have sr : CompactLane6.Schedule r pp pn x live seen more :=
    ⟨s.first,s.penultimate,by simp (disch := decide) only [eq]; exact s.tag⟩
  have gr : CompactLane6.RequestGates r pp pn := by
    obtain ⟨_,_,_⟩ := req
    constructor <;> simp (disch := decide) only [eq] <;> assumption
  have b6 := CompactLane5.preserve_block (r := r) b (fun j lo hi => eq j (by omega))
    (fun j hj => eq _ (by omega))
  have r6 : CompactLane6.Routes r := by
    intro i j hj
    have hf : r (CompactLane6.flag i) = src (CompactLane6.flag i) := by cases i <;> apply eq <;> decide
    rw [hf,eq (3695+j) (by omega),CompactLane6.operand_congr i (fun k hk => eq k (by omega))
      (fun _ k _ _ => eq k (by omega))]
    exact route i j hj
  have shared : r 3756 = r 3755 := (show r 3756 = src 3755 from rfl).trans (eq _ (by decide)).symm
  have e := shared.trans ((sub_eq_zero.mp gr.tag).trans sr.tag)
  have ir (j : Nat) (hj : j < 24) : r (3719+j) = input j := install_input src input j hj
  refine ⟨r,⟨rb,g5,sr,gr,b6,r6,shared,install_block _ _,?_⟩,?_,keep⟩
  · intro j hj
    have same : operand r j = operand src j := by
      unfold operand; split <;> apply eq <;> omega
    rw [e,ir j hj,same]
    by_cases h : CompactLane6.wanted x live seen more .tag <;> simp [input,bit,h]
  · intro off j hj
    rw [ir j hj]; simp [input,off]

/-- On an active row the compact cells recover all 215 wide change-word cells. -/
theorem active_agrees_with_wide (g : JointRow r pp pn pi x live seen more)
    (on : CompactLane6.wanted x live seen more .tag) (wide : Nat → K)
    (scalar : ∀ j, j < 448 → r j = wide (CompactLane3Witness.wideColumn j))
    (tag : RawPermBlock wide 5551 (CompactLane6.operand (CompactLane6.wideReads wide) .tag))
    (change : RawPermBlock wide 3216 (fun j => if j < 12 then wide (5742+j) else wide j))
    (d : Nat) (hd : d < 215) : r (3408+d) = wide (3216+d) := by
  have tagInputs : Specie.Machines.PermFaithful.EqOn24 (fun j => r (3695+j)) (CompactLane6.operand (CompactLane6.wideReads wide) .tag) := by
    intro j hj
    have e := g.routes6 .tag j hj
    have en : r 3755 = 1 := (sub_eq_zero.mp g.requests6.tag).trans (by simpa [bit,on] using g.schedule6.tag)
    rw [show CompactLane6.flag .tag = 3755 from rfl,en,one_mul,sub_eq_zero] at e
    refine e.trans ?_
    interval_cases j <;> first | rfl | exact scalar _ (by decide)
  have bt := CompactChangeWord.withInput (Specie.Gen.GenPermConnect.raw_to_perm g.block6) tagInputs
  have bp := CompactChangeWord.withInput (Specie.Gen.GenPermConnect.raw_to_perm g.block7)
    (y := fun j => if j < 12 then wide (5742+j) else wide j) (by
      intro j hj
      have e := g.routes7 j hj
      rw [flag_eq g,show bit (CompactLane6.wanted x live seen more .tag) = 1 by simp [bit,on],
        one_mul,sub_eq_zero] at e
      change r (3719+j) = if j < 12 then wide (5742+j) else wide j
      rw [e,operand]
      split
      · rw [permBlock_eq_cellsOf bt _ (by omega) (by omega),
          permBlock_eq_cellsOf (Specie.Gen.GenPermConnect.raw_to_perm tag) _ (by omega) (by omega)]
        simp only [cellsOf]
        exact congrArg _ (show 3384+j-3193 = 5742+j-5551 by omega)
      · have id : CompactLane3Witness.wideColumn j = j := by
          have check : ∀ k : Fin 24, CompactLane3Witness.wideColumn k.val = k.val := by decide
          exact check ⟨j,hj⟩
        simp [scalar j (by omega),id])
  rw [permBlock_eq_cellsOf bp _ (by omega) (by omega),
    permBlock_eq_cellsOf (Specie.Gen.GenPermConnect.raw_to_perm change) _ (by omega) (by omega)]
  simp [cellsOf]

/-- Transfers the wide change-word digest tie to the compact row. -/
theorem rowGates_of_wide (g : JointRow r pp pn pi x live seen more) (wide : Nat → K)
    (scalar : ∀ j, j < 448 → r j = wide (CompactLane3Witness.wideColumn j))
    (tag : RawPermBlock wide 5551 (CompactLane6.operand (CompactLane6.wideReads wide) .tag))
    (change : RawPermBlock wide 3216 (fun j => if j < 12 then wide (5742+j) else wide j))
    (wideDigest : CompactLane6.wanted x live seen more .tag → ∀ i, i < 12 → wide (3431+i) = wide (3407+i)) :
    CompactChangeWord.RowGates r := by
  have digest (i : Nat) (hi : i < 12) :
      ((r 433-r 724)*r 435)*(r (421+i)-r (3599+i)) = 0 := by
    rw [g.schedule6.tag]
    by_cases on : CompactLane6.wanted x live seen more .tag
    · have e := active_agrees_with_wide g on wide scalar tag change (191+i) (by omega)
      have map : ∀ k : Fin 12, CompactLane3Witness.wideColumn (421+k.val) = 3431+k.val := by decide
      simp only [← Nat.add_assoc] at e
      rw [scalar _ (by omega), map ⟨i,hi⟩,wideDigest on i hi,e,sub_self,mul_zero]
    · simp [bit,on]
  have tagRoute := g.routes6 .tag
  have changeRoute := g.routes7
  exact ⟨g.block6,g.block7,g.requests6.tag,by rw [g.sharedRequest]; exact g.requests6.tag,
    tagRoute 0 (by decide), tagRoute 1 (by decide), tagRoute 2 (by decide), tagRoute 3 (by decide),
    tagRoute 4 (by decide), tagRoute 5 (by decide), tagRoute 6 (by decide), tagRoute 7 (by decide),
    tagRoute 8 (by decide), tagRoute 9 (by decide), tagRoute 10 (by decide), tagRoute 11 (by decide),
    tagRoute 12 (by decide), tagRoute 13 (by decide), tagRoute 14 (by decide), tagRoute 15 (by decide),
    tagRoute 16 (by decide), tagRoute 17 (by decide), tagRoute 18 (by decide), tagRoute 19 (by decide),
    tagRoute 20 (by decide), tagRoute 21 (by decide), tagRoute 22 (by decide), tagRoute 23 (by decide),
    changeRoute 0 (by decide), changeRoute 1 (by decide), changeRoute 2 (by decide), changeRoute 3 (by decide),
    changeRoute 4 (by decide), changeRoute 5 (by decide), changeRoute 6 (by decide), changeRoute 7 (by decide),
    changeRoute 8 (by decide), changeRoute 9 (by decide), changeRoute 10 (by decide), changeRoute 11 (by decide),
    changeRoute 12 (by decide), changeRoute 13 (by decide), changeRoute 14 (by decide), changeRoute 15 (by decide),
    changeRoute 16 (by decide), changeRoute 17 (by decide), changeRoute 18 (by decide), changeRoute 19 (by decide),
    changeRoute 20 (by decide), changeRoute 21 (by decide), changeRoute 22 (by decide), changeRoute 23 (by decide),
    digest 0 (by decide), digest 1 (by decide), digest 2 (by decide), digest 3 (by decide),
    digest 4 (by decide), digest 5 (by decide), digest 6 (by decide), digest 7 (by decide),
    digest 8 (by decide), digest 9 (by decide), digest 10 (by decide), digest 11 (by decide)⟩

open Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Machines.LayoutJoint
open Specie.Gen.WitnessBool CompactLane3Witness

/-- Idle inputs for every time-shared lane. -/
structure Idle (r : Nat → K) (x : Row) (live : Prop) (seen more : Bool) : Prop where
  lane3 : (∀ i, ¬CompactLane3.wanted x i) → ∀ j, j < 24 → r (3623+j) = 0
  lane4 : (∀ i, ¬CompactLane4.wanted x i) → ∀ j, j < 24 → r (3647+j) = 0
  lane5 : (∀ i, ¬CompactLane5.wanted x seen i) → ∀ j, j < 24 → r (3671+j) = 0
  lane6 : (∀ i, ¬CompactLane6.wanted x live seen more i) → ∀ j, j < 24 → r (3695+j) = 0
  lane7 : ¬CompactLane6.wanted x live seen more .tag → ∀ j, j < 24 → r (3719+j) = 0

/-- Permutation and scalar obligations of one physical row. -/
def PhysicalRow (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64) (segs groups T : Nat)
    (n : Fin T) (r : Nat → K) : Prop :=
  let fixed := ppAll segs h groups
  let ops := segSpecsOf H b
  let x := bodyRow b ops segs h n.val
  let seen := CompactLane5.earlierDelete ops h fixed n.val
  let more := hasNextAt ops h n.val
  JointRow r (fun j => (fixed n.val j : K)) (fun j => (fixed ((n.val+1)%T) j : K))
    (fun j => (pub j : K)) x (n.val < segs*h) seen more ∧
  Idle r x (n.val < segs*h) seen more ∧
  ∀ j, j < 1903 → r j = CompactLane3Operands.laneScalars
    (scalarRow (wideTrace H b h pl ld sel rest wired fixed pub T) n.val)
    (CompactLane3Operands.grossAt (CompactLane3Operands.releaseStart H b) gross (n.val / h)) j

open Specie.Machines.ColBuilder (col)

private theorem digest_formula (free pp : Nat → Nat → Int) (pub : Nat → Int) (n i : Nat) (hi : i < 12) :
    let w := fun j => col j free pp pub n
    w (3431+i) = (w 3443-w 4379)*((1-w 3445)*free n (263+i)+w 3445*w (3407+i)) + w 4379*free n (3431+i) := by
  interval_cases i <;> rfl

/-- On the builder trace the active digest tie follows from selectors and column definitions. -/
theorem rowGates_of_builder (g : JointRow r pp pn pi x live seen more)
    (free fixed : Nat → Nat → Int) (pub : Nat → Int) (n : Nat)
    (wide : Nat → K) (hw : wide = fun j => (col j free fixed pub n : K))
    (scalar : ∀ j, j < 725 → r j = wide (wideColumn j))
    (tag : RawPermBlock wide 5551 (CompactLane6.operand (CompactLane6.wideReads wide) .tag))
    (change : RawPermBlock wide 3216 (fun j => if j < 12 then wide (5742+j) else wide j)) :
    CompactChangeWord.RowGates r := by
  apply rowGates_of_wide g wide (fun j hj => scalar j (by omega)) tag change
  intro on i hi
  have ⟨hp,ho,hs,_⟩ := on
  have dig : r 433 = 1 := by simp [g.lanes345.digest,CompactLane5.wanted,bit,hp,ho,hs]
  have extra : r 724 = 0 := by simp [g.lanes345.selectors.extra,CompactLane3.wanted,bit,hp]
  have last : r 435 = 1 := by
    have e := g.schedule6.tag
    simpa [dig,extra,bit,show CompactLane6.wanted x live seen more .tag from on] using e
  have wd : wide 3443 = 1 := (scalar 433 (by decide)).symm.trans dig
  have we : wide 4379 = 0 := (scalar 724 (by decide)).symm.trans extra
  have wl : wide 3445 = 1 := (scalar 435 (by decide)).symm.trans last
  have e := congrArg (fun z : Int => (z : K)) (digest_formula free fixed pub n i hi)
  push_cast at e
  calc
    wide (3431+i) = (wide 3443-wide 4379)*((1-wide 3445)*(free n (263+i) : K)+wide 3445*wide (3407+i)) +
        wide 4379*(free n (3431+i) : K) := by simpa only [hw] using e
    _ = wide (3407+i) := by rw [wd,we,wl]; ring

section
variable {H : Prim} {b : Body Sig} {h pl ld sel segs groups T : Nat} {rest : SelData}
variable {wired : Nat → Nat → St} {pub : Nat → Int} {gross : Fin b.releases.length → UInt64}
private theorem readScalar {n : Fin T} (hr : PhysicalRow H b h pl ld sel rest wired pub gross segs groups T n r)
    (j : Nat) (hj : j < 1753) : r j = ((wideTrace H b h pl ld sel rest wired (ppAll segs h groups) pub T).main n.val (wideColumn j) : K) := by
  simpa [CompactLane3Operands.laneScalars,scalarRow,hj,show j < 1903 by omega] using hr.2.2 j (by omega)

/-- The legacy scalar columns agree with the wide builder values as a matrix. -/
theorem legacy_scalar_matrix {rows : Fin T → Nat → K}
    (built : ∀ n, PhysicalRow H b h pl ld sel rest wired pub gross segs groups T n (rows n)) :
    (fun (n : Fin T) (j : Fin 1753) => rows n j.val) =
    (fun n j => ((wideTrace H b h pl ld sel rest wired (ppAll segs h groups) pub T).main
      n.val (wideColumn j.val) : K)) := by
  funext n j
  exact readScalar (built n) j.val j.isLt

/-- On a constructed row, two wide permutation blocks give every change-word gate. -/
theorem physical_changeWord {n : Fin T} (hr : PhysicalRow H b h pl ld sel rest wired pub gross segs groups T n r) :
    let wide := fun j => ((wideTrace H b h pl ld sel rest wired (ppAll segs h groups) pub T).main n.val j : K)
    RawPermBlock wide 5551 (CompactLane6.operand (CompactLane6.wideReads wide) .tag) →
    RawPermBlock wide 3216 (fun j => if j < 12 then wide (5742+j) else wide j) →
    CompactChangeWord.RowGates r := by
  intro wide tag change
  exact rowGates_of_builder hr.1 _ _ pub n.val wide rfl (fun j hj => readScalar hr j (by omega)) tag change

private theorem owner_step (free fixed : Nat → Nat → Int) (pub : Nat → Int) (n i : Nat) (hi : i < 12) :
    col (3446+i) free fixed pub (n+1) = (1*fixed n 0)*col (12+i) free fixed pub n +
      (1-1*fixed n 0)*col (3446+i) free fixed pub n := by interval_cases i <;> rfl

/-- On consecutive physical rows the output owner is latched at segment start. -/
theorem physical_ownerTransition {n k : Fin T}
    (prev : PhysicalRow H b h pl ld sel rest wired pub gross segs groups T n r)
    (next : PhysicalRow H b h pl ld sel rest wired pub gross segs groups T k s)
    (succ : k.val = n.val+1) :
    CompactChangeWord.OwnerTransition r s (fun j => (ppAll segs h groups n.val j : K)) 1 := by
  have lane (i : Nat) (hi : i < 12) :
      1*((1*(ppAll segs h groups n.val 0 : K))*(s (436+i)-r (12+i))) = 0 := by
    have oldMap : ∀ a : Fin 12, wideColumn (12+a.val) = 12+a.val := by decide
    have newMap : ∀ a : Fin 12, wideColumn (436+a.val) = 3446+a.val := by decide
    by_cases start : n.val < segs*h ∧ n.val%h = 0
    · have enabled : ppAll segs h groups n.val 0 = 1 := by simp [ppAll,Specie.Layout.ppOf,start]
      rw [readScalar next _ (by omega),readScalar prev _ (by omega),newMap ⟨i,hi⟩,oldMap ⟨i,hi⟩,succ]
      change 1*((1*(ppAll segs h groups n.val 0 : K))*((col (3446+i) _ _ _ (n.val+1) : K) -
        (col (12+i) _ _ _ n.val : K))) = 0
      rw [owner_step _ _ _ n.val i hi,enabled]; simp
    · simp [ppAll,Specie.Layout.ppOf,start]
  exact ⟨lane 0 (by decide), lane 1 (by decide), lane 2 (by decide), lane 3 (by decide),
    lane 4 (by decide), lane 5 (by decide), lane 6 (by decide), lane 7 (by decide),
    lane 8 (by decide), lane 9 (by decide), lane 10 (by decide), lane 11 (by decide)⟩

end

/-- One compact matrix with all eight windows on every physical row, scalars unchanged. -/
theorem rows_of_block (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (groups T : Nat)
    (room : segs*h ≤ T) :
    ∃ rows : Fin T → Nat → K, ∀ n, PhysicalRow H b h pl ld sel rest wired pub gross segs groups T n (rows n) := by
  apply Classical.axiomOfChoice (r := PhysicalRow H b h pl ld sel rest wired pub gross segs groups T)
  intro n
  obtain ⟨mid,db,g,s,q,b6,r6,i6,i3,i4,i5,unchanged⟩ := CompactLane6.jointRow_of_block H b h pl ld sel rest
    wired pub gross hs hcb hh fits groups n.val T room n.isLt
  obtain ⟨r,joint,i7,keep⟩ := extendRow g db s q b6 r6
  refine ⟨r,joint,⟨?_,?_,?_,?_,i7⟩,?_⟩
  · exact fun off j hj => (keep _ (by unfold written; omega)).trans (i3 off j hj)
  · exact fun off j hj => (keep _ (by unfold written; omega)).trans (i4 off j hj)
  · exact fun off j hj => (keep _ (by unfold written; omega)).trans (i5 off j hj)
  · exact fun off j hj => (keep _ (by unfold written; omega)).trans (i6 off j hj)
  · intro j hj
    exact (keep j (by unfold written; omega)).trans (unchanged j (by unfold CompactLane6.written; omega)
      (Or.inl hj) (by unfold CompactLane5.written; omega) (by unfold CompactLane4.written; omega)
      (by simp only [CompactLane3.writtenColumns,List.mem_cons,List.not_mem_nil,or_false]; omega))

end Specie.Block.CompactLane7
