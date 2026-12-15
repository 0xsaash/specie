import Specie.Block.CompactScheduleComplete

/-!
Packs a supplied wide witness for the modeled body into the compact representation and recovers
the same witness, signature columns included, on expansion. For a fixed body schedule, exactly
the satisfying wide witnesses admit a satisfying compact representation with the same expansion
and public inputs.
-/
namespace Specie.Block.CompactPacking

open Specie.Poseidon2 CompactConsumers CompactSchedule CompactSoundness
open Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Machines.LayoutJoint
open Specie.Gen.WitnessBool CompactLane3Witness

private theorem flag_lt (s : Producer) : flag s < 3759 := by
  cases s <;> first | decide | (rename_i i; cases i <;> decide)

/-- Scalars the modeled scheduler reads: the legacy scalars and the two gross limbs. -/
def ScheduleScalar (j : Nat) : Prop := j < 1753 ∨ j = 1756 ∨ j = 1757

private abbrev ScheduleCell (j : Nat) := (ScheduleScalar j ∨ 1903 ≤ j) ∧ j < 3759

private theorem full_of_agreement {r t pp pn pi : Nat → K}
    (g : FullGates r pp pn pi) (eq : ∀ j, ScheduleCell j → t j = r j) : FullGates t pp pn pi := by
  have inp (s : Producer) (j : Nat) (hj : j < 24) : ScheduleCell (inputBase s+j) := by
    cases s <;> simp only [ScheduleCell,inputBase] <;> omega
  have flagCell (s : Producer) : ScheduleCell (flag s) := by
    refine ⟨Or.inr ?_,flag_lt s⟩
    cases s <;> first | decide | (rename_i i; cases i <;> decide)
  have op (s : Producer) (j : Nat) (hj : j < 24) : operand t pp pi s j = operand r pp pi s j := by
    cases s with
    | lane3 i =>
      simp only [operand]
      unfold CompactLane3Operands.operand
      split <;> first | rfl | simp (disch := (unfold ScheduleCell ScheduleScalar; decide)) only [eq]
    | lane4 i =>
      simp only [operand]
      unfold CompactLane4.operand
      split <;> first | rfl | simp (disch := (unfold ScheduleCell ScheduleScalar; decide)) only [eq]
    | lane5 i =>
      simp only [operand]
      unfold CompactLane5.operand
      split <;> first | rfl | simp (disch := (unfold ScheduleCell ScheduleScalar; decide)) only [eq]
    | lane6 i =>
      simp only [operand]
      unfold CompactLane6.operand
      split <;> first | rfl | simp (disch := (unfold ScheduleCell ScheduleScalar; decide)) only [eq]
    | change =>
      simp (disch := (unfold ScheduleCell ScheduleScalar; omega)) only [operand,CompactLane7.operand,eq]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_⟩ := g.requests3
    constructor <;> simp (disch := (unfold ScheduleCell ScheduleScalar; decide)) only [eq] <;> assumption
  · obtain ⟨_,_,_⟩ := g.requests4
    constructor <;> simp (disch := (unfold ScheduleCell ScheduleScalar; decide)) only [eq] <;> assumption
  · obtain ⟨_,_⟩ := g.requests5
    constructor <;> simp (disch := (unfold ScheduleCell ScheduleScalar; decide)) only [eq] <;> assumption
  · obtain ⟨_,_,_⟩ := g.requests6
    constructor <;> simp (disch := (unfold ScheduleCell ScheduleScalar; decide)) only [eq] <;> assumption
  · simpa (disch := (unfold ScheduleCell ScheduleScalar; decide)) only [eq] using g.change
  · simpa (disch := (unfold ScheduleCell ScheduleScalar; decide)) only [eq] using g.digestBool
  · simpa (disch := (unfold ScheduleCell ScheduleScalar; decide)) only [eq] using g.bridgeBool
  · intro s
    apply CompactLane5.preserve_block (g.dedicated s)
    · intro j lo hi
      apply eq
      cases s <;> simp only [CompactDedicated.placement] at lo hi <;> unfold ScheduleCell <;> omega
    · intro j hj
      apply eq
      cases s <;> simp only [CompactDedicated.placement] <;> unfold ScheduleCell ScheduleScalar <;> omega
  · intro s
    apply CompactLane5.preserve_block (g.block s)
    · intro j lo hi
      apply eq
      cases s <;> simp only [base] at lo hi <;> unfold ScheduleCell <;> omega
    · exact fun j hj => eq _ (inp s j hj)
  · intro s j hj
    rw [eq _ (flagCell s),eq _ (inp s j hj),op s j hj]
    exact g.route s j hj
  · intro s
    rw [eq _ (flagCell s)]
    exact g.flagBool s
  · intro i
    have same : laneCount t i = laneCount r i := by
      fin_cases i <;> simp (disch := (unfold ScheduleCell ScheduleScalar; decide)) only [laneCount,laneFlags,List.foldl_cons,List.foldl_nil,eq]
    rw [same]
    exact g.countBool i

private def packRow (scheduled wide : Nat → K) (j : Nat) : K :=
  if j < 1903 then wide (wideColumn j) else
  if j < 3759 then scheduled j else wide (6203+(j-3759))

/-- Packs a wide witness; expansion recovers it at every row and column. -/
theorem pack_of_wide (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (groups T : Nat)
    (room : segs*h ≤ T) (wide : Matrix T) :
    let fixed := fun (n : Fin T) (j : Nat) => (ppAll segs h groups n.val j : K)
    let pi := fun j => (pub j : K)
    WideSat wide fixed pi →
    (∀ n j, ScheduleScalar j → wide n (wideColumn j) = CompactLane3Operands.laneScalars
      (scalarRow (wideTrace H b h pl ld sel rest wired (ppAll segs h groups) pub T) n.val)
      (CompactLane3Operands.grossAt (CompactLane3Operands.releaseStart H b) gross (n.val/h)) j) →
    ∃ compact : Matrix T,
      (∀ n, FullGates (compact n) (fixed n) (fixed (CompactWide.nextRow n)) pi) ∧
      CompactSat compact fixed pi ∧ CompactWide.matrix compact fixed pi = wide := by
  intro fixed pi hw scalar
  obtain ⟨a,rows,gates⟩ := scheduled_matrix_of_block H b h pl ld sel rest wired pub gross hs hcb hh fits groups T room
  let compact : Matrix T := fun n => packRow (a n) (wide n)
  have same (n : Fin T) (j : Nat) (hj : ScheduleCell j) : compact n j = a n j := by
    by_cases small : j < 1903
    · have read := hj.1.resolve_right (by omega)
      simpa [compact,packRow,small] using (scalar n j read).trans ((rows n).2.2 j small).symm
    · simp [compact,packRow,small,hj.2]
  have full n := full_of_agreement (gates n) (same n)
  have recover : CompactWide.matrix compact fixed pi = wide := by
    funext n
    apply CompactWide.row_eq_wide
    · intro j hj
      simp [compact,packRow,hj]
    · exact hw.permutations n
    · intro j
      simp [compact,packRow,show ¬3759+j < 1903 by omega]
  refine ⟨compact,full,compact_of_wide (fun n => (full n).toGates) ?_,recover⟩
  rw [recover]
  exact hw.retained

/-- Satisfying wide witnesses are exactly those with a satisfying compact representation. -/
theorem wide_iff_compact (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (groups T : Nat)
    (room : segs*h ≤ T) (wide : Matrix T)
    (scalar : ∀ n j, ScheduleScalar j → wide n (wideColumn j) = CompactLane3Operands.laneScalars
      (scalarRow (wideTrace H b h pl ld sel rest wired (ppAll segs h groups) pub T) n.val)
      (CompactLane3Operands.grossAt (CompactLane3Operands.releaseStart H b) gross (n.val/h)) j) :
    let fixed := fun (n : Fin T) (j : Nat) => (ppAll segs h groups n.val j : K)
    let pi := fun j => (pub j : K)
    WideSat wide fixed pi ↔ ∃ compact : Matrix T,
      (∀ n, FullGates (compact n) (fixed n) (fixed (CompactWide.nextRow n)) pi) ∧
      CompactSat compact fixed pi ∧ CompactWide.matrix compact fixed pi = wide := by
  intro fixed pi
  constructor
  · intro sat
    exact pack_of_wide H b h pl ld sel rest wired pub gross hs hcb hh fits groups T room wide sat scalar
  · rintro ⟨compact,_,sat,recovers⟩
    exact recovers ▸ wide_of_compact sat

end Specie.Block.CompactPacking
