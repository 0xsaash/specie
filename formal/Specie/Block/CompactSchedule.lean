import Specie.Block.CompactWide

/-!
Compact block AIR: compact-to-wide permutation transport from the equations on an arbitrary row.
Proves that for any compact cells satisfying a small subset of the compact AIR, every requested
permutation site agrees with the wide permutation on its own wired input, with no supplied
block, selector interpretation, segment height or schedule. The two cross-lane dependencies
follow from request equations: either fold enables the operation leaf, and the change hash
enables its tag.
-/

namespace Specie.Block.CompactSchedule

open Specie.Poseidon2 Specie.Machines.PermComplete Specie.Gen.GenPermRaw
open CompactConsumers (Producer Family flag producer base operand wideBase wideOperand)
open CompactWide (row read)
open Specie.Machines.PermFaithful (EqOn24)

def inputBase : Producer → Nat
  | .lane3 _ => 3623
  | .lane4 _ => 3647
  | .lane5 _ => 3671
  | .lane6 _ => 3695
  | .change => 3719

/-- Compact AIR subset used in the reverse direction; each premise is a field equation on cells. -/
structure Gates (r pp pn pi : Nat → K) : Prop where
  requests3 : CompactLane3.RequestGates r pp
  requests4 : CompactLane4.RequestGates r pp
  requests5 : CompactLane5.RequestGates r pp
  requests6 : CompactLane6.RequestGates r pp pn
  change : (r 3756 - ((r 433 - r 724) * r 435)) = 0
  digestBool : (r 3747 * (r 3747 - 1)) = 0
  bridgeBool : (r 3748 * (r 3748 - 1)) = 0
  dedicated : CompactDedicated.Blocks r
  block : ∀ s, RawPermBlock r (base s) (fun j => r (inputBase s+j))
  route : ∀ s j, j < 24 → r (flag s) * (r (inputBase s+j) - operand r pp pi s j) = 0

/-- The modeled witness supplies the same equations the reverse direction takes from any row. -/
theorem of_joint (g : CompactLane7.JointRow r pp pn pi x live seen more) : Gates r pp pn pi := by
  have lane := g.lanes345
  refine ⟨lane.requests3,lane.requests4,lane.requests5,g.requests6,?_,?_,?_,g.dedicated,?_,?_⟩
  · rw [g.sharedRequest]; exact g.requests6.tag
  · have eq := CompactLane4.flag_eq lane.requests4 lane.selectors lane.window .digest
    change r 3747 = _ at eq
    rw [eq]; unfold CompactLane3.bit; split <;> simp
  · have eq := CompactLane5.flag_eq lane.requests5 lane.selectors lane.digest .bridge
    change r 3748 = _ at eq
    rw [eq]; unfold CompactLane3.bit; split <;> simp
  · intro s
    cases s with
    | lane3 _ => exact lane.block3
    | lane4 _ => exact lane.block4
    | lane5 _ => exact lane.block5
    | lane6 _ => exact g.block6
    | change => exact g.block7
  · intro s
    cases s with
    | lane3 i => exact lane.routes3 i
    | lane4 i => exact lane.routes4 i
    | lane5 i => exact lane.routes5 i
    | lane6 i => exact g.routes6 i
    | change => exact g.routes7

private theorem bit_one {q : K} (h : q*(q-1) = 0) (on : q ≠ 0) : q = 1 := by
  let _ : Fact (Nat.Prime Specie.Poseidon2.p) := ⟨Specie.Machines.MsgLane.koala_prime⟩
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left on)

theorem leaf_enabled (g : Gates r pp pn pi) (on : r 3747 ≠ 0 ∨ r 3748 ≠ 0) : r 3746 = 1 := by
  rw [sub_eq_zero.mp g.requests3.leaf]
  rcases on with h|h
  · rw [bit_one g.digestBool h]; ring
  · rw [bit_one g.bridgeBool h]; ring

theorem tag_request (g : Gates r pp pn pi) : r 3756 = r 3755 :=
  (sub_eq_zero.mp g.change).trans (sub_eq_zero.mp g.requests6.tag).symm

private theorem match_site (g : Gates r pp pn pi) (s : Producer) (on : r (flag s) ≠ 0)
    (inputs : EqOn24 (operand r pp pi s) (wideOperand (row r pp pi) pp pi s))
    (d : Nat) (hd : d < 215) : r (base s+d) = row r pp pi (wideBase s+d) := by
  have wide := Specie.Gen.GenPermConnect.raw_to_perm (CompactWide.blocks r pp pi (.shared s))
  have b := CompactChangeWord.withInput wide (fun j hj => (inputs j hj).symm)
  have w := permBlock_eq_cellsOf b (wideBase s+d) (by change wideBase s ≤ _; omega)
    (by change _ < wideBase s+215; omega)
  exact (CompactConsumers.selected_cell (g.block s) (g.route s) on d hd).trans
    (by simpa only [CompactWide.position,cellsOf,Nat.add_sub_cancel_left] using w.symm)

private theorem lane3_inputs (r pp pi : Nat → K) (s : CompactLane3.Site) :
    operand r pp pi (.lane3 s) = wideOperand (row r pp pi) pp pi (.lane3 s) :=
  CompactLane3Operands.operand_congr pp pi (fun j hj => (CompactWide.scalar r pp pi j hj).symm) s

private theorem leaf_cells (g : Gates r pp pn pi) (on : r 3747 ≠ 0 ∨ r 3748 ≠ 0)
    (j : Nat) (lo : 2739 ≤ j) (hi : j < 2751) :
    r j = CompactLane4.wideReads (row r pp pi) j := by
  have enabled : r 3746 ≠ 0 := by rw [leaf_enabled g on]; decide
  have eq := match_site g (.lane3 .leaf) enabled (fun k _ => congrFun (lane3_inputs _ _ _ .leaf) k)
    (j-2548) (by omega)
  simpa [CompactLane4.wideReads,show ¬j < 1903 by omega,base,wideBase,CompactLane3Operands.wideBase,
    show 2548+(j-2548) = j by omega] using eq

private theorem lane6_inputs (g : Gates r pp pn pi) (s : CompactLane6.Site) :
    operand r pp pi (.lane6 s) = wideOperand (row r pp pi) pp pi (.lane6 s) := by
  apply CompactLane6.operand_congr
  · intro j hj; simpa [CompactLane6.wideReads,hj] using (CompactWide.scalar r pp pi j hj).symm
  · intro _ j lo hi
    have eq := CompactWide.retained g.dedicated pp pi j (Or.inl (by omega))
    simpa [CompactWide.read,CompactLane6.wideReads,show ¬j < 1903 by omega,show j < 2118 by omega] using eq.symm

/-- All 215 cells at a requested site agree with the wide permutation on its wired input. -/
theorem active_cells (g : Gates r pp pn pi) (s : Producer) (on : r (flag s) ≠ 0)
    (d : Nat) (hd : d < 215) : r (base s+d) = row r pp pi (wideBase s+d) := by
  apply match_site g s on _ d hd
  have sc (j : Nat) (hj : j < 1903) : r j = CompactLane4.wideReads (row r pp pi) j := by
    simpa [CompactLane4.wideReads,hj] using (CompactWide.scalar r pp pi j hj).symm
  cases s with
  | lane3 i => exact fun k _ => congrFun (lane3_inputs r pp pi i) k
  | lane4 i =>
    apply fun k _ => congrFun (CompactLane4.operand_congr i sc ?_) k
    rintro rfl
    exact leaf_cells g (Or.inl on)
  | lane5 i =>
    apply fun k _ => congrFun (CompactLane5.operand_congr i sc ?_) k
    rintro rfl
    exact leaf_cells g (Or.inr on)
  | lane6 i => exact fun k _ => congrFun (lane6_inputs g i) k
  | change =>
    intro j hj
    change (if j < 12 then r (3384+j) else r j) =
      (if j < 12 then row r pp pi (5742+j) else row r pp pi j)
    split
    · have tag : r 3755 ≠ 0 := by rw [← tag_request g]; exact on
      have eq := match_site g (.lane6 .tag) tag (fun k _ => congrFun (lane6_inputs g .tag) k)
        (191+j) (by omega)
      simpa [base,wideBase,CompactLane6.wideBase,← Nat.add_assoc] using eq
    · have id : ∀ i : Fin 24, CompactLane3Witness.wideColumn i.val = i.val := by decide
      simpa [id ⟨j,hj⟩] using (CompactWide.scalar r pp pi j (by omega)).symm

/-- The reverse direction for arbitrary compact cells, with no block or schedule supplied. -/
theorem consumer (g : Gates r pp pn pi) (n : Nat → K) (f : Family)
    (transition last : K) (i : Nat) (hi : i < 24) :
    let s := producer f
    let w := row r pp pi
    CompactConsumers.eval r n pp pn pi transition last (r (base s+(191+i))) i f =
      CompactConsumers.eval (read w) (read (row n pn pi)) pp pn pi transition last
        (w (wideBase s+(191+i))) i f := by
  dsimp only
  rw [CompactConsumers.eval_congr_of_request f n transition last _ (row r pp pi (wideBase (producer f)+(191+i)))
    i (CompactConsumers.request_of_gates g.requests3 g.requests4 g.requests5 g.requests6 (sub_eq_zero.mp g.change) f)
    (fun on => active_cells g _ on _ (by omega))]
  have cur (j : Nat) (hj : j < 2548) := CompactWide.retained g.dedicated pp pi j (Or.inl hj)
  have succ (j : Nat) (hj : j < 1903) : read (row n pn pi) j = n j := by
    simp [CompactWide.read,hj,CompactWide.scalar _ _ _ j hj]
  cases f <;> simp (disch := omega) only [CompactConsumers.eval,cur,succ]

/-- One wide reconstruction works for any compact matrix, using the same successor on both sides. -/
theorem matrix_agreement (compact fixed : Fin T → Nat → K) (pi : Nat → K)
    (g : ∀ n, Gates (compact n) (fixed n) (fixed (CompactWide.nextRow n)) pi) :
    let wide := CompactWide.matrix compact fixed pi
    (∀ n s, RawPermBlock (wide n) (CompactWide.position s) (CompactWide.input (wide n) (fixed n) pi s)) ∧
    (∀ n j, CompactWide.Retained j → read (wide n) j = compact n j) ∧
    (∀ n f transition last i, i < 24 →
      let k := CompactWide.nextRow n
      let s := producer f
      CompactConsumers.eval (compact n) (compact k) (fixed n) (fixed k) pi transition last
        (compact n (base s+(191+i))) i f =
      CompactConsumers.eval (read (wide n)) (read (wide k)) (fixed n) (fixed k) pi transition last
        (wide n (wideBase s+(191+i))) i f) :=
  ⟨fun n s => CompactWide.blocks (compact n) (fixed n) pi s,
   fun n j hj => CompactWide.retained (g n).dedicated _ _ j hj,
   fun n f transition last i hi => consumer (g n) _ f transition last i hi⟩

end Specie.Block.CompactSchedule
