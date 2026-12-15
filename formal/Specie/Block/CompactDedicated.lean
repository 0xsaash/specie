import Specie.Block.CompactLane5

/-!
The three dedicated permutation blocks of the compact block layout (old node, new node, previous
root) run on every row. Each relocated 215-cell window takes the same 24 scalar inputs as its
counterpart in the wide layout, so its cells agree with the wide block, including on padding rows,
and the wide equations can be recovered from a compact verifier's block. Also proves that on an
enabled release the 24 routed lane-6 inputs are PO's final word and the nullifier, and that
installing these blocks preserves the other lanes, giving all six lanes jointly on every row.
-/

namespace Specie.Block.CompactDedicated

open Specie.Poseidon2 Specie.Gen.GenPermRaw Specie.Machines.PermComplete
open CompactLane3 (Row)

inductive Site where
  | oldNode | newNode | previousRoot
  deriving DecidableEq

structure Placement where
  wideBase : Nat
  compactBase : Nat
  wideInput : Nat
  compactInput : Nat

def placement : Site → Placement
  | .oldNode => ⟨72, 1903, 0, 0⟩
  | .newNode => ⟨287, 2118, 24, 24⟩
  | .previousRoot => ⟨1078, 2333, 1054, 194⟩

private theorem input_scalar (s : Site) (j : Nat) (hj : j < 24) :
    (placement s).compactInput + j < 1903 := by
  cases s <;> simp [placement] <;> omega

/-- The input positions of each dedicated block under the scalar projection of the wide layout. -/
theorem input_column (s : Site) (j : Nat) (hj : j < 24) :
    CompactLane3Witness.wideColumn ((placement s).compactInput+j) = (placement s).wideInput+j := by
  suffices all : ∀ k : Fin 24,
      CompactLane3Witness.wideColumn ((placement s).compactInput+k.val) = (placement s).wideInput+k.val
    from all ⟨j,hj⟩
  cases s <;> decide

def Blocks (r : Nat → K) : Prop :=
  ∀ s, RawPermBlock r (placement s).compactBase (fun j => r ((placement s).compactInput+j))

private def build (src : Nat → K) (s : Site) : Nat → K :=
  cellsOf (fun j => src ((placement s).compactInput+j)) (placement s).compactBase

def install (src : Nat → K) (j : Nat) : K :=
  if j < 1903 then src j else if j < 2118 then build src .oldNode j else
  if j < 2333 then build src .newNode j else if j < 2548 then build src .previousRoot j else src j

theorem frame (src : Nat → K) (j : Nat) (hj : j < 1903 ∨ 2548 ≤ j) : install src j = src j := by
  rcases hj with h|h
  · simp [install,h]
  · simp [install,show ¬j < 1903 by omega,show ¬j < 2118 by omega,show ¬j < 2333 by omega,
      show ¬j < 2548 by omega]

private theorem on_window (src : Nat → K) (s : Site) (j : Nat)
    (lo : (placement s).compactBase ≤ j) (hi : j < (placement s).compactBase+215) :
    install src j = build src s j := by
  cases s <;> simp only [placement] at lo hi <;> simp (disch := omega) only [install,ite_eq_left,ite_eq_right]

theorem blocks_install (src : Nat → K) : Blocks (install src) := by
  intro s
  have built := permBlock_congr (on_window src s)
    (permBlock_cellsOf (fun j => src ((placement s).compactInput+j)) (placement s).compactBase)
  exact PermRawComplete.perm_to_raw (CompactChangeWord.withInput built
    (y := fun j => install src ((placement s).compactInput+j))
    (fun j hj => (frame src _ (Or.inl (input_scalar s j hj))).symm))

/-- A dedicated compact block agrees on all 215 cells with the wide block on the same 24 inputs. -/
theorem agrees_with_wide (g : Blocks r) (s : Site) (wide : Nat → K)
    (same : ∀ j, j < 24 → r ((placement s).compactInput+j) = wide ((placement s).wideInput+j))
    (wb : RawPermBlock wide (placement s).wideBase (fun j => wide ((placement s).wideInput+j)))
    (d : Nat) (hd : d < 215) : r ((placement s).compactBase+d) = wide ((placement s).wideBase+d) := by
  have b := CompactChangeWord.withInput (Specie.Gen.GenPermConnect.raw_to_perm (g s)) same
  rw [permBlock_eq_cellsOf b _ (by omega) (by omega),
    permBlock_eq_cellsOf (Specie.Gen.GenPermConnect.raw_to_perm wb) _ (by omega) (by omega)]
  simp [cellsOf]

/-- The wide block equations follow from a compact block once its window and inputs are copied. -/
theorem wide_of_compact (g : Blocks r) (s : Site) (wide : Nat → K)
    (inputs : ∀ j, j < 24 → r ((placement s).compactInput+j) = wide ((placement s).wideInput+j))
    (copied : ∀ d, d < 215 → wide ((placement s).wideBase+d) = r ((placement s).compactBase+d)) :
    RawPermBlock wide (placement s).wideBase (fun j => wide ((placement s).wideInput+j)) := by
  have b := CompactChangeWord.withInput (Specie.Gen.GenPermConnect.raw_to_perm (g s)) inputs
  apply PermRawComplete.perm_to_raw
  apply permBlock_congr _ (permBlock_cellsOf _ _)
  intro j lo hi
  let d := j - (placement s).wideBase
  have hd : d < 215 := by dsimp [d]; omega
  have hj : (placement s).wideBase+d = j := by dsimp [d]; omega
  have eq := (copied d hd).trans (permBlock_eq_cellsOf b _ (by omega) (by omega))
  simpa only [hj,cellsOf,Nat.add_sub_cancel_left] using eq

/-- The routed release pair: PO's final word in the low half, the nullifier in the high half. -/
def releaseInput (r : Nat → K) (j : Nat) : K :=
  if j < 12 then r (2094+j) else r (281+(j-12))

theorem release_input_agrees (g : Blocks r) (wide : Nat → K)
    (po : RawPermBlock wide 72 (fun j => wide (0+j)))
    (oldInput : ∀ k, k < 24 → r k = wide k)
    (nf : ∀ k, k < 12 → r (281+k) = wide (2216+k))
    (j : Nat) (hj : j < 24) :
    releaseInput r j = if j < 12 then wide (263+j) else wide (2216+(j-12)) := by
  by_cases lo : j < 12
  · have eq := agrees_with_wide g .oldNode wide (fun k hk => by simpa [placement] using oldInput k hk)
      po (191+j) (by omega)
    simpa [releaseInput,lo,placement,← Nat.add_assoc] using eq
  · simpa only [releaseInput,ite_eq_right lo] using nf (j-12) (by omega)

def ReleaseRoutes (r : Nat → K) : Prop :=
  ∀ j, j < 24 → r 3745 * (r (3695+j) - releaseInput r j) = 0

/-- On an enabled release all 24 physical lane-6 inputs equal the wide release pair. -/
theorem release_routes_agree (g : Blocks r) (wide : Nat → K) (routes : ReleaseRoutes r)
    (enabled : r 3745 = 1) (po : RawPermBlock wide 72 (fun j => wide (0+j)))
    (oldInput : ∀ k, k < 24 → r k = wide k) (nf : ∀ k, k < 12 → r (281+k) = wide (2216+k))
    (j : Nat) (hj : j < 24) : r (3695+j) = if j < 12 then wide (263+j) else wide (2216+(j-12)) := by
  have eq := routes j hj
  rw [enabled,one_mul,sub_eq_zero] at eq
  exact eq.trans (release_input_agrees g wide po oldInput nf j hj)

/-- Installing the dedicated blocks preserves every request, route and permutation of lanes 3 to 5. -/
theorem preserve_joint (g : CompactLane5.JointRow src pp pi x seen) :
    CompactLane5.JointRow (install src) pp pi x seen := by
  have eq := frame src
  have g34 := CompactLane5.preserve_joint34 g.toJointRow (fun j hj => eq j (by omega))
  refine ⟨g34,(eq 433 (by decide)).trans g.digest,?_,?_,?_⟩
  · obtain ⟨_,_⟩ := g.requests5
    constructor <;> simp (disch := decide) only [eq] <;> assumption
  · apply CompactLane5.preserve_block g.block5 <;> intros <;> apply eq <;> omega
  · intro i j hj
    have hf : install src (CompactLane5.flag i) = src (CompactLane5.flag i) := by
      cases i <;> apply eq <;> decide
    rw [hf,eq (3671+j) (by omega), CompactLane5.operand_congr i (fun k hk => eq k (Or.inl hk))
      (fun _ k _ _ => eq k (by omega))]
    exact g.routes5 i j hj

open Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Machines.LayoutJoint
open Specie.Gen.WitnessBool CompactLane3Witness

/-- Every block-witness row admits all six lanes at once, with idle inputs zero on unused lanes. -/
theorem jointRow_of_block (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (groups n T : Nat) :
    let fixed := ppAll segs h groups
    let x := bodyRow b (segSpecsOf H b) segs h n
    let seen := CompactLane5.earlierDelete (segSpecsOf H b) h fixed n
    let src := CompactLane3Operands.laneScalars
      (scalarRow (wideTrace H b h pl ld sel rest wired fixed pub T) n)
      (CompactLane3Operands.grossAt (CompactLane3Operands.releaseStart H b) gross (n / h))
    ∃ r : Nat → K, Blocks r ∧ CompactLane5.JointRow r (fun j => (fixed n j : K)) (fun j => (pub j : K)) x seen ∧
      ((∀ i, ¬CompactLane3.wanted x i) → ∀ j, j < 24 → r (3623+j) = 0) ∧
      ((∀ i, ¬CompactLane4.wanted x i) → ∀ j, j < 24 → r (3647+j) = 0) ∧
      ((∀ i, ¬CompactLane5.wanted x seen i) → ∀ j, j < 24 → r (3671+j) = 0) ∧
      (∀ j, (j < 1903 ∨ 2548 ≤ j) → ¬CompactLane5.written j → ¬CompactLane4.written j →
        ¬CompactLane3.writtenColumns j → r j = src j) := by
  obtain ⟨r,g,i3,i4,i5,unchanged⟩ := CompactLane5.jointRow_of_block H b h pl ld sel rest wired pub gross
    hs hcb hh fits groups n T
  exact ⟨install r,blocks_install r,preserve_joint g,
    fun off j hj => (frame r _ (by omega)).trans (i3 off j hj),
    fun off j hj => (frame r _ (by omega)).trans (i4 off j hj),
    fun off j hj => (frame r _ (by omega)).trans (i5 off j hj),
    fun j a b c d => (frame r j a).trans (unchanged j b c d)⟩

end Specie.Block.CompactDedicated
