import Specie.Block.CompactChainProjection
import Specie.Block.CompactTreeProjection
import Specie.Block.CompactSignature
import Specie.Machines.WotsPermLiftRaw
import Specie.Machines.SigPermLiftRaw

/-!
Derives the signature-side permutation blocks from the compact AIR. For any trace satisfying the
compact assertions, the six WOTS permutation windows, the two XMSS path hashes and both public
digest folds are constrained on every physical row of the signature trace.
-/

namespace Specie.Block.CompactSignatureBlocks

open Specie.Poseidon2 Specie.AirCol Specie.Machines.LockAuth Specie.Machines.PermFaithful
open Specie.Machines.PermComplete Specie.Machines.WotsPermLiftRaw Specie.Machines.SigState
open Specie.Gen.GenPermRaw CompactSoundness CompactRetainedProgram CompactPermProjection CompactSignature

private abbrev ledgerBase : Nat := c_MB_IS_REAL - 1802

variable {a fixed : Matrix T} {pi : Nat → K}
local notation "bt" => batchTrace a fixed pi
local notation "row" r => rowInputs false a fixed pi r

private theorem window (h : RetainedSat e) (slot : Nat) (bound : slot+215 ≤ air.roots.size) : Window e slot := by
  intro k hk
  have limits := of_decide_eq_true hk
  have small : k < air.roots.size := by omega
  exact asserted_eq_zero h small rfl (CompactSignatureSupport.root_bound k small)

private theorem projected (s : OwnerSite) (e : Inputs) (h : RetainedSat e) :
    RawPermBlock (cell e) s.base (s.state e) := by
  have w := window h s.slot (by cases s <;> decide)
  cases s <;> first | exact chain0Block _ w | exact chain1Block _ w | exact chain2Block _ w
                    | exact endsBlock _ w | exact pkBlock _ w | exact innerBlock _ w | exact outerBlock _ w

private theorem placed (r : Fin T) (off : Nat) {x y : St}
    (raw : RawPermBlock (cell (row r)) off x) (eq : EqOn24 x y) :
    RawPermBlock (cellK bt r.val) (ledgerBase+off) y := by
  have B := CompactChangeWord.withInput (Specie.Gen.GenPermConnect.raw_to_perm raw) eq
  apply PermRawComplete.perm_to_raw
  apply permBlock_congr _ (permBlock_cellsOf y (ledgerBase+off))
  intro j lo hi
  let k := j - ledgerBase
  have back : ledgerBase+k = j := by dsimp [k]; omega
  have cells : cellK bt r.val (ledgerBase+k) = a r (3759+k) := by
    change (((bt).main r.val (ledgerBase+k) : Int) : K) = _
    simp [batchTrace,CompactLedger.trace,CompactLedger.extend,r.isLt,ledgerBase]
  rw [← back,cells]
  have atCell := permBlock_eq_cellsOf B k (by dsimp [k]; omega) (by dsimp [k]; omega)
  change a r (3759+k) = cellAt y ((ledgerBase+k)-(ledgerBase+off))
  change a r (3759+k) = cellAt y (k-off) at atCell
  simpa only [Nat.add_sub_add_left] using atCell

local macro "identify_lanes" hr:ident n:ident : tactic => `(tactic|
  (intro j hj
   interval_cases j <;> simp (config := {decide := true}) [OwnerSite.state,OwnerSite.lane,
     OwnerSite.chainLane,OwnerSite.col,OwnerSite.pp,OwnerSite.lit,Pattern.eval,evalOp,rowInputs,
     scalarInput,input,cell,packW,ofWord,word,chainTweak,kpw,digit,pkTweak,wordW,tweakW,
     DOM_TREE,DOM_CHAIN,DOM_PK,batchTrace,CompactLedger.trace,CompactLedger.extend,
     Nat.add_assoc,($hr : _)] <;> first | rfl | (simp only [$n:ident, mul_comm] <;> rfl)))

/-- The six WOTS permutation windows follow from the compact assertions on every physical row. -/
theorem wots (h : CompactSat a fixed pi) : WotsPermBlocks bt where
  chain0 := by
    intro r hr
    change r < T at hr
    let n : Fin T := ⟨r, hr⟩
    apply placed n 12 (projected .chain0 _ (h.retained n))
    identify_lanes hr n
  chain1 := by
    intro r hr
    change r < T at hr
    let n : Fin T := ⟨r, hr⟩
    apply placed n 227 (projected .chain1 _ (h.retained n))
    identify_lanes hr n
  chain2 := by
    intro r hr
    change r < T at hr
    let n : Fin T := ⟨r, hr⟩
    apply placed n 442 (projected .chain2 _ (h.retained n))
    identify_lanes hr n
  ends := by
    intro r hr
    change r < T at hr
    let n : Fin T := ⟨r, hr⟩
    apply placed n 688 (projected .ends _ (h.retained n))
    identify_lanes hr n
  sponge := by
    intro r hr
    change r < T at hr
    let n : Fin T := ⟨r, hr⟩
    apply placed n 1145 (spongeBlock_of_window _ (window (h.retained n) _ (by decide)))
    identify_lanes hr n
  pk := by
    intro r hr
    change r < T at hr
    let n : Fin T := ⟨r, hr⟩
    apply placed n 1587 (projected .pk _ (h.retained n))
    identify_lanes hr n

/-- The two XMSS path hashes and both public digest folds are constrained on the same trace. -/
theorem sig (h : CompactSat a fixed pi) : Specie.Machines.SigPermLiftRaw.SigPermBlocks bt where
  apInner := by
    intro r hr
    change r < T at hr
    let n : Fin T := ⟨r, hr⟩
    apply placed n 1858 (projected .inner _ (h.retained n))
    identify_lanes hr n
  apOuter := by
    intro r hr
    change r < T at hr
    let n : Fin T := ⟨r, hr⟩
    apply placed n 2073 (projected .outer _ (h.retained n))
    identify_lanes hr n
  msd := by
    intro r hr
    change r < T at hr
    let n : Fin T := ⟨r, hr⟩
    apply placed n 1372 (messageBlock _ (h.retained n))
    identify_lanes hr n
  rsd := by
    intro r hr
    change r < T at hr
    let n : Fin T := ⟨r, hr⟩
    apply placed n 2300 (rootBlock _ (h.retained n))
    identify_lanes hr n

end Specie.Block.CompactSignatureBlocks
