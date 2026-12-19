import Specie.Block.CompactSignatureSupport

/-!
Compact block AIR: where the signature component's eleven permutation windows sit.
Lists each window's compact column base and the slot of its first defining equation, and
identifies the local DAG nodes (local signature cells, local fixed columns and constants).
Proves, by kernel check over the committed retained DAG, that those nodes are closed under
their operands, including the backward edge added when a physical cell is filled, and that
each permutation equation subtracts exactly the cell filled from its left operand.
-/

namespace Specie.Block.CompactSignatureWiring

open CompactRetainedProgram CompactSignatureSupport

/-- Pairs of compact column base and first defining slot, in emitted batch and XMSS order. -/
def sites : List (Nat × Nat) :=
  -- WOTS chain steps; then ends fold, public-key compression and ends set; then message sponge
  -- and message set; then XMSS inner, outer and root set.
  [(3771,2640), (3986,2855), (4201,3070),
   (4447,3299), (5346,3514), (4674,3729),
   (4904,4012), (5131,4227),
   (5617,4556), (5832,4771), (6059,5016)]

def slotFor (column : Nat) : Option Nat := sites.findSome? fun (base,slot) =>
  if base ≤ column ∧ column < base+215 then some (slot+(column-base)) else none

def isPermutation (slot : Nat) : Bool := sites.any fun (_,start) => start ≤ slot && slot < start+215

theorem permutation_count :
    ((List.range 2640).filter (fun k => isPermutation (2640+k))).length = 2365 := by decide +kernel

open Lean Elab Term in
elab "signature_local_nodes%" : term => do
  let mut keep := #[]
  let mut mask := 0
  for i in [:air.nodes.size] do
    let valid := match instruction i with
      | .main false j => 3759 ≤ j && j < 6274
      | .fixed false _ | .lit _ => true
      | .neg a => keep[a]!
      | .add a b | .sub a b | .mul a b => keep[a]! && keep[b]!
      | _ => false
    keep := keep.push valid
    if valid then mask := mask ||| (1 <<< i)
  return mkNatLit mask

private def localMask : Nat := signature_local_nodes%
def localNode (i : Nat) := localMask.testBit i
private def back (i j : Nat) := decide (j < i) && localNode j

def validAt (i : Nat) : Op → Bool
  | .main false j => (3759 ≤ j && j < 6274) && match slotFor j with
    | none => true
    | some k => back i (root k-2)
  | .fixed false _ | .lit _ => true
  | .neg a => back i a
  | .add a b | .sub a b | .mul a b => back i a && back i b
  | _ => false

private def nodeTest (i : Nat) : Bool :=
  if i < air.nodes.size ∧ localNode i = true then validAt i (instruction i) else true

-- On the pinned toolchain, elaboration uses about 248k heartbeats, above the 200k default; the
-- 2^16 position checks run in the kernel under `decide +kernel` and are not heartbeat-metered.
-- Plain `decide` exceeds the recursion depth before the heartbeat budget, so the kernel path is
-- the viable one. The ceiling is headroom over elaboration cost and AIR growth, not the observed
-- cost.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem nodesChecked : scan nodeTest 0 16 = true := by
  iterate 8 (all_goals apply scan_join)
  all_goals as_aux_lemma => decide +kernel

theorem valid_node {i : Nat} (hi : i < air.nodes.size) (localOk : localNode i = true) :
    validAt i (instruction i) = true := by
  have size : air.nodes.size = 54235 := rfl
  have ok := scan_at 16 0 i nodesChecked (Nat.zero_le _) (by rw [size] at hi; omega)
  simpa [nodeTest,hi,localOk] using ok

/-- Whether slot `k` subtracts exactly the cell filled from this equation's left operand. -/
def definesCell (k i : Nat) : Bool :=
  match instruction (i-1) with
  | .main false c => slotFor c == some k
  | _ => false

private def siteTest (k : Nat) : Bool :=
  if isPermutation k then
    let i := root k
    decide (2 ≤ i ∧ i < air.nodes.size) && localNode i &&
      decide (instruction i = .sub (i-2) (i-1)) && definesCell k i
  else true

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private theorem sitesChecked : scan siteTest 2640 12 = true := by
  iterate 5 (all_goals apply scan_join)
  all_goals as_aux_lemma => decide +kernel

theorem site_equation (j : Fin 2640) (target : isPermutation (2640+j.val) = true) :
    let k := 2640+j.val
    let i := root k
    2 ≤ i ∧ i < air.nodes.size ∧ localNode i = true ∧
      instruction i = .sub (i-2) (i-1) ∧ definesCell k i = true := by
  have ok := scan_at 12 2640 (2640+j.val) sitesChecked (by omega) (by omega)
  simpa [siteTest,target,and_assoc] using ok

theorem valid_back {i j : Nat} : back i j = true ↔ j < i ∧ localNode j = true := by simp [back]

end Specie.Block.CompactSignatureWiring
