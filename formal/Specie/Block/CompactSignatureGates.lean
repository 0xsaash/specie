import Specie.Block.CompactSignatureBlocks

/-! Transport of the extracted signature gates to the signature view of a compact
trace. The elaborator reads an expression from the retained DAG. Both its slot
and its interpretation as an existing integer gate are checked by the kernel. -/
namespace Specie.Block.CompactSignatureGates

open Specie.Poseidon2 Specie.Trace Specie.AirCol CompactSoundness CompactRetainedProgram CompactSignature
open Specie.Machines.MsgLane
private abbrev ledgerBase : Nat := c_MB_IS_REAL - 1802

inductive Formula where
  | main (next : Bool) (offset : Nat)
  | fixed (next : Bool) (col : Nat)
  | lit (v : Nat) | first | last | transition
  | add (x y : Formula) | sub (x y : Formula) | mul (x y : Formula)
  deriving Inhabited

def Formula.pattern : Formula → Pattern
  | .main o j => .op (.main o (3759+j))
  | .fixed o j => .op (.fixed o j)
  | .lit v => .op (.lit v)
  | .first => .op .first | .last => .op .last | .transition => .op .transition
  | .add x y => x.pattern.add y.pattern | .sub x y => x.pattern.sub y.pattern | .mul x y => x.pattern.mul y.pattern

def Formula.gate (p : Formula) : Gate := fun l n pp pn _ f z t =>
  let rec val : Formula → Int
    | .main o j => (if o then n else l) (ledgerBase+j)
    | .fixed o j => (if o then pn else pp) j
    | .lit v => v
    | .first => f | .last => z | .transition => t
    | .add x y => val x + val y | .sub x y => val x - val y | .mul x y => val x * val y
  val p

variable {a fixed : Matrix T} {pi : Nat → K}
local notation "bt" => batchTrace a fixed pi

private theorem current (r : Fin T) (j : Nat) : (((bt).main r.val (ledgerBase+j) : Int) : K) = a r (3759+j) := by
  unfold batchTrace
  rw [CompactLedger.main_cast]
  simp [ledgerBase]
private theorem fixedCast (r : Fin T) (j : Nat) : (((bt).pp r.val j : Int) : K) = fixed r j := by
  simp [batchTrace,CompactLedger.trace,CompactLedger.extend,r.isLt]

private theorem cast_gate (p : Formula) (r : Fin T) :
    ((p.gate ((bt).main r.val) ((bt).main (CompactWide.nextRow r).val) ((bt).pp r.val)
      ((bt).pp (CompactWide.nextRow r).val) (bt).pub_ (first r.val) (last T r.val) (trans T r.val) : Int) : K)
       = p.pattern.eval (rowInputs false a fixed pi r) := by
  induction p with
  | main o j =>
    have keep : 3759+j < 2548 ∨ 3759 ≤ 3759+j := Or.inr (Nat.le_add_right _ _)
    cases o <;> simp only [Formula.gate,Formula.gate.val,Formula.pattern,Pattern.eval,evalOp,
      dite_eq_left keep,rowInputs,Bool.false_eq_true,ite_true,ite_false] <;> apply current
  | fixed o j => cases o <;> apply fixedCast
  | lit => rfl
  | first => simp [Formula.gate,Formula.gate.val,Formula.pattern,Pattern.eval,evalOp,rowInputs,first]
  | last => simp [Formula.gate,Formula.gate.val,Formula.pattern,Pattern.eval,evalOp,rowInputs,last]
  | transition => simp [Formula.gate,Formula.gate.val,Formula.pattern,Pattern.eval,evalOp,rowInputs,Specie.Trace.trans]
  | add x y ix iy => exact (Int.cast_add ..).trans (congrArg₂ (·+·) ix iy)
  | sub x y ix iy => exact (Int.cast_sub ..).trans (congrArg₂ (·-·) ix iy)
  | mul x y ix iy => exact (Int.cast_mul ..).trans (congrArg₂ (·*·) ix iy)

theorem mod_of_pattern (h : CompactSat a fixed pi) (f : Formula) (k : Nat) (ok : f.pattern.atRoot k = true) :
    SatMod bt f.gate := by
  intro r hr
  apply Int.emod_eq_zero_of_dvd
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ Specie.Poseidon2.p).mp
  exact (cast_gate f (⟨r,hr⟩ : Fin T)).trans (Pattern.zero ok (h.retained ⟨r,hr⟩))

open Lean Elab Term
private partial def readFormula (i : Nat) : TermElabM Expr := do
  let pair (name : Name) (x y : Nat) := do
    unless x < i && y < i do throwError "invalid signature gate operand"
    return mkApp2 (mkConst name) (← readFormula x) (← readFormula y)
  match instruction i with
  | .main o j =>
    unless 3759 ≤ j && j < 6274 do throwError "unexpected signature column {j}"
    return mkApp2 (mkConst ``Formula.main) (toExpr o) (mkNatLit (j-3759))
  | .fixed o j => return mkApp2 (mkConst ``Formula.fixed) (toExpr o) (mkNatLit j)
  | .lit v => return mkApp (mkConst ``Formula.lit) (mkNatLit v)
  | .first => return mkConst ``Formula.first
  | .last => return mkConst ``Formula.last
  | .transition => return mkConst ``Formula.transition
  | .add x y => pair ``Formula.add x y | .sub x y => pair ``Formula.sub x y | .mul x y => pair ``Formula.mul x y
  | op => throwError "unexpected signature scalar instruction {repr op}"

elab "signature_formulas% " start:num stride:num count:num : term => do
  let mut formulas := #[]
  for i in [:count.getNat] do
    let k := start.getNat + stride.getNat*i
    unless 2638 ≤ k && k < air.roots.size do throwError "invalid signature assertion {k}"
    formulas := formulas.push (← readFormula (root k))
  return ← Meta.mkArrayLit (mkConst ``Formula) formulas.toList

theorem family {count : Nat} (h : CompactSat a fixed pi) (fs : Array Formula)
    (start stride : Nat) (g : Nat → Gate)
    (ok : ∀ i : Fin count, (fs[i.val]!).pattern.atRoot (start+stride*i.val) = true)
    (same : ∀ i : Fin count, (fs[i.val]!).gate = g i.val) :
    ∀ i, i < count → SatMod bt (g i) := by
  intro i hi
  rw [←same ⟨i,hi⟩]
  exact mod_of_pattern h _ _ (ok ⟨i,hi⟩)

end Specie.Block.CompactSignatureGates
