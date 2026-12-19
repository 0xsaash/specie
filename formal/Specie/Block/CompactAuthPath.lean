import Specie.Block.CompactSignatureLayout

namespace Specie.Block.CompactAuthPath
open Specie.Poseidon2 Specie.Trace Specie.AirCol Specie.Machines.LiftCore Specie.Machines.SigLiftCore
open Specie.Machines.SigState Specie.Machines.MsgLane CompactSignatureGates CompactSoundness CompactSignature
set_option maxRecDepth 8192

private inductive Rule where
  | bit | index | top | ascent
  | order (right : Bool) (i : Fin 12)
  | link (leaf : Bool) (i : Fin 12)
  | key (i : Fin 4)

private def slot : Rule → Nat
  | .bit => 4531 | .index => 4998 | .top => 5231 | .ascent => 4999
  | .order b i => (if b then 4533 else 4532)+2*i.val
  | .link b i => (if b then 4986 else 5000)+i.val
  | .key i => 5012+i.val

private def form : Rule → Formula
  | .bit => (signature_formulas% 4531 0 1)[0]!
  | .index => (signature_formulas% 4998 0 1)[0]!
  | .top => (signature_formulas% 5231 0 1)[0]!
  | .ascent => (signature_formulas% 4999 0 1)[0]!
  | .order false i => (signature_formulas% 4532 2 12)[i.val]!
  | .order true i => (signature_formulas% 4533 2 12)[i.val]!
  | .link true i => (signature_formulas% 4986 1 12)[i.val]!
  | .link false i => (signature_formulas% 5000 1 12)[i.val]!
  | .key i => (signature_formulas% 5012 1 4)[i.val]!

private def gate (s : Rule) : Gate := fun l n pp _ _ _ _ _ =>
  let start := c_MB_IS_REAL - 1802 + 1803
  match s with
  | .bit => pp 56 * l c_XM_BIT * (l c_XM_BIT-1)
  | .index => pp 56 * (l c_XM_GIDX - (l c_XM_PIDX*2 + l c_XM_BIT))
  | .top => pp 58 * l c_XM_PIDX
  | .ascent => pp 59 * (n c_XM_GIDX - l c_XM_PIDX)
  | .order b i =>
    let node := l (start+i.val)
    let sib := l (start+12+i.val)
    pp 56 * (l (start+(if b then 43 else 31)+i.val) -
      (l c_XM_BIT*(if b then node else sib) + (1-l c_XM_BIT)*(if b then sib else node)))
  | .link b i => pp (if b then 61 else 59) * (n (start+i.val) - l (c_MB_IS_REAL-1802+(if b then 1778 else 2264)+i.val))
  | .key i => pp 59 * (n (start+27+i.val) - l (start+27+i.val))

private theorem checked (s : Rule) : (form s).pattern.atRoot (slot s) = true ∧ (form s).gate = gate s := by
  cases s with
  | bit | index | top | ascent => exact ⟨by decide +kernel,rfl⟩
  | order b i | link b i => cases b <;> fin_cases i <;> exact ⟨by decide +kernel,rfl⟩
  | key i => fin_cases i <;> exact ⟨by decide +kernel,rfl⟩

variable {a fixed : Matrix T} {pi : Nat → K}
local notation "bt" => batchTrace a fixed pi

private theorem modular (h : CompactSat a fixed pi) (s : Rule) : SatMod bt (gate s) :=
  (checked s).2 ▸ mod_of_pattern h (form s) (slot s) (checked s).1

private theorem gatedDifference (sel x y : Int) (s : sel = 0 ∨ sel = 1)
    (hx : 0 ≤ x ∧ x < 2130706433) (hy : 0 ≤ y ∧ y < 2130706433)
    (hm : (sel*(x-y)) % 2130706433 = 0) : sel*(x-y) = 0 := by
  rcases s with rfl | rfl
  · simp
  · simp only [one_mul] at hm ⊢
    exact bounded_liftable _ (by omega) hm

private theorem exactRule (h : CompactSat a fixed pi) (facts : SigFacts bt) (s : Rule) : Sat bt (gate s) := by
  intro r hr
  have K : CanonCells bt := CompactLedger.canonical _ _ _
  have M := modular h s r hr
  cases s with
  | bit =>
    rcases facts.pp01 r 56 (by decide) with off|on
    · simp [gate,off]
    · rcases facts.gb8030 r hr on with z|z <;> simp [gate,z]
  | index =>
    rcases facts.pp01 r 56 (by decide) with off|on
    · simp [gate,off]
    · obtain ⟨xs,ys⟩ := facts.apidx r hr on
      have bit := facts.gb8030 r hr on
      simp only [gate,on,one_mul] at M ⊢
      exact bounded_liftable _ (by omega) M
  | top =>
    rcases facts.pp01 r 58 (by decide) with off|on
    · simp [gate,off]
    · simp only [gate,on,one_mul] at M ⊢
      exact bounded_liftable _ (by have := K.main r c_XM_PIDX; omega) M
  | ascent => exact gatedDifference _ _ _ (facts.pp01 _ _ (by decide)) (K.main _ _) (K.main _ _) M
  | key i => exact gatedDifference _ _ _ (facts.pp01 _ _ (by decide)) (K.main _ _) (K.main _ _) M
  | link b i => cases b <;> exact gatedDifference _ _ _ (facts.pp01 _ _ (by decide)) (K.main _ _) (K.main _ _) M
  | order b i =>
    rcases facts.pp01 r 56 (by decide) with off|on
    · simp [gate,off]
    · rcases facts.gb8030 r hr on with z|z <;> cases b <;>
        simp only [gate,on,z,one_mul,zero_mul,sub_zero,sub_self,zero_add,add_zero,ite_true,ite_false,Bool.false_eq_true] at M ⊢ <;>
        exact bounded_liftable _ (by have := K.main r (c_MB_IS_REAL-1802+1803+i.val)
                                     have := K.main r (c_MB_IS_REAL-1802+1803+12+i.val)
                                     have := K.main r (c_MB_IS_REAL-1802+1803+31+i.val)
                                     have := K.main r (c_MB_IS_REAL-1802+1803+43+i.val)
                                     omega) M

private theorem sheet {l : List Gate} (f : Fin n → Rule) (same : l = (List.finRange n).map (fun i => gate (f i)))
    (exactAll : ∀ s, Sat t (gate s)) : SatAll t l := by
  intro g hg
  rw [same] at hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  exact exactAll _

theorem sound (h : CompactSat a fixed pi) (layout : BatchLayout bt groups) (auth : AuthLayout bt groups) : ApSat bt := by
  have real : SatMod bt Specie.Extracted.BatchMsg.ogc61 :=
    mod_of_pattern h (signature_formulas% 3944 0 1)[0]! 3944 (by decide +kernel)
  have f := Specie.Machines.SigLift.sigfacts_of (CompactLedger.canonical _ _ _) layout auth real
    (modular h .bit) (modular h .index) (modular h .top) (modular h .ascent)
  have exactAll := exactRule h f
  exact ⟨exactAll .bit,exactAll .index,sheet (.order false) rfl exactAll,sheet (.order true) rfl exactAll,
    exactAll .top,sheet (.link false) rfl exactAll,exactAll .ascent,sheet .key rfl exactAll,sheet (.link true) rfl exactAll⟩

end Specie.Block.CompactAuthPath
