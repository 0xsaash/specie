import Specie.Machines.WitnessSel
import Specie.Protocol.ValidBlock
import Mathlib.Tactic

/-!
The capacity class a block is proven at, and the trace shape that class fixes.

A block's capacity load places it in a signature class (128, 256 or 512), and the class fixes the
trace shape: 8 C - 1 segments of height 32 and trace height 256 C, with a 32-row padding tail.
This module ties a block to its class so the completeness statement can be class-indexed.

  * `segSpecsOf_length`  one segment per coinbase output, input, output, v2/v3 bridge op, matured
                         insert and release, matching the node's capacity segment count.
  * `CapacityFormula`    load = max(total_inputs, floor(S_real / 8) + 1), as a premise class.
  * `place`              a block within the top class has a class C with S_real + 1 <= 8 C and
                         total_inputs <= C.
  * `shape_of_class`     the arithmetic facts of the class shape.
-/

set_option linter.unusedVariables false

namespace Specie.Block.ClassShape

open Specie.Protocol Specie.Machines.LockAuth Specie.Protocol.ExecLink Specie.Machines.WitnessSel

/-- Segment count of one transaction: inputs plus outputs, plus one for a non-spend. -/
theorem txSpecs_length {Sig : Type} (H : Prim) (k : Nat) (tx : Tx Sig) :
    (txSpecs H k tx).length = tx.inputs.length + tx.outputs.length + (if tx.kind.version = 1 then 0 else 1) := by
  obtain ⟨kind, ins, outs, fm, ex⟩ := tx
  cases kind <;> simp [txSpecs, Kind.version] <;> omega

theorem flat_len {Sig : Type} (H : Prim) :
    ∀ (l : List (Tx Sig)) (off : Nat),
      ((List.range l.length).flatMap (fun k => match l[k]? with | some tx => txSpecs H (k + off) tx | none => [])).length
        = (l.map (fun tx => tx.inputs.length + tx.outputs.length + (if tx.kind.version = 1 then 0 else 1))).sum := by
  intro l
  induction l with
  | nil => intro off; simp
  | cons x xs ih =>
    intro off
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.length_append, List.getElem?_cons_zero, List.getElem?_cons_succ, List.map_cons,
      List.sum_cons, txSpecs_length]
    have := ih (off + 1)
    try simp only [Function.comp_def] at this ⊢
    simp only [show ∀ k, k + 1 + off = k + (off + 1) from fun k => by omega]
    omega

theorem ver_cases {Sig : Type} (tx : Tx Sig) : tx.kind.version = 1 ∨ tx.kind.version = 2 ∨ tx.kind.version = 3 := by
  cases tx.kind <;> simp [Kind.version]

theorem ext_sum {Sig : Type} (l : List (Tx Sig)) :
    (l.map (fun tx => if tx.kind.version = 1 then 0 else 1)).sum
      = (l.filter (fun tx => tx.kind.version = 2)).length + (l.filter (fun tx => tx.kind.version = 3)).length := by
  induction l with
  | nil => simp
  | cons tx l ih =>
    rcases ver_cases tx with h | h | h <;> simp [List.filter_cons, h, ih] <;> omega

theorem opSpecs_length {Sig : Type} (H : Prim) (b : Body Sig) :
    (opSpecs H b).length = b.matured.length + (b.txs.map (fun tx => tx.inputs.length + tx.outputs.length
        + (if tx.kind.version = 1 then 0 else 1))).sum + b.releases.length := by
  unfold opSpecs
  simp only [List.length_append, List.length_map]
  show b.matured.length + ((List.range b.txs.length).flatMap
      (fun k => match b.txs[k]? with | some tx => txSpecs H (k + 1) tx | none => [])).length
      + b.releases.length = _
  rw [flat_len H b.txs 1]

/-- The AIR's segment count equals the node's capacity segment count for the block. -/
theorem segSpecsOf_length {Sig : Type} (H : Prim) (b : Body Sig) :
    (segSpecsOf H b).length
      = b.coinbase.length + totalInputs b + totalOutputs b + countKind b 2 + countKind b 3
        + b.matured.length + b.releases.length := by
  unfold segSpecsOf
  rw [List.length_append, List.length_map, opSpecs_length]
  have hin : (b.txs.map (fun tx => tx.inputs.length + tx.outputs.length + (if tx.kind.version = 1 then 0 else 1))).sum
      = totalInputs b + totalOutputs b + (countKind b 2 + countKind b 3) := by
    unfold totalInputs totalOutputs countKind
    rw [← ext_sum]
    induction b.txs with
    | nil => simp
    | cons tx l ih => simp only [List.map_cons, List.sum_cons]; omega
  omega


/-- The capacity classes, in signature-equivalent load. -/
def sigClasses : List Nat := [128, 256, 512]

/-- The smallest class that is at least the load, if any. -/
def classOf (load : Int) : Option Nat := sigClasses.find? (fun c => decide (load ≤ (c : Int)))

/-- The capacity load of a block. -/
def capLoad {Sig : Type} (H : Prim) (b : Body Sig) : Int :=
  H.blockCapacityLoad b.coinbase.length (totalInputs b) (totalOutputs b) (countKind b 2) (countKind b 3)
    b.matured.length b.releases.length

/-- Premise: block load is max(total_inputs, floor(S_real / 8) + 1) with S_real the segment count. -/
structure CapacityFormula (H : Prim) : Prop where
  load_def : ∀ ncb tin tout nv2 nv3 nm nr : Nat,
    H.blockCapacityLoad ncb tin tout nv2 nv3 nm nr
      = max (tin : Int) (((ncb + tin + tout + nv2 + nv3 + nm + nr) / 8 + 1 : Nat) : Int)

/-- A block within the top class has a class whose segment bake and signature count fit it. -/
theorem place {Sig : Type} (H : Prim) (F : CapacityFormula H) (b : Body Sig)
    (hcap : capLoad H b ≤ 512) :
    ∃ C, classOf (capLoad H b) = some C ∧ C ∈ sigClasses ∧ capLoad H b ≤ (C : Int)
      ∧ (segSpecsOf H b).length + 1 ≤ 8 * C ∧ totalInputs b ≤ C := by
  have hs := segSpecsOf_length H b
  have hload : capLoad H b = max (totalInputs b : Int) (((segSpecsOf H b).length / 8 + 1 : Nat) : Int) := by
    unfold capLoad; rw [F.load_def, hs]
  have hsome : (classOf (capLoad H b)).isSome = true := by
    unfold classOf
    rw [List.find?_isSome]
    exact ⟨512, by simp [sigClasses], by simpa using hcap⟩
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.1 hsome
  have hmem : C ∈ sigClasses := List.mem_of_find?_eq_some hC
  have hle : capLoad H b ≤ (C : Int) := by simpa using List.find?_some hC
  refine ⟨C, hC, hmem, hle, ?_, ?_⟩
  · rw [hload] at hle
    have := le_max_right (totalInputs b : Int) (((segSpecsOf H b).length / 8 + 1 : Nat) : Int)
    omega
  · rw [hload] at hle
    have := le_max_left (totalInputs b : Int) (((segSpecsOf H b).length / 8 + 1 : Nat) : Int)
    omega


/-- The trace height of class C. -/
def classT (C : Nat) : Nat := 256 * C
/-- The segment count of class C; segments beyond the real ones are inactive padding. -/
def classSegs (C : Nat) : Nat := 8 * C - 1
/-- The segment height. -/
def classH : Nat := 32

/-- Every class is positive. -/
theorem class_pos (C : Nat) (hC : C ∈ sigClasses) : 0 < C := by
  simp only [sigClasses, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl <;> norm_num

/-- The arithmetic facts of the shape a class fixes, including a 32-row padding tail. -/
theorem shape_of_class (C : Nat) (hC : C ∈ sigClasses) :
    0 < classSegs C * classH ∧ classSegs C * classH < classT C ∧ 19 ≤ classH ∧ classH ≤ 32
      ∧ classT C ≤ 262144 := by
  unfold classSegs classH classT
  simp only [sigClasses, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl <;> norm_num

/-- A class returned by `classOf` is a member and bounds the load. -/
theorem classOf_spec {load : Int} {C : Nat} (h : classOf load = some C) : C ∈ sigClasses ∧ load ≤ (C : Int) :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- Every class is at most the top class. -/
theorem class_le_top {C : Nat} (hC : C ∈ sigClasses) : C ≤ 512 := by
  simp only [sigClasses, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl <;> norm_num

/-- If `classOf` names class C, the block's segments fit 8 C - 1 and its inputs fit C. -/
theorem place_at {Sig : Type} (H : Prim) (F : CapacityFormula H) (b : Body Sig) {C : Nat}
    (hcl : classOf (capLoad H b) = some C) :
    (segSpecsOf H b).length + 1 ≤ 8 * C ∧ totalInputs b ≤ C := by
  obtain ⟨hmem, hle⟩ := classOf_spec hcl
  have hcap : capLoad H b ≤ 512 := le_trans hle (by exact_mod_cast class_le_top hmem)
  obtain ⟨C', h1, -, -, h4, h5⟩ := place H F b hcap
  rw [hcl] at h1
  have : C = C' := Option.some.inj h1
  subst this
  exact ⟨h4, h5⟩

/-- A valid block has a class whose bake holds all its segments. -/
theorem place_valid {Sig Ring Bridge : Type} {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {headerId : Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {PoWValid : Header → Prop} {ringPop : Ring → Int → List Word}
    {RingStep : Ring → Int → List Word → Ring → Prop} {ringRoot : Ring → Word}
    {BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop} {bridgeRoot : Bridge → Word}
    {ReleaseAccepted : Bridge → Release → Prop} {ctx : Context Sig Ring Bridge} {st : State}
    {hdr : Header} {body : Body Sig} {st' : State} {ring' : Ring} {bridge' : Bridge}
    (F : CapacityFormula H) (hmax : Q.MAX_BLOCK_LOAD = 512)
    (V : ValidBlock Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot
          ReleaseAccepted ctx st hdr body st' ring' bridge') :
    ∃ C, classOf (capLoad H body) = some C ∧ C ∈ sigClasses
      ∧ (segSpecsOf H body).length + 1 ≤ 8 * C ∧ totalInputs body ≤ C :=
  let ⟨C, h1, h2, _, h4, h5⟩ := place H F body (by have := V.capacity; unfold capLoad; rw [hmax] at this; exact this)
  ⟨C, h1, h2, h4, h5⟩

end Specie.Block.ClassShape
