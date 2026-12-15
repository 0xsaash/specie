import Specie

/-!
Probe: does the statement of block validity mention any attestation premise?

Walks the TYPE of validBlock_scaffold, following structure fields, constructors, abbreviations
and computed types (never definition bodies), and fails if CryptoAssumptions, signed, wots,
no_forgery or SigForgery is reachable. It also checks that the spend statement
authorized_attested still retains the signing history. Every hit reports its path.
Normalizing a type may only add constants; a check enforces that. Fails closed when a root
does not resolve. Run: lake env lean ci/lean/dep_probe_attestation_boundary.lean
-/

open Lean Meta

namespace AttestationBoundary

def deps (ci : ConstantInfo) : Array Name :=
  match ci with
  | .axiomInfo _  => #[]
  | .defnInfo v   => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v    => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .quotInfo _   => #[]
  | .ctorInfo v   => v.type.getUsedConstants
  | .recInfo v    => v.type.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants

/-- Every constant reachable from `root`, following both types and values. -/
def closure (env : Environment) (root : Name) : Except String (Std.HashSet Name) := do
  let some _ := env.find? root
    | throw s!"root does not resolve: {root}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : List Name := [root]
  while !stack.isEmpty do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := env.find? n then
        for d in deps ci do
          if !seen.contains d then stack := d :: stack
  return seen

/-- Constants a type reaches, with each binder domain normalized; may only add names. -/
partial def normConsts (t : Expr) : MetaM (Array Name) := do
  let raw := t.getUsedConstants
  let t' ← (do if t.getAppFn.isConst then
                 try withTransparency .default (whnf t) catch _ => pure t
               else pure t)
  if t'.isForall then
    forallTelescope t' fun xs body => do
      let mut acc : Array Name := raw
      for x in xs do
        acc := acc ++ (← normConsts (← inferType x))
      return acc ++ (← normConsts body)
  else
    return raw ++ t'.getUsedConstants

def typeEdgesM (ci : ConstantInfo) : MetaM (Array Name) := do
  match ci with
  | .inductInfo v => return (← normConsts v.type) ++ v.ctors.toArray
  | .ctorInfo v   => normConsts v.type
  | _ => normConsts ci.type

/-- Throws if the walk dropped any constant that the declaration's type mentions. -/
def boundaryMonotone (n : Name) (got : Array Name) : MetaM Unit := do
  let env ← getEnv
  let some ci := env.find? n | throwError s!"not found: {n}"
  let present : Std.HashSet Name := got.foldl (·.insert ·) {}
  for r in ci.type.getUsedConstants do
    unless present.contains r do
      throwError s!"MONOTONICITY VIOLATED for {n}: the type mentions {r} and the walk dropped it. Normalization must only ever ADD constants -- an erased name cannot be checked against the blacklist."

/-- Every constant a declaration's type reaches, through bundles, aliases and computed types. -/
def typeConsts (n : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let some ci := env.find? n | throwError s!"not found: {n}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : List Name := (← normConsts ci.type).toList
  while !stack.isEmpty do
    match stack with
    | [] => break
    | m :: rest =>
      stack := rest
      if seen.contains m then continue
      seen := seen.insert m
      if let some mi := env.find? m then
        for d in (← typeEdgesM mi) do
          if !seen.contains d then stack := d :: stack
  return seen.toArray

/-- The path by which `target` is reachable from the type of `root`, or empty. -/
def typePath (root target : Name) : MetaM (List Name) := do
  let env ← getEnv
  let some ci := env.find? root | throwError s!"not found: {root}"
  let mut parent : Std.HashMap Name Name := {}
  let mut seen : Std.HashSet Name := {}
  let mut stack : List Name := (← normConsts ci.type).toList
  let mut found := false
  while !stack.isEmpty && !found do
    match stack with
    | [] => break
    | m :: rest =>
      stack := rest
      if seen.contains m then continue
      seen := seen.insert m
      if m == target then
        found := true
      else if let some mi := env.find? m then
        for d in (← typeEdgesM mi) do
          if !seen.contains d then
            parent := parent.insert d m
            stack := stack ++ [d]
  if !found then return []
  let mut path : List Name := [target]
  let mut cur : Name := target
  for _ in [0:40] do
    match parent[cur]? with
    | some pr => path := pr :: path; cur := pr
    | none    => break
  return path

def ATTEST : Array String := #["CryptoAssumptions", "signed", "wots", "no_forgery", "SigForgery"]

def run : MetaM Unit := do
  let mut bad : Nat := 0
  let blk := `Specie.Block.BlockComposition.validBlock_scaffold
  let cs ← typeConsts blk
  boundaryMonotone blk cs
  let hits := cs.filter fun c =>
    let s := c.toString
    ATTEST.any fun a => (s.splitOn a).length > 1
  IO.println s!"-- block statement: {cs.size} constants in its TYPE"
  if hits.isEmpty then
    IO.println "   OK  mentions no attestation premise: no CryptoAssumptions, signed, wots, no_forgery"
  else
    IO.println s!"   FAIL still mentions: {hits.toList}"
    for h in hits do
      IO.println s!"        via: {← typePath blk h}"
    bad := bad + 1
  let names := cs.map (·.toString)
  let hasVB := names.any fun x => (x.splitOn "ValidBlock").length > 1
  let hasRI := names.any fun x => (x.splitOn "RingInv").length > 1
  IO.println s!"   ValidBlock in the type: {hasVB}   RingInv in the type: {hasRI}"
  if !(hasVB && hasRI) then bad := bad + 1
  let spd := `Specie.Block.BlockComposition.authorized_attested
  let cs2 ← typeConsts spd
  let n2 := cs2.map (·.toString)
  let hasSigned := n2.any fun x => (x.splitOn "CryptoAssumptions.signed").length > 1
  let hasVerify := n2.any fun x => (x.splitOn "Variant").length > 1
  IO.println s!"-- spend statement: {cs2.size} constants in its TYPE"
  IO.println s!"   signing history retained: {hasSigned}   signed-variant retained: {hasVerify}"
  if !(hasSigned && hasVerify) then bad := bad + 1
  if bad != 0 then throwError s!"{bad} boundary check(s) FAILED"
  IO.println "-- attestation boundary: OK"


end AttestationBoundary

run_cmd Lean.Elab.Command.liftTermElabM AttestationBoundary.run
