import Specie

/-!
Probe: which `NativeChecks` fields does ordinary-spend authorization consume?

Reading source cannot answer this: a name-substring walk reports a field that appears only in
a prose comment. This probe asks the elaborator instead, walking every constant reachable from
each root (types and values) and listing the `NativeChecks` projections found.
Fails closed: a root that does not resolve throws, so printing nothing never means looking
failed. Run: lake env lean ci/lean/dep_probe_spend_auth.lean
-/

open Lean

namespace SpendAuth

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

/-- The `NativeChecks` projections in a set of constants, as sorted field names. -/
def nativeFields (names : Std.HashSet Name) : Array Name :=
  let hits := names.toArray.filter fun n =>
    let s := n.toString
    (s.splitOn "NativeChecks.").length == 2 && !s.endsWith "NativeChecks.mk"
  hits.qsort (fun a b => a.toString < b.toString)

def ROOTS : Array Name :=
  #[`Specie.Block.BlockComposition.authorized_attested,
    `Specie.Block.BlockComposition.authorized_attested_of_delete,
    `Specie.Block.BlockComposition.v1_head_attested,
    `Specie.Block.BlockComposition.leaf_is_input_commit,
    `Specie.Block.BlockComposition.delfacts_of_v1_map,
    `Specie.Block.BlockComposition.input_map_derived,
    `Specie.Block.BlockComposition.exec_eq,
    `Specie.Block.BlockComposition.credited_chain_derived,
    `Specie.Block.BlockComposition.v1_conservation_derived,
    `Specie.Block.BlockComposition.v1_amounts_derived,
    `Specie.Block.BlockComposition.window_sec_is_secFee,
    `Specie.Machines.TxEconomics.v1_win]

def run : CoreM Unit := do
  let env ← getEnv
  let mut bad : Nat := 0
  for r in ROOTS do
    match closure env r with
    | .error e => IO.println s!"  FAIL  {e}"; bad := bad + 1
    | .ok names =>
      let fs := nativeFields names
      let shown := fs.map (fun n => n.getString!)
      IO.println s!"── {r.getString!}: {names.size} constants, {fs.size} NativeChecks field(s)"
      if fs.isEmpty then
        IO.println "     (none)"
      else
        for f in shown do IO.println s!"     {f}"
  if bad != 0 then
    throwError s!"{bad} root(s) did not resolve -- the probe could not look, which is not the same as finding nothing"
  IO.println "── probe complete"

end SpendAuth

#eval SpendAuth.run
