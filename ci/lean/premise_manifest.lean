import Specie

/-!
Stage 1 of the premise-boundary audit: resolve each field of the ModPremises structure to the
gates it assumes satisfied, using Lean name and type resolution rather than text matching.
ci/lean/premise_routes.py maps these subjects to the checks that defend them.
The walk starts at satisfaction applications (Sat, SatAll, ...) in each field type, collects
the gate argument of each, and reports any expansion left unvisited.
Output lines (MANIFEST-FIELDS, FIELD, LIST, SUBJ) are logged for the stage-2 script to parse.
-/

open Lean Lean.Meta

namespace PremiseManifest

/-- The satisfaction predicates whose second argument is a gate or gate list. -/
def satHeads : List Name :=
  [``Specie.Trace.Sat, ``Specie.Trace.SatAll, ``Specie.Trace.SatOn, ``Specie.Trace.SatAllOn,
   ``Specie.Machines.LiftCore.SatModP, ``Specie.Machines.LiftCore.SatAllModP,
   ``Specie.Lift.SatModP, ``Specie.Lift.SatAllModP,
   ``Specie.Machines.MsgLane.SatMod, ``Specie.Machines.MsgLaneLift.SatModAll]

/-- Returns the number of leading Nat parameters if n is a gate, else none. -/
def gateArity? (n : Name) : MetaM (Option Nat) := do
  let env ← getEnv
  let some ci := env.find? n | return none
  forallTelescopeReducing ci.type fun xs body => do
    unless body.isConstOf ``Int do return none
    if xs.size < 8 then return none
    let k := xs.size - 8
    let mut tys : Array Expr := #[]
    for x in xs do
      tys := tys.push (← whnf (← inferType x))
    for i in [0:5] do
      let t := tys[k + i]!
      unless t.isForall && t.bindingDomain!.isConstOf ``Nat && t.bindingBody!.isConstOf ``Int do
        return none
    for i in [5:8] do
      unless tys[k + i]!.isConstOf ``Int do return none
    for i in [0:k] do
      unless tys[i]!.isConstOf ``Nat do return none
    return some k

/-- Collects the gates reachable from the given names by unfolding definition values. -/
partial def gateClosure (seen : NameSet) (todo : List Name) (acc : Array (Name × Nat)) :
    MetaM (NameSet × Array (Name × Nat)) := do
  match todo with
  | [] => return (seen, acc)
  | n :: rest =>
    if seen.contains n then gateClosure seen rest acc
    else
      let seen := seen.insert n
      match ← gateArity? n with
      | some k => gateClosure seen rest (acc.push (n, k))
      | none =>
        match (← getEnv).find? n with
        | some (.defnInfo di) => gateClosure seen (di.value.getUsedConstants.toList ++ rest) acc
        | _ => gateClosure seen rest acc

/-- Finds each satisfaction application with its gate argument, plus structure heads to expand. -/
partial def scan (e : Expr) : MetaM (Array (Name × Expr) × Array Name) := do
  let mut as : Array (Name × Expr) := #[]
  let mut hs : Array Name := #[]
  if let .const c _ := e.getAppFn then
    if satHeads.contains c then
      let args := e.getAppArgs
      if args.size ≥ 2 then as := as.push (c, args[1]!)
    -- ModPremises is never expanded; reaching it again means a binder leaked into the scan.
    else if isStructure (← getEnv) c && c != `Specie.AuthModP.ModPremises then
      hs := hs.push c
  for a in e.getAppArgs do
    let (a', h') ← scan a
    as := as ++ a'; hs := hs ++ h'
  match e with
  | .forallE _ d b _ =>
    let (a1, h1) ← scan d; let (a2, h2) ← scan b
    as := as ++ a1 ++ a2; hs := hs ++ h1 ++ h2
  | .lam _ d b _ =>
    let (a1, h1) ← scan d; let (a2, h2) ← scan b
    as := as ++ a1 ++ a2; hs := hs ++ h1 ++ h2
  | .letE _ t v b _ =>
    let (a1, h1) ← scan t; let (a2, h2) ← scan v; let (a3, h3) ← scan b
    as := as ++ a1 ++ a2 ++ a3; hs := hs ++ h1 ++ h2 ++ h3
  | .mdata _ b => let (a1, h1) ← scan b; as := as ++ a1; hs := hs ++ h1
  | _ => pure ()
  return (as, hs)

/-- The result type of a projection with its binders removed. -/
def projBody (ty : Expr) : MetaM Expr :=
  forallTelescope ty fun _ body => pure body

/-- The module that compiled the declaration, from the environment module index. -/
def moduleOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx => (env.header.moduleNames[idx.toNat]!).toString
  | none => "?"

end PremiseManifest

run_cmd Lean.Elab.Command.liftTermElabM do
  let env ← getEnv
  let S := `Specie.AuthModP.ModPremises
  let fields := Lean.getStructureFields env S
  Lean.logInfo m!"MANIFEST-FIELDS {fields.size}"
  for f in fields do
    let some info := env.find? (S ++ f)
      | Lean.logInfo m!"FIELD {f} | NO-PROJECTION"; continue
    let mut satArgs : Array (Name × Expr) := #[]
    let mut structs : Array Name := #[]
    let mut seenS : NameSet := {}
    let mut queue : Array Expr := #[← PremiseManifest.projBody info.type]
    let mut rounds := 0
    while !queue.isEmpty && rounds < 16 do
      rounds := rounds + 1
      let mut next : Array Expr := #[]
      for e in queue do
        let (as, hs) ← PremiseManifest.scan e
        satArgs := satArgs ++ as
        for h in hs do
          unless seenS.contains h do
            seenS := seenS.insert h
            structs := structs.push h
            for g in Lean.getStructureFields env h do
              if let some pi := env.find? (h ++ g) then
                next := next.push (← PremiseManifest.projBody pi.type)
      queue := next
    if !queue.isEmpty then
      Lean.logInfo m!"FIELD {f} | QUEUE-RESIDUE {queue.size} — expansion hit the round bound, NOT complete"
    let mut gs : Array (Name × Nat) := #[]
    for h : i in [0:satArgs.size] do
      let (sh, arg) := satArgs[i]!
      let headDesc ←
        match arg.getAppFn with
        | .const c _ =>
          if c == ``List.cons || c == ``List.nil then
            pure m!"LITERAL | -"
          else
            pure m!"{c} | {PremiseManifest.moduleOf env c}"
        | _ => pure m!"NON-CONST | -"
      -- Subjects are attributed per list, not pooled per field: the route is a property of the list.
      let (_, lgs) ← PremiseManifest.gateClosure {} arg.getUsedConstants.toList #[]
      for (g, k) in lgs do
        Lean.logInfo m!"SUBJ {f} | {i} | {g} | arity {k} | {PremiseManifest.moduleOf env g}"
      Lean.logInfo m!"LIST {f} | {i} | {headDesc} | {sh} | SUBJECTS {lgs.size}"
      gs := gs ++ lgs
    if gs.isEmpty then
      if satArgs.isEmpty then
        Lean.logInfo m!"FIELD {f} | STRUCTURAL | SATAPPS 0 | STRUCTS {structs.toList}"
      else
        Lean.logInfo m!"FIELD {f} | UNCLASSIFIED | SATAPPS {satArgs.size} | STRUCTS {structs.toList}"
    else
      Lean.logInfo m!"FIELD {f} | GATEBEARING | SUBJECTS {gs.size} | LISTS {satArgs.size} | STRUCTS {structs.toList}"
