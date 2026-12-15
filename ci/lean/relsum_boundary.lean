import Specie

/-!
CI gate: every production block-validity endpoint must derive the K=32 release-fee sum.
The obligation `ReleaseFeeMatchesBody` equates the AIR's two release-accumulator columns with
the sum of release fees, each priced at the inclusion height on the authenticated gross.
For each listed endpoint and derived theorem the gate checks that no binder carries the
obligation (by name anywhere in the binder type, or inline by its column fingerprint) and that
a proof of it is reachable from the declaration's value. Endpoints are also discovered from the
environment, so an unlisted `validBlock_*` declaration fails the gate. Positive and negative
controls exercise the binder detector and the dependency walk before any verdict is trusted.
-/

open Lean

set_option maxHeartbeats 0

namespace RelsumBoundary

/-- The two release-accumulator columns the obligation reads (low and high limb). -/
def ACC_LO : Nat := 6060
def ACC_HI : Nat := 6061

/-- Production endpoints: must not accept the obligation and must reach a proof of it. -/
def endpoints : List Name :=
  [``Specie.Block.PowInstantiated.validBlock_at_concrete_pow,
   ``Specie.Block.PowInstantiated.validBlock_at_concrete_pow_with_position,
   ``Specie.Block.ConcreteBlock.validBlock_from_field_events_at_concrete_pow,
   ``Specie.Block.ConcreteBlock.validBlock_at_concrete_pow_with_gross_bound,
   ``Specie.Block.ConcreteBlock.validBlock_at_concrete_pow_payload_specialized,
   ``Specie.Block.ConcreteBlock.validBlock_and_ring_of_unbundled]

/-- Theorems that derive the obligation: none may assume it, and each must reach its proof. -/
def derived : List Name :=
  [``Specie.Block.BlockComposition.validBlock_scaffold,
   ``Specie.Block.BlockComposition.cb_emission_derived,
   ``Specie.Block.BlockFromFieldEvents.validBlock_native_from_field_events,
   ``Specie.Block.BlockFromFieldEvents.validBlock_and_digests_from_field_events,
   ``Specie.Block.BlockFromFieldEvents.validBlock_from_ring_and_mat_events,
   ``Specie.Block.DecodeIntegration.validBlock_wots_decoder_derived,
   ``Specie.Block.DecodeIntegration.validBlock_wots_fully_derived,
   ``Specie.Block.NativeBlock.validBlock_native_derived,
   ``Specie.Block.WotsDerived.validBlock_wots_derived]

/-- Theorems permitted to carry the obligation as a hypothesis. -/
def generic : List Name := []

/-- Proofs combining the pricing gates, the accumulator and the ordered wire withdrawals. -/
def proofsOfObligation : List Name := [``Specie.Block.BlockComposition.release_fee_total_derived]

def obligationName : Name := ``Specie.Block.BlockComposition.ReleaseFeeMatchesBody

/-- Conclusion an endpoint's type must mention for its reachability verdict to mean anything. -/
def concludedStructure : Name := ``Specie.Protocol.ValidBlock

/-- Namespaces whose `validBlock_*` declarations are production-facing endpoints. -/
def endpointNamespaces : List Name := [`Specie.Block.PowInstantiated, `Specie.Block.ConcreteBlock]

/-- Declared exceptions to production-endpoint discovery. -/
def endpointExempt : List Name := []

/-- Whether `e` contains the raw natural literal `n`. -/
partial def hasLit (n : Nat) (e : Expr) : Bool :=
  match e with
  | .lit (.natVal m) => m == n
  | .app f a => hasLit n f || hasLit n a
  | .lam _ d b _ => hasLit n d || hasLit n b
  | .forallE _ d b _ => hasLit n d || hasLit n b
  | .letE _ t v b _ => hasLit n t || hasLit n v || hasLit n b
  | .mdata _ b => hasLit n b
  | .proj _ _ b => hasLit n b
  | _ => false

/-- Whether the constant `c` occurs anywhere in `e`. -/
partial def hasConst (c : Name) (e : Expr) : Bool :=
  match e with
  | .const n _ => n == c
  | .app f a => hasConst c f || hasConst c a
  | .lam _ d b _ => hasConst c d || hasConst c b
  | .forallE _ d b _ => hasConst c d || hasConst c b
  | .letE _ t v b _ => hasConst c t || hasConst c v || hasConst c b
  | .mdata _ b => hasConst c b
  | .proj _ _ b => hasConst c b
  | _ => false

/-- Binders of `n` carrying the obligation, split into named and column-fingerprint spellings. -/
def obligationBinders (n : Name) : MetaM (Array Name × Array Name) := do
  let some ci := (← getEnv).find? n | return (#[], #[])
  Meta.forallTelescope ci.type fun xs _ => do
    let mut named : Array Name := #[]
    let mut inline : Array Name := #[]
    for x in xs do
      let ty ← Meta.inferType x
      if hasConst obligationName ty || hasConst ``Specie.Block.BlockComposition.ReleaseSumMatchesCount ty then
        named := named.push (← x.fvarId!.getUserName)
      else if (hasLit ACC_LO ty && hasLit ACC_HI ty) || (hasLit 5388 ty && hasLit 4375 ty) then
        inline := inline.push (← x.fvarId!.getUserName)
    return (named, inline)

/-- Returns a target in the constant closure of `start`'s value, if any (iterative walk). -/
def reachesAny (targets : List Name) (start : Name) : MetaM (Option Name) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[start]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if targets.contains c then return some c
    if !seen.contains c then
      seen := seen.insert c
      -- Only `Specie.*` constants are descended into. Targets are tested before this prune, so it
      -- cannot hide a hit, but a start outside the prefix is never walked.
      if c.toString.startsWith "Specie." then
        if let some ci := env.find? c then
          let body : Option Expr := match ci with
            | .defnInfo v   => some v.value
            -- `ConstantInfo.value?` returns `none` for theorems, which would make every proof a leaf;
            -- the constant kinds are matched explicitly instead.
            | .thmInfo v    => some v.value
            | .opaqueInfo v => some v.value
            | _             => none
          if let some v := body then
            for d in v.getUsedConstants do
              todo := todo.push d
  return none

end RelsumBoundary

namespace RelsumBoundaryControl
open Specie.Trace Specie.Protocol

theorem inline_shape {Sig : Type} {t : Trace} {segs h : Nat} {Q : Params} {H : Prim}
    {height : Int} {body : Body Sig}
    (hr : let r := segs * h - 1
          (t.main r 6060 + t.main r 6058) + 65536 * (t.main r 6061 + t.main r 6059) =
            (body.releases.map (fun x => releaseFee Q H height x.gross)).sum) : True := trivial

theorem named_shape {Sig : Type} {t : Trace} {segs h : Nat} {Q : Params} {H : Prim}
    {height : Int} {body : Body Sig}
    (hr : Specie.Block.BlockComposition.ReleaseFeeMatchesBody t segs h Q H height body) : True := trivial

/-- Pins the obligation's content to the written equation over the accumulator and fee columns. -/
theorem obligation_is_the_equation {Sig : Type} {t : Trace} {segs h : Nat} {Q : Params}
    {H : Prim} {height : Int} {body : Body Sig} :
    Specie.Block.BlockComposition.ReleaseFeeMatchesBody t segs h Q H height body ↔
      (let r := segs * h - 1
       (t.main r 6060 + t.main r 6058) + 65536 * (t.main r 6061 + t.main r 6059) =
         (body.releases.map (fun x => releaseFee Q H height x.gross)).sum) := Iff.rfl

theorem wrapped_shape {Sig : Type} {t : Trace} {segs h : Nat} {Q : Params} {H : Prim}
    {height : Int} {body : Body Sig}
    (hr : True ∧ Specie.Block.BlockComposition.ReleaseFeeMatchesBody t segs h Q H height body) : True := trivial

end RelsumBoundaryControl

namespace Specie.RelsumBoundaryProbe

/-- Positive control: its value is one of the proofs, so the walk must find it. -/
def does_reach := @Specie.Block.BlockComposition.release_fee_total_derived

/-- Negative control: the count-times-fixed-fee identity cannot discharge the priced fee sum. -/
def does_not_reach := @Specie.Block.BlockComposition.relsum_of_native

end Specie.RelsumBoundaryProbe

run_cmd Lean.Elab.Command.liftTermElabM do
  let mut bad : Nat := 0
  Lean.logInfo m!"RELSUM obligation: name {RelsumBoundary.obligationName}, fingerprint columns \
{RelsumBoundary.ACC_LO} and {RelsumBoundary.ACC_HI}"

  let (cn, ci) ← RelsumBoundary.obligationBinders ``RelsumBoundaryControl.inline_shape
  if cn.isEmpty && ci.size == 1 then
    Lean.logInfo m!"CONTROL-OK inline spelling detected as a restatement | inline {ci.toList}"
  else
    bad := bad + 1
    Lean.logInfo m!"CONTROL-FAILED the inline spelling was NOT flagged | named {cn.toList} inline {ci.toList}"
  let (dn, di) ← RelsumBoundary.obligationBinders ``RelsumBoundaryControl.named_shape
  if dn.size == 1 && di.isEmpty then
    Lean.logInfo m!"CONTROL-OK named spelling detected by head constant | named {dn.toList}"
  else
    bad := bad + 1
    Lean.logInfo m!"CONTROL-FAILED the named spelling was NOT detected | named {dn.toList} inline {di.toList}"

  let posHit ← RelsumBoundary.reachesAny RelsumBoundary.proofsOfObligation
                 ``Specie.RelsumBoundaryProbe.does_reach
  if let some t := posHit then
    Lean.logInfo m!"CONTROL-OK the dependency walk reaches a referenced proof | via {t}"
  else
    bad := bad + 1
    Lean.logInfo m!"CONTROL-FAILED the walk did NOT reach a proof its probe references directly — \
every DOES-NOT-DISCHARGE below is therefore uninterpretable"
  let negHit ← RelsumBoundary.reachesAny RelsumBoundary.proofsOfObligation
                 ``Specie.RelsumBoundaryProbe.does_not_reach
  if negHit.isNone then
    Lean.logInfo m!"CONTROL-OK the dependency walk rejects the former count-times-fixed-fee proof"
  else
    bad := bad + 1
    Lean.logInfo m!"CONTROL-FAILED the walk claimed a proof is reached from a probe that references \
none (found {negHit}) — every DISCHARGES below is therefore uninterpretable"

  if ((← getEnv).find? ``RelsumBoundaryControl.obligation_is_the_equation).isSome then
    Lean.logInfo m!"CONTROL-OK the obligation's CONTENT is pinned: {RelsumBoundary.obligationName} is \
definitionally the written equation over columns {RelsumBoundary.ACC_LO}/{RelsumBoundary.ACC_HI} (Iff.rfl)"
  else
    bad := bad + 1
    Lean.logInfo m!"CONTROL-FAILED the content pin `obligation_is_the_equation` is GONE — the \
abbreviation could be weakened to True and every verdict below would still read OK"

  let (wn, wi) ← RelsumBoundary.obligationBinders ``RelsumBoundaryControl.wrapped_shape
  if wn.size == 1 && wi.isEmpty then
    Lean.logInfo m!"CONTROL-OK a WRAPPED obligation binder is detected | named {wn.toList}"
  else
    bad := bad + 1
    Lean.logInfo m!"CONTROL-FAILED a wrapped obligation binder was NOT detected | named {wn.toList} \
inline {wi.toList} — the detector is keyed on the head constant again, so `A ∧ obligation` and \
`X → obligation` are invisible to it"

  let env ← getEnv
  let mut discovered : Array Name := #[]
  for ns in RelsumBoundary.endpointNamespaces do
    for (c, _) in env.constants.toList do
      if c.getPrefix == ns then
        if (c.getString!).startsWith "validBlock_" then
          discovered := discovered.push c
  let mut undeclared : Array Name := #[]
  for c in discovered do
    if !(RelsumBoundary.endpoints.contains c) && !(RelsumBoundary.endpointExempt.contains c) then
      undeclared := undeclared.push c
  if undeclared.isEmpty then
    Lean.logInfo m!"ENDPOINT-COVERAGE OK: {discovered.size} `validBlock_*` declaration(s) in \
{RelsumBoundary.endpointNamespaces} are all declared (or exempt)"
  else
    bad := bad + 1
    Lean.logInfo m!"ENDPOINT-COVERAGE GAP: {undeclared.toList} look like production endpoints and are in \
neither `endpoints` nor `endpointExempt`. A new endpoint that nobody adds to the list is a new endpoint \
nobody checks; add it, or exempt it with the reason."
  if discovered.isEmpty then
    bad := bad + 1
    Lean.logInfo m!"ENDPOINT-COVERAGE VACUOUS: no `validBlock_*` declaration found in \
{RelsumBoundary.endpointNamespaces} — the namespaces were renamed, so this check is comparing against \
nothing and every endpoint is unchecked"

  for n in RelsumBoundary.endpoints do
    let (named, inline) ← RelsumBoundary.obligationBinders n
    let via ← RelsumBoundary.reachesAny RelsumBoundary.proofsOfObligation n
    if !named.isEmpty || !inline.isEmpty then
      bad := bad + 1
      Lean.logInfo m!"ENDPOINT-ACCEPTS-OBLIGATION {n} | named {named.toList} | inline {inline.toList} \
— a production endpoint moved onto the conditional lane"
    else if let some t := via then
      if RelsumBoundary.hasConst RelsumBoundary.concludedStructure ((← getEnv).find? n |>.get!).type then
        Lean.logInfo m!"ENDPOINT-CLEAN {n} | 0 obligation binders | concludes \
{RelsumBoundary.concludedStructure} | a proof of the obligation is in its closure via {t} (reachability, \
not instantiation at this body)"
      else
        bad := bad + 1
        Lean.logInfo m!"ENDPOINT-STATES-NOTHING {n} — its proof reaches {t}, but its type does not \
mention {RelsumBoundary.concludedStructure} at all, so reaching a release-sum proof says nothing about \
what this endpoint concludes"
    else
      bad := bad + 1
      Lean.logInfo m!"ENDPOINT-DOES-NOT-DISCHARGE {n} — it does not accept the obligation, but its proof \
reaches none of {RelsumBoundary.proofsOfObligation}, so the correspondence is neither assumed nor proved \
here"

  for n in RelsumBoundary.derived do
    let (named, inline) ← RelsumBoundary.obligationBinders n
    let via ← RelsumBoundary.reachesAny RelsumBoundary.proofsOfObligation n
    if !named.isEmpty || !inline.isEmpty then
      bad := bad + 1
      Lean.logInfo m!"DERIVED-ACCEPTS-OBLIGATION {n} | named {named.toList} | inline {inline.toList} \
— it was discharged and has taken the hypothesis back, so the ledger's clearance no longer holds"
    else if let some t := via then
      Lean.logInfo m!"DERIVED-CLEAN {n} | 0 obligation binders | derives it via {t}"
    else
      bad := bad + 1
      Lean.logInfo m!"DERIVED-LOST-OBLIGATION {n} — it neither accepts the obligation nor reaches any \
proof of it, so the correspondence has left its claim entirely"

  for n in RelsumBoundary.generic do
    let (named, inline) ← RelsumBoundary.obligationBinders n
    if !inline.isEmpty then
      bad := bad + 1
      Lean.logInfo m!"GENERIC-INLINE-RESTATEMENT {n} | {inline.toList} — carries the obligation by column \
fingerprint but not by name; write it as {RelsumBoundary.obligationName} so the check stays structural"
    else if named.isEmpty then
      bad := bad + 1
      Lean.logInfo m!"GENERIC-LOST-OBLIGATION {n} — it is declared as carrying the hypothesis and does \
not; either it gained evidence (then move it to `derived`) or the hypothesis was refactored away"
    else
      Lean.logInfo m!"GENERIC-CONDITIONAL {n} | {RelsumBoundary.obligationName} binders {named.toList}"

  if bad == 0 then
    Lean.logInfo m!"RELSUM BOUNDARY OK: {RelsumBoundary.endpoints.length} production endpoint(s) and \
{RelsumBoundary.derived.length} formerly-conditional theorem(s) all free of the obligation and all \
reaching a proof of it; {RelsumBoundary.generic.length} still carrying it as \
{RelsumBoundary.obligationName}; 0 inline restatements; walk controls both fired"
  else
    Lean.logError m!"RELSUM BOUNDARY: {bad} problem(s)"
