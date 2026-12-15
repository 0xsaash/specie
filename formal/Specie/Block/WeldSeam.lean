/-!
Completeness table for the fold's welds between the header and the block proof's public inputs.

The fold binds the inner block proof to the concrete header the node sees by connecting header
words to proof public inputs. A consensus header field that is not welded would let a proof attest
a state transition for a different header than the one on the wire. Each header field is given a
role (does the proof compute it?) and a binding (how does the fold constrain it?), and the theorems
check that every field the proof computes is welded.

Limits: the tables are hand-maintained. `allFields_complete` only covers the constructors of the
Lean type here and does not compare against the Rust header; the tables record which weld each field
owes, not that the runtime constraint exists. That is checked by the tamper-negative tests.
-/

set_option linter.unusedVariables false

namespace Specie.Weld


/-- Every consensus field of the block header, in wire-offset order. -/
inductive HeaderField
  | nVersion | hashPrev | payloadRoot | nTime | nBits | nNonce
  | stateRoot | rulesVersion | extraNonce
  | ringRoot | executionRoot | bridgeRoot | baseFee
  deriving DecidableEq

open HeaderField

/-- The enumeration the completeness theorems range over; must list every constructor. -/
def allFields : List HeaderField :=
  [nVersion, hashPrev, payloadRoot, nTime, nBits, nNonce, stateRoot,
   rulesVersion, extraNonce, ringRoot, executionRoot, bridgeRoot, baseFee]

/-- Why, or whether, the block proof must attest a header field. -/
inductive Role
  | StateOutput
  | NativeRecheck
  | PowPreimage
  | Structural
  deriving DecidableEq

open Role

/-- How the fold binds a header field: welded, pinned to zero, or not bound. -/
inductive Bind
  | Welded
  | PinnedZero
  | NotBound
  deriving DecidableEq

open Bind

/-- Role of each header field. -/
def role : HeaderField → Role
  | nVersion     => Structural
  | hashPrev     => StateOutput
  | payloadRoot  => NativeRecheck
  | nTime        => PowPreimage
  | nBits        => StateOutput
  | nNonce       => PowPreimage
  | stateRoot    => StateOutput
  | rulesVersion => Structural
  | extraNonce   => PowPreimage
  | ringRoot     => StateOutput
  | executionRoot => StateOutput
  | bridgeRoot   => StateOutput
  | baseFee      => StateOutput

/-- Fold binding of each header field in the production lane. -/
def bind : HeaderField → Bind
  | nVersion     => Welded
  | hashPrev     => Welded
  | payloadRoot  => NotBound
  | nTime        => NotBound
  | nBits        => Welded
  | nNonce       => NotBound
  | stateRoot    => Welded
  | rulesVersion => Welded
  | extraNonce   => NotBound
  | ringRoot     => Welded
  | executionRoot => Welded
  | bridgeRoot   => Welded
  | baseFee      => Welded

/-- State outputs whose weld is not yet present; empty. -/
def deferred : List HeaderField := []


/-- Every HeaderField constructor appears in allFields. -/
theorem allFields_complete : ∀ f : HeaderField, f ∈ allFields := by
  intro f; cases f <;> decide

/-- Every state-output field is welded to a proof public input or explicitly deferred. -/
theorem weld_complete :
    ∀ f ∈ allFields, role f = StateOutput → (bind f = Welded ∨ f ∈ deferred) := by decide

/-- A field is deferred exactly when it is an unwelded state output. -/
theorem deferred_are_exactly_the_unwelded_state_outputs :
    ∀ f ∈ allFields, (role f = StateOutput ∧ bind f ≠ Welded) ↔ f ∈ deferred := by decide

/-- executionRoot is a state output and is welded. -/
theorem execroot_is_welded_state_output :
    role executionRoot = StateOutput ∧ bind executionRoot = Welded := by decide

theorem execroot_not_deferred : executionRoot ∉ deferred := by decide

/-- No field is deferred: every state output is welded. -/
theorem no_deferral : deferred = [] := rfl

/-- bridgeRoot is a state output and is welded. -/
theorem bridgeroot_is_welded_state_output :
    role bridgeRoot = StateOutput ∧ bind bridgeRoot = Welded := by decide

/-- No state-output field is left unbound; a property of the table, not of the runtime. -/
theorem no_state_output_is_free :
    ∀ f ∈ allFields, role f = StateOutput → bind f ≠ NotBound := by decide

end Specie.Weld
