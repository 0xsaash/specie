/-!
Hand-written models for three `core` items that Aeneas leaves as axioms.

Aeneas models `?` on `Result` but not on `Option`, and does not model `Result::ok()`. The probe
decoder needs all three, and axioms would enlarge the trusted base and hide the control flow.
This file is trusted glue: each definition is transcribed from the cited std source, and an
error here would make every theorem about the translation describe something production does not do.
-/
module
public import Aeneas
public import Wp.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
open wireprobe

/-- Models `Result::ok`: `Ok(v)` becomes `some v`, `Err(_)` becomes `none`. -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::ok"]
def core.result.Result.ok
  {T : Type _} {E : Type _} : core.result.Result T E → Result (Option T)
  | .Ok v => Aeneas.Std.Result.ok (some v)
  | .Err _ => Aeneas.Std.Result.ok none

/-- Models `Option::branch`: `?` continues on `some v` and breaks with `none` on `none`. -/
@[rust_fun "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch
  {T : Type _} :
  Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | some v => Aeneas.Std.Result.ok (.Continue v)
  | none => Aeneas.Std.Result.ok (.Break none)

/-- Models `Option::from_residual`: the residual of a broken `?` is always `none`. -/
@[rust_fun "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  (T : Type _) : Option Never → Result (Option T)
  | _ => Aeneas.Std.Result.ok none
