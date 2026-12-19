import Specie.Block.CompactConsumers
import Lean

/-!
Loads the retained AIR program once, preserving node numbers and the order and multiplicity of
assertions. Operands are stored in packed literal tables so the kernel can check an individual
instruction without evaluating thousands of unrelated field operations; each packed operand and
assertion is checked against the exported text in emission order.
-/
namespace Specie.Block.CompactRetainedProgram

inductive Pages where
  | leaf (bits : Nat)
  | fork (pivot : Nat) (left right : Pages)

def Pages.page : Pages → Nat → Nat
  | .leaf bits, _ => bits
  | .fork pivot l r, i => if i < pivot then l.page i else r.page i

structure Table where
  size : Nat
  pages : Pages

/-- Reads record `i`; each page holds 32 little-endian 64-bit records. -/
def Table.get (t : Table) (i : Nat) : Nat :=
  ((t.pages.page (i / 32)) >>> (64 * (i % 32))) % 2^64

structure Program where
  nodes : Table
  roots : Table

inductive Op where
  | main (next : Bool) (col : Nat) | fixed (next : Bool) (col : Nat)
  | pub (col : Nat) | lit (v : Nat) | first | last | transition
  | neg (a : Nat) | add (a b : Nat) | sub (a b : Nat) | mul (a b : Nat)
  | consumer (family limb : Nat)
  deriving Inhabited, DecidableEq, Repr

def Op.decode (v : Nat) : Op :=
  let a := (v / 16) % 2^32
  let b := v / 2^36
  match v % 16 with
  | 0 => .main false a | 1 => .main true a | 2 => .fixed false a | 3 => .fixed true a
  | 4 => .pub a | 5 => .lit a | 6 => .first | 7 => .last | 8 => .transition
  | 9 => .neg a | 10 => .add a b | 11 => .sub a b | 12 => .mul a b
  | _ => .consumer a b

private def families : Array (String × CompactConsumers.Family) := #[
  ("salt0", .salt0), ("salt1", .salt1), ("release", .release),
  ("executionFold", .executionFold), ("bridgeFold", .bridgeFold), ("lockFold", .lockFold),
  ("keyFold", .keyFold), ("feeAdvance", .feeAdvance), ("feeFinal", .feeFinal),
  ("owner", .owner), ("message", .message), ("spendDigest", .spendDigest),
  ("change", .change), ("expand", .expand), ("messageFold", .messageFold)]

def consumerFamily (i : Nat) := (families[i]?.map Prod.snd).getD CompactConsumers.Family.messageFold

private def parse (lines : List String) : Except String (Array Nat × Array Nat) := do
  let mut nodes := #[]
  let mut roots := #[]
  for line in lines do
    let number (s : String) : Except String Nat := match s.toNat? with
      | some v => .ok v | none => .error s!"invalid number in {line}"
    let ref (s : String) := do
      let i ← number s
      unless i < nodes.size do throw s!"forward reference in {line}"
      pure i
    let pack (op a b : Nat) := do
      unless a < 2^32 && b < 2^28 do throw s!"operand overflow in {line}"
      pure (op + 16*a + 2^36*b)
    let offset (o : String) := match o with
      | "0" => pure 0 | "1" => pure 1 | _ => throw s!"invalid offset in {line}"
    match line.splitOn " " with
    | ["=", a] => roots := roots.push (← ref a)
    | fields =>
      let v ← match fields with
        | ["m", o, i] => do
          let j ← number i
          unless j < 2548 || 3759 ≤ j do throw s!"shared cell in {line}"
          pack (← offset o) j 0
        | ["p", o, i] => do pack (2 + (← offset o)) (← number i) 0
        | ["u", a] => do pack 4 (← number a) 0
        | ["c", a] => do pack 5 (← number a) 0
        | ["first"] => pure 6 | ["last"] => pure 7 | ["transition"] => pure 8
        | ["neg", a] => do pack 9 (← ref a) 0
        | ["+", a, b] => do pack 10 (← ref a) (← ref b)
        | ["-", a, b] => do pack 11 (← ref a) (← ref b)
        | ["*", a, b] => do pack 12 (← ref a) (← ref b)
        | ["consumer", family, limb] => do
          let f := families.findIdx (fun entry => entry.1 == family)
          let i ← number limb
          unless f < families.size && i < 24 do throw s!"invalid consumer in {line}"
          pack 13 f i
        | _ => throw s!"unknown instruction {line}"
      nodes := nodes.push v
  return (nodes, roots)

open Lean in
private def tableExpr (data : Array Nat) : Expr := Id.run do
  let mut pages := #[]
  for i in [:((data.size+31)/32)] do
    let mut bits := 0
    for j in [:min 32 (data.size - i*32)] do
      bits := bits ||| (data[i*32+j]! <<< (64*j))
    pages := pages.push bits
  let rec tree (lo hi : Nat) (fuel : Nat) : Expr := match fuel with
    | 0 => mkApp (mkConst ``Pages.leaf) (mkNatLit pages[lo]!)
    | f+1 => if hi ≤ lo+1 then mkApp (mkConst ``Pages.leaf) (mkNatLit pages[lo]!) else
      let mid := (lo+hi)/2
      mkApp3 (mkConst ``Pages.fork) (mkNatLit mid) (tree lo mid f) (tree mid hi f)
  return mkApp2 (mkConst ``Table.mk) (mkNatLit data.size) (tree 0 pages.size (pages.size.log2+1))

open Lean Elab Term in
elab "retained_air%" : term => do
  let source := include_str "../../extracted/compact_k32_retained.dag"
  let (nodes, roots) ← match parse (source.trimAsciiEnd.toString.splitOn "\n") with
    | .ok records => pure records
    | .error msg => throwError "invalid retained AIR program: {msg}"
  unless roots.size == 5280 do throwError "incomplete retained AIR program"
  return mkApp2 (mkConst ``Program.mk) (tableExpr nodes) (tableExpr roots)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
def air : Program := retained_air%

def instruction (i : Nat) : Op := Op.decode (air.nodes.get i)
def root (i : Nat) : Nat := air.roots.get i

private def render : Op → String
  | .main o j => s!"m {if o then 1 else 0} {j}"
  | .fixed o j => s!"p {if o then 1 else 0} {j}"
  | .pub j => s!"u {j}" | .lit j => s!"c {j}"
  | .first => "first" | .last => "last" | .transition => "transition"
  | .neg a => s!"neg {a}" | .add a b => s!"+ {a} {b}"
  | .sub a b => s!"- {a} {b}" | .mul a b => s!"* {a} {b}"
  | .consumer f i => s!"consumer {(families[f]?.map Prod.fst).getD "?"} {i}"

run_cmd
  let source := include_str "../../extracted/compact_k32_retained.dag"
  let mut node := 0
  let mut assertion := 0
  for line in source.trimAsciiEnd.toString.splitOn "\n" do
    if line.startsWith "= " then
      unless assertion < air.roots.size && s!"= {root assertion}" == line do
        throwError "packed assertion {assertion} disagrees with {line}"
      assertion := assertion+1
    else
      unless node < air.nodes.size && render (instruction node) == line do
        throwError "packed instruction {node} disagrees with {line}"
      node := node+1
  unless node == air.nodes.size && assertion == air.roots.size do
    throwError "extra records in retained program"

end Specie.Block.CompactRetainedProgram
