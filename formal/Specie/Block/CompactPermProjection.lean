import Specie.Block.CompactProjection
import Specie.Block.CompactSignatureSupport
import Specie.Gen.GenPermRaw

/-!
Projects the retained compact AIR equations onto raw Poseidon2 permutation blocks at the
signature permutation sites. If the 215 defining equations at a site evaluate to zero, the
site's physical cells form a valid permutation of its input. The equations are read from the
extracted equation list and each round equation is proved by a generated, kernel-checked term,
so the projection does not trust the elaborator. Covers the message-fold, root-fold and message
sponge sites, both from a satisfied window and from retained-equation satisfaction.
-/

namespace Specie.Block.CompactPermProjection
open Specie.Poseidon2 CompactSoundness CompactRetainedProgram

/-- Signature cells are physical columns in the suffix of the compact matrix. -/
def cell (e : Inputs) (j : Nat) : K := e.main false ⟨3759+j, Or.inr (Nat.le_add_right _ _)⟩
def input (e : Inputs) (left right : Nat) : St :=
  fun i => if i < 12 then cell e (left+i) else cell e (right+(i-12))

/-- A message sponge input: one packed word in the first limb of the right half. -/
def scalarInput (e : Inputs) (left right : Nat) : St :=
  fun i => if i < 12 then cell e (left+i) else if i = 12 then cell e right else 0


/-- Permutations on the path from the signature chain values to the XMSS root. -/
inductive OwnerSite where
  | chain0 | chain1 | chain2 | ends | pk | inner | outer
  deriving DecidableEq, Repr

namespace OwnerSite

def base : OwnerSite → Nat
  | .chain0 => 12 | .chain1 => 227 | .chain2 => 442 | .ends => 688
  | .pk => 1587 | .inner => 1858 | .outer => 2073

def slot : OwnerSite → Nat
  | .chain0 => 2638 | .chain1 => 2853 | .chain2 => 3068 | .ends => 3297
  | .pk => 3512 | .inner => 4554 | .outer => 4769

def col (n : Nat) := Pattern.op (.main false (3759+n))
def pp (n : Nat) := Pattern.op (.fixed false n)
def lit (n : Nat) := Pattern.op (.lit n)

def chainLane (left step i : Nat) : Pattern :=
  if i < 12 then col (left+i) else if i = 12 then lit 1464812360
  else if i = 13 then pp 43 else if i = 14 then
    let d := (col 657).add ((col 658).mul (lit 2))
    if step = 0 then d else d.add (lit step)
  else if i < 20 then col (683+(i-15)) else lit 0

def lane (s : OwnerSite) (i : Nat) : Pattern :=
  match s with
  | .chain0 => chainLane 0 0 i
  | .chain1 => chainLane 203 1 i
  | .chain2 => chainLane 418 2 i
  | .ends => if i < 12 then col (671+i) else col (659+(i-12))
  | .pk => if i < 12 then col (879+i) else if i = 12 then lit 1464815691
    else if i < 18 then col (683+(i-13)) else lit 0
  | .inner => col (1834+i)
  | .outer => if i < 12 then col (2049+i) else if i = 12 then lit 1481462611
    else if i = 13 then pp 60 else if i = 14 then col 1829
    else if i < 19 then col (1830+(i-15)) else lit 0

def state (s : OwnerSite) (e : Inputs) : St := fun i => (s.lane i).eval e

private theorem fromLane (s : OwnerSite) (e : Inputs) (j i : Nat)
    (ok : (s.lane j).matches i = true) : s.state e j = nodeValue e i :=
  (Pattern.value ok e).symm

end OwnerSite

private def checkNode (i : Nat) (op : Op) [Decidable (earlierRefs i op)] : Bool :=
  decide (i < air.nodes.size ∧ instruction i = op ∧ earlierRefs i op)
private theorem value (e : Inputs) (i : Nat) (op : Op) [Decidable (earlierRefs i op)]
    (ok : checkNode i op = true) : evalOp e (nodeValue e) op = nodeValue e i := by
  obtain ⟨hi,hop,refs⟩ := of_decide_eq_true ok
  exact (node_eq e hi hop refs).symm

private theorem fromCell (e : Inputs) (i j : Nat)
    (ok : checkNode i (.main false (3759+j)) = true) : cell e j = nodeValue e i := by
  simpa [evalOp,cell] using value e i _ ok
private theorem fromConst (e : Inputs) (i k : Nat) (ok : checkNode i (.lit k) = true) :
    (k : K) = nodeValue e i := value e i _ ok
private theorem fromAdd (e : Inputs) (i l r : Nat) (x y : K)
    (ok : checkNode i (.add l r) = true)
    (a : x = nodeValue e l) (b : y = nodeValue e r) : x+y = nodeValue e i := by
  rw [a,b]; exact value e i _ ok
private theorem fromMul (e : Inputs) (i l r : Nat) (x y : K)
    (ok : checkNode i (.mul l r) = true)
    (a : x = nodeValue e l) (b : y = nodeValue e r) : x*y = nodeValue e i := by
  rw [a,b]; exact value e i _ ok
/-- The 215 defining equations at one signature permutation site evaluate to zero. -/
def Window (e : Inputs) (start : Nat) : Prop :=
  ∀ k, decide (start ≤ k ∧ k < start+215) = true → nodeValue e (root k) = 0

private theorem fromRoot (e : Inputs) (start : Nat) (h : Window e start) (slot l r : Nat) (x y : K)
    (ok : checkNode (root slot) (.sub l r) = true) (hk : decide (start ≤ slot ∧ slot < start+215) = true)
    (a : x = nodeValue e l) (b : y = nodeValue e r) : x = y := by
  have ⟨hi,hop,refs⟩ := of_decide_eq_true ok
  have z := h slot hk
  rw [node_eq e hi hop refs] at z
  exact a.trans ((sub_eq_zero.mp z).trans b.symm)

open Lean Elab Tactic

private def permText : String := include_str "../../extracted/poseidon2_perm_equations.txt"

private inductive NodeKey where
  | column (j : Nat) | prep (j : Nat) | literal (v : Nat) | add (l r : Nat) | mul (l r : Nat)
  deriving BEq, Hashable

private def instructionKey : Op → Option NodeKey
  | .main false j => some (.column j)
  | .fixed false j => some (.prep j)
  | .lit j => some (.literal j)
  | .add l r => some (.add l r)
  | .mul l r => some (.mul l r)
  | _ => none

private def locateLane (get : NodeKey → TacticM Nat) : Pattern → TacticM Nat
  | .op v => do
    let some key := instructionKey v | throwError "unsupported permutation input"
    get key
  | .add a b => do get (.add (← locateLane get a) (← locateLane get b))
  | .mul a b => do get (.mul (← locateLane get a) (← locateLane get b))
  | _ => throwError "unsupported permutation input"

private def projectSite (e h : Expr) (base left right slot : Nat) (scalar : Bool := false)
    (owner : Option (OwnerSite × Expr) := none) : TacticM Unit := do
  let cellFn := mkApp (mkConst ``cell) e
  let state := match owner with
    | some (_,s) => mkApp2 (mkConst ``OwnerSite.state) s e
    | none => mkApp3 (mkConst (if scalar then ``scalarInput else ``input)) e (mkNatLit left) (mkNatLit right)
  let args := #[cellFn,mkNatLit base,state]
  let ok := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let mut lookup : Std.HashMap NodeKey Nat := {}
  for i in [:air.nodes.size] do
    if let some k := instructionKey (instruction i) then lookup := lookup.insert k i
  let getNode (k : NodeKey) : TacticM Nat := do
    let some i := lookup[k]? | throwError "raw permutation instruction absent from compact AIR"
    pure i
  let number (s : String) : TacticM Nat := do
    let some v := s.toNat? | throwError "invalid raw permutation number: {s}"
    pure v
  let rawNode (i : Nat) := mkAppN (mkConst (.str (``Specie.Gen.GenPermRaw.RawPermBlock).getPrefix s!"r{i}")) args
  let mut nodes : Array (Nat × Expr) := #[]
  let mut equations := #[]
  for line in permText.trimAsciiEnd.toString.splitOn "\n" do
    let fields := (line.splitOn " ").toArray
    let id := fields[0]!
    if id.startsWith "n" && fields.size == 4 then
      let op := fields[2]!
      let operand := fields[3]!
      let ix ← number operand
      unless id == s!"n{nodes.size}" do throwError "invalid raw node {id}"
      if let some (site,s) := owner.filter (fun _ => op == "in") then
        let i ← locateLane getNode (site.lane ix)
        nodes := nodes.push (i,mkAppN (mkConst ``OwnerSite.fromLane) #[s,e,mkNatLit ix,mkNatLit i,ok])
      else if op == "const" || (scalar && op == "in" && ix > 12) then
        let ix := if op == "const" then ix else 0
        let i ← getNode (.literal ix)
        nodes := nodes.push (i,mkAppN (mkConst ``fromConst) #[e,mkNatLit i,mkNatLit ix,ok])
      else
        unless op == "cell" || op == "in" && ix < 24 do throwError "invalid raw node {line}"
        let j := if op == "cell" then base+ix else if ix < 12 then left+ix else right+(ix-12)
        let i ← getNode (.column (3759+j))
        nodes := nodes.push (i,mkAppN (mkConst ``fromCell) #[e,mkNatLit i,mkNatLit j,ok])
    else if id.startsWith "n" && fields.size == 5 then
      let op := fields[2]!
      let l := fields[3]!
      let r := fields[4]!
      unless id == s!"n{nodes.size}" && (op == "add" || op == "mul") do throwError "invalid raw node {line}"
      let a ← number l
      let b ← number r
      unless a < nodes.size && b < nodes.size do throwError "forward reference in {line}"
      let (il,pl) := nodes[a]!
      let (ir,pr) := nodes[b]!
      let i ← getNode (if op == "add" then .add il ir else .mul il ir)
      let head := if op == "add" then ``fromAdd else ``fromMul
      nodes := nodes.push (i,mkAppN (mkConst head) #[e,mkNatLit i,mkNatLit il,mkNatLit ir,rawNode a,rawNode b,ok,pl,pr])
    else if id == "eq" && fields.size == 3 then
      let col := fields[1]!
      let id := fields[2]!
      let j ← number col
      unless j == equations.size do throwError "out-of-order raw equation {line}"
      let v ← number (id.drop 1).toString
      unless id.startsWith "n" && v < nodes.size do throwError "unknown assertion operand {id}"
      let (il,pl) := nodes[v]!
      let ir ← getNode (.column (3759+base+j))
      let rhs := mkApp cellFn (mkNatLit (base+j))
      let pr := mkAppN (mkConst ``fromCell) #[e,mkNatLit ir,mkNatLit (base+j),ok]
      equations := equations.push (mkAppN (mkConst ``fromRoot)
        #[e,mkNatLit slot,h,mkNatLit (slot+j),mkNatLit il,mkNatLit ir,rawNode v,rhs,ok,ok,pl,pr])
    else unless line.startsWith "#" || line.startsWith "out " || line.isEmpty do throwError "invalid raw record {line}"
  unless equations.size == 215 do throwError "incomplete raw permutation"
  let goal ← getMainGoal
  goal.assign (mkAppN (mkConst ``Specie.Gen.GenPermRaw.RawPermBlock.mk) (args ++ equations))
  replaceMainGoal []

elab "project_fold_site " ev:ident sat:ident base:num left:num right:num slot:num : tactic => do
  projectSite (mkFVar (← getFVarId ev)) (mkFVar (← getFVarId sat))
    base.getNat left.getNat right.getNat slot.getNat

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem messageBlock_of_window (e : Inputs) (h : Window e 4225) :
    Specie.Gen.GenPermRaw.RawPermBlock (cell e) 1372 (input e 1360 1336) := by
  project_fold_site e h 1372 1360 1336 4225

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem rootBlock_of_window (e : Inputs) (h : Window e 5014) :
    Specie.Gen.GenPermRaw.RawPermBlock (cell e) 2300 (input e 2288 2264) := by
  project_fold_site e h 2300 2288 2264 5014

elab "project_sponge_site " ev:ident sat:ident : tactic => do
  projectSite (mkFVar (← getFVarId ev)) (mkFVar (← getFVarId sat)) 1145 1133 1131 4010 true

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem spongeBlock_of_window (e : Inputs) (h : Window e 4010) :
    Specie.Gen.GenPermRaw.RawPermBlock (cell e) 1145 (scalarInput e 1133 1131) := by
  project_sponge_site e h

elab "project_owner_site " ev:ident sat:ident kind:ident : tactic => do
  let sites : List (String × OwnerSite) := [("chain0",.chain0),("chain1",.chain1),("chain2",.chain2),
    ("ends",.ends),("pk",.pk),("inner",.inner),("outer",.outer)]
  let some (_,s) := sites.find? (fun (name,_) => name == kind.getId.toString)
    | throwError "unknown owner site {kind}"
  let id := Name.str ``OwnerSite kind.getId.toString
  projectSite (mkFVar (← getFVarId ev)) (mkFVar (← getFVarId sat)) s.base 0 0 s.slot false (some (s,mkConst id))

private theorem window_of_sat (h : RetainedSat e) (bound : start+215 ≤ air.roots.size) : Window e start := by
  intro k hk
  have limits := of_decide_eq_true hk
  have small : k < air.roots.size := by omega
  exact asserted_eq_zero h small rfl (CompactSignatureSupport.root_bound k small)

/-- Under retained satisfaction, the message-fold site holds a valid permutation block. -/
theorem messageBlock (e : Inputs) (h : RetainedSat e) :
    Specie.Gen.GenPermRaw.RawPermBlock (cell e) 1372 (input e 1360 1336) :=
  messageBlock_of_window e (window_of_sat h (by decide))

/-- Under retained satisfaction, the root-fold site holds a valid permutation block. -/
theorem rootBlock (e : Inputs) (h : RetainedSat e) :
    Specie.Gen.GenPermRaw.RawPermBlock (cell e) 2300 (input e 2288 2264) :=
  rootBlock_of_window e (window_of_sat h (by decide))

end Specie.Block.CompactPermProjection
