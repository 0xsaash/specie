import Specie.Machines.WitnessSel
import Specie.Machines.Poseidon2Spec
import Specie.Machines.WitnessFold

/-!
Differential test driver for the witness-selector and fold lanes.
Run with `lean --run`, it prints one tab-separated row per (fixture, row, lane, value) for small
spend, lock and register block bodies, so the output can be compared with the values the
Rust-side witness generator produces for the same fixtures.
The lanes are the operation-selector columns (ISACT, DEL, INS, MAT, SLOCKW, ...) and, for three
commit-row fixtures, the fold-row limbs (INO, SIB, RPSIB).
The Poseidon2 compression is re-implemented over arrays (PZM) because the spec's function-valued
words recompute the permutation on every limb read, which does not finish under `lean --run`.
-/

open Specie.Protocol Specie.Machines.WitnessSel Specie.Protocol.ExecLink Specie.Machines.LockAuth

namespace WitnessLaneDifferential

def coin : Coin := ⟨0, ZERO, ZERO⟩
def input (version : Nat) : Input Unit :=
  ⟨{ coin with amount := if version = 3 then 210084 else 0 }, 0, ()⟩
def output : Output := ⟨coin, 1⟩
def opening : MintOpening := ⟨ZERO, 0, ZERO, ZERO⟩
def params : RegParams := ⟨ZERO, ZERO, ZERO, ZERO, ZERO⟩

def kind : Nat → Kind
  | 1 => .spend
  | 2 => .lock 0 opening ZERO
  | _ => .register ZERO params

def body (version : Nat) : Body Unit :=
  { coinbase := [{ coin with amount := if version = 3 then 84 else 0 }, coin]
    txs := [{ kind := kind version, inputs := [input version], outputs := [output], feeMax := 0, expiry := 0 }]
    releases := [], matured := [], words := [] }

def spec (op txi slot : Nat) : OpSpec := ⟨op, txi, slot, ZERO, ZERO, 0⟩

def specs (version : Nat) : List OpSpec :=
  [spec 1 0 0, spec 1 0 0, spec 0 1 0, spec 1 1 1] ++
    (if version = 2 then [spec 3 1 2] else if version = 3 then [spec 5 1 2] else [])

def versionFlag (version : Nat) (ss : List OpSpec) (r wanted : Nat) : Bool :=
  decide (txVersionOf ss 4 (body version) r = some wanted)

def value (version : Nat) (ss : List OpSpec) (r : Nat) (lane : String) : Nat :=
  let op := otOf ss 4 r
  let b : Bool := match lane with
    | "ISACT" => op.isSome
    | "DEL" => decide (op = some 0)
    | "INS" => decide (op = some 1 ∨ op = some 4)
    | "MAT" => decide (op = some 2)
    | "SLOCKW" => decide (op = some 3)
    | "SRELW" => decide (op = some 4)
    | "SREGW" => decide (op = some 5)
    | "SLKTX" => versionFlag version ss r 2
    | "SRGTX" => versionFlag version ss r 3
    | "SCB2" => decide (r / 4 = 1 ∧ 2 ≤ (body version).coinbase.length)
    | "SLO_SEG" => sloOf (fun q => versionFlag version ss q 2)
        (fun q => versionFlag version ss q 3) ss 4 r
    | "BIT" => slotBit ss 4 r
    | "HOSTW" => hostAt ss 4 r
    | "HASNEXT" => hasNextAt ss 4 r
    | _ => false
  if lane = "STXEW" then Int.toNat (stxewAt ss 4 r) else if b then 1 else 0

def lanes : List String :=
  ["ISACT", "DEL", "INS", "MAT", "SLOCKW", "SRELW", "SREGW", "SLKTX", "SRGTX",
   "SCB2", "SLO_SEG", "BIT", "HOSTW", "HASNEXT", "STXEW"]

open Specie.Poseidon2 in
/-- Reads a 24-limb permutation state into an array once, so later reads do not recompute it. -/
def toArr (s : St) : Array K := Array.ofFn (fun i : Fin 24 => s i.val)
open Specie.Poseidon2 in
@[noinline] def ofArr (v : Array K) : St := fun i => v.getD i 0
open Specie.Poseidon2 in
def begA (x : St) : Nat → Array K
  | 0 => toArr (extLin x)
  | k + 1 => toArr (fullRound (begC k) (ofArr (begA x k)))
open Specie.Poseidon2 in
def partA (x : St) : Nat → Array K
  | 0 => begA x 4
  | k + 1 => toArr (partRound (partC k) (ofArr (partA x k)))
open Specie.Poseidon2 in
def endA (x : St) : Nat → Array K
  | 0 => partA x 23
  | k + 1 => toArr (fullRound (endC k) (ofArr (endA x k)))
open Specie.Poseidon2 in
def permArr (x : St) : Array K := endA x 4
open Specie.Poseidon2 in
@[noinline] def wordOf (v : Array K) : Specie.Machines.LockAuth.Word := fun i => ((v.getD i.val 0).val : Int)
open Specie.Poseidon2 in
/-- Poseidon2 compression that reads both operands into arrays once, to stay evaluable. -/
@[noinline] def PZM (a b : Specie.Machines.LockAuth.Word) : Specie.Machines.LockAuth.Word :=
  let aa : Array Int := Array.ofFn (fun i : Fin 12 => a i)
  let bb : Array Int := Array.ofFn (fun i : Fin 12 => b i)
  wordOf (permArr (fun j => if j < 12 then ((aa.getD j 0 : Int) : K) else ((bb.getD (j - 12) 0 : Int) : K)))

def Hz : Prim :=
  { P := PZM, txMessage := id, emission := fun _ => 0, realizedFee := fun _ _ => 0,
    secFee := fun _ _ => 0, vsize := fun _ _ _ => 0, baseFeeNext := fun _ _ _ => 0,
    blockLoad := fun _ _ _ _ _ _ => 0, blockCapacityLoad := fun _ _ _ _ _ _ _ => 0,
    asertNbits := fun _ _ _ => 0, treeRoot := fun _ => ZERO, coinbaseSalt := fun _ _ => ZERO,
    releaseSalt := id, payloadRoot := fun _ => ZERO, payloadLen := fun _ => 0, payloadBytes := fun _ => 0 }

def wd (base : Int) : Word := Specie.Protocol.w fun i => base + i

/-- Builds a one-transaction body of kind k with distinct nonzero amounts, owners and salts. -/
def inoBodyOf (k : Kind) : Body Unit :=
  { coinbase := [⟨305419896, wd 11, wd 101⟩, ⟨100000, wd 21, wd 201⟩]
    txs := [{ kind := k, inputs := [⟨⟨2000000000, wd 31, wd 301⟩, 0, ()⟩],
              outputs := [⟨⟨1234567, wd 41, wd 401⟩, 1⟩], feeMax := 0, expiry := 0 }]
    releases := [], matured := [], words := [] }

def inoFixtures : List (String × Nat × Body Unit) :=
  [("ino", 4, inoBodyOf .spend),
   ("inolock", 5, inoBodyOf (.lock 777777 ⟨wd 61, 0, wd 71, wd 81⟩ (wd 51))),
   ("inoreg", 5, inoBodyOf (.register (wd 91) params))]

def main : IO Unit := do
  for (name, nseg, body) in inoFixtures do
    let ss := Specie.Machines.WitnessSel.segSpecsOf Hz body
    let c0 := commit Hz ⟨2000000000, wd 31, wd 301⟩
    let st0 : State := fun i => if i = 0 then c0 else ZERO
    for seg in List.range nseg do
      for j in List.range 4 do
        let r := seg * 4 + j
        match (if name = "ino" then Specie.Machines.WitnessFold.foldAt ss 4 r else none) with
        | some (a, d) =>
            let (sw, rw, lw) := Specie.Machines.WitnessFold.foldWords Hz body st0 a seg d
            for l in List.range 2 do
              IO.println s!"{name}\t{r}\tINO{l}\t{Int.toNat (Specie.Machines.WitnessFold.limb lw l)}"
            for l in List.range 12 do
              IO.println s!"{name}\t{r}\tSIB{l}\t{Int.toNat (Specie.Machines.WitnessFold.limb sw l)}"
              IO.println s!"{name}\t{r}\tRPSIB{l}\t{Int.toNat (Specie.Machines.WitnessFold.limb rw l)}"
        | none =>
            if j < 2 then
              for l in List.range 2 do
                IO.println s!"{name}\t{r}\tINO{l}\t{Int.toNat (inoOf Hz body 4 (fun _ _ => 0) r l)}"
  for (name, version) in [("spend", 1), ("lock", 2), ("register", 3)] do
    let ss := specs version
    if hasBlockSlot ss 4 0 || hasBlockSlot ss 4 4 ||
        !hasBlockSlot ss 4 8 || !hasBlockSlot ss 4 12 ||
        hasBlockSlot ss 4 20 then
      throw <| IO.userError s!"{name}: unexpected block-slot classification"
    for r in List.range 32 do
      for lane in lanes do
        if lane != "BIT" || (8 ≤ r && r < 16) then
          IO.println s!"{name}\t{r}\t{lane}\t{value version ss r lane}"

end WitnessLaneDifferential

def main : IO Unit := WitnessLaneDifferential.main
