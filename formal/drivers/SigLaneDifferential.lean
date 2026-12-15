import Specie.Machines.SigLanes
import Specie.Machines.Poseidon2Spec

/-!
Differential driver for the signature-lane columns.
It reads the fixture `extracted/sig_lane_fixture.tsv`, computes every signature-lane cell the Lean
model defines, and prints the nonzero cells as `row, name, value` lines. They are sorted by row and
then by lane name as a string, the order of the Rust test's BTreeMap in
`prover/validity/tests/sig_lane_differential.rs`, which compares them with the real trace builder.
The Poseidon2 compression is evaluated on arrays so that `lean --run` terminates.
-/

open Specie.Machines.SigLanes Specie.Protocol.SigVerifyInst

open Specie.Poseidon2 in
/-- Poseidon2 state as an array, so limb reads do not recompute the permutation. -/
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
/-- Compression of two words with both operands read into arrays once. -/
@[noinline] def PZM (a b : Specie.Machines.LockAuth.Word) : Specie.Machines.LockAuth.Word :=
  let aa : Array Int := Array.ofFn (fun i : Fin 12 => a i)
  let bb : Array Int := Array.ofFn (fun i : Fin 12 => b i)
  wordOf (permArr (fun j => if j < 12 then ((aa.getD j 0 : Int) : K) else ((bb.getD (j - 12) 0 : Int) : K)))

/-- One hash-fold step carried out on arrays rather than function-valued words. -/
def PZA (acc : Array Int) (x : Int) : Array Int :=
  let a : Specie.Machines.LockAuth.Word := fun i => acc.getD i.val 0
  let w := PZM a (Specie.Machines.MsgLane.single x)
  Array.ofFn (fun i : Fin 12 => w i)

def msgArr (s : SigWitness) : Array Int := s.words.foldl PZA (Array.replicate 12 0)

def readFixture : IO SigWitness := do
  let ls ← IO.FS.lines "extracted/sig_lane_fixture.tsv"
  let mut tbl : Std.HashMap (String × Nat) Int := {}
  for l in ls do
    match l.splitOn "\t" with
    | [t, i, v] => tbl := tbl.insert (t, i.toNat!) v.toInt!
    | _ => pure ()
  let g := fun (t : String) (i : Nat) => tbl.getD (t, i) 0
  let word : String → Nat → Specie.Machines.LockAuth.Word := fun t i => fun k => g t (i * 12 + k.val)
  let dg := fun i => g "DIGIT" i
  return { words := (List.range 16).map (fun j => Specie.Machines.WotsPacking.pk dg (8 * j) 8)
           digits := dg
           sigma := fun i => word "SIGMA" i
           kp := fun k => g "KP" k.val
           sibs := fun k => word "SIB" k.val
           kpx := fun k => g "KPX" k.val
           leafIndex := g "IDX" 0 }

def main : IO UInt32 := do
  let sw ← readFixture
  let sigs := [sw]
  let rows := 512
  let seg : Nat → Specie.Protocol.ExecLink.OpSpec := fun op =>
    ⟨op, 0, 0, Specie.Machines.LockAuth.ZERO, Specie.Machines.LockAuth.ZERO, 0⟩
  let ss := [seg 1, seg 0, seg 1]
  let mut cells : Array (Nat × String × Int) := #[]
  let add := fun (cells : Array (Nat × String × Int)) (r : Nat) (n : String) (v : Int) =>
    if v == 0 then cells else cells.push (r, n, v)
  for r in List.range rows do
    for i in List.range 12 do
      cells := add cells r s!"MB_A0_{i}" (mbA0 sigs r i)
      cells := add cells r s!"XM_SIB_{i}" (xmSib sigs r i)
    if r % 32 == 0 then
      if (ss[r / 32]?.map (·.op)) == some 0 then
        let m := msgArr (sigs.getD (delIdx ss (r / 32)) dummySig)
        for i in List.range 12 do
          cells := add cells r s!"MSG_{i}" (m.getD i 0)
    cells := add cells r "MB_D0" (if mbD0 sigs r then 1 else 0)
    cells := add cells r "MB_D1" (if mbD1 sigs r then 1 else 0)
    for i in List.range 5 do
      cells := add cells r s!"MB_KPW_{i}" (mbKPW sigs r i)
    cells := add cells r "MB_IS_REAL" (if isReal sigs r then 1 else 0)
    cells := add cells r "XM_BIT" (if xmBit sigs r then 1 else 0)
    cells := add cells r "XM_PIDX" (xmPidx sigs r)
    cells := add cells r "XM_GIDX" (xmGidx sigs r)
    for i in List.range 4 do
      cells := add cells r s!"XM_KPX_{i}" (xmKpx sigs r i)
  let sorted := cells.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1))
  let out ← IO.getStdout
  for (r, n, v) in sorted do
    out.putStr s!"{r}\t{n}\t{v}\n"
  return 0
