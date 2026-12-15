/-!
Checks the fold value of the proof of work, and states what kind of evidence that check is.
The proof-of-work stage reduces to one equality per block: `powDigestBytes d` equals the exported
48 bytes, for the `d` produced by the model's eight Poseidon2 compressions. This file settles it.
Proved: `PowEval.powDigestBytesA_eq_model` shows the array evaluator's bytes equal the model fold's.
Executed: the array evaluator is run (`lake env lean --run`, Lean's evaluator, not the kernel)
and its bytes are compared with the export. A kernel `decide` over the fold does not terminate,
so this run is not a kernel-checked equality and reports under its own marker.
Each `*_powValid_of_executed_fold` theorem has exactly one hypothesis, the executed one.
Discrimination controls fold each header with a wrong seed, two transposed words and a dropped
word; each result must differ from the exported precommit.
-/

namespace Specie.RefChainPowTwin

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec
open Specie.PermEval Specie.DigEval Specie.PowEval
open Specie.RefChainChainFixture Specie.RefChainNative


/-- The array fold evaluator yields a result for all three fixture headers. -/
theorem fold_evaluator_available :
    (powDigestA gRaw).isSome ∧ (powDigestA b1Raw).isSome ∧ (powDigestA b2Raw).isSome := by decide


/-- An executed array-fold result licenses the corresponding model-fold bytes equation. -/
theorem licensed {r : RawHeader} {a : Array Specie.Poseidon2.K} {d : Word}
    (ha : powDigestA r = some a) (hd : powDigest r = some d) {dig : List Nat}
    (hexec : powDigestBytesA a = dig) : powDigestBytes d = dig := by
  rw [← hexec]
  exact (powDigestBytesA_eq_model r ha hd).symm


/-- `powValid` for any header from the executed fold equation plus kernel-checked facts. -/
theorem powValid_of_executed_fold {r : RawHeader} {idb dig : List Nat} (W : HeaderWF r)
    (hav : (powDigestA r).isSome) (hdv : (powDigest r).isSome)
    (ht : targetOfNBits r.nBits = some (2 ^ 232))
    (hmeet : meetsTarget (leToNat idb) (2 ^ 232))
    (hblake : Specie.Machines.Blake3.blake3Chunk
        (beBytes4 DOM_POW_OUTER ++ leBytes4 PREFIX_LEN ++ serializePrefix r ++ dig) = idb)
    (hexec : ∀ a, powDigestA r = some a → powDigestBytesA a = dig) :
    powValid realBlake3 r := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hav
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hdv
  exact Specie.RefChainPowStage.powValid_of_precommit_bytes W ht hmeet d hd
    (licensed ha hd (hexec a ha)) hblake

/-- Block 1's proof of work, with the executed fold as its only hypothesis. -/
theorem b1_powValid_of_executed_fold
    (hexec : ∀ a, powDigestA b1Raw = some a → powDigestBytesA a = b1Dig) :
    powValid realBlake3 b1Raw :=
  powValid_of_executed_fold b1Raw_wf fold_evaluator_available.2.1
    Specie.RefChainPowStage.precommit_available.2.1 nbits_decodes_to_max_target.2.1
    exported_ids_meet_the_target.1
    (by rw [Specie.RefChainPowStage.preimages_are_constructed.2.1]; exact Specie.RefChainPowStage.b1_blake3)
    hexec

/-- Block 2's proof of work, with the executed fold as its only hypothesis. -/
theorem b2_powValid_of_executed_fold
    (hexec : ∀ a, powDigestA b2Raw = some a → powDigestBytesA a = b2Dig) :
    powValid realBlake3 b2Raw :=
  powValid_of_executed_fold b2Raw_wf fold_evaluator_available.2.2
    Specie.RefChainPowStage.precommit_available.2.2 nbits_decodes_to_max_target.2.2
    exported_ids_meet_the_target.2
    (by rw [Specie.RefChainPowStage.preimages_are_constructed.2.2]; exact Specie.RefChainPowStage.b2_blake3)
    hexec


def digA (r : RawHeader) : List Nat := ((powDigestA r).map powDigestBytesA).getD []

def digBadSeed (r : RawHeader) : List Nat :=
  match powWords r with
  | some (_ :: w2 :: rest) => powDigestBytesA ((rest.map toA12).foldl pzA (toA12 w2))
  | _ => []

def digSwapped (r : RawHeader) : List Nat :=
  match powWords r with
  | some (w :: a :: b :: rest) => powDigestBytesA (((b :: a :: rest).map toA12).foldl pzA (toA12 w))
  | _ => []

def digSkipped (r : RawHeader) : List Nat :=
  match powWords r with
  | some (w :: _ :: rest) => powDigestBytesA ((rest.map toA12).foldl pzA (toA12 w))
  | _ => []

private def agree (name : String) (got want : List Nat) : IO Nat :=
  if got == want then do IO.println s!"  ok    {name}"; pure 0
  else do IO.println s!"  FAIL  {name}: got {got} want {want}"; pure 1

private def differ (name : String) (got want : List Nat) : IO Nat :=
  if got != want then do IO.println s!"  ok    {name}"; pure 0
  else do IO.println s!"  FAIL  {name}: INDISTINGUISHABLE from the exported precommit"; pure 1

def twinMain : IO Unit := do
  let mut bad := 0
  for (n, r, want) in [("genesis", gRaw, genesisDig), ("b1", b1Raw, b1Dig), ("b2", b2Raw, b2Dig)] do
    bad := bad + (← agree s!"fold {n}: the array fold's BYTES are the exported precommit" (digA r) want)
    bad := bad + (← differ s!"discrimination {n}/badseed: a wrong seed DIFFERS" (digBadSeed r) want)
    bad := bad + (← differ s!"discrimination {n}/swapped: a transposition DIFFERS" (digSwapped r) want)
    bad := bad + (← differ s!"discrimination {n}/skipped: a dropped word DIFFERS" (digSkipped r) want)
  if bad == 0 then
    IO.println "TWIN: GREEN -- EXECUTED (Lean's evaluator, not the kernel), licensed by the PROVED"
    IO.println "             PowEval.powDigestBytesA_eq_model. This is not a kernel-checked equality."
  else
    IO.println s!"TWIN: RED -- {bad} comparison(s) failed"

end Specie.RefChainPowTwin

def main : IO Unit := Specie.RefChainPowTwin.twinMain
