import Specie.Block.CompactInputWords
/-!
Replays a signed-spend fixture exported by the Rust prover test against the Lean compact model.
The opening example checks that the modeled block witness reads the first owner twice and the
second owner after the lock tail, at the three expected physical rows. The executable reads a
one-group trace, checks every honest row, rebuilds the signature columns from their raw inputs
and compares them cell by cell, then mutates single cells (selectors, digests, path links, word
packing, sponge holds) and requires that the specific equation guarding each cell rejects it.
This ties the Lean signature construction to the bytes the real prover produces.
-/

open Specie.Block.CompactDigestBinding (groupItems deleteItems itemCol offset)
open Specie.Block.CompactSpongeWitness (SignatureData inputRow buildRow advanceState)
open Specie.Block.CompactWordWitness (Words)
open Specie.Block.CompactPathWitness (Address)
open Specie.Block.CompactDigestWitness Specie.Block.CompactSignature
open Specie.Block.CompactSignatureWiring Specie.Block.CompactSignatureConstruction
open Specie.Poseidon2 Specie.Block.CompactSoundness

open Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Block.CompactDeleteOrder
  Specie.Block.CompactBlockWitness Specie.Block.CompactInputWords Specie.Machines.SigState
  Specie.Block.CompactLedger in
example (H : Prim) (a b : Coin) (opening : MintOpening) (rel : Release)
    (rest : SelData) (wired : Nat → Nat → St) (pub : Nat → Int) (extra : Matrix 2048) :
    let lock : Tx Unit := ⟨.lock 1 opening a.owner,[⟨a,17,()⟩,⟨a,9,()⟩],[⟨a,2⟩],0,0⟩
    let spend : Tx Unit := ⟨.spend,[⟨b,11,()⟩],[⟨b,3⟩],0,0⟩
    let body : Body Unit := ⟨[a],[lock,spend],[rel],[(a.owner,4)],[]⟩
    let w := wideWitness H body 32 0 0 0 rest wired pub (fun _ => 0) 12 5 extra
    let t := trace w (classFixed 12 32 5) (fun j => (pub j : K))
    deletionSegments (segSpecsOf H body) = [2,3,6] ∧
    ((wireInputSpecs H body).map fun s => (s.txi,s.slot)) = [(1,17),(1,9),(2,11)] ∧
    (∀ g, ((List.range 5).filter (groupsForBody body g).active) = [0,1,2]) ∧
    [ownerAt t 64,ownerAt t 96,ownerAt t 192] = [fieldWord a.owner,fieldWord a.owner,fieldWord b.owner] := by
  intro lock spend body w t
  refine ⟨rfl,rfl,fun _ => rfl,?_⟩
  exact owner_inputs H body 32 0 0 0 rest wired pub (fun _ => 0) 12 5 extra (by decide)
    (by change 9 ≤ 12; decide) (by decide)

private def fixtureWords (compact : Array (Array K)) : IO Words := do
  let values := fun w : Fin 16 => (compact[8*w.val+7]!)[4890]!.val
  if h : ∀ w, values w < 65536 then return fun w => ⟨values w,h w⟩
  else throw <| IO.userError "packed WOTS word exceeds 16 bits"

/-- Replays the one-group signed-spend fixture exported by the Rust test. -/
def main (args : List String) : IO Unit := do
  let (path, address) : String × Address ← match args with
    | [path] => pure (path, ⟨0,fun _ => 0⟩)
    | [path,"nonzero"] => pure (path, ⟨0xa55a,fun i => (i.val+1 : Nat)⟩)
    | _ => throw <| IO.userError "expected a fixture path and optionally nonzero for the nonzero XMSS address"
  let text ← IO.FS.readFile path
  let lines := (text.trimAsciiEnd.toString.splitOn "\n").toArray
  unless lines.size == 513 do throw <| IO.userError "wrong row count"
  let parse (line : String) : Array K := (line.splitOn " ").toArray.map fun s => (s.toNat! : K)
  let pi := parse lines[0]!
  let fixed := (lines.extract 1 257).map parse
  let compact := (lines.extract 257 513).map parse
  let get (a : Array (Array K)) (n : Fin 256) (j : Nat) : K := (a[n.val]!)[j]!
  unless pi.size == 166 && compact.all (fun r => r.size == 6274) && fixed.all (fun r => r.size == 63) do
    throw <| IO.userError "unexpected trace width"
  let inputs := fun (n : Fin 256) => rowInputs false (get compact) (get fixed) (fun j => pi[j]!) n
  for i in [:256] do
    let n : Fin 256 := ⟨i % 256, Nat.mod_lt _ (by decide)⟩
    unless checkRetained (inputs n) do throw <| IO.userError s!"honest row {i} rejected"
  let key := fun (i : Fin 5) => (compact[0]!)[4442+i.val]!
  let words ← fixtureWords compact
  let groupWords : Specie.Block.CompactWordWitness.Groups := ⟨1,(· == 0),(fun _ => address),(fun _ => words),(fun _ => key)⟩
  let g := groupWords.toEnds
  let digits := g.digits 0
  let data : SignatureData :=
    ⟨fun _ i j => (compact[i.val]!)[3759+j.val]!,
     fun _ level j => (compact[133+level.val]!)[5574+j.val]!⟩
  let mut rebuilt := #[]
  let mut st := Specie.Block.CompactSpongeWitness.initial
  for i in [:256] do
    let row := compact[i]!
    let src := inputRow (fun _ => 17) g.count data i
    let fx := fun j => (fixed[i]!)[j]!
    let filled := buildRow src fx groupWords i st
    -- Perturb every constructed cell, including honest zeros: the rebuild must use only raw
    -- signature inputs (signed chain inputs and authentication siblings), never supplied values.
    let perturbed := fun c =>
      if c < 6215 || (8018 ≤ c && c < 8030) then src c else row[3759+(c-6203)]! + 1
    unless buildRow perturbed fx groupWords i st == filled do
      throw <| IO.userError s!"signature reconstruction used a supplied intermediate value on row {i}"
    for j in [:2515] do
      unless filled[j]! == row[3759+j]! do
        throw <| IO.userError s!"signature reconstruction disagrees at row {i}, column {3759+j}"
    rebuilt := rebuilt.push filled
    st := advanceState st groupWords i fx filled
    for s in [Side.owner,.message] do
      if i == bindRow 1 s then
        for d in List.finRange 12 do
          unless limb st.inner.ends.inner.digests s d == pi[digest s+d]! do
            throw <| IO.userError s!"final digest mismatch at public input {digest s+d}"
  let batch : Matrix 256 := fun r j => (rebuilt[r.val]!)[j-6203]!
  let wide := Specie.Block.CompactWide.matrix (get compact) (get fixed) (fun j => pi[j]!)
  for side in [Side.owner,.message] do
    let expected := (deleteItems wide (get fixed) (fun j => pi[j]!) side).map List.ofFn
    let inputs := fun (a : Matrix 256) => (groupItems a side g.active g.count).map List.ofFn
    unless expected.length == 1 && inputs batch == expected do
      throw <| IO.userError "real signature and active deletion fold different input words"
    for i in [:12] do
      let changed : Matrix 256 := fun r j =>
        if r.val == offset side && j == 6203+itemCol side+i then batch r j + 1 else batch r j
      if inputs changed == expected then throw <| IO.userError "changed group input matched the deletion"
    unless (groupItems batch side (fun _ => false) g.count).isEmpty do
      throw <| IO.userError "an inactive signature group entered the fold"
  let bad := compact.modify 0 (fun r => r.set! 719 2)
  if checkRetained (rowInputs false (get bad) (get fixed) (fun j => pi[j]!) 0) then
    throw <| IO.userError "changed bridge selector accepted"
  let wideSource := fun (n : Fin 256) j =>
    if j < 6203 then (17 : K) else get compact n (3759+(j-6203))
  let sourceInputs := fun n => rowInputs true wideSource (get fixed) (fun j => pi[j]!) n
  for i in [:256] do
    let n : Fin 256 := ⟨i % 256, Nat.mod_lt _ (by decide)⟩
    unless checkRange (sourceInputs n) 2638 2640 do
      throw <| IO.userError s!"signature source rejected on row {i}"
  unless checkRange (rowInputs false (get bad) (get fixed) (fun j => pi[j]!) 0) 2638 2640 do
    throw <| IO.userError "signature checks read the poisoned block selector"
  for base in [54, 78] do
    for limb in [:12] do
      let changed := pi.modify (base + limb) (· + 1)
      if checkRetained (rowInputs false (get compact) (get fixed) (fun j => changed[j]!) 255) then
        throw <| IO.userError s!"changed digest limb {base + limb} accepted"
  let atSlot := fun e slot => nodeValue e (Specie.Block.CompactRetainedProgram.root slot)
  for (base, step, row, slot) in [(54,4,148,5233), (78,7,127,4451)] do
    for limb in [:12] do
      let changed := pi.modify (base + limb) (· + 1)
      let e := rowInputs false (get compact) (get fixed) (fun j => changed[j]!) row
      if atSlot e (slot + step*limb) == 0 then
        throw <| IO.userError s!"signature bind accepted changed public limb {base + limb}"
  for (row, value, slot) in [(0,2,3942), (1,0,3943)] do
    let changed := compact.modify row (fun r => r.set! (3759+1802) value)
    let e := rowInputs false (get changed) (get fixed) (fun j => pi[j]!) 0
    if checkRange e 2638 2640 then throw <| IO.userError s!"signature checks accepted changed flag on row {row}"
    unless checkRange e 0 2638 do throw <| IO.userError s!"block checks read changed signature flag on row {row}"
    if atSlot e slot == 0 then throw <| IO.userError s!"changed real-group flag accepted by slot {slot}"
  let checkSlot := fun (atRow changedRow : Fin 256) col slot (edit : K → K) => do
    let changed := compact.modify changedRow.val (fun cells => cells.modify col edit)
    let e := rowInputs false (get changed) (get fixed) (fun j => pi[j]!) atRow
    if atSlot e slot == 0 then throw <| IO.userError s!"signature slot {slot} accepted changed column {col}"
  for i in [:12] do
    checkSlot 0 0 (4892+i) (4445+7*i) (· + 1)
    for word in List.finRange 16 do
      checkSlot ⟨8*word.val+7,by omega⟩ ⟨8*word.val+8,by omega⟩ (4892+i) (4446+7*i) (· + 1)
      checkSlot ⟨8*word.val+6,by omega⟩ ⟨8*word.val+7,by omega⟩ (4892+i) (4447+7*i) (· + 1)
  for word in List.finRange 16 do
    let start : Fin 256 := ⟨8*word.val,by omega⟩
    let last : Fin 256 := ⟨8*word.val+7,by omega⟩
    checkSlot start start 4889 4440 (· + 1)
    checkSlot last last 4890 4009 (· + 1)
    checkSlot ⟨8*word.val+6,by omega⟩ last 4889 4441 (· + 1)
  checkSlot 0 0 4891 4442 (· + 1)
  for r in List.finRange 5 do
    checkSlot ⟨127+r.val,by omega⟩ ⟨128+r.val,by omega⟩ 4891 4443 (· + 1)
  checkSlot 132 132 4891 4444 (· + 1)
  for i in [:12] do
    checkSlot 0 0 (4662+i) (3951+5*i) (· + 1)
    checkSlot 132 133 (4662+i) (3952+5*i) (· + 1)
    checkSlot 133 134 (4662+i) (3953+5*i) (· + 1)
  for i in [:5] do
    checkSlot 0 1 (4442+i) (3944+i) (· + 1)
    checkSlot 131 132 (4442+i) (3944+i) (· + 1)
  for i in [:12] do
    checkSlot 0 1 (4430+i) (3949+5*i) (· + 1)
    checkSlot 131 132 (4430+i) (3950+5*i) (· + 1)
  checkSlot 0 0 4416 3283 (fun _ => 2)
  checkSlot 0 0 4417 3284 (fun _ => 2)
  for d in List.finRange 4 do
    let some r := (List.finRange 133).find? (fun i => digits i == d)
      | throw <| IO.userError s!"fixture does not exercise WOTS digit {d.val}"
    let n : Fin 256 := ⟨r.val,by omega⟩
    for i in [:12] do
      checkSlot n n (4418+i) (3285+i) (· + 1)
  checkSlot 133 133 5586 4529 (fun _ => 2)
  checkSlot 133 133 5587 4996 (· + 1)
  checkSlot 133 134 5587 4997 (· + 1)
  checkSlot 148 148 5588 5229 (· + 1)
  for i in [:12] do
    checkSlot 133 133 (5593+i) (4530+2*i) (· + 1)
    checkSlot 133 133 (5605+i) (4531+2*i) (· + 1)
  for i in [:4] do
    checkSlot 133 134 (5589+i) (5010+i) (· + 1)
  for i in [:12] do
    checkSlot 132 133 (5562+i) (4984+i) (· + 1)
    for level in List.finRange 15 do
      checkSlot ⟨133+level,by omega⟩ ⟨134+level,by omega⟩ (5562+i) (4998+i) (· + 1)
  for (base,slot,row) in ([(1372,4225,127), (2300,5014,148)] : List (Nat × Nat × Fin 256)) do
    for offset in [0,96,118,191,202,214] do
      let col := 3759 + base + offset
      let changed := compact.modify row.val (fun cells => cells.modify col (· + 1))
      let e := rowInputs false (get changed) (get fixed) (fun j => pi[j]!) row
      if atSlot e (slot+offset) == 0 then throw <| IO.userError s!"permutation slot {slot+offset} accepted changed cell {col}"
  IO.println "WOTS bits and endpoints, XMSS nodes, address, child order, both digest folds and eleven signature windows reconstructed on 256 rows. All 396 message-sponge, 55 word/checksum, 36 ends-set, 34 group-key and endpoint-fold, 50 WOTS, 32 address and 192 node-link mutations rejected. Both ordered fold inputs matched the active deletion, all 24 input-limb changes were detected, and all 24 final public limbs matched. Honest rows and relocated signature rows accepted. Block selector, all 24 block and signature digest limbs, both real-group flags and 12 signature permutation cell mutations rejected."
