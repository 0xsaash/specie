import Specie.Block.CompactWordWitness

/-!
Builds the message sponge part of the compact signature witness and proves its equations.
The sponge state (`MACC`) is reset at the end of each 256-row group and absorbs one packed word
where the schedule says so; the supplied sponge columns never influence the constructed trace.
After this step every remaining root of the emitted signature program is discharged, so the
only private signature inputs per group are the WOTS chain values and the XMSS authentication
siblings. The final theorem packs a block witness built from those inputs into a compact matrix.
-/

namespace Specie.Block.CompactSpongeWitness

open Specie.Poseidon2 CompactSoundness CompactRetainedProgram CompactSignature
open CompactDigestWitness CompactPathWitness CompactSignatureConstruction CompactSignatureWiring
open CompactWordWitness (Groups isWordSlot)
open CompactEndsSetWitness (setupSet isEndsSetSlot)
open CompactEndsWitness (isEndsSlot)
open CompactNodeWitness (isNodeSlot)
open CompactWotsWitness (isEndpointSlot)
open Specie.Machines.LayoutJoint

/-- Writes the message sponge state held on entry to the row into the `MACC` columns. -/
def setupSponge (seed : Nat → K) (word : Vector K 12) (j : Nat) : K :=
  if h : 7336 ≤ j ∧ j < 7348 then word[j-7336]'(by omega) else seed j

def advanceSponge (word : Vector K 12) (r : Nat) (fx : Nat → K) (row : Array K) : Vector K 12 :=
  if r%256 = 255 then Vector.replicate 12 0
  else if fx 52 = 1 then Vector.ofFn fun i : Fin 12 => row[1336+i.val]?.getD 0
  else word

structure State where
  inner : CompactEndsSetWitness.State
  word : Vector K 12

def initial : State := ⟨CompactEndsSetWitness.initial,Vector.replicate 12 0⟩

def advanceState (st : State) (g : Groups) (r : Nat) (fx : Nat → K) (row : Array K) : State :=
  ⟨CompactEndsSetWitness.advanceState st.inner g.toEnds r fx row,advanceSponge st.word r fx row⟩

/-- Executes one row, sharing the computed WOTS endpoint across all reads of the row. -/
def buildRow (seed fx : Nat → K) (g : Groups) (r : Nat) (st : State) : Array K :=
  let wordRow := CompactWordWitness.setupWords (setupSponge seed st.word) g r
  let setRow := setupSet wordRow st.inner.word
  let keyRow := CompactEndsWitness.setupEnds setRow st.inner.ends.left g.toEnds r
  let d := CompactWotsWitness.digitAt g.toEnds.count g.toEnds.digits r
  let endpoint := CompactWotsWitness.buildEndpoint keyRow fx d
  let src := CompactNodeWitness.rowSource (CompactWotsWitness.endpointRow endpoint)
    g.toEnds.count g.toEnds.active g.toEnds.address r st.inner.ends.inner
  suffix src fx

def states (seed fixed : Matrix T) (g : Groups) : Nat → State
  | 0 => initial
  | r+1 =>
    let st := states seed fixed g r
    if h : r < T then
      let n : Fin T := ⟨r,h⟩
      advanceState st g r (fixed n) (buildRow (seed n) (fixed n) g r st)
    else st

def seedOf (seed fixed : Matrix T) (g : Groups) : Matrix T := fun r =>
  setupSponge (seed r) (states seed fixed g r.val).word

private theorem setup_eq {a b : Nat → K} (word : Vector K 12)
    (same : ∀ j, (j < 7336 ∨ 7348 ≤ j) → a j = b j) :
    setupSponge a word = setupSponge b word := by
  funext j; unfold setupSponge
  split
  · rfl
  · exact same j (by omega)

theorem seed_independent {a b : Matrix T} (fixed : Matrix T) (g : Groups)
    (same : ∀ r j, (j < 7336 ∨ 7348 ≤ j) → a r j = b r j) :
    seedOf a fixed g = seedOf b fixed g := by
  have eqState (r : Nat) : states a fixed g r = states b fixed g r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      simp only [states,ih]
      split
      · rename_i h; simp only [buildRow,setup_eq _ (same ⟨r,h⟩)]
      · rfl
  funext r
  simp only [seedOf,eqState,setup_eq _ (same r)]

private abbrev words (seed fixed : Matrix T) (g : Groups) :=
  CompactWordWitness.seedOf (seedOf seed fixed g) g

abbrev completed (seed fixed : Matrix T) (g : Groups) :=
  CompactWordWitness.completed (seedOf seed fixed g) fixed g

private theorem inner_eq (seed fixed : Matrix T) (g : Groups) (r : Nat) :
    CompactEndsSetWitness.states (words seed fixed g) fixed g.toEnds r = (states seed fixed g r).inner := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [states,CompactEndsSetWitness.states]
    split <;> simp only [ih,words,CompactWordWitness.seedOf,seedOf,advanceState,buildRow,CompactEndsWitness.rowSource,CompactWotsWitness.prepare]

private theorem read_word (seed fixed : Matrix T) (g : Groups) (r : Fin T) (i : Fin 12) :
    completed seed fixed g r (6203+(1133+i.val)) = (states seed fixed g r.val).word[i] := by
  let src := CompactEndsSetWitness.seedOf (words seed fixed g) fixed g.toEnds
  have keep : ∀ i : Fin 12, slotFor (3759+(1133+i.val)) = none := by decide +kernel
  rw [show completed seed fixed g r _ = _ from CompactEndsWitness.scalar_after_key src fixed g.toEnds r _
    (by omega) (by omega) (keep i)]
  simp [src,CompactEndsSetWitness.seedOf,setupSet,words,CompactWordWitness.seedOf,CompactWordWitness.setupWords,
    seedOf,setupSponge,show ¬(7106≤6203+(1133+i.val) ∧ 6203+(1133+i.val)<7118) by omega,
    show 6203+(1133+i.val)≠7333 by omega,show 6203+(1133+i.val)≠7334 by omega,show 6203+(1133+i.val)≠7335 by omega,
    show 7336≤6203+(1133+i.val) ∧ 6203+(1133+i.val)<7348 by omega,show 6203+(1133+i.val)-7336=i.val by omega]

theorem first_word (seed fixed : Matrix T) (g : Groups) (r : Fin T) (first : r.val%256 = 0)
    (i : Fin 12) : completed seed fixed g r (6203+(1133+i.val)) = 0 := by
  rw [read_word]
  cases n : r.val with
  | zero => simp [states,initial]
  | succ k =>
    have prev : k%256 = 255 := by omega
    have inTrace : k < T := by omega
    simp [states,inTrace,advanceState,advanceSponge,prev]

theorem next_word (seed fixed : Matrix T) (g : Groups) (r : Fin T)
    (lt : r.val+1 < T) (mid : r.val%256 ≠ 255) (i : Fin 12) :
    let a := completed seed fixed g
    a (CompactWide.nextRow r) (6203+(1133+i.val)) =
    if fixed r 52 = 1 then a r (6203+(1336+i.val)) else a r (6203+(1133+i.val)) := by
  intro a
  have n : (CompactWide.nextRow r).val = r.val+1 := Nat.mod_eq_of_lt lt
  have out := CompactEndsSetWitness.computed (words seed fixed g) fixed g.toEnds r (1336+i.val) (by omega)
  simp only [inner_eq,words,CompactWordWitness.seedOf,seedOf] at out
  rw [show a (CompactWide.nextRow r) _ = _ from read_word seed fixed g _ i,
    show a r (6203+(1133+i.val)) = _ from read_word seed fixed g r i,
    ← show _ = a r (6203+(1336+i.val)) from out]
  simp only [n,states,dite_eq_left r.isLt,advanceState,advanceSponge,ite_eq_right mid]
  split <;> simp [buildRow,CompactEndsWitness.rowSource,CompactWotsWitness.prepare]

private inductive Rule where | seed | absorb | hold
private def slot (s : Rule) (i : Fin 12) : Nat :=
  (match s with | .seed => 4445 | .absorb => 4446 | .hold => 4447) + 7*i.val

private def pat (s : Rule) (i : Fin 12) : Pattern :=
  let m := fun o j => Pattern.op (.main o (3759+j))
  let p := fun j => Pattern.op (.fixed false j)
  let old := m false (1133+i.val)
  let nxt := m true (1133+i.val)
  match s with
  | .seed => (p 44).mul old
  | .absorb => (Pattern.op .transition).mul ((p 52).mul (nxt.sub (m false (1336+i.val))))
  | .hold => (Pattern.op .transition).mul ((p 49).mul (nxt.sub old))

set_option maxRecDepth 8192 in
private theorem positions (s : Rule) : ∀ i : Fin 12, (pat s i).atRoot (slot s i) = true := by
  cases s <;> decide +kernel

private theorem equation (seed : Matrix T) (g : Groups) (segs h : Nat) (fits : g.count*256 ≤ T)
    (pi : Nat → K) (r : Fin T) (s : Rule) (i : Fin 12) :
    let fixed := classFixed (T:=T) segs h g.count
    let a := completed seed fixed g
    nodeValue (rowInputs true a fixed pi r) (root (slot s i)) = 0 := by
  intro fixed a
  let e := rowInputs true a fixed pi r
  change nodeValue e _ = 0
  rw [Pattern.value (Bool.and_eq_true_iff.mp (positions s i)).2 e]
  let cur := fun j => (Pattern.op (.main false (3759+j))).eval e
  let nxt := fun j => (Pattern.op (.main true (3759+j))).eval e
  let tr := (Pattern.op .transition).eval e
  have c (j : Nat) : cur j = a r (6203+j) := CompactNodeWitness.signature_main _ _ _ _ _
  have n (j : Nat) : nxt j = a (CompactWide.nextRow r) (6203+j) := CompactEndsWitness.signature_next a fixed pi r j
  have f44 : fixed r 44 = if r.val < g.count*256 ∧ r.val%256=0 then 1 else 0 := by
    simp (config := {decide := true}) [fixed,classFixed,ppAll]
  have f49 : fixed r 49 = if r.val < g.count*256 ∧ r.val%256<128 ∧ r.val%256%8≠7 then 1 else 0 := by
    simp (config := {decide := true}) [fixed,classFixed,ppAll]
  have f52 : fixed r 52 = if r.val < g.count*256 ∧ r.val%256<128 ∧ r.val%256%8=7 then 1 else 0 := by
    simp (config := {decide := true}) [fixed,classFixed,ppAll]
  cases s with
  | seed =>
    change fixed r 44 * cur (1133+i.val) = 0
    rw [c,f44]; split
    · rename_i on; rw [show a r _ = _ from first_word seed fixed g r on.2 i]; simp
    · simp
  | absorb =>
    change tr * (fixed r 52 * (nxt (1133+i.val) - cur (1336+i.val))) = 0
    rw [n,c,f52]; split
    · rename_i on
      rw [show a (CompactWide.nextRow r) _ = _ from next_word seed fixed g r (by omega) (by omega) i]
      simp [f52,on,a]
    · simp
  | hold =>
    change tr * (fixed r 49 * (nxt (1133+i.val) - cur (1133+i.val))) = 0
    rw [n,c,f49]; split
    · rename_i on
      rw [show a (CompactWide.nextRow r) _ = _ from next_word seed fixed g r (by omega) (by omega) i]
      have off : fixed r 52 = 0 := by
        rw [f52,ite_eq_right (by omega)]
      simp (config := {decide := true}) [off,a]
    · simp

private def slots := (List.finRange 12).flatMap fun i => [slot .seed i,slot .absorb i,slot .hold i]

set_option maxRecDepth 8192 in
private theorem covers : ∀ j : Fin 2640,
    !isPermutation (2638+j.val) && !isDigestSlot (2638+j.val) && !isPathSlot (2638+j.val) &&
    !isNodeSlot (2638+j.val) && !isEndpointSlot (2638+j.val) && !isEndsSlot (2638+j.val) &&
    !isEndsSetSlot (2638+j.val) && !isWordSlot (2638+j.val) → slots.contains (2638+j.val) := by
  decide +kernel

/-- Every remaining signature-program root evaluates to zero on the completed witness. -/
theorem remaining_zero (seed : Matrix T) (g : Groups) (segs h : Nat) (fits : g.count*256 ≤ T)
    (pi : Nat → K) (r : Fin T) :
    let fixed := classFixed (T:=T) segs h g.count
    CompactWordWitness.Remaining (rowInputs true (completed seed fixed g) fixed pi r) := by
  intro fixed j a b c d e f g' h'
  have all := covers j (by simp [a,b,c,d,e,f,g',h'])
  simp only [slots,List.contains_iff_mem,List.mem_flatMap,List.mem_cons,List.mem_nil_iff,or_false] at all
  obtain ⟨i,_,eq|eq|eq⟩ := all
  · rw [eq]; exact equation seed g segs h fits pi r .seed i
  · rw [eq]; exact equation seed g segs h fits pi r .absorb i
  · rw [eq]; exact equation seed g segs h fits pi r .hold i

open Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Gen.WitnessBool
open CompactBlockWitness CompactSignaturePreservation

/-- Private signature inputs per group: the WOTS chain values and the XMSS siblings. -/
structure SignatureData where
  chains : Nat → Fin 133 → Fin 12 → K
  siblings : Nat → Fin 16 → Fin 12 → K

def inputRow (block : Nat → K) (count : Nat) (data : SignatureData) (r j : Nat) : K :=
  if j < 6203 then block j
  else if hc : r/256 < count ∧ r%256 < 133 ∧ j < 6215 then
    data.chains (r/256) ⟨r%256,hc.2.1⟩ ⟨j-6203,by omega⟩
  else if hp : r/256 < count ∧ 133 ≤ r%256 ∧ r%256 < 149 ∧ 8018 ≤ j ∧ j < 8030 then
    data.siblings (r/256) ⟨r%256-133,by omega⟩ ⟨j-8018,by omega⟩
  else 0

/-- A satisfying block witness built from signature data packs into a satisfying compact matrix. -/
theorem pack_from_signature_witness (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (segs : Nat) (g : Groups) (data : SignatureData) (blockSeed : Matrix T)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (room : segs*h ≤ T)
    (positive : 0 < g.count) (groupRoom : g.count*256 ≤ T) :
    let fixed := classFixed (T:=T) segs h g.count
    let seed : Matrix T := fun r => inputRow (blockSeed r) g.count data r.val
    let pi := fun j => (pub j : K)
    let extra := completed seed fixed g
    let w := wideWitness H b h pl ld sel rest wired pub gross segs g.count extra
    (∀ n, BlockAssertions (rowInputs true w fixed pi n)) →
    (∀ s (i : Fin 12), updated extra (finalRow s g.count positive groupRoom) s i = pi (digest s+i)) →
    ∃ compact : Matrix T,
      (∀ n, CompactSchedule.FullGates (compact n) (fixed n) (fixed (CompactWide.nextRow n)) pi) ∧
      CompactSat compact fixed pi ∧ CompactWide.matrix compact fixed pi = w := by
  intro fixed seed pi extra w block dig
  apply CompactWordWitness.pack_from_word_witness H b h pl ld sel rest wired pub gross segs g
    (seedOf seed fixed g) hs hcb hh fits room positive groupRoom block dig
  exact remaining_zero seed g segs h groupRoom pi

end Specie.Block.CompactSpongeWitness
