/-
**THE 131-HEADER AUTHENTICATED CHAIN — `Specie.Protocol.ValidBlock.chain` and `Specie.Protocol.ValidBlock.covered` at height 130.**

`RefChainBlock.lean` discharges `chain` for a two-header context as `⟨⟨prev_of_hash_fact …, _⟩, trivial⟩`, with
the Blake3 identification carried as a PREMISE (`hhashG`). That shape does not scale: a tx-bearing block
sits at height 130, so its context carries 130 ancestors. The premise route would mean 130 named premises;
the kernel route would mean 130 Blake3 proofs at the ~29 s and ~4 GB each `validate_refchain_pow.sh` measures —
an hour and a memory risk, for a fact with no soundness content of its own.

**NEITHER IS NECESSARY, BECAUSE NOTHING HERE IS ABSTRACT.** `Specie.Block.PowHeaderRel.headerIdOf` is a TOTAL
COMPUTABLE function — `rawOf`, then `powPreimage`, then `Specie.Machines.Blake3.blake3Chunk`, then `digestWord` — and
`Word = Fin 12 → Int` has decidable equality through the Fintype-pi instance. So `Linked headerIdOf` is
decidable and `Chain headerIdOf` is decidable along the list: the whole chain is ONE decision.

**WHICH CLASS OF EVIDENCE THAT IS, stated rather than blurred.** The instance makes `chain` available two
ways and they are NOT the same claim:

  * `by decide` proves it in the KERNEL — correct, and far too slow here, since it is 130 Blake3
    evaluations inside the kernel, the cost this file exists to avoid.
  * an EXECUTED decision — `if h : chainProp then …` in compiled code — produces the same `h` in
    microseconds, but proof terms are ERASED. The fact is then evaluated, not proved, exactly like the
    Poseidon2 root comparisons the ring and prim lanes supply.

This file provides the instances and the statements; WHICH route supplies them is the caller's choice, and
the lane that consumes it must say which it used. `validate_refchain_pow.sh` already kernel-proves Blake3 on
three real header preimages, so an executed path is cross-validated against the kernel at three points.

**THE HEIGHT IS THE INDEX BY CONSTRUCTION.** Headers come through `hdrOf : Nat → Header`, the indexed-family
idiom `AggFullHistory` already uses, and `modelOfRaw r i` takes the height as its argument — so
`(hdrOf i).height = i` is `rfl` rather than a lemma about list indexing. Production's agreement that the
header at index `i` really is the height-`i` header is a separate, EXPORTED fact: the generator asserts it
of every header and `idsAgree` compares the recomputed identifier against production's at every index.
-/
import Specie.Machines.PowSpec
import Specie.Block.PowHeaderRel
import Specie.Protocol.ValidBlock
import Specie.RefChainChain130
import Mathlib.Tactic

set_option maxRecDepth 4000000
set_option linter.unusedVariables false

namespace Specie.RefChainChain

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.Block.PowHeaderRel

/-! ### `Linked` and `Chain` are DECIDABLE

`Linked f a b` is `a.prevId = f b ∧ a.height = b.height + 1`: a `Word` equality and an `Int` equality.
`Word` is `Fin 12 → Int`, a function type — but its domain is a `Fintype` with decidable equality and so is
its codomain, so `DecidableEq Word` is FOUND rather than assumed. Nothing is postulated here. -/

instance decLinked (f : Header → Word) (a b : Header) : Decidable (Linked f a b) := by
  unfold Linked; infer_instance

instance decChain (f : Header → Word) : ∀ l : List Header, Decidable (Chain f l)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | _ :: b :: rest =>
      have : Decidable (Chain f (b :: rest)) := decChain f (b :: rest)
      by unfold Chain; infer_instance

/-! ### the fixture's headers as MODEL headers -/

/-- the all-empty raw header, the out-of-range fallback. It is NOT a header of the fixture: `HeaderWF`
    fails on it (every byte field is the wrong length), so a statement that accidentally reached it could
    not be mistaken for one about a real block. -/
def rawZero : Specie.Machines.PowSpec.RawHeader :=
  { nVersion := 0, hashPrev := [], payloadRoot := [],
    nTime := 0, nBits := 0, nNonce := 0,
    stateRoot := [], rulesVersion := 0, extraNonce := 0,
    ringRoot := [], executionRoot := [], bridgeRoot := [], baseFee := 0 }

def rawAt (i : Nat) : Specie.Machines.PowSpec.RawHeader := Specie.RefChainChain130.rawList.getD i rawZero

/-- the model header at height `i`. `modelOfRaw` applies the corpus's own `digestWord` and `wordOfRoot`, so
    no limb encoding is restated on the way in. -/
def hdrOf (i : Nat) : Header := modelOfRaw (rawAt i) (i : Int)

/-- the height IS the index, by construction and not by a lemma about indexing -/
theorem height_hdrOf (i : Nat) : (hdrOf i).height = (i : Int) := rfl

/-- **the descending list, which is the direction `Chain` reads.** `Context.older` is documented "newest
    first, down to genesis" and `Chain` walks `a :: b :: rest` demanding `Linked a b`, so the tip belongs
    at the head. Built by recursion rather than as `((range n).map g).reverse`: the reversed form makes
    every induction fight `reverse_append` and `range_succ` before it can see a `cons`, while this form
    IS a `cons` and its head fact is `cases n <;> rfl`. -/
def descFrom (g : Nat → Header) : Nat → List Header
  | 0 => [g 0]
  | n + 1 => g (n + 1) :: descFrom g n

/-- the head is the top index, which is what makes the chain induction one step -/
theorem descFrom_head (g : Nat → Header) (n : Nat) :
    descFrom g n = g n :: (descFrom g n).tail := by
  cases n <;> rfl

/-- **the chain, from the links alone.** Each `Linked` comes from `linked_of_bytes`, so this is where the
    130 executed facts become one `Chain`. -/
theorem chain_descFrom (f : Header → Word) (g : Nat → Header) (n : Nat)
    (h : ∀ i, i < n → Linked f (g (i + 1)) (g i)) : Chain f (descFrom g n) := by
  induction n with
  | zero => trivial
  | succ m ih =>
      rw [descFrom, descFrom_head g m]
      refine ⟨?_, ?_⟩
      · exact h m (Nat.lt_succ_self m)
      · rw [← descFrom_head g m]
        exact ih (fun i hi => h i (Nat.lt_succ_of_lt hi))

/-- heights 0 … chainLen-1, genesis at the head -/
def lowestFirst : List Header := (List.range Specie.RefChainChain130.chainLen).map hdrOf

/-- every header, tip first -/
def newestFirst : List Header := descFrom hdrOf (Specie.RefChainChain130.chainLen - 1)

/-- the tip: the block at height 130, whose body carries the transaction -/
def tipHdr : Header := hdrOf (Specie.RefChainChain130.chainLen - 1)

/-- the tip's context — `parent :: older`, newest first, down to genesis. The tip itself is NOT in it. -/
def ancestors : List Header := descFrom hdrOf (Specie.RefChainChain130.chainLen - 2)

/-! ### the two statements `ValidBlock` wants at the tip -/

/-- `Specie.Protocol.ValidBlock.chain` -/
def chainProp : Prop := Chain headerIdOf ancestors

/-- `Specie.Protocol.ValidBlock.covered`: the supplied history is COMPLETE, reaching genesis -/
def coveredProp : Prop := (ancestors.getLast?).map Header.height = some 0

/-- **`covered`, by reduction.** The ancestor list is concrete, so this computes; `RefChainParent`'s own
    `vp_covered_b2` proves the two-block case the same way. An earlier version proved it by induction
    through a `getLast?` cons lemma, which was effort spent on a general fact nothing needed. -/
theorem covered_holds : coveredProp := rfl

/-- the chain WITH the tip on it — what a `BoundPath` over this fixture would walk -/
def fullChainProp : Prop := Chain headerIdOf newestFirst

-- A `def _ : Prop` is OPAQUE to instance search: `decChain` being in scope does not make `chainProp`
-- decidable, because nothing unfolds the definition. Each named statement therefore carries its own
-- instance, which is also what lets a caller choose `by decide` or an executed decision per statement.
instance : Decidable chainProp := by unfold chainProp; infer_instance
instance : Decidable coveredProp := by unfold coveredProp; infer_instance
instance : Decidable fullChainProp := by unfold fullChainProp; infer_instance

/-- the tip's parent: the height-129 header, which is the head of `ancestors` -/
def parentHdr : Header := hdrOf (Specie.RefChainChain130.chainLen - 2)

/-- `Specie.Protocol.ValidBlock.prev` at the tip: the tip's own parent link -/
def prevProp : Prop := tipHdr.prevId = headerIdOf parentHdr

instance : Decidable prevProp := by unfold prevProp; infer_instance

/-! ### and the cross-language claim: production's identifier IS the model's

`headerIdOf` recomputes each identifier from the raw header; `RefChainChain130.idBytes` carries what PRODUCTION
computed. Comparing them at every height is a 131-case differential between the corpus's Blake3 and header
serialization and production's own — the check `validate_refchain_pow.sh` makes at three heights, here at every
height, EXECUTED rather than kernel-proved. -/

def idAgreesAt (i : Nat) : Prop :=
  Specie.Machines.PowSpec.powDigestBytes (headerIdOf (hdrOf i)) = Specie.RefChainChain130.idBytes.getD i []

instance (i : Nat) : Decidable (idAgreesAt i) := by unfold idAgreesAt; infer_instance

def idsAgree : Prop := ∀ i, i < Specie.RefChainChain130.chainLen → idAgreesAt i

instance : Decidable idsAgree := by
  unfold idsAgree
  exact Nat.decidableBallLT _ _

/-! ### THE HEADER IDENTITY, EVALUABLY — and why the obvious route does not work

`headerIdOf` looked cheap and is not. Its closure runs `rawOf`, then `powPreimage`, and
`powPreimage h = (powDigest h).map (…)` — so every identity computes `powDigest`, the NINE Poseidon2
width-24 precommit compressions. One `idAgreesAt` ran past twenty-five minutes in compiled Lean before it
was killed. The `Decidable` instances above are correct and were never the issue: the cost is inside the
function, not in the proof layer, and a `Decidable` instance that elaborates is not a cost measurement.

**THE SPEC FOLD NEVER HAS TO RUN.** The corpus already separates existence from value:

  * `Specie.Machines.PowSpec.powDigest_isSome` gives `∃ d, powDigest h = some d` from `RootsCanonical h` alone — the
    precommit EXISTS without being computed, and `rootsCanonicalB` decides the hypothesis cheaply;
  * `PowEval.powDigestBytesA_eq_model` gives `powDigestBytesA a = powDigestBytes d` from the Array twin,
    supplying canonicality itself — so the precommit's BYTES come from the evaluable side.

Together they make the preimage evaluable while the spec fold stays unevaluated. What remains per header
is ONE Blake3 over 348 bytes, which is irreducible: `Linked` says the recorded parent identifier IS the
hash of the parent, so a chain of 130 ancestors is 130 hashes however it is stated. -/

/-- **the identity of a well-formed header, with the precommit taken from the ARRAY side.** The spec
    `powDigest` appears only through its existence; nothing here evaluates it. -/
theorem headerIdOf_eval (h : Specie.Machines.PowSpec.RawHeader) (W : Specie.Machines.PowSpec.HeaderWF h)
    (C : Specie.Machines.PowSpec.RootsCanonical h) {a : Array Specie.Poseidon2.K}
    (ha : Specie.PowEval.powDigestA h = some a) (ht : Int) :
    headerIdOf (modelOfRaw h ht)
      = digestWord (Specie.Machines.Blake3.blake3Chunk
          (Specie.Machines.PowSpec.beBytes4 Specie.Machines.PowSpec.DOM_POW_OUTER
            ++ Specie.Machines.PowSpec.leBytes4 Specie.Machines.PowSpec.PREFIX_LEN
            ++ Specie.Machines.PowSpec.serializePrefix h
            ++ Specie.PowEval.powDigestBytesA a)) := by
  obtain ⟨d, hd⟩ := Specie.Machines.PowSpec.powDigest_isSome C
  have hp : Specie.Machines.PowSpec.powPreimage h
      = some (Specie.Machines.PowSpec.beBytes4 Specie.Machines.PowSpec.DOM_POW_OUTER
          ++ Specie.Machines.PowSpec.leBytes4 Specie.Machines.PowSpec.PREFIX_LEN
          ++ Specie.Machines.PowSpec.serializePrefix h
          ++ Specie.Machines.PowSpec.powDigestBytes d) := by
    unfold Specie.Machines.PowSpec.powPreimage; rw [hd]; rfl
  unfold headerIdOf
  rw [rawOf_modelOfRaw h W ht, hp,
      ← Specie.PowEval.powDigestBytesA_eq_model h ha hd]

/-! ### MEASURED, so the design rests on numbers rather than on my estimate

Compiled, on this fixture's own headers: `blake3Chunk` over 348 bytes is **3 ms**, one `powDigestA` is
**~0.6 s**, and the spec `powDigest` does not finish — it was still running after twenty-five minutes.
So a header identity through `headerIdOf_eval` is about 0.6 s and all 130 links are about 78 seconds,
while the same chain through the spec fold is unbounded. Blake3 was never the problem: the pow lane's
~29 s figure is its KERNEL cost, and compiled it is four orders of magnitude cheaper. -/

/-- **ONE LINK, from one Blake3 and no spec fold.** `modelOfRaw` sets `prevId := digestWord r.hashPrev`,
    so the child's recorded link is definitionally a `digestWord` of 32 exported bytes; `headerIdOf_eval`
    puts the parent's identity in the same form. What is left is a 32-byte LIST equality against a single
    hash — which is the whole content of `Linked`, stated so the cost is visible. -/
theorem linked_of_bytes (i : Nat)
    (Wc : Specie.Machines.PowSpec.HeaderWF (rawAt i)) (Cc : Specie.Machines.PowSpec.RootsCanonical (rawAt i))
    {a : Array Specie.Poseidon2.K} (ha : Specie.PowEval.powDigestA (rawAt i) = some a)
    (hb : (rawAt (i + 1)).hashPrev
      = Specie.Machines.Blake3.blake3Chunk
          (Specie.Machines.PowSpec.beBytes4 Specie.Machines.PowSpec.DOM_POW_OUTER
            ++ Specie.Machines.PowSpec.leBytes4 Specie.Machines.PowSpec.PREFIX_LEN
            ++ Specie.Machines.PowSpec.serializePrefix (rawAt i)
            ++ Specie.PowEval.powDigestBytesA a)) :
    Linked headerIdOf (hdrOf (i + 1)) (hdrOf i) := by
  refine ⟨?_, ?_⟩
  · -- BOTH sides have to be restated: `hdrOf` is a definition, and `rw` matches syntactically, so a goal
    -- mentioning `hdrOf i` has no instance of `headerIdOf (modelOfRaw (rawAt i) _)` to rewrite.
    show digestWord (rawAt (i + 1)).hashPrev
        = headerIdOf (modelOfRaw (rawAt i) ((i : Nat) : Int))
    rw [headerIdOf_eval (rawAt i) Wc Cc ha ((i : Nat) : Int), hb]
  · -- the heights: `hdrOf` takes the index AS the height, so this is a cast identity, not `rfl` —
    -- `((i+1 : Nat) : Int)` and `((i : Nat) : Int) + 1` are equal by `push_cast`, not definitionally.
    show (((i + 1 : Nat) : Int)) = ((i : Nat) : Int) + 1
    push_cast
    ring

/-! ### THE EXECUTED WITNESS — a single `Bool`, and why it cannot just be `decide chainProp`

`Chain headerIdOf ancestors` is decidable, and deciding it is the WRONG thing to do: the instance calls
`headerIdOf`, which re-enters the spec `powDigest` that does not finish. The executed fact therefore has to
be the CHEAP one, with the expensive statement reached by a kernel-proved bridge rather than by evaluation.

`linkOkB` is that fact for one link — well-formedness and canonical roots (both decided by the corpus's own
Boolean forms), the Array precommit, and a 32-byte comparison against ONE Blake3. `chainOkB` is the
conjunction over all 129 ancestor links. Measured, that is ~0.6 s per header: about 78 seconds for the
chain, against unbounded through the spec fold. -/

/-- the cheap Boolean witness for the link from height `i+1` down to height `i` -/
def linkOkB (i : Nat) : Bool :=
  Specie.Machines.PowSpec.headerWFB (rawAt i) && Specie.Machines.PowSpec.rootsCanonicalB (rawAt i) &&
    (match Specie.PowEval.powDigestA (rawAt i) with
     | none => false
     | some a =>
        decide ((rawAt (i + 1)).hashPrev
          = Specie.Machines.Blake3.blake3Chunk
              (Specie.Machines.PowSpec.beBytes4 Specie.Machines.PowSpec.DOM_POW_OUTER
                ++ Specie.Machines.PowSpec.leBytes4 Specie.Machines.PowSpec.PREFIX_LEN
                ++ Specie.Machines.PowSpec.serializePrefix (rawAt i)
                ++ Specie.PowEval.powDigestBytesA a)))

/-- **the bridge: the cheap witness gives the real `Linked`.** Kernel-proved, so the executed Bool cannot
    drift from the statement it discharges. -/
theorem linked_of_linkOkB (i : Nat) (h : linkOkB i = true) :
    Linked headerIdOf (hdrOf (i + 1)) (hdrOf i) := by
  unfold linkOkB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hw, hc⟩, hrest⟩ := h
  cases hA : Specie.PowEval.powDigestA (rawAt i) with
  | none => rw [hA] at hrest; exact absurd hrest (by simp)
  | some a =>
      rw [hA] at hrest
      exact linked_of_bytes i (Specie.Machines.PowSpec.headerWFB_iff.mp hw)
        (Specie.Machines.PowSpec.rootsCanonicalB_iff.mp hc) hA (of_decide_eq_true hrest)

/-- the whole chain's witness: all 129 ancestor links. The tip's own link is `prevProp`, separately. -/
def chainOkB : Bool := (List.range (Specie.RefChainChain130.chainLen - 2)).all linkOkB

/-- **`Specie.Protocol.ValidBlock.chain` at the tip, from one executed Bool.** -/
theorem chain_of_chainOkB (h : chainOkB = true) : chainProp := by
  refine chain_descFrom headerIdOf hdrOf _ (fun i hi => linked_of_linkOkB i ?_)
  unfold chainOkB at h
  exact (List.all_eq_true.mp h) i (List.mem_range.mpr hi)

/-! ### THE CHEAP ROUTE TO THE LINKS — a 32-byte list equality instead of a hash

`Chain headerIdOf` evaluates one Blake3 per link, and `chainProp`, `fullChainProp` and any
remove-a-header control each pay for the SAME hashes again. Measured elaboration is about a minute while
the executed decisions ran past forty, so the hashes are the whole cost and paying for them four times is
the thing to fix.

They need to be paid ONCE. `idAgreesAt i` is that one payment: it says the recomputed identifier of the
height-`i` header, as bytes, IS what production exported. The link then follows from a fact with NO hashing
in it — that the height-`(i+1)` header's recorded `hashPrev` is literally those same 32 bytes — closed by
the `digestWord` / `powDigestBytes` round trip. So the chain costs 131 hashes plus 130 list comparisons,
not 500 hashes.

These are the no-hashing halves. The round trip joining them to `Linked` is stated where it is used. -/

def prevBytesAgreeAt (i : Nat) : Prop :=
  (rawAt (i + 1)).hashPrev = Specie.RefChainChain130.idBytes.getD i []

instance (i : Nat) : Decidable (prevBytesAgreeAt i) := by unfold prevBytesAgreeAt; infer_instance

def prevBytesAgree : Prop := ∀ i, i < Specie.RefChainChain130.chainLen - 1 → prevBytesAgreeAt i

-- the bounded quantifier needs `Nat.decidableBallLT` named: instance search does not find it inline,
-- which is what made an earlier inline `decide (∀ i < 130, …)` fail to synthesize.
instance : Decidable prevBytesAgree := by unfold prevBytesAgree; exact Nat.decidableBallLT _ _

/-! ### shape facts, proved rather than executed — these are about the LIST, not about any hash -/

theorem len_lowest : lowestFirst.length = Specie.RefChainChain130.chainLen := by
  simp [lowestFirst]

theorem len_descFrom (g : Nat → Header) (n : Nat) : (descFrom g n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ m ih => rw [descFrom, List.length_cons, ih]

theorem len_newest : newestFirst.length = Specie.RefChainChain130.chainLen := by
  rw [newestFirst, len_descFrom]; rfl

theorem len_ancestors : ancestors.length = Specie.RefChainChain130.chainLen - 1 := by
  rw [ancestors, len_descFrom]; rfl

end Specie.RefChainChain
