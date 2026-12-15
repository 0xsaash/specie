/-
**TIER 3 GROUNDWORK — A `ValidBlock` AT EVERY HEIGHT, AND THE `Chained` RUN OVER THEM.**

`BoundPath` is NOT the target this fixture can reach. Its constructors demand `V.InnerVerified cfg.vkTag a`
and the `Step*Components` — a real recursive aggregate proof with public inputs — and this chain has no
proof at all. The NATIVE analogue is `Specie.Machines.ChainHistory.Chained`, which needs no proof system: per block the
linkage, a `ValidBlock`, `MAXCB = 2`, non-zero input and release commitments, `Specie.Protocol.SupplyLedger.SpendsAgree`,
and a `StepWork`, then recursion. `chained_append` composes adjacent runs.

**GENESIS IS THE ANCHOR, NOT A VALIDATED BLOCK, AND THAT IS WHY NO RE-MINE IS NEEDED.** `Chained`'s `nil`
constructor anchors anywhere, so a run that records heights 1 to 130 reads genesis only through height 1's
`parent_*` fields, and `g` is not the deployed
genesis block. Genesis could not be a validated block here in any case: it is unmined, and its body carries
NO coinbase output at all — 17 bytes against 73, the difference being exactly one 8-byte amount and one
48-byte owner.

**HEIGHTS 1 TO 128 ARE GENUINELY UNIFORM**, which is what makes 130 instances tractable as one lemma:

  * the same `nBits` (`0x1e010000`) at all 131 headers, so one target and one per-block work value;
  * the same emission (50,000,000) at every height from 1;
  * the same `baseFee` (2) at every header;
  * a 73-byte body: one coinbase output, NOTHING matured, no transactions, no releases.

Nothing matures below 129 because a coinbase deposited at height `h` is popped at `h + 128` and genesis
deposits none, so slot 0 is empty when height 128 pops it. The state is therefore EMPTY throughout heights 1
to 129 — one empty-ladder root, compared against 128 headers, rather than 128 roots.

**WHAT VARIES PER HEIGHT**: the coinbase owner, `nTime`, the nonce, `hashPrev`, and the ring. The ring is
the real cost: 128 depth-7 roots, cheaper early where the ring is sparse and `subR`'s shortcut fires.

**NOTHING HERE RECOMPUTES A COMMITMENT.** The producer exports every height's coinbase commitment and
ASSERTS that each is what the ring entering the tip holds at that height's slot, so the height-to-slot map
(slot 0 is height 128, slot 1 is height 129, slots 2..127 are heights 2..127) is checked in Rust rather
than reconstructed here.
-/

import Specie.Machines.PowSpec
import Specie.Block.PowHeaderRel
import Specie.Protocol.ValidBlock
import Specie.Machines.CoinbaseLink
import Specie.Machines.ChainHistory
import Specie.Machines.Merkle
import Specie.Machines.FieldCollision
import Specie.Block.BodyWireDecode
import Specie.Block.DecodeGate
import Specie.Block.GatedDecode
import Specie.Block.CV2PayloadInst
import Specie.RefChainChain130
import Mathlib.Tactic

set_option maxHeartbeats 2000000

namespace Specie.RefChainUniform

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.Block.PowHeaderRel
open Specie.PermEval Specie.DigEval Specie.BridgeEval Specie.PowEval
open Specie.RingModel (RingM leafOf ringRootM ringStepM ringPopM slotOf)

/-! ### THE PER-HEIGHT DATA -/

/-- the body at height `h`, as the model's words -/
def wordsAt (h : Nat) : List Word :=
  Specie.Block.BodyWireDecode.encodeBodyBytes
    (Specie.RefChainFields.bytesOf (Specie.RefChainChain130.bodyBytesAt h))

/-- height `h`'s coinbase commitment, read from the data — no `PZ` composition is evaluated -/
def cbCommitAt (h : Nat) : Word :=
  Specie.RefChainTip.wOf (Specie.RefChainChain130.cbCommitLimbsAt h)

/-- the ring ENTERING height `h`, built the way the chain builds it: height 1 enters an empty ring, and
    each height pushes its own coinbase into the slot it popped. Defined recursively so `Specie.Protocol.ValidBlock.ring`
    at every height is `ringStepM_next` and never a comparison. -/
def ringAt : Nat → RingM
  | 0 => fun _ => []
  | 1 => fun _ => []
  | h + 1 => Specie.Block.BlockComposition.ringNext 7 (ringAt h) (h : Int) [cbCommitAt h]

/-- **`Specie.Protocol.ValidBlock.ring` at every height from 1, for free.** `ringAt` pins heights 0 and 1 to the empty
    ring, so the recursion — and this step — begin at height 1. At height 0 there is no block to validate:
    genesis is the anchor. -/
theorem ring_step_at (h : Nat) (hh : 1 ≤ h) :
    ringStepM 7 (ringAt h) ((h : Nat) : Int) [cbCommitAt h] (ringAt (h + 1)) := by
  cases h with
  | zero => exact absurd hh (by decide)
  | succ m => exact Specie.Block.BlockComposition.ringStepM_next 7 _ _ _

/-- the state entering every height from 1 to 129: EMPTY, because nothing matures below 129 -/
def stEmpty : State := fun _ => ZERO

theorem stEmpty_off (k : Nat) (h : k ∉ ([] : List Nat)) : stEmpty k = ZERO := rfl

def stEmptyLeafA : Nat → Array Specie.Poseidon2.K := fun k => toA12 (stEmpty k)

theorem stEmptyLeafA_holds (k : Nat) : Holds (stEmptyLeafA k) (stEmpty k) := holds_toA12 _

/-- ONE empty depth-30 ladder, compared against 128 headers rather than recomputed for each -/
def stEmptyRootA : Array Specie.Poseidon2.K := subS stEmptyLeafA [] 30 0

theorem stEmptyRoot_holds :
    Holds stEmptyRootA (Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 stEmpty) :=
  subS_holds stEmptyLeafA_holds stEmpty_off 30 0

/-! ### THE RING ROOT AT A GIVEN HEIGHT — the one real per-height cost

`subR` takes the occupancy list, so the slots that are actually filled entering height `h` have to be
named: slots 1 to `h-1` for `h ≤ 128`, and all 128 from 129. `occAt` is that list, and
`ringAt_empty_off` is what `subR_holds` needs. -/

/-- the slots occupied entering height `h`. Written with `filter` rather than `tail` so membership is
    `List.mem_filter` and `List.mem_range` — two stable lemmas — instead of a `drop`/`getElem?` detour
    through names I would be guessing at. -/
def occAt (h : Nat) : List Nat :=
  if h ≤ 128 then (List.range h).filter (fun k => decide (k ≠ 0)) else List.range 128

def ringLeafA (h : Nat) : Nat → Array Specie.Poseidon2.K := fun k =>
  Specie.RefChainRingTwin.leafArrOf (ringAt h k)

theorem ringLeafA_holds (h k : Nat) :
    Holds (ringLeafA h k) (leafOf Specie.Poseidon2.PZ (ringAt h k)) :=
  Specie.RefChainRingTwin.leafArrOf_holds _

def ringRootAtA (h : Nat) : Array Specie.Poseidon2.K := Specie.RefChainRingTwin.subR (ringLeafA h) (occAt h) 7 0

/-! ### THE RING IS EMPTY OFF ITS OCCUPANCY LIST — the one substantive proof here

`subR_holds` needs "every slot outside the occupancy list has the EMPTY-SLOT leaf `zlW 1`", and for a ring built by
recursion that is an induction: `ringAt H` has pushed heights 1 to `H-1`, each into slot `slotOf 7 j = j % 128`,
so a slot no such height maps to is still empty. The occupancy list is `[1 … H-1]` below 129 and all 128
slots from 129, because by then heights 1 to 128 have covered every slot. -/

theorem slotOf_nat (j : Nat) : slotOf 7 ((j : Nat) : Int) = j % 128 := by
  unfold slotOf RingModel.ringSlots
  omega

/-- `ringAt H k` is empty when no height below `H` maps to slot `k` -/
theorem ringAt_eq_nil (H k : Nat) (hk : ∀ j, 1 ≤ j → j < H → j % 128 ≠ k) : ringAt H k = [] := by
  induction H with
  | zero => rfl
  | succ m ih =>
    match m with
    | 0 => rfl
    | n + 1 =>
      have hne : k ≠ slotOf 7 (((n + 1 : Nat)) : Int) := by
        rw [slotOf_nat]
        exact fun he => hk (n + 1) (by omega) (by omega) he.symm
      show (Specie.Block.BlockComposition.ringNext 7 (ringAt (n + 1)) (((n + 1 : Nat)) : Int)
              [cbCommitAt (n + 1)]) k = []
      simp only [Specie.Block.BlockComposition.ringNext, hne, if_false]
      exact ih (fun j h1 h2 => hk j h1 (by omega))

/-- **what `subR_holds` needs.** Below 129 the occupancy list is `[1 … H-1]` and a slot outside it is either
    0 or at least `H`; from 129 it is all 128 slots and a slot outside it is at least 128, which no
    `% 128` can be. -/
theorem ringAt_empty_off (H : Nat) (hH : H ≤ 130) (k : Nat) (hk : k ∉ occAt H) :
    leafOf Specie.Poseidon2.PZ (ringAt H k) = zlW 1 := by
  rw [ringAt_eq_nil H k ?_]
  · rfl
  intro j h1 h2 he
  unfold occAt at hk
  by_cases hle : H ≤ 128
  · rw [if_pos hle] at hk
    -- below 129 every height is its own slot, so the occupancy list IS `[1 … H-1]`
    have hj : j % 128 = j := Nat.mod_eq_of_lt (by omega)
    rw [hj] at he
    subst he
    exact hk (List.mem_filter.mpr ⟨List.mem_range.mpr h2,
      by simp only [decide_eq_true_eq, ne_eq]; omega⟩)
  · rw [if_neg hle] at hk
    -- from 129 the list is all 128 slots, and `% 128` always lands inside it
    exact hk (List.mem_range.mpr (by omega))

def ringLeafA_at (H : Nat) : Nat → Array Specie.Poseidon2.K := ringLeafA H

theorem ringRootAtA_holds (H : Nat) (hH : H ≤ 130) :
    Holds (ringRootAtA H) (ringRootM 7 Specie.Poseidon2.PZ (ringAt H)) :=
  Specie.RefChainRingTwin.subR_holds (ringLeafA_holds H) (ringAt_empty_off H hH) 7 0

/-! ### THE DECIDABLE BUNDLE PER HEIGHT

Everything about a uniform block that is a computation rather than a construction, as ONE `Bool` so the
driver evaluates one thing per height and the bridge lemma is kernel-proved once. -/

/-- the header-only and body-decidable checks at height `h` -/
def uniformOkB (h : Nat) : Bool :=
  -- the body decodes, and to the uniform shape: one coinbase output, nothing matured, no txs, no releases
  (match Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H (wordsAt h) with
   | none => false
   -- `Tx` and `Release` carry `Word` fields, so `= []` has NO `DecidableEq` instance; `List.isEmpty`
   -- needs none and says the same thing about the shape.
   | some d => decide (d.coinbase.length = 1) && decide (d.maturedSlots = [])
                 && d.txs.isEmpty && d.releases.isEmpty)
  -- the header commits to that body
  && decide (Specie.Block.PowHeaderRel.digestWord (Specie.RefChainChain.rawAt h).payloadRoot
        = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot (wordsAt h))
  -- the state entering AND leaving is the empty ladder, so one root serves both
  && decide (powDigestBytesA stEmptyRootA = (Specie.RefChainChain.rawAt h).stateRoot)
  -- the executed op table is empty, so the header must carry the ZERO fold
  && decide ((Specie.RefChainChain.rawAt h).executionRoot = List.replicate 48 0)

instance (h : Nat) : Decidable (uniformOkB h = true) := by infer_instance

/-! ### THE GENERAL HELPERS A UNIFORM HEIGHT NEEDS

The decidable half of a uniform block is already written: `RefChainBlock129`'s props take the header, the state
and the body as parameters precisely so a second height needs no second copy. What is new here is what
depends on the height being a VARIABLE rather than a literal — `covered` over a `descFrom` of unknown
length, the ZERO execution root, and the body's shape. -/

/-- the oldest header in a descending run is index 0, at every length. `covered` at the tip and at 129 was
    `rfl` because the list was concrete; at a variable height it is this induction. -/
theorem descFrom_getLast (g : Nat → Header) (n : Nat) :
    (Specie.RefChainChain.descFrom g n).getLast? = some (g 0) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      show (g (k + 1 + 1) :: Specie.RefChainChain.descFrom g (k + 1)).getLast? = _
      rw [show Specie.RefChainChain.descFrom g (k + 1)
            = g (k + 1) :: Specie.RefChainChain.descFrom g k from rfl,
          List.getLast?_cons_cons]
      exact ih

/-- **`covered` at any height.** -/
theorem covered_at (h : Nat) :
    ((Specie.RefChainChain.descFrom Specie.RefChainChain.hdrOf h).getLast?).map Header.height = some 0 := by
  rw [descFrom_getLast]
  rfl

/-- an all-ZERO 48-byte root field IS the `ZERO` word, which is what an empty op table folds to -/
theorem wordOfRoot_zero :
    Specie.Block.PowHeaderRel.wordOfRoot (List.replicate 48 0) = ZERO := by
  have h : ∀ j : Fin 12, Specie.Block.PowHeaderRel.wordOfRoot (List.replicate 48 0) j = ZERO j := by decide
  funext i
  exact h i

/-! ### THE UNIFORM BODY AT A HEIGHT

One coinbase output, nothing matured, no transactions, no releases — so every transaction field, every
release field, `no_reuse`, `no_double_write` and `inserts_empty` quantify over nothing, and the state does
not move: `next_state` is the entering state itself. -/

def decAt (h : Nat) : Option (Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :=
  Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H (wordsAt h)

/-- the structured body at height `h`, with nothing matured -/
def bodyAt (h : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Body Specie.Protocol.SigVerifyInst.SigWitness :=
  Specie.RefChainTip.bodyOfDecodedMatured ((h : Nat) : Int) d [] (wordsAt h)

/-- **`next_state` at a uniform height: the state does not move.** No transactions, so `runState _ _ _ 0`
    is the entering state; nothing matured and no releases, so both folds are the identity. -/
theorem uniform_next_state (P : Prim) (h : Nat)
    (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (htx : d.txs = []) (hrel : d.releases = []) (hmat : d.maturedSlots = []) :
    stEmpty
      = ((bodyAt h d).releases.foldl
          (fun s r => State.write s r.slot (commit P (releaseCoin P r)))
          ((bodyAt h d).matured.foldl (fun s m => State.write s m.2 m.1)
            (runState P stEmpty (bodyAt h d).txs (bodyAt h d).txs.length))) := by
  have htx' : (bodyAt h d).txs = [] := by show d.txs = []; exact htx
  have hrel' : (bodyAt h d).releases = [] := by show d.releases = []; exact hrel
  have hmat' : (bodyAt h d).matured = [] := by
    show (List.range d.maturedSlots.length).map _ = []
    rw [hmat]; rfl
  rw [htx', hrel', hmat']
  rfl

/-- **`matured_from_ring` at a uniform height**: both sides are empty — the body matures nothing and the
    slot the height pops has never been filled. -/
theorem uniform_matured_from_ring (h : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hmat : d.maturedSlots = []) (hpop : ringPopM 7 (ringAt h) ((h : Nat) : Int) = []) :
    (bodyAt h d).matured.map (·.1) = ringPopM 7 (ringAt h) ((h : Nat) : Int) := by
  have hmat' : (bodyAt h d).matured = [] := by
    show (List.range d.maturedSlots.length).map _ = []
    rw [hmat]; rfl
  rw [hmat', hpop]
  rfl

/-- the slot a uniform height pops is empty: below 129 it is the height's own slot, which only a LATER
    height fills, and height 128 pops slot 0, which genesis never filled. -/
theorem uniform_pop_empty (h : Nat) (h1 : 1 ≤ h) (h2 : h ≤ 128) :
    ringPopM 7 (ringAt h) ((h : Nat) : Int) = [] := by
  unfold ringPopM
  rw [slotOf_nat]
  refine ringAt_eq_nil h (h % 128) (fun j hj1 hj2 he => ?_)
  -- below 129 every height is its own slot, so `j % 128 = h % 128` forces `j = h`, and `j < h`
  have hjm : j % 128 = j := Nat.mod_eq_of_lt (by omega)
  have hhm : h % 128 = h % 128 := rfl
  rw [hjm] at he
  by_cases hh : h = 128
  · subst hh; omega
  · have : h % 128 = h := Nat.mod_eq_of_lt (by omega)
    rw [this] at he
    omega

/-! ### THE CONTEXT AT A UNIFORM HEIGHT

`Specie.Protocol.ValidBlock.chain` is about `ctx.parent :: ctx.older`, so the context has to be built so that list IS the
ancestor run. Indexing by the PARENT's height `m` — the block is at `m + 1` — avoids `Nat` subtraction and
its edge case at height 1 entirely. -/

/-- a descending run is its own head consed onto its tail, at every length. Both cases are `rfl`: at 0 the
    run is `[g 0]`, and at `k+1` it is already a cons. -/
theorem descFrom_cons (g : Nat → Header) (m : Nat) :
    Specie.RefChainChain.descFrom g m = g m :: (Specie.RefChainChain.descFrom g m).tail := by
  cases m <;> rfl

/-- the context for the block at height `m + 1` -/
def ctxAt (m : Nat) (pb : Body Specie.Protocol.SigVerifyInst.SigWitness) :
    Context Specie.Protocol.SigVerifyInst.SigWitness RingM Specie.Machines.BridgeModel.BridgeM :=
  { parent := Specie.RefChainChain.hdrOf m,
    older := (Specie.RefChainChain.descFrom Specie.RefChainChain.hdrOf m).tail,
    parentBody := pb,
    ring := ringAt (m + 1),
    bridge := Specie.Machines.BridgeModel.genesisBridge }

theorem ctxAt_ancestors (m : Nat) (pb : Body Specie.Protocol.SigVerifyInst.SigWitness) :
    (ctxAt m pb).parent :: (ctxAt m pb).older = Specie.RefChainChain.descFrom Specie.RefChainChain.hdrOf m :=
  (descFrom_cons Specie.RefChainChain.hdrOf m).symm

/-- **`chain` at any height**, from the SAME executed Boolean the tip and 129 use. -/
theorem chain_at (m : Nat) (hm : m ≤ 129) (h : Specie.RefChainChain.chainOkB = true) :
    Chain Specie.Block.PowHeaderRel.headerIdOf (Specie.RefChainChain.descFrom Specie.RefChainChain.hdrOf m) := by
  refine Specie.RefChainChain.chain_descFrom Specie.Block.PowHeaderRel.headerIdOf Specie.RefChainChain.hdrOf m
    (fun i hi => Specie.RefChainChain.linked_of_linkOkB i ?_)
  unfold Specie.RefChainChain.chainOkB at h
  have hlen : Specie.RefChainChain130.chainLen = 131 := rfl
  exact (List.all_eq_true.mp h) i (List.mem_range.mpr (by omega))

/-- **`height`** — `hdrOf` takes the index AS the height, so this is the cast identity -/
theorem height_at (m : Nat) :
    (Specie.RefChainChain.hdrOf (m + 1)).height = (Specie.RefChainChain.hdrOf m).height + 1 := by
  show (((m + 1 : Nat)) : Int) = ((m : Nat) : Int) + 1
  push_cast
  ring

/-- **`prev`** — the first component of the link the chain run already decided -/
theorem prev_at (m : Nat) (h : Specie.RefChainChain.linkOkB m = true) :
    (Specie.RefChainChain.hdrOf (m + 1)).prevId
      = Specie.Block.PowHeaderRel.headerIdOf (Specie.RefChainChain.hdrOf m) :=
  (Specie.RefChainChain.linked_of_linkOkB m h).1

/-! ### THE TWO ROOT INVERSIONS AT A GENERAL HEIGHT

Each is the pattern `RefChainTip` and `RefChainBlock129` use, with the index a variable: an executed byte comparison, then
`wordOfRoot ∘ rootBytes48 = id` on a canonical root. -/

/-- the EMPTY state's root IS header `i`'s field, given the executed comparison. Serves `parent_state` at
    every height from 1 to 129 and `state_root` at every height from 1 to 128 — ONE root, many headers. -/
theorem empty_state_root_at (i : Nat)
    (hexec : powDigestBytesA stEmptyRootA = (Specie.RefChainChain.rawAt i).stateRoot) :
    Specie.RefChainPrim.H.treeRoot stEmpty = (Specie.RefChainChain.hdrOf i).stateRoot := by
  have hb : Specie.Block.PowHeaderRel.rootBytes48
      (Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 stEmpty) = (Specie.RefChainChain.rawAt i).stateRoot := by
    rw [← Specie.RefChainRingTwin.digestBytes_is_rootBytes,
        ← powDigestBytesA_eq stEmptyRoot_holds (Specie.RefChainTip.stateRoot_canon stEmpty), hexec]
  show Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 stEmpty
      = Specie.Block.PowHeaderRel.wordOfRoot (Specie.RefChainChain.rawAt i).stateRoot
  rw [← hb, Specie.RefChainRingTwin.wordOfRoot_rootBytes48
    (Specie.RefChainTip.stateRoot_canonical stEmpty)]

/-- the ring entering height `H` has header `i`'s `ringRoot`, given the executed comparison. Each ring root
    is computed ONCE and serves twice: as `ring_root` of the block below it and `parent_ring` of the block
    above. -/
theorem ring_root_at (H i : Nat) (hH : H ≤ 130)
    (hexec : powDigestBytesA (ringRootAtA H) = (Specie.RefChainChain.rawAt i).ringRoot) :
    ringRootM 7 Specie.Poseidon2.PZ (ringAt H) = (Specie.RefChainChain.hdrOf i).ringRoot := by
  have hb : Specie.Block.PowHeaderRel.rootBytes48
      (ringRootM 7 Specie.Poseidon2.PZ (ringAt H)) = (Specie.RefChainChain.rawAt i).ringRoot := by
    rw [← Specie.RefChainRingTwin.digestBytes_is_rootBytes,
        ← powDigestBytesA_eq (ringRootAtA_holds H hH)
            (Specie.RefChainRingTwin.ringRoot_canon (ringAt H)), hexec]
  show _ = Specie.Block.PowHeaderRel.wordOfRoot (Specie.RefChainChain.rawAt i).ringRoot
  rw [← hb, Specie.RefChainRingTwin.wordOfRoot_rootBytes48
    (Specie.RefChainRingTwin.ringRoot_canonical (ringAt H))]

/-- **`execution_root` at a uniform height**: the op table is EMPTY, so the fold is `ZERO`, and the header
    must carry the all-ZERO field. -/
theorem exec_root_at (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (htx : d.txs = []) (hrel : d.releases = []) (hmat : d.maturedSlots = [])
    (hz : (Specie.RefChainChain.rawAt i).executionRoot = List.replicate 48 0) :
    (Specie.RefChainChain.hdrOf i).executionRoot
      = (opTable Specie.RefChainPrim.H (bodyAt i d)).foldl Specie.RefChainPrim.H.P ZERO := by
  have htx' : (bodyAt i d).txs = [] := by show d.txs = []; exact htx
  have hrel' : (bodyAt i d).releases = [] := by show d.releases = []; exact hrel
  have hmat' : (bodyAt i d).matured = [] := by
    show (List.range d.maturedSlots.length).map _ = []
    rw [hmat]; rfl
  have hops : opTable Specie.RefChainPrim.H (bodyAt i d) = [] := by
    unfold opTable
    rw [htx', hrel', hmat']
    rfl
  rw [hops]
  show Specie.Block.PowHeaderRel.wordOfRoot (Specie.RefChainChain.rawAt i).executionRoot = ZERO
  rw [hz]
  exact wordOfRoot_zero

/-! ### `StepWork`'S ACCUMULATOR, AS AN EXECUTED BOOLEAN

`Specie.Machines.ChainHistory.accChain_one_work` puts a block's work in a SINGLE 16-bit group and needs `w < groupBase`.
This chain's work does not fit: `workFromTarget (2^232) = 2^256 / (2^232 + 1) = 0xFFFFFF`, which is
`[65535, 255]` in groups. So the accumulator here is a genuine limb addition, and it is supplied the way
this corpus supplies every other expensive fact — ONE `Bool` the driver evaluates, ONE kernel-proved bridge
to the real inductive.

The cumulative work over all 130 blocks is 2,181,037,950, which is `[65406, 33279]` — still two groups, so
nothing in this chain ever carries past the second. The lists are padded to the sixteen groups production
uses, which is the width `accChain_replicate_zero` and `accChain_one_work` are written at. -/

/-- the per-limb accumulator check: `is + ws = os` with a carry, each group below `groupBase`, and the
    carry out of each step at most one. `cond = 1`, so the inner term enters unscaled. -/
def accOkB : List Nat → List Nat → List Nat → Nat → Nat → Bool
  | [], [], [], c, c' => decide (c = c')
  | i :: is, w :: ws, o :: os, cin, cout =>
      decide (i < Specie.Machines.WorkSpec.groupBase) && decide (w < Specie.Machines.WorkSpec.groupBase)
      && decide (o < Specie.Machines.WorkSpec.groupBase)
      && decide ((i + w + cin) / Specie.Machines.WorkSpec.groupBase ≤ 1)
      && decide (i + w + cin = o + Specie.Machines.WorkSpec.groupBase * ((i + w + cin) / Specie.Machines.WorkSpec.groupBase))
      && accOkB is ws os ((i + w + cin) / Specie.Machines.WorkSpec.groupBase) cout
  | _, _, _, _, _ => false

/-- **the executed Boolean gives the real `AccChain`.** Kernel-proved, so the arithmetic the driver runs
    cannot drift from the inductive it discharges. -/
theorem accChain_of_accOkB : ∀ (is ws os : List Nat) (cin cout : Nat),
    accOkB is ws os cin cout = true → Specie.Machines.WorkSpec.AccChain 1 is ws os cin cout := by
  intro is
  induction is with
  | nil =>
    intro ws os cin cout h
    match ws, os with
    | [], [] =>
      have hc : cin = cout := by simpa [accOkB] using h
      subst hc
      exact Specie.Machines.WorkSpec.AccChain.nil
    | [], _ :: _ => simp [accOkB] at h
    | _ :: _, [] => simp [accOkB] at h
    | _ :: _, _ :: _ => simp [accOkB] at h
  | cons i is ih =>
    intro ws os cin cout h
    match ws, os with
    | w :: ws, o :: os =>
      simp only [accOkB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hi, hw⟩, ho⟩, hcm⟩, hsp⟩, hrest⟩ := h
      exact Specie.Machines.WorkSpec.AccChain.cons hi hw ho hcm (by omega) (ih _ _ _ _ hrest)
    | [], _ => simp [accOkB] at h
    | _ :: _, [] => simp [accOkB] at h

/-! ### THIS CHAIN'S WORK AND ITS ACCUMULATOR

`nBits` is `0x1e010000` at every one of the 131 headers, so the target and the per-block work are the same
at every height and the accumulator adds the same groups 130 times. -/

/-- the production group width -/
def GROUPS : Nat := 16

/-- this chain's per-block work in groups: `0xFFFFFF` is `[65535, 255]`, padded -/
def workGroups : List Nat := 65535 :: 255 :: List.replicate (GROUPS - 2) 0

/-- the cumulative work entering height `m + 1`, i.e. after `m` blocks -/
def accGroups (m : Nat) : List Nat :=
  let t := m * 16777215
  (t % 65536) :: (t / 65536 % 65536) :: List.replicate (GROUPS - 2) 0

/-- **`StepWork`'s accumulator at any height**, from the executed Boolean -/
theorem acc_at (m : Nat) (h : accOkB (accGroups m) workGroups (accGroups (m + 1)) 0 0 = true) :
    Specie.Machines.WorkSpec.AccChain 1 (accGroups m) workGroups (accGroups (m + 1)) 0 0 :=
  accChain_of_accOkB _ _ _ _ _ h

/-! ### THE BODY-SIDE FIELDS AT A GENERAL HEIGHT

These mirror `RefChainBlock129`'s at 129 with the index a variable. One thing gets SIMPLER rather than harder: at 129 the
body was built at `tipHeightI - 1` while the field read `hdr129.height`, two spellings of the same integer
that needed a `decide` bridge. Here the body is built at `((i : Nat) : Int)` and `hdrOf i` takes the index
AS its height, so the two are the same term and nothing bridges them. -/

theorem payload_at (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hexec : Specie.Block.PowHeaderRel.digestWord (Specie.RefChainChain.rawAt i).payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot (wordsAt i)) :
    (Specie.RefChainChain.hdrOf i).payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot (bodyAt i d).words := by
  show Specie.Block.PowHeaderRel.digestWord (Specie.RefChainChain.rawAt i).payloadRoot = _
  simpa [bodyAt, Specie.RefChainTip.bodyOfDecodedMatured] using hexec

theorem parses_at (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : decAt i = some d) :
    Specie.RefChainTxParse.decodeCTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H
        (Specie.RefChainChain.hdrOf i).rulesVersion (bodyAt i d).words
      = some ((bodyAt i d).coinbase.map (fun c => (c.amount, c.owner)),
              (bodyAt i d).matured.map (·.2), (bodyAt i d).txs, (bodyAt i d).releases) := by
  have hw : (bodyAt i d).words = wordsAt i := rfl
  rw [hw]
  unfold Specie.RefChainTxParse.decodeCTx
  rw [show Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H (wordsAt i)
        = some d from hd]
  simp only [Option.map_some, Specie.CV2.Decoded.projected, bodyAt,
             Specie.RefChainTip.bodyOfDecodedMatured, List.map_map]
  refine congrArg some (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl)))
  · exact (Specie.RefChainTip.map_range_getD d.coinbase (0, ZERO)).symm
  · exact (Specie.RefChainTip.map_range_getD d.maturedSlots 0).symm

theorem cb_count_at (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (h1 : 1 ≤ d.coinbase.length) (h2 : d.coinbase.length ≤ Specie.RefChainPrim.Qprod.MAXCB) :
    1 ≤ (bodyAt i d).coinbase.length
      ∧ (bodyAt i d).coinbase.length ≤ Specie.RefChainPrim.Qprod.MAXCB := by
  simpa [bodyAt, Specie.RefChainTip.bodyOfDecodedMatured] using And.intro h1 h2

/-- **`cb_salt` at a general height, and here it needs NO height bridge.** The body is built at
    `((i : Nat) : Int)` and `hdrOf i` takes the index as its height, so the two spellings `RefChainBlock129` had to
    reconcile with `decide` are one term. -/
theorem cb_salt_at (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    ∀ k, ∀ c ∈ (bodyAt i d).coinbase[k]?,
      c.salt = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).coinbaseSalt
        (Specie.RefChainChain.hdrOf i).height k := by
  intro k c hc
  have hk : k < d.coinbase.length := by
    by_contra hno
    have hnone : (List.range d.coinbase.length)[k]? = none := by
      rw [List.getElem?_eq_none_iff, List.length_range]
      exact Nat.not_lt.mp hno
    simp [bodyAt, Specie.RefChainTip.bodyOfDecodedMatured, List.getElem?_map, hnone] at hc
  have hval : (bodyAt i d).coinbase[k]? = some
      { amount := (d.coinbase.getD k (0, ZERO)).1,
        owner := (d.coinbase.getD k (0, ZERO)).2,
        salt := Specie.RefChainPrim.H.coinbaseSalt ((i : Nat) : Int) k } := by
    simp [bodyAt, Specie.RefChainTip.bodyOfDecodedMatured, List.getElem?_map, List.getElem?_range, hk]
  rw [hval, Option.mem_def, Option.some.injEq] at hc
  subst hc
  rfl

/-- the coinbase coin at height `i`, named so the Array commitment has one subject -/
def cbCoinAt (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Coin :=
  { amount := (d.coinbase.getD 0 (0, ZERO)).1,
    owner := (d.coinbase.getD 0 (0, ZERO)).2,
    salt := Specie.RefChainPrim.H.coinbaseSalt ((i : Nat) : Int) 0 }

theorem bodyAt_coinbase_single (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hone : d.coinbase.length = 1) : (bodyAt i d).coinbase = [cbCoinAt i d] := by
  show (List.range d.coinbase.length).map _ = _
  rw [hone]
  rfl

/-- `cbCommitA_holds_at` concludes about a RECONSTRUCTED record — `{amount := c.amount, owner := c.owner,
    salt := coinbaseSalt h 0}` — and not literally `cbCoinAt i d`, so a later rewrite cannot find its
    pattern. The two are the same term by structure eta, and naming that is what lets the rewrite land. -/
theorem cbCoinAt_eta (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    ({ amount := (cbCoinAt i d).amount, owner := (cbCoinAt i d).owner,
       salt := Specie.RefChainPrim.H.coinbaseSalt ((i : Nat) : Int) 0 } : Coin) = cbCoinAt i d := rfl

def cbLeavesPropAt (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  powDigestBytesA (Specie.RefChainTip.cbCommitA (cbCoinAt i d).amount (cbCoinAt i d).owner ((i : Nat) : Int))
    ≠ List.replicate 48 0

instance (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Decidable (cbLeavesPropAt i d) := by unfold cbLeavesPropAt; infer_instance

theorem cb_leaves_at (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hone : d.coinbase.length = 1) (h : cbLeavesPropAt i d) :
    ∀ c ∈ (bodyAt i d).coinbase, commit Specie.RefChainPrim.H c ≠ ZERO := by
  rw [bodyAt_coinbase_single i d hone]
  intro c hc
  rw [List.mem_singleton] at hc
  subst hc
  intro hz
  apply h
  rw [powDigestBytesA_eq (Specie.RefChainBlock129.cbCommitA_holds_at _ _ ((i : Nat) : Int))
        (fun j => Specie.Machines.FieldCollision.pz_canon _ _ j), cbCoinAt_eta i d, hz]
  decide

/-! ### THE VACUOUS GROUPS AT A GENERAL HEIGHT -/

theorem tx_fields_vacuous_at (i : Nat) (Q : Params) (P : Prim)
    (SigVerify : Word → Word → Specie.Protocol.SigVerifyInst.SigWitness → Prop)
    (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) (htx : d.txs = []) :
    ∀ k : Nat, ∀ t ∈ (bodyAt i d).txs[k]?,
      ValidTx Q P SigVerify (Specie.RefChainChain.hdrOf i).height
        (Specie.RefChainChain.hdrOf i).baseFee stEmpty
        (runState P stEmpty (bodyAt i d).txs k) t := by
  have htx' : (bodyAt i d).txs = [] := by show d.txs = []; exact htx
  intro k t ht
  rw [htx'] at ht
  simp at ht

theorem release_fields_vacuous_at (i : Nat) (Q : Params) (B : Specie.Machines.BridgeModel.BridgeM)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) (hrel : d.releases = []) :
    (∀ r ∈ (bodyAt i d).releases, ReleaseAccepted B r)
    ∧ ((bodyAt i d).releases ≠ [] → Q.AGG_LAG < (Specie.RefChainChain.hdrOf i).height)
    ∧ (∀ r ∈ (bodyAt i d).releases, 0 ≤ r.gross ∧ r.gross ≤ Q.A_MAX ∧ r.gross ≤ Q.MAX_RELEASE_AMOUNT ∧ r.net = r.gross - releaseFee Q (Specie.RefChainTxParse.Htx Q) (Specie.RefChainChain.hdrOf i).height r.gross ∧ Q.FLOOR ≤ r.net) := by
  have hrel' : (bodyAt i d).releases = [] := by show d.releases = []; exact hrel
  refine ⟨?_, ?_, ?_⟩
  · intro r hr; rw [hrel'] at hr; simp at hr
  · intro h; rw [hrel'] at h; exact absurd rfl h
  · intro r hr; rw [hrel'] at hr; simp at hr

/-! ### THE PUSHED COMMITMENT IS THE EXPORTED ONE

`Specie.Protocol.ValidBlock.ring` wants the pushed list to be `body.coinbase.map (commit H)`, while `ring_step_at` pushes
`cbCommitAt`, which is read from the data. So every height needs the same check `RefChainBlock129` needs at 129: this
height's own coinbase commitment IS the exported one. It is a limb comparison on the Array side, and it is
what ties the exported ring to the coinbase each body declares. -/

def ringPushMatchesAt (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  ∀ j : Fin 12,
    ((Specie.RefChainTip.cbCommitA (cbCoinAt i d).amount (cbCoinAt i d).owner ((i : Nat) : Int)).getD
      j.val 0).val = cbCommitAt i j

instance (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Decidable (ringPushMatchesAt i d) := by unfold ringPushMatchesAt; infer_instance

theorem cb_commit_is_exported (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (h : ringPushMatchesAt i d) : commit Specie.RefChainPrim.H (cbCoinAt i d) = cbCommitAt i := by
  funext j
  rw [← h j]
  have hH := Specie.RefChainBlock129.cbCommitA_holds_at (cbCoinAt i d).amount (cbCoinAt i d).owner
    ((i : Nat) : Int) j.val j.isLt
  rw [cbCoinAt_eta i d] at hH
  rw [hH]
  simpa only [Specie.Poseidon2.ofWord, dif_pos j.isLt, Specie.Protocol.commit, Specie.RefChainPrim.same_hash]
    using (Specie.Poseidon2.val_of_canon (Specie.Machines.FieldCollision.pz_canon _ _ j)).symm

/-- **`Specie.Protocol.ValidBlock.ring` at a uniform height** — the step, with the pushed list identified -/
theorem ring_at (i : Nat) (hi : 1 ≤ i) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hone : d.coinbase.length = 1) (hpush : ringPushMatchesAt i d) :
    ringStepM 7 (ringAt i) ((i : Nat) : Int)
      ((bodyAt i d).coinbase.map (fun c => commit Specie.RefChainPrim.H c)) (ringAt (i + 1)) := by
  have h : (bodyAt i d).coinbase.map (fun c => commit Specie.RefChainPrim.H c) = [cbCommitAt i] := by
    rw [bodyAt_coinbase_single i d hone, List.map_cons, List.map_nil,
        cb_commit_is_exported i d hpush]
  rw [h]
  exact ring_step_at i hi

/-! ### THE UNIFORM BLOCK — THIRTY-EIGHT FIELDS AT ONE PARAMETERISED HEIGHT

Everything decidable, as ONE bundle, so the theorem's signature carries only that bundle and the facts
that cost seconds: the two ring roots and the per-height proof of work. The block is at `m + 1` and its
parent at `m`, which keeps `Nat` subtraction and the height-1 edge case out of the statement. -/

def uniformFacts (m : Nat) (d pd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  (d.coinbase.length = 1 ∧ d.maturedSlots = [])
  ∧ (1 ≤ d.coinbase.length ∧ d.coinbase.length ≤ Specie.RefChainPrim.Qprod.MAXCB)
  ∧ cbLeavesPropAt (m + 1) d
  ∧ ringPushMatchesAt (m + 1) d
  ∧ Specie.RefChainBlock129.versionPropAt (Specie.RefChainChain.hdrOf (m + 1))
  ∧ Specie.RefChainBlock129.difficultyPropAt (Specie.RefChainChain.hdrOf (m + 1))
      (Specie.RefChainChain.hdrOf m) (Specie.RefChainChain.descFrom Specie.RefChainChain.hdrOf m)
  ∧ Specie.RefChainBlock129.timePropAt (Specie.RefChainChain.hdrOf (m + 1))
      (Specie.RefChainChain.descFrom Specie.RefChainChain.hdrOf m)
  ∧ Specie.RefChainBlock129.baseFeePropAt (Specie.RefChainChain.hdrOf (m + 1))
      (Specie.RefChainChain.hdrOf m) (bodyAt m pd)
  ∧ Specie.RefChainBlock129.cbAmountsPropAt (bodyAt (m + 1) d)
  ∧ Specie.RefChainBlock129.cbEmissionPropAt (Specie.RefChainChain.hdrOf (m + 1)) (bodyAt (m + 1) d)
  ∧ Specie.RefChainBlock129.sizePropAt (bodyAt (m + 1) d)
  ∧ Specie.RefChainBlock129.capacityPropAt (bodyAt (m + 1) d)
  ∧ Specie.RefChainBlock129.noReusePropAt (bodyAt (m + 1) d)
  ∧ Specie.RefChainBlock129.noDoubleWritePropAt (bodyAt (m + 1) d)
  ∧ Specie.RefChainBlock129.insertsEmptyPropAt stEmpty (bodyAt (m + 1) d)
  ∧ Specie.Block.PowHeaderRel.digestWord (Specie.RefChainChain.rawAt (m + 1)).payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot (wordsAt (m + 1))
  ∧ Specie.Block.PowHeaderRel.digestWord (Specie.RefChainChain.rawAt m).payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot (wordsAt m)
  ∧ (Specie.RefChainChain.rawAt (m + 1)).executionRoot = List.replicate 48 0
  ∧ powDigestBytesA stEmptyRootA = (Specie.RefChainChain.rawAt m).stateRoot
  ∧ powDigestBytesA stEmptyRootA = (Specie.RefChainChain.rawAt (m + 1)).stateRoot
  ∧ (Specie.RefChainChain.rawAt m).bridgeRoot = (Specie.RefChainChain.rawAt (m + 1)).bridgeRoot
  ∧ Specie.RefChainChain.linkOkB m = true
  ∧ Specie.RefChainChain.chainOkB = true

instance (m : Nat) (d pd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Decidable (uniformFacts m d pd) := by unfold uniformFacts; infer_instance

/-- `Tx` and `Release` carry `Word` fields, so `= []` has no `DecidableEq` and these cannot join the
    bundle; the driver supplies them by matching on the list shape. -/
def uniformEmpty (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  d.txs = [] ∧ d.releases = []

/-- **A UNIFORM BLOCK IS VALID — all thirty-eight fields, at any height from 1 to 128.** -/
theorem uniform_block (m : Nat) (hm : m ≤ 127)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (d pd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : decAt (m + 1) = some d) (hpd : decAt m = some pd)
    (hE : uniformEmpty d) (F : uniformFacts m d pd)
    (hpow : Specie.RefChainBlock129.powOkBAt (m + 1) = true)
    (hr1 : powDigestBytesA (ringRootAtA (m + 1)) = (Specie.RefChainChain.rawAt m).ringRoot)
    (hr2 : powDigestBytesA (ringRootAtA (m + 2)) = (Specie.RefChainChain.rawAt (m + 1)).ringRoot)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = (Specie.RefChainChain.rawAt (m + 1)).bridgeRoot) :
    ValidBlock Specie.RefChainPrim.Qprod (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
      (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
      Specie.Block.PowHeaderRel.headerIdOf
      (Specie.RefChainTxParse.decodeCTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H)
      Specie.Block.PowHeaderRel.powValidOfModel
      (ringPopM 7) (ringStepM 7) (ringRootM 7 Specie.Poseidon2.PZ)
      (Specie.Machines.BridgeModel.BridgeStepM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      ReleaseAccepted
      (ctxAt m (bodyAt m pd)) stEmpty (Specie.RefChainChain.hdrOf (m + 1)) (bodyAt (m + 1) d)
      stEmpty (ringAt (m + 2)) Specie.Machines.BridgeModel.genesisBridge := by
  obtain ⟨htx, hrel⟩ := hE
  obtain ⟨⟨hone, hmat⟩, ⟨hc1, hc2⟩, hleaf, hpush, hver, hdiff, htime, hbf, hcba, hcbe, hsz, hcap,
          hnr, hndw, hie, hpay1, hpay0, hez, hst0, hst1, hbsame, hlink, hchain⟩ := F
  have htxb : (bodyAt (m + 1) d).txs = [] := by show d.txs = []; exact htx
  have hrelb : (bodyAt (m + 1) d).releases = [] := by show d.releases = []; exact hrel
  refine
    { chain := ?_, covered := ?_, parent_body := ?_, parent_parses := ?_, parent_state := ?_,
      parent_ring := ?_, parent_bridge := ?_, height := ?_, prev := ?_, version := hver,
      pow := ?_, difficulty := ?_, time := ?_, base_fee := hbf, parses := ?_, payload := ?_,
      size := hsz, capacity := hcap, cb_count := ?_, cb_amounts := hcba, cb_emission := hcbe,
      cb_salt := ?_, cb_leaves := ?_, matured_from_ring := ?_, ring := ?_, ring_root := ?_,
      txs := ?_, no_reuse := hnr, no_double_write := hndw, inserts_empty := hie,
      releases := ?_, release_height := ?_, release_amounts := ?_, bridge := ?_, bridge_root := ?_,
      next_state := ?_, state_root := ?_, execution_root := ?_, bridge_count := by
        apply le_trans (bridgeOpCount_le_lengths _)
        simp only [htxb, hrelb, List.length_cons, List.length_nil] <;> decide,
      bridge_position := bridgeTxSuffix_of_last _ ?_ }
  · show Chain Specie.Block.PowHeaderRel.headerIdOf
      ((ctxAt m (bodyAt m pd)).parent :: (ctxAt m (bodyAt m pd)).older)
    rw [ctxAt_ancestors]
    exact chain_at m (by omega) hchain
  · show (((ctxAt m (bodyAt m pd)).parent :: (ctxAt m (bodyAt m pd)).older).getLast?).map
      Header.height = some 0
    rw [ctxAt_ancestors]
    exact covered_at m
  · exact payload_at m pd hpay0
  · exact parses_at m pd hpd
  · exact empty_state_root_at m hst0
  · exact ring_root_at (m + 1) m (by omega) hr1
  · show Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod Specie.RefChainPrim.H
        Specie.Machines.BridgeModel.genesisBridge
      = Specie.Block.PowHeaderRel.wordOfRoot (Specie.RefChainChain.rawAt m).bridgeRoot
    rw [hbsame, ← Specie.RefChainBlock129.bridgeRoot_at Specie.RefChainPrim.Qprod (m + 1) hbr]
    rfl
  · exact height_at m
  · exact prev_at m hlink
  · exact Specie.RefChainBlock129.pow_of_powOkBAt (m + 1) hpow
  · rw [ctxAt_ancestors]; exact hdiff
  · rw [ctxAt_ancestors]; exact htime
  · exact parses_at (m + 1) d hd
  · exact payload_at (m + 1) d hpay1
  · exact cb_count_at (m + 1) d hc1 hc2
  · exact cb_salt_at (m + 1) d
  · exact cb_leaves_at (m + 1) d hone hleaf
  · exact uniform_matured_from_ring (m + 1) d hmat (uniform_pop_empty (m + 1) (by omega) (by omega))
  · exact ring_at (m + 1) (by omega) d hone hpush
  · exact (ring_root_at (m + 2) (m + 1) (by omega) hr2).symm
  · exact tx_fields_vacuous_at (m + 1) Specie.RefChainPrim.Qprod _ _ d htx
  · exact (release_fields_vacuous_at (m + 1) Specie.RefChainPrim.Qprod
      Specie.Machines.BridgeModel.genesisBridge ReleaseAccepted d hrel).1
  · exact (release_fields_vacuous_at (m + 1) Specie.RefChainPrim.Qprod
      Specie.Machines.BridgeModel.genesisBridge ReleaseAccepted d hrel).2.1
  · exact (release_fields_vacuous_at (m + 1) Specie.RefChainPrim.Qprod
      Specie.Machines.BridgeModel.genesisBridge ReleaseAccepted d hrel).2.2
  · rw [htxb, hrelb]
    exact Specie.RefChainRingTwin.genesis_bridgeStep_is_the_identity Specie.RefChainPrim.Qprod
  · exact Specie.RefChainBlock129.bridgeRoot_at Specie.RefChainPrim.Qprod (m + 1) hbr
  · exact uniform_next_state _ (m + 1) d htx hrel hmat
  · exact (empty_state_root_at (m + 1) hst1).symm
  · exact exec_root_at (m + 1) d htx hrel hmat hez
  · intro k t hk _
    have htxb' : (bodyAt (m + 1) d).txs = [] := by show d.txs = []; exact htx
    rw [htxb'] at hk; simp at hk

/-- **THE INSTANCE'S DECODER IS THE PRODUCTION ONE**: the structural parse gated by `BodyGate` and the wire-word gate.
    `Specie.Block.ChainComplete.modPremises_of_chain` takes `decode = decodeCheckedWire base`; the history is stated over it. -/
noncomputable abbrev decG : Nat → List Word → Option (List (Int × Word) × List Nat × List (Specie.Protocol.Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release) :=
  Specie.Block.DecodeGate.decodeCheckedWire (Specie.RefChainTxParse.decodeCTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H)

/-! ### A `Chained` STEP OVER A REAL BLOCK — the gap this repository flagged against itself

`Specie.Machines.ChainHistory.accChain_one_work` establishes that the work/accumulator interface is inhabited at production
width, and its own docstring is explicit about what that does NOT show:

> "CONSTRUCTS NO `ValidBlock` — so it does not show that a `Chained` step exists. Whether one does depends
> on `ValidBlock` being inhabited, which would need the concrete endpoint instantiated: a different and
> much larger exercise."

That exercise is the per-block instances (`RefChainBlock129`, `RefChainTip` and the rest). `chained_one` below is the step: one `Chained` constructor over a block of this
chain, with a real `ValidBlock` in it, a real header's `nBits` decoding to a real target, and the
accumulator closing on this chain's own work. No induction is needed to settle the question the docstring
raises — a single step does it.

`Tgt` and the work are left as arguments rather than computed here, because `nBits` is the same at all 131
headers and the driver supplies the decode once for the whole chain. -/

theorem chained_one (m : Nat) (hm : m ≤ 127) (Tgt : Nat)
    (sc : Specie.Protocol.SupplyLedger.StateCoins) (coins : Specie.Block.BlockComposition.RingCoins)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (d pd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : decAt (m + 1) = some d) (hpd : decAt m = some pd)
    (hE : uniformEmpty d) (F : uniformFacts m d pd)
    (hpow : Specie.RefChainBlock129.powOkBAt (m + 1) = true)
    (hr1 : powDigestBytesA (ringRootAtA (m + 1)) = (Specie.RefChainChain.rawAt m).ringRoot)
    (hr2 : powDigestBytesA (ringRootAtA (m + 2)) = (Specie.RefChainChain.rawAt (m + 1)).ringRoot)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = (Specie.RefChainChain.rawAt (m + 1)).bridgeRoot)
    -- the work side: this header's own `nBits`, its target, and the accumulator
    (hnb : 0 ≤ (Specie.RefChainChain.hdrOf (m + 1)).nBits)
    (hdec : Specie.Machines.PowSpec.targetOfNBits (Specie.RefChainChain.hdrOf (m + 1)).nBits.toNat = some Tgt)
    (hwork : Specie.Machines.WorkSpec.ofGroups workGroups = Specie.Machines.WorkSpec.workFromTarget Tgt)
    (hacc : accOkB (accGroups m) workGroups (accGroups (m + 1)) 0 0 = true)
    (hmaxcb : Specie.RefChainPrim.Qprod.MAXCB = 2)
    (hgb : Specie.Block.GatedDecode.bodyGateB (bodyAt (m + 1) d) = true) (hgp : Specie.Block.GatedDecode.bodyGateB (bodyAt m pd) = true) :
    Specie.Protocol.ChainHistory.Chained 7 Specie.RefChainPrim.Qprod
      (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
      (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
      Specie.Block.PowHeaderRel.headerIdOf
      decG
      Specie.Block.PowHeaderRel.powValidOfModel
      (ringRootM 7 Specie.Poseidon2.PZ)
      (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      ReleaseAccepted
      (Specie.RefChainChain.hdrOf m) stEmpty (ringAt (m + 1)) Specie.Machines.BridgeModel.genesisBridge
      sc coins (accGroups m)
      (Specie.RefChainChain.hdrOf (m + 1)) stEmpty (ringAt (m + 2)) Specie.Machines.BridgeModel.genesisBridge
      (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) sc (bodyAt (m + 1) d)
        (Specie.Protocol.SupplyBlock.mpsOf coins
          (slotOf 7 (Specie.RefChainChain.hdrOf (m + 1)).height) (bodyAt (m + 1) d).matured))
      (Specie.Block.BlockComposition.coinsNext 7 coins (Specie.RefChainChain.hdrOf (m + 1)).height
        (bodyAt (m + 1) d).coinbase)
      (accGroups (m + 1))
      [(Specie.RefChainChain.hdrOf (m + 1), bodyAt (m + 1) d, Tgt)] := by
  obtain ⟨htx, hrel⟩ := hE
  have htxb : (bodyAt (m + 1) d).txs = [] := by show d.txs = []; exact htx
  have hrelb : (bodyAt (m + 1) d).releases = [] := by show d.releases = []; exact hrel
  refine Specie.Protocol.ChainHistory.Chained.step rfl rfl rfl
    (Specie.Protocol.ValidBlock.toCheckedB
      (uniform_block m hm ReleaseAccepted d pd hd hpd ⟨htx, hrel⟩ F hpow hr1 hr2 hbr) hgb hgp)
    hmaxcb ?_ ?_ ?_ ⟨hnb, hdec, hwork, accChain_of_accOkB _ _ _ _ _ hacc⟩
    (Specie.Protocol.ChainHistory.Chained.nil _ _ _ _ _ _ _)
  · intro k tx htk; rw [htxb] at htk; simp at htk
  · intro r hr; rw [hrelb] at hr; simp at hr
  · intro k tx htk; rw [htxb] at htk; simp at htk

/-! ### THE FULL RUN — ONE BOOLEAN PER HEIGHT, AND AN INDUCTION

The run needs a `ValidBlock` and a `StepWork` at every height from 1 to 128, which is 128 instances of
`chained_one`. Hand-writing 128 applications is not the shape; the corpus's shape is `linkOkB` / `chainOkB`
— one `Bool` per step, their conjunction over a range, and a kernel-proved bridge from the Bool to the real
statement. That is what `stepOkB` and `runOkB` are.

**WHY THE LEDGER INDICES ARE EXISTENTIAL.** `Chained` carries a `StateCoins` and a `RingCoins` through its
indices, threaded by `nextLedger` and `coinsNext`. Nothing in a transaction-free run constrains them —
`SpendsAgree` quantifies over `tx.inputs` and so is vacuous at every uniform height — so naming them would
add no information and a great deal of index arithmetic. They are bound existentially and this says so
rather than hiding it. For a run carrying transactions they would have to be named. -/

/-- a one-element list is a singleton of its head; the `isEmpty` bridge, proved rather than looked up -/
theorem eq_nil_of_isEmpty {α : Type} {l : List α} (h : l.isEmpty = true) : l = [] := by
  cases l with
  | nil => rfl
  | cons a t => simp [List.isEmpty] at h

/-- `Tx` and `Release` have no `DecidableEq`, so emptiness is checked as a `Bool` and bridged -/
def uniformEmptyB (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Bool :=
  d.txs.isEmpty && d.releases.isEmpty

theorem uniformEmpty_of_B (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (h : uniformEmptyB d = true) : uniformEmpty d := by
  unfold uniformEmptyB at h
  simp only [Bool.and_eq_true] at h
  exact ⟨eq_nil_of_isEmpty h.1, eq_nil_of_isEmpty h.2⟩

/-- the empty body, so the recorded block list is a TOTAL function of the height -/
def emptyBody : Body Specie.Protocol.SigVerifyInst.SigWitness := ⟨[], [], [], [], []⟩

/-- the body at height `i`, total -/
def bodyAtD (i : Nat) : Body Specie.Protocol.SigVerifyInst.SigWitness :=
  match decAt i with
  | some d => bodyAt i d
  | none => emptyBody

theorem bodyAtD_eq (i : Nat) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : decAt i = some d) : bodyAtD i = bodyAt i d := by
  unfold bodyAtD
  rw [hd]

/-- the blocks a run from height `m` of length `k` records, earliest first -/
def blocksFrom (Tgt : Nat) : Nat → Nat → List (Header × Body Specie.Protocol.SigVerifyInst.SigWitness × Nat)
  | _, 0 => []
  | m, k + 1 => (Specie.RefChainChain.hdrOf (m + 1), bodyAtD (m + 1), Tgt) :: blocksFrom Tgt (m + 1) k

/-- the ring-root comparison at a height, as a `Bool` -/
def ringRootOkB (H i : Nat) : Bool :=
  decide (powDigestBytesA (ringRootAtA H) = (Specie.RefChainChain.rawAt i).ringRoot)

/-- the empty bridge's root against header `i`, as a `Bool` -/
def bridgeRootOkB (i : Nat) : Bool :=
  decide (powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
            (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
            (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
          = (Specie.RefChainChain.rawAt i).bridgeRoot)

/-- **EVERYTHING ONE STEP NEEDS, as one Boolean.** The ring roots inside it are the cost: 2 s at one
    occupied slot rising to 10 s at 128, and each is computed once and used by two adjacent steps. -/
def stepOkB (Tgt : Nat) (m : Nat) : Bool :=
  (match decAt (m + 1), decAt m with
   | some d, some pd =>
       uniformEmptyB d && decide (uniformFacts m d pd)
   | _, _ => false)
  && Specie.RefChainBlock129.powOkBAt (m + 1)
  && ringRootOkB (m + 1) m
  && ringRootOkB (m + 2) (m + 1)
  && bridgeRootOkB (m + 1)
  && decide (0 ≤ (Specie.RefChainChain.hdrOf (m + 1)).nBits)
  && decide (Specie.Machines.PowSpec.targetOfNBits (Specie.RefChainChain.hdrOf (m + 1)).nBits.toNat = some Tgt)
  && decide (Specie.Machines.WorkSpec.ofGroups workGroups = Specie.Machines.WorkSpec.workFromTarget Tgt)
  && accOkB (accGroups m) workGroups (accGroups (m + 1)) 0 0
  && decide (Specie.RefChainPrim.Qprod.MAXCB = 2)
  && Specie.Block.GatedDecode.bodyGateB (bodyAtD m)
  && Specie.Block.GatedDecode.bodyGateB (bodyAtD (m + 1))

/-- the whole run's witness: every step from `m` for `k` heights -/
def runOkB (Tgt : Nat) (m k : Nat) : Bool := (List.range k).all (fun j => stepOkB Tgt (m + j))

/-! ### THE BRIDGE AND THE INDUCTION -/

/-- **one step, from its Boolean.** Kernel-proved, so the arithmetic and the byte comparisons the driver
    runs cannot drift from the `Chained` step they discharge. -/
theorem chained_step_of_B (Tgt m : Nat) (hm : m ≤ 127) (h : stepOkB Tgt m = true)
    (sc : Specie.Protocol.SupplyLedger.StateCoins) (coins : Specie.Block.BlockComposition.RingCoins)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop) :
    Specie.Protocol.ChainHistory.Chained 7 Specie.RefChainPrim.Qprod
      (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
      (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
      Specie.Block.PowHeaderRel.headerIdOf
      decG
      Specie.Block.PowHeaderRel.powValidOfModel
      (ringRootM 7 Specie.Poseidon2.PZ)
      (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      ReleaseAccepted
      (Specie.RefChainChain.hdrOf m) stEmpty (ringAt (m + 1)) Specie.Machines.BridgeModel.genesisBridge
      sc coins (accGroups m)
      (Specie.RefChainChain.hdrOf (m + 1)) stEmpty (ringAt (m + 2)) Specie.Machines.BridgeModel.genesisBridge
      (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) sc (bodyAtD (m + 1))
        (Specie.Protocol.SupplyBlock.mpsOf coins
          (slotOf 7 (Specie.RefChainChain.hdrOf (m + 1)).height) (bodyAtD (m + 1)).matured))
      (Specie.Block.BlockComposition.coinsNext 7 coins (Specie.RefChainChain.hdrOf (m + 1)).height
        (bodyAtD (m + 1)).coinbase)
      (accGroups (m + 1))
      [(Specie.RefChainChain.hdrOf (m + 1), bodyAtD (m + 1), Tgt)] := by
  unfold stepOkB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdec0, hpw⟩, hr1⟩, hr2⟩, hbrb⟩, hnb⟩, hdt⟩, hwk⟩, hac⟩, hmc⟩, hgpar⟩, hgbod⟩ := h
  cases hA : decAt (m + 1) with
  | none => rw [hA] at hdec0; exact absurd hdec0 (by simp)
  | some d =>
    cases hB : decAt m with
    | none => rw [hA, hB] at hdec0; exact absurd hdec0 (by simp)
    | some pd =>
      rw [hA, hB] at hdec0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdec0
      rw [bodyAtD_eq (m + 1) d hA] at hgbod ⊢
      rw [bodyAtD_eq m pd hB] at hgpar
      exact chained_one m hm Tgt sc coins ReleaseAccepted d pd hA hB
        (uniformEmpty_of_B d hdec0.1) hdec0.2 hpw
        (of_decide_eq_true hr1) (of_decide_eq_true hr2) (of_decide_eq_true hbrb)
        hnb hdt hwk hac hmc hgbod hgpar

/-- **THE RUN.** `Chained` from height `m` for `k` blocks, by induction on `k`.

    THE ENDPOINT IS A VARIABLE WITH AN EQUATION, not `m + k`. Written the obvious way the induction has to
    reconcile `(m + 1) + n` with `m + (n + 1)` INSIDE `hdrOf`, `ringAt` and `accGroups` — equal
    arithmetically but not definitionally while `m` and `n` are variables, so every step would need a
    congruence. Carrying `N` with `m + k = N` moves that to one `omega`.

    The ledger and ring-coin indices at the far end are existentially bound: nothing in a transaction-free
    run constrains them, since `SpendsAgree` quantifies over `tx.inputs`. -/
theorem chained_run (Tgt : Nat) : ∀ (k m N : Nat), m + k = N → N ≤ 128 → runOkB Tgt m k = true →
    ∀ (sc : Specie.Protocol.SupplyLedger.StateCoins) (coins : Specie.Block.BlockComposition.RingCoins)
      (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop),
    ∃ sc₂ coins₂,
      Specie.Protocol.ChainHistory.Chained 7 Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
        (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
        Specie.Block.PowHeaderRel.headerIdOf
        decG
        Specie.Block.PowHeaderRel.powValidOfModel
        (ringRootM 7 Specie.Poseidon2.PZ)
        (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
          (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
        ReleaseAccepted
        (Specie.RefChainChain.hdrOf m) stEmpty (ringAt (m + 1)) Specie.Machines.BridgeModel.genesisBridge
        sc coins (accGroups m)
        (Specie.RefChainChain.hdrOf N) stEmpty (ringAt (N + 1))
        Specie.Machines.BridgeModel.genesisBridge sc₂ coins₂ (accGroups N)
        (blocksFrom Tgt m k) := by
  intro k
  induction k with
  | zero =>
    intro m N hN _ _ sc coins RA
    have : N = m := by omega
    subst this
    exact ⟨sc, coins, Specie.Protocol.ChainHistory.Chained.nil _ _ _ _ _ _ _⟩
  | succ n ih =>
    intro m N hN hle hrun sc coins RA
    have hstep : stepOkB Tgt m = true := by
      unfold runOkB at hrun
      have := (List.all_eq_true.mp hrun) 0 (List.mem_range.mpr (by omega))
      simpa using this
    have hrest : runOkB Tgt (m + 1) n = true := by
      unfold runOkB at hrun ⊢
      refine List.all_eq_true.mpr (fun j hj => ?_)
      have hj' : j < n := List.mem_range.mp hj
      have h2 := (List.all_eq_true.mp hrun) (j + 1) (List.mem_range.mpr (by omega))
      have hidx : m + (j + 1) = m + 1 + j := by omega
      rw [hidx] at h2
      exact h2
    obtain ⟨sc₂, coins₂, tail⟩ := ih (m + 1) N (by omega) hle hrest
      (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) sc (bodyAtD (m + 1))
        (Specie.Protocol.SupplyBlock.mpsOf coins
          (slotOf 7 (Specie.RefChainChain.hdrOf (m + 1)).height) (bodyAtD (m + 1)).matured))
      (Specie.Block.BlockComposition.coinsNext 7 coins (Specie.RefChainChain.hdrOf (m + 1)).height
        (bodyAtD (m + 1)).coinbase) RA
    refine ⟨sc₂, coins₂, ?_⟩
    have head := chained_step_of_B Tgt m (by omega) hstep sc coins RA
    have glued := Specie.Protocol.ChainHistory.chained_append 7 head tail
    show Specie.Protocol.ChainHistory.Chained 7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (blocksFrom Tgt m (n + 1))
    show Specie.Protocol.ChainHistory.Chained 7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ([(Specie.RefChainChain.hdrOf (m + 1), bodyAtD (m + 1), Tgt)] ++ blocksFrom Tgt (m + 1) n)
    exact glued

/-! ### THE BRIDGE TO THE TIP'S RING — the term-level gap between the two constructions

The uniform side builds its ring by RECURSION from the exported commitments: `ringAt (h+1) = ringNext
(ringAt h) h [cbCommitAt h]`. `RefChainTip` and `RefChainBlock129` build theirs by PATCHING the exported ring — `tipRing` read
straight from `ringSlots`, and `ring129` that with slot 1 restored. The two are extensionally equal, and
their roots both match header 128's field, but `chained_append` needs the end of one run to BE the start of
the next, so the gap has to be closed as a TERM.

It closes as a 128-slot comparison, decided: beyond slot 127 both sides are empty, and `ringAt_eq_nil`
already gives that for the recursive side. -/

/-- the exported ring is empty beyond its 128 slots -/
theorem tipRing_nil_off (k : Nat) (hk : ¬ k < 128) : Specie.RefChainTip.tipRing k = [] := by
  have hlen : Specie.RefChainChain130.ringSlots.length = 128 := by rfl
  have hnone : Specie.RefChainChain130.ringSlots[k]? = none :=
    List.getElem?_eq_none (by omega)
  simp [Specie.RefChainTip.tipRing, hnone]

/-- a bounded `∀` over a range ALWAYS needs its instance named, and it must come BEFORE the definition
    that uses it -/
instance : Decidable (∀ k, k < 128 → ringAt 130 k = Specie.RefChainTip.tipRing k) :=
  Nat.decidableBallLT 128 _

/-- the 128-slot comparison, as one Boolean -/
def ringAt130_eq_tipRingB : Bool :=
  decide (∀ k, k < 128 → ringAt 130 k = Specie.RefChainTip.tipRing k)

/-- **the recursive ring AT 130 IS the exported one.** This is what lets `RefChainTip`'s instance, stated over
    `tipRing`, be the continuation of a run whose rings are `ringAt`. -/
theorem ringAt130_eq_tipRing (h : ringAt130_eq_tipRingB = true) :
    ringAt 130 = Specie.RefChainTip.tipRing := by
  unfold ringAt130_eq_tipRingB at h
  funext k
  by_cases hk : k < 128
  · exact (of_decide_eq_true h) k hk
  · rw [tipRing_nil_off k hk]
    refine ringAt_eq_nil 130 k (fun j _ _ he => ?_)
    have : j % 128 < 128 := by omega
    omega

/-- and at 129 it is `RefChainBlock129`'s, which is the exported ring with slot 1 restored to the maturing coin -/
instance : Decidable (∀ k, k < 128 → ringAt 129 k = Specie.RefChainBlock129.ring129 k) :=
  Nat.decidableBallLT 128 _

def ringAt129_eq_ring129B : Bool :=
  decide (∀ k, k < 128 → ringAt 129 k = Specie.RefChainBlock129.ring129 k)

theorem ringAt129_eq_ring129 (h : ringAt129_eq_ring129B = true) :
    ringAt 129 = Specie.RefChainBlock129.ring129 := by
  unfold ringAt129_eq_ring129B at h
  funext k
  by_cases hk : k < 128
  · exact (of_decide_eq_true h) k hk
  · have h1 : Specie.RefChainBlock129.ring129 k = Specie.RefChainTip.tipRing k := by
      have : k ≠ 1 := by omega
      simp [Specie.RefChainBlock129.ring129, this]
    rw [h1, tipRing_nil_off k hk]
    refine ringAt_eq_nil 129 k (fun j _ _ he => ?_)
    have : j % 128 < 128 := by omega
    omega

/-! ### HEIGHT 129 — THE ONE BLOCK THAT IS NOT UNIFORM, AS A `ValidBlock` AND A `Chained` STEP

The run above stops at 128 because heights 1 to 128 share a body shape and 129 does not: 129 is where the
first coinbase matures, so its body carries a matured pair, its post state is `tipState` rather than empty,
and its op table folds one leaf rather than none. `RefChainBlock129` proves all thirty-eight fields at that height
separately; what was never built is the STRUCTURE. A field proved is not a `ValidBlock`, and `Chained.step`
takes the structure.

`ringAt129_eq_ring129` is what lets the step attach: the run's own ring entering 129 is `ringAt 129`, built
by recursion from the exported commitments, while `RefChainBlock129`'s fields are stated over `ring129`, the exported ring
with slot 1 restored. `Chained.step`'s `hring` field is exactly the place that identification belongs. -/

/-- the context for the height-129 block: header 128 and its ancestors, the grandparent body, and `RefChainBlock129`'s
    ring. -/
def ctx129 (pb : Body Specie.Protocol.SigVerifyInst.SigWitness) :
    Context Specie.Protocol.SigVerifyInst.SigWitness RingM Specie.Machines.BridgeModel.BridgeM :=
  { parent := Specie.RefChainChain.hdrOf 128,
    older := (Specie.RefChainChain.descFrom Specie.RefChainChain.hdrOf 128).tail,
    parentBody := pb,
    ring := Specie.RefChainBlock129.ring129,
    bridge := Specie.Machines.BridgeModel.genesisBridge }

theorem ctx129_ancestors (pb : Body Specie.Protocol.SigVerifyInst.SigWitness) :
    (ctx129 pb).parent :: (ctx129 pb).older
      = Specie.RefChainChain.descFrom Specie.RefChainChain.hdrOf 128 :=
  (descFrom_cons Specie.RefChainChain.hdrOf 128).symm

/-- every decidable field input at 129, as one bundle — the same discipline as `uniformFacts`, so the
    driver decides one proposition and the signature carries no list of booleans. -/
def facts129 (d gpd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  (d.coinbase.length = 1
    ∧ 1 ≤ d.coinbase.length ∧ d.coinbase.length ≤ Specie.RefChainPrim.Qprod.MAXCB)
  ∧ Specie.RefChainBlock129.cbLeavesProp129 d
  ∧ Specie.RefChainBlock129.ringPushMatchesProp d
  ∧ Specie.RefChainBlock129.ringSlotSingletonProp
  ∧ Specie.RefChainBlock129.maturedIsTipProp d
  ∧ d.maturedSlots.length
      = (ringPopM 7 Specie.RefChainBlock129.ring129 Specie.RefChainBlock129.h129).length
  ∧ Specie.RefChainBlock129.versionPropAt Specie.RefChainBlock129.hdr129
  ∧ Specie.RefChainBlock129.difficultyPropAt Specie.RefChainBlock129.hdr129 Specie.RefChainBlock129.hdr128
      (Specie.RefChainChain.descFrom Specie.RefChainChain.hdrOf 128)
  ∧ Specie.RefChainBlock129.timePropAt Specie.RefChainBlock129.hdr129
      (Specie.RefChainChain.descFrom Specie.RefChainChain.hdrOf 128)
  ∧ Specie.RefChainBlock129.baseFeePropAt Specie.RefChainBlock129.hdr129 Specie.RefChainBlock129.hdr128
      (Specie.RefChainBlock129.gpBodyOf gpd)
  ∧ Specie.RefChainBlock129.cbAmountsPropAt (Specie.RefChainBlock129.body129 d)
  ∧ Specie.RefChainBlock129.cbEmissionPropAt Specie.RefChainBlock129.hdr129
      (Specie.RefChainBlock129.body129 d)
  ∧ Specie.RefChainBlock129.sizePropAt (Specie.RefChainBlock129.body129 d)
  ∧ Specie.RefChainBlock129.capacityPropAt (Specie.RefChainBlock129.body129 d)
  ∧ Specie.RefChainBlock129.noReusePropAt (Specie.RefChainBlock129.body129 d)
  ∧ Specie.RefChainBlock129.noDoubleWritePropAt (Specie.RefChainBlock129.body129 d)
  ∧ Specie.RefChainBlock129.insertsEmptyPropAt stEmpty (Specie.RefChainBlock129.body129 d)
  ∧ Specie.Block.PowHeaderRel.digestWord Specie.RefChainBlock129.raw128.payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot Specie.RefChainBlock129.gpWords
  ∧ Specie.Block.PowHeaderRel.digestWord Specie.RefChainTip.parentRaw.payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot Specie.RefChainTip.parentWords
  ∧ Specie.RefChainBlock129.raw128.bridgeRoot = Specie.RefChainBlock129.raw129.bridgeRoot
  ∧ Specie.RefChainChain.linkOkB 128 = true
  ∧ Specie.RefChainChain.chainOkB = true

instance (d gpd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Decidable (facts129 d gpd) := by unfold facts129; infer_instance

/-- **THE HEIGHT-129 BLOCK IS VALID — the thirty-eight fields as a STRUCTURE.** -/
theorem valid_block_129
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (d gpd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : Specie.RefChainTip.parentDecoded = some d)
    (hgp : Specie.RefChainBlock129.gpDecoded = some gpd)
    (htx : d.txs = []) (hrel : d.releases = [])
    (F : facts129 d gpd)
    (hpow : Specie.RefChainBlock129.powOkBAt 129 = true)
    (hst : powDigestBytesA Specie.RefChainBlock129.st129RootA
             = Specie.RefChainBlock129.raw128.stateRoot)
    (hrg : powDigestBytesA Specie.RefChainBlock129.ring129RootA
             = Specie.RefChainBlock129.raw128.ringRoot)
    (hsr : powDigestBytesA Specie.RefChainTip.tipStateRootA = Specie.RefChainTip.parentRaw.stateRoot)
    (hrr : powDigestBytesA Specie.RefChainTip.tipRingRootA = Specie.RefChainTip.parentRaw.ringRoot)
    (hex : powDigestBytesA (Specie.RefChainBlock129.exec129A Specie.RefChainTip.tipInSlot
             (toA12 Specie.RefChainTip.tipInCommit)) = Specie.RefChainBlock129.raw129.executionRoot)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = Specie.RefChainBlock129.raw129.bridgeRoot) :
    ValidBlock Specie.RefChainPrim.Qprod (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
      (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
      Specie.Block.PowHeaderRel.headerIdOf
      (Specie.RefChainTxParse.decodeCTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H)
      Specie.Block.PowHeaderRel.powValidOfModel
      (ringPopM 7) (ringStepM 7) (ringRootM 7 Specie.Poseidon2.PZ)
      (Specie.Machines.BridgeModel.BridgeStepM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      ReleaseAccepted
      (ctx129 (Specie.RefChainBlock129.gpBodyOf gpd)) stEmpty
      Specie.RefChainBlock129.hdr129 (Specie.RefChainBlock129.body129 d)
      Specie.RefChainTip.tipState Specie.RefChainTip.tipRing Specie.Machines.BridgeModel.genesisBridge := by
  obtain ⟨⟨hone, hc1, hc2⟩, hleaf, hpush, hsing, hmat, hlen, hver, hdiff, htime, hbf,
          hcba, hcbe, hsz, hcap, hnr, hndw, hie, hgppay, hpay, hbsame, hlink, hchain⟩ := F
  have htxb : (Specie.RefChainBlock129.body129 d).txs = [] := by show d.txs = []; exact htx
  have hrelb : (Specie.RefChainBlock129.body129 d).releases = [] := by show d.releases = []; exact hrel
  refine
    { chain := ?_, covered := ?_, parent_body := ?_, parent_parses := ?_, parent_state := ?_,
      parent_ring := ?_, parent_bridge := ?_, height := ?_, prev := ?_, version := hver,
      pow := ?_, difficulty := ?_, time := ?_, base_fee := hbf, parses := ?_, payload := ?_,
      size := hsz, capacity := hcap, cb_count := ?_, cb_amounts := hcba, cb_emission := hcbe,
      cb_salt := ?_, cb_leaves := ?_, matured_from_ring := ?_, ring := ?_, ring_root := ?_,
      txs := ?_, no_reuse := hnr, no_double_write := hndw, inserts_empty := hie,
      releases := ?_, release_height := ?_, release_amounts := ?_, bridge := ?_, bridge_root := ?_,
      next_state := ?_, state_root := ?_, execution_root := ?_, bridge_count := by
        apply le_trans (bridgeOpCount_le_lengths _)
        simp only [htxb, hrelb, List.length_cons, List.length_nil] <;> decide,
      bridge_position := bridgeTxSuffix_of_last _ ?_ }
  · show Chain Specie.Block.PowHeaderRel.headerIdOf
      ((ctx129 (Specie.RefChainBlock129.gpBodyOf gpd)).parent
        :: (ctx129 (Specie.RefChainBlock129.gpBodyOf gpd)).older)
    rw [ctx129_ancestors]
    exact chain_at 128 (by omega) hchain
  · show ((((ctx129 (Specie.RefChainBlock129.gpBodyOf gpd)).parent
        :: (ctx129 (Specie.RefChainBlock129.gpBodyOf gpd)).older)).getLast?).map Header.height = some 0
    rw [ctx129_ancestors]
    exact covered_at 128
  · exact Specie.RefChainBlock129.p129_parent_body gpd hgppay
  · exact Specie.RefChainBlock129.p129_parent_parses gpd hgp
  · exact Specie.RefChainBlock129.p129_parent_state hst
  · exact Specie.RefChainBlock129.p129_parent_ring hrg
  · exact Specie.RefChainBlock129.p129_parent_bridge Specie.RefChainPrim.Qprod hbsame hbr
  · exact height_at 128
  · exact Specie.RefChainBlock129.p129_prev hlink
  · exact Specie.RefChainBlock129.pow_of_powOkBAt 129 hpow
  · rw [ctx129_ancestors]; exact hdiff
  · rw [ctx129_ancestors]; exact htime
  · exact Specie.RefChainBlock129.p129_parses d hd
  · exact Specie.RefChainBlock129.p129_payload d hpay
  · exact Specie.RefChainBlock129.p129_cb_count d hc1 hc2
  · exact Specie.RefChainBlock129.p129_cb_salt d
  · exact Specie.RefChainBlock129.p129_cb_leaves d hone hleaf
  · exact Specie.RefChainBlock129.p129_matured_from_ring d hlen
  · exact Specie.RefChainBlock129.p129_ring d hone hpush hsing
  · exact Specie.RefChainBlock129.p129_ring_root hrr
  · exact Specie.RefChainBlock129.p129_tx_fields_vacuous Specie.RefChainPrim.Qprod _ d htx
  · exact (Specie.RefChainBlock129.p129_release_fields_vacuous Specie.RefChainPrim.Qprod
      Specie.Machines.BridgeModel.genesisBridge ReleaseAccepted d hrel).1
  · exact (Specie.RefChainBlock129.p129_release_fields_vacuous Specie.RefChainPrim.Qprod
      Specie.Machines.BridgeModel.genesisBridge ReleaseAccepted d hrel).2.1
  · exact (Specie.RefChainBlock129.p129_release_fields_vacuous Specie.RefChainPrim.Qprod
      Specie.Machines.BridgeModel.genesisBridge ReleaseAccepted d hrel).2.2
  · rw [htxb, hrelb]
    exact Specie.RefChainBlock129.p129_bridge Specie.RefChainPrim.Qprod
  · exact Specie.RefChainBlock129.bridgeRoot_at Specie.RefChainPrim.Qprod 129 hbr
  · exact Specie.RefChainBlock129.p129_next_state d htx hrel hmat
  · exact Specie.RefChainBlock129.p129_state_root hsr
  · exact (Specie.RefChainBlock129.p129_execution_root Specie.RefChainTip.tipInSlot
      (holds_toA12 Specie.RefChainTip.tipInCommit) hex).trans
      (Specie.RefChainBlock129.p129_opTable_fold d htx hrel hmat).symm
  · intro k t hk _
    rw [htxb] at hk; simp at hk

/-- **THE `Chained` STEP AT 129.** Its three side conditions are vacuous for the same reason the uniform
    ones are — no transactions and no releases — but `next_state` is NOT vacuous here: the step leaves the
    state at `tipState`, with the matured commitment written into it. -/
theorem chained_129 (Tgt : Nat)
    (sc : Specie.Protocol.SupplyLedger.StateCoins) (coins : Specie.Block.BlockComposition.RingCoins)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (d gpd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : Specie.RefChainTip.parentDecoded = some d)
    (hgp : Specie.RefChainBlock129.gpDecoded = some gpd)
    (htx : d.txs = []) (hrel : d.releases = [])
    (F : facts129 d gpd)
    (hpow : Specie.RefChainBlock129.powOkBAt 129 = true)
    (hst : powDigestBytesA Specie.RefChainBlock129.st129RootA
             = Specie.RefChainBlock129.raw128.stateRoot)
    (hrg : powDigestBytesA Specie.RefChainBlock129.ring129RootA
             = Specie.RefChainBlock129.raw128.ringRoot)
    (hsr : powDigestBytesA Specie.RefChainTip.tipStateRootA = Specie.RefChainTip.parentRaw.stateRoot)
    (hrr : powDigestBytesA Specie.RefChainTip.tipRingRootA = Specie.RefChainTip.parentRaw.ringRoot)
    (hex : powDigestBytesA (Specie.RefChainBlock129.exec129A Specie.RefChainTip.tipInSlot
             (toA12 Specie.RefChainTip.tipInCommit)) = Specie.RefChainBlock129.raw129.executionRoot)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = Specie.RefChainBlock129.raw129.bridgeRoot)
    (hrb : ringAt129_eq_ring129B = true)
    (hnb : 0 ≤ Specie.RefChainBlock129.hdr129.nBits)
    (hdec : Specie.Machines.PowSpec.targetOfNBits Specie.RefChainBlock129.hdr129.nBits.toNat = some Tgt)
    (hwork : Specie.Machines.WorkSpec.ofGroups workGroups = Specie.Machines.WorkSpec.workFromTarget Tgt)
    (hacc : accOkB (accGroups 128) workGroups (accGroups 129) 0 0 = true)
    (hmaxcb : Specie.RefChainPrim.Qprod.MAXCB = 2)
    (hg129 : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainBlock129.body129 d) = true)
    (hggp : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainBlock129.gpBodyOf gpd) = true) :
    Specie.Protocol.ChainHistory.Chained 7 Specie.RefChainPrim.Qprod
      (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
      (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
      Specie.Block.PowHeaderRel.headerIdOf
      decG
      Specie.Block.PowHeaderRel.powValidOfModel
      (ringRootM 7 Specie.Poseidon2.PZ)
      (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      ReleaseAccepted
      (Specie.RefChainChain.hdrOf 128) stEmpty (ringAt 129) Specie.Machines.BridgeModel.genesisBridge
      sc coins (accGroups 128)
      (Specie.RefChainChain.hdrOf 129) Specie.RefChainTip.tipState Specie.RefChainTip.tipRing
      Specie.Machines.BridgeModel.genesisBridge
      (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) sc
        (Specie.RefChainBlock129.body129 d)
        (Specie.Protocol.SupplyBlock.mpsOf coins
          (slotOf 7 Specie.RefChainBlock129.hdr129.height) (Specie.RefChainBlock129.body129 d).matured))
      (Specie.Block.BlockComposition.coinsNext 7 coins Specie.RefChainBlock129.hdr129.height
        (Specie.RefChainBlock129.body129 d).coinbase)
      (accGroups 129)
      [(Specie.RefChainChain.hdrOf 129, Specie.RefChainBlock129.body129 d, Tgt)] := by
  have htxb : (Specie.RefChainBlock129.body129 d).txs = [] := by show d.txs = []; exact htx
  have hrelb : (Specie.RefChainBlock129.body129 d).releases = [] := by show d.releases = []; exact hrel
  refine Specie.Protocol.ChainHistory.Chained.step rfl
    (ringAt129_eq_ring129 hrb).symm rfl
    (Specie.Protocol.ValidBlock.toCheckedB
      (valid_block_129 ReleaseAccepted d gpd hd hgp htx hrel F hpow hst hrg hsr hrr hex hbr) hg129 hggp)
    hmaxcb ?_ ?_ ?_ ⟨hnb, hdec, hwork, accChain_of_accOkB _ _ _ _ _ hacc⟩
    (Specie.Protocol.ChainHistory.Chained.nil _ _ _ _ _ _ _)
  · intro k tx htk; rw [htxb] at htk; simp at htk
  · intro r hr; rw [hrelb] at hr; simp at hr
  · intro k tx htk; rw [htxb] at htk; simp at htk

/-- **GENESIS TO HEIGHT 129 — the uniform run with the maturation block on the end.** The recorded list is
    129 blocks, and the far endpoint's state is the tip's entering state as a TERM, not merely a state with
    the same root. -/
theorem chained_to_129 (Tgt : Nat)
    (sc : Specie.Protocol.SupplyLedger.StateCoins) (coins : Specie.Block.BlockComposition.RingCoins)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (hrun : runOkB Tgt 0 128 = true)
    (d gpd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : Specie.RefChainTip.parentDecoded = some d)
    (hgp : Specie.RefChainBlock129.gpDecoded = some gpd)
    (htx : d.txs = []) (hrel : d.releases = [])
    (F : facts129 d gpd)
    (hpow : Specie.RefChainBlock129.powOkBAt 129 = true)
    (hst : powDigestBytesA Specie.RefChainBlock129.st129RootA
             = Specie.RefChainBlock129.raw128.stateRoot)
    (hrg : powDigestBytesA Specie.RefChainBlock129.ring129RootA
             = Specie.RefChainBlock129.raw128.ringRoot)
    (hsr : powDigestBytesA Specie.RefChainTip.tipStateRootA = Specie.RefChainTip.parentRaw.stateRoot)
    (hrr : powDigestBytesA Specie.RefChainTip.tipRingRootA = Specie.RefChainTip.parentRaw.ringRoot)
    (hex : powDigestBytesA (Specie.RefChainBlock129.exec129A Specie.RefChainTip.tipInSlot
             (toA12 Specie.RefChainTip.tipInCommit)) = Specie.RefChainBlock129.raw129.executionRoot)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = Specie.RefChainBlock129.raw129.bridgeRoot)
    (hrb : ringAt129_eq_ring129B = true)
    (hnb : 0 ≤ Specie.RefChainBlock129.hdr129.nBits)
    (hdec : Specie.Machines.PowSpec.targetOfNBits Specie.RefChainBlock129.hdr129.nBits.toNat = some Tgt)
    (hwork : Specie.Machines.WorkSpec.ofGroups workGroups = Specie.Machines.WorkSpec.workFromTarget Tgt)
    (hacc : accOkB (accGroups 128) workGroups (accGroups 129) 0 0 = true)
    (hmaxcb : Specie.RefChainPrim.Qprod.MAXCB = 2)
    (hg129 : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainBlock129.body129 d) = true)
    (hggp : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainBlock129.gpBodyOf gpd) = true) :
    ∃ sc₂ coins₂,
      Specie.Protocol.ChainHistory.Chained 7 Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
        (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
        Specie.Block.PowHeaderRel.headerIdOf
        decG
        Specie.Block.PowHeaderRel.powValidOfModel
        (ringRootM 7 Specie.Poseidon2.PZ)
        (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
          (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
        ReleaseAccepted
        (Specie.RefChainChain.hdrOf 0) stEmpty (ringAt 1) Specie.Machines.BridgeModel.genesisBridge
        sc coins (accGroups 0)
        (Specie.RefChainChain.hdrOf 129) Specie.RefChainTip.tipState Specie.RefChainTip.tipRing
        Specie.Machines.BridgeModel.genesisBridge sc₂ coins₂ (accGroups 129)
        (blocksFrom Tgt 0 128
          ++ [(Specie.RefChainChain.hdrOf 129, Specie.RefChainBlock129.body129 d, Tgt)]) := by
  obtain ⟨sc₁, coins₁, run⟩ := chained_run Tgt 128 0 128 (by omega) (by omega) hrun sc coins
    ReleaseAccepted
  exact ⟨_, _, Specie.Protocol.ChainHistory.chained_append 7 run
    (chained_129 Tgt sc₁ coins₁ ReleaseAccepted d gpd hd hgp htx hrel F hpow hst hrg hsr hrr hex
      hbr hrb hnb hdec hwork hacc hmaxcb hg129 hggp)⟩

/-! ### THE TIP — THE THIRTY-EIGHT FIELDS AT 130 AS A STRUCTURE

`RefChainTip` proves every field at the tip and the lane applies each one, but no `ValidBlock` was ever CONSTRUCTED
there: a field proved is not the structure, and `Chained.step` takes the structure. This assembles it.

Two things are genuinely different from 129 and from the uniform heights, and they are the reason this is
the last block rather than the first: the tip carries a real transaction, so `txs` is not vacuous and
`next_state` runs a spend; and its parent body must be the SAME TERM `RefChainBlock129` validated, `body129`, or the two
instances would be about different height-129 blocks. `tip_parent_body` and `tip_parent_parses` take the
matured content as an argument precisely because neither reads it, so `body129`'s own pop is what goes in. -/

def ctx130 (pb : Body Specie.Protocol.SigVerifyInst.SigWitness) :
    Context Specie.Protocol.SigVerifyInst.SigWitness RingM Specie.Machines.BridgeModel.BridgeM :=
  { parent := Specie.RefChainChain.hdrOf 129,
    older := (Specie.RefChainChain.descFrom Specie.RefChainChain.hdrOf 129).tail,
    parentBody := pb,
    ring := Specie.RefChainTip.tipRing,
    bridge := Specie.Machines.BridgeModel.genesisBridge }

theorem ctx130_ancestors (pb : Body Specie.Protocol.SigVerifyInst.SigWitness) :
    (ctx130 pb).parent :: (ctx130 pb).older
      = Specie.RefChainChain.descFrom Specie.RefChainChain.hdrOf 129 :=
  (descFrom_cons Specie.RefChainChain.hdrOf 129).symm

/-- the header- and body-decidable field inputs at the tip -/
def facts130 (d pd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  (d.coinbase.length = 1
    ∧ 1 ≤ d.coinbase.length ∧ d.coinbase.length ≤ Specie.RefChainPrim.Qprod.MAXCB)
  ∧ Specie.RefChainTip.cbLeavesProp d
  ∧ d.maturedSlots.length = (ringPopM 7 Specie.RefChainTip.tipRing Specie.RefChainTip.tipHeightI).length
  ∧ Specie.RefChainBlock129.versionPropAt Specie.RefChainTip.tipHdr
  ∧ Specie.RefChainBlock129.difficultyPropAt Specie.RefChainTip.tipHdr Specie.RefChainTip.parentHdr
      (Specie.RefChainChain.descFrom Specie.RefChainChain.hdrOf 129)
  ∧ Specie.RefChainBlock129.timePropAt Specie.RefChainTip.tipHdr
      (Specie.RefChainChain.descFrom Specie.RefChainChain.hdrOf 129)
  ∧ Specie.RefChainBlock129.baseFeePropAt Specie.RefChainTip.tipHdr Specie.RefChainTip.parentHdr
      (Specie.RefChainBlock129.body129 pd)
  ∧ Specie.RefChainBlock129.cbAmountsPropAt (Specie.RefChainTip.tipBodyOf d)
  ∧ Specie.RefChainBlock129.cbEmissionPropAt Specie.RefChainTip.tipHdr (Specie.RefChainTip.tipBodyOf d)
  ∧ Specie.RefChainBlock129.sizePropAt (Specie.RefChainTip.tipBodyOf d)
  ∧ Specie.RefChainBlock129.capacityPropAt (Specie.RefChainTip.tipBodyOf d)
  ∧ Specie.RefChainBlock129.noReusePropAt (Specie.RefChainTip.tipBodyOf d)
  ∧ Specie.RefChainBlock129.noDoubleWritePropAt (Specie.RefChainTip.tipBodyOf d)
  ∧ Specie.RefChainBlock129.insertsEmptyPropAt Specie.RefChainTip.tipState (Specie.RefChainTip.tipBodyOf d)
  ∧ Specie.Block.PowHeaderRel.digestWord (Specie.RefChainChain.rawAt 130).payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot Specie.RefChainTip.tipWords
  ∧ Specie.Block.PowHeaderRel.digestWord Specie.RefChainTip.parentRaw.payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot Specie.RefChainTip.parentWords
  ∧ (Specie.RefChainChain.rawAt 129).bridgeRoot = (Specie.RefChainChain.rawAt 130).bridgeRoot
  ∧ Specie.RefChainChain.linkOkB 129 = true
  ∧ Specie.RefChainChain.chainOkB = true

instance (d pd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Decidable (facts130 d pd) := by unfold facts130; infer_instance

/-- the nine decidable facts about the tip's ONE transaction that `tip_txs_of_facts` consumes -/
def txFacts130 (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  Specie.RefChainTip.txArithProp tx
  ∧ Specie.RefChainTip.txCommitProp tx
  ∧ Specie.RefChainTip.witCanonProp i0.sig
  ∧ Specie.RefChainTip.txWordsProp tx i0.sig
  ∧ Specie.RefChainTip.tipDigitsProp i0.sig
  ∧ (0 ≤ i0.sig.leafIndex ∧ i0.sig.leafIndex < 2 ^ 16)
  ∧ Specie.RefChainTip.tipRootIsOwnerProp i0.sig
  ∧ Specie.RefChainTip.tipOwnerIsRootProp i0.coin
  ∧ Specie.RefChainTip.ownerRootCanonProp

instance (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness) : Decidable (txFacts130 tx i0) := by
  unfold txFacts130; infer_instance

/-- **THE TIP IS A VALID BLOCK — all thirty-eight fields as ONE STRUCTURE, over a real transaction.** -/
theorem valid_block_130
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (d pd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness)
    (o1 o2 : Specie.Protocol.Output) (mc : Word) (ms : Nat)
    (hd : Specie.RefChainTip.tipDecoded = some d)
    (hpd : Specie.RefChainTip.parentDecoded = some pd)
    (htx : d.txs = [tx]) (hrel : d.releases = [])
    (hin : tx.inputs = [i0]) (hout : tx.outputs = [o1, o2])
    (hmat : (Specie.RefChainTip.tipBodyOf d).matured = [(mc, ms)])
    (hspend : tx.kind = Kind.spend) (hislot : i0.slot = Specie.RefChainTip.tipInSlot)
    (F : facts130 d pd) (T : txFacts130 tx i0)
    (hpow : Specie.RefChainTip.powOkB = true)
    (hps : powDigestBytesA Specie.RefChainTip.tipStateRootA = Specie.RefChainTip.parentRaw.stateRoot)
    (hpr : powDigestBytesA Specie.RefChainTip.tipRingRootA = Specie.RefChainTip.parentRaw.ringRoot)
    (hrr : powDigestBytesA (Specie.RefChainTip.tipRingNextRootA d)
             = (Specie.RefChainChain.rawAt 130).ringRoot)
    (hsr : powDigestBytesA (Specie.RefChainTip.tipStateNextRootA o1.slot o2.slot ms
             (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) mc)
           = (Specie.RefChainChain.rawAt 130).stateRoot)
    (hex : powDigestBytesA (Specie.RefChainTip.tipExecA ms i0.slot o1.slot o2.slot (toA12 mc)
             (Specie.DigEval.commitA i0.coin) (Specie.DigEval.commitA o1.coin)
             (Specie.DigEval.commitA o2.coin)) = (Specie.RefChainChain.rawAt 130).executionRoot)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = (Specie.RefChainChain.rawAt 130).bridgeRoot) :
    ValidBlock Specie.RefChainPrim.Qprod (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
      (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
      Specie.Block.PowHeaderRel.headerIdOf
      (Specie.RefChainTxParse.decodeCTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H)
      Specie.Block.PowHeaderRel.powValidOfModel
      (ringPopM 7) (ringStepM 7) (ringRootM 7 Specie.Poseidon2.PZ)
      (Specie.Machines.BridgeModel.BridgeStepM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      ReleaseAccepted
      (ctx130 (Specie.RefChainBlock129.body129 pd)) Specie.RefChainTip.tipState
      Specie.RefChainTip.tipHdr (Specie.RefChainTip.tipBodyOf d)
      (Specie.RefChainTip.tipStateNextOf o1.slot o2.slot ms
        (commit Specie.RefChainPrim.H o1.coin) (commit Specie.RefChainPrim.H o2.coin) mc)
      (Specie.RefChainTip.tipRingNext d) Specie.Machines.BridgeModel.genesisBridge := by
  obtain ⟨⟨hone, hc1, hc2⟩, hleaf, hlen, hver, hdiff, htime, hbf, hcba, hcbe, hsz, hcap,
          hnr, hndw, hie, hpay, hppay, hbsame, hlink, hchain⟩ := F
  obtain ⟨harith, hcommit, hcanon, hwords, hdigits, hidx, hroot, howner, hcan⟩ := T
  have hrelb : (Specie.RefChainTip.tipBodyOf d).releases = [] := by show d.releases = []; exact hrel
  have htxb : (Specie.RefChainTip.tipBodyOf d).txs = [tx] := by show d.txs = [tx]; exact htx
  refine
    { chain := ?_, covered := ?_, parent_body := ?_, parent_parses := ?_, parent_state := ?_,
      parent_ring := ?_, parent_bridge := ?_, height := ?_, prev := ?_, version := hver,
      pow := ?_, difficulty := ?_, time := ?_, base_fee := hbf, parses := ?_, payload := ?_,
      size := hsz, capacity := hcap, cb_count := ?_, cb_amounts := hcba, cb_emission := hcbe,
      cb_salt := ?_, cb_leaves := ?_, matured_from_ring := ?_, ring := ?_, ring_root := ?_,
      txs := ?_, no_reuse := hnr, no_double_write := hndw, inserts_empty := hie,
      releases := ?_, release_height := ?_, release_amounts := ?_, bridge := ?_, bridge_root := ?_,
      next_state := ?_, state_root := ?_, execution_root := ?_, bridge_count := by
        apply le_trans (bridgeOpCount_le_lengths _)
        simp only [htxb, hrelb, List.length_cons, List.length_nil] <;> decide,
      bridge_position := bridgeTxSuffix_of_last _ ?_ }
  · show Chain Specie.Block.PowHeaderRel.headerIdOf
      ((ctx130 (Specie.RefChainBlock129.body129 pd)).parent
        :: (ctx130 (Specie.RefChainBlock129.body129 pd)).older)
    rw [ctx130_ancestors]
    exact chain_at 129 (by omega) hchain
  · show ((((ctx130 (Specie.RefChainBlock129.body129 pd)).parent
        :: (ctx130 (Specie.RefChainBlock129.body129 pd)).older)).getLast?).map Header.height = some 0
    rw [ctx130_ancestors]
    exact covered_at 129
  · exact Specie.RefChainTip.tip_parent_body pd
      (ringPopM 7 Specie.RefChainBlock129.ring129 Specie.RefChainBlock129.h129) hppay
  · exact Specie.RefChainTip.tip_parent_parses pd
      (ringPopM 7 Specie.RefChainBlock129.ring129 Specie.RefChainBlock129.h129) hpd
  · exact Specie.RefChainTip.tip_parent_state hps
  · exact (Specie.RefChainTip.tip_parent_ring hpr).symm
  · exact Specie.RefChainTip.tip_parent_bridge Specie.RefChainPrim.Qprod hbsame hbr
  · exact height_at 129
  · exact prev_at 129 hlink
  · exact Specie.RefChainTip.tip_pow_of_powOkB hpow
  · rw [ctx130_ancestors]; exact hdiff
  · rw [ctx130_ancestors]; exact htime
  · exact Specie.RefChainTip.tip_parses d hd
  · exact Specie.RefChainTip.tip_payload d hpay
  · exact Specie.RefChainTip.tip_cb_count d hc1 hc2
  · exact Specie.RefChainTip.tip_cb_salt d
  · exact Specie.RefChainTip.tip_cb_leaves d hone hleaf
  · exact Specie.RefChainTip.tip_matured_from_ring d hlen
  · exact Specie.RefChainTip.tip_ring_step d hone
  · exact Specie.RefChainTip.tip_ring_root d hrr
  · exact Specie.RefChainTip.tip_txs_of_facts d tx i0
      htx hin hspend harith hcommit hcanon hwords hdigits hidx hroot howner hcan
  · exact (Specie.RefChainTip.tip_release_fields_vacuous ReleaseAccepted
      Specie.Machines.BridgeModel.genesisBridge d hrel).1
  · exact (Specie.RefChainTip.tip_release_fields_vacuous ReleaseAccepted
      Specie.Machines.BridgeModel.genesisBridge d hrel).2.1
  · exact (Specie.RefChainTip.tip_release_fields_vacuous ReleaseAccepted
      Specie.Machines.BridgeModel.genesisBridge d hrel).2.2
  · rw [htxb, hrelb]
    exact Specie.RefChainTip.tip_bridge Specie.RefChainPrim.Qprod tx hspend
  · exact Specie.RefChainTip.tip_bridge_root Specie.RefChainPrim.Qprod hbr
  · exact Specie.RefChainTip.tip_next_state d tx i0 o1 o2 mc ms htx hrel hmat hin hislot hout
  · exact Specie.RefChainTip.tip_state_root o1.slot o2.slot ms
      (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o1.coin)
      (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o2.coin) mc hsr
  · exact (Specie.RefChainTip.tip_execution_root ms i0.slot o1.slot o2.slot (holds_toA12 mc)
      (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl i0.coin)
      (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o1.coin)
      (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o2.coin) hex).trans
      (Specie.RefChainTip.tip_opTable_fold d tx i0 o1 o2 mc ms htx hrel hmat hin hout hspend).symm
  · intro k t hk hv
    rw [htxb] at hk
    cases k with
    | zero =>
      simp at hk
      subst hk
      exact absurd (by simp [hspend, Kind.version]) hv
    | succ k => simp at hk

/-! ### THE TIP'S TWO NON-VACUOUS SIDE CONDITIONS

`Chained.step` asks three things of the body beyond `ValidBlock`. At every uniform height and at 129 all
three are vacuous, because those bodies carry no transaction. At the tip two of them are REAL:

  * `hinz`, that the spent coin's commitment is not `ZERO`. This one closes here: `tip_inputs_exist`
    already says the entering state holds that commitment at the input's slot, the entering state is
    `tipState`, and `tipState tipInSlot` is `tipInCommit` by construction — so the obligation reduces to
    one decidable word comparison.

  * `hsa`, `Specie.Protocol.SupplyLedger.SpendsAgree` at the entering LEDGER. This one does NOT close here, and the reason
    is worth stating precisely rather than hiding in a premise: the ledger entering the tip is whatever the
    128-height run left, and `chained_run` binds that existentially. The obligation is
    `sc i.slot = some c → commit H c = commit H i.coin → c.amount = i.coin.amount`, which is decidable
    ONCE `sc` is a term — the ring coins at slot 1 are height 1's coinbase and its amount is the emission,
    the same integer the tip's input claims. Reaching it means naming the run's outgoing ledger instead of
    existentially binding it. Until then `chained_130` carries `hsa` as a visible hypothesis.
-/

/-- the spent coin's commitment is the entering state's own occupied leaf, so non-zero is one comparison -/
theorem tip_input_commit_ne_zero (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness) (hin : tx.inputs = [i0])
    (hislot : i0.slot = Specie.RefChainTip.tipInSlot)
    (hcommit : Specie.RefChainTip.txCommitProp tx)
    (hnz : Specie.RefChainTip.tipInCommit ≠ ZERO) :
    commit (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) i0.coin ≠ ZERO := by
  show commit Specie.RefChainPrim.H i0.coin ≠ ZERO
  have hmem : i0 ∈ tx.inputs := by rw [hin]; exact List.mem_singleton_self i0
  have h := Specie.RefChainTip.tip_inputs_exist tx hcommit i0 hmem
  rw [hislot] at h
  have hw : Specie.RefChainTip.tipState Specie.RefChainTip.tipInSlot = Specie.RefChainTip.tipInCommit := by
    simp [Specie.RefChainTip.tipState, State.write]
  rw [hw] at h
  rw [← h]
  exact hnz

/-- **THE `Chained` STEP AT THE TIP.** `hsa` is the one premise this file does not discharge; see the
    section header for exactly what closing it requires. Everything else is proved. -/
theorem chained_130 (Tgt : Nat)
    (sc : Specie.Protocol.SupplyLedger.StateCoins) (coins : Specie.Block.BlockComposition.RingCoins)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (d pd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness)
    (o1 o2 : Specie.Protocol.Output) (mc : Word) (ms : Nat)
    (hd : Specie.RefChainTip.tipDecoded = some d)
    (hpd : Specie.RefChainTip.parentDecoded = some pd)
    (htx : d.txs = [tx]) (hrel : d.releases = [])
    (hin : tx.inputs = [i0]) (hout : tx.outputs = [o1, o2])
    (hmat : (Specie.RefChainTip.tipBodyOf d).matured = [(mc, ms)])
    (hspend : tx.kind = Kind.spend) (hislot : i0.slot = Specie.RefChainTip.tipInSlot)
    (F : facts130 d pd) (T : txFacts130 tx i0)
    (hpow : Specie.RefChainTip.powOkB = true)
    (hps : powDigestBytesA Specie.RefChainTip.tipStateRootA = Specie.RefChainTip.parentRaw.stateRoot)
    (hpr : powDigestBytesA Specie.RefChainTip.tipRingRootA = Specie.RefChainTip.parentRaw.ringRoot)
    (hrr : powDigestBytesA (Specie.RefChainTip.tipRingNextRootA d)
             = (Specie.RefChainChain.rawAt 130).ringRoot)
    (hsr : powDigestBytesA (Specie.RefChainTip.tipStateNextRootA o1.slot o2.slot ms
             (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) mc)
           = (Specie.RefChainChain.rawAt 130).stateRoot)
    (hex : powDigestBytesA (Specie.RefChainTip.tipExecA ms i0.slot o1.slot o2.slot (toA12 mc)
             (Specie.DigEval.commitA i0.coin) (Specie.DigEval.commitA o1.coin)
             (Specie.DigEval.commitA o2.coin)) = (Specie.RefChainChain.rawAt 130).executionRoot)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = (Specie.RefChainChain.rawAt 130).bridgeRoot)
    (hnz : Specie.RefChainTip.tipInCommit ≠ ZERO)
    (hsa : ∀ k : Nat, ∀ t ∈ (Specie.RefChainTip.tipBodyOf d).txs[k]?,
      Specie.Protocol.SupplyLedger.SpendsAgree (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
        (Specie.Protocol.SupplyLedger.runLedger sc (Specie.RefChainTip.tipBodyOf d).txs k) t)
    (hnb : 0 ≤ Specie.RefChainTip.tipHdr.nBits)
    (hdec : Specie.Machines.PowSpec.targetOfNBits Specie.RefChainTip.tipHdr.nBits.toNat = some Tgt)
    (hwork : Specie.Machines.WorkSpec.ofGroups workGroups = Specie.Machines.WorkSpec.workFromTarget Tgt)
    (hacc : accOkB (accGroups 129) workGroups (accGroups 130) 0 0 = true)
    (hmaxcb : Specie.RefChainPrim.Qprod.MAXCB = 2)
    (hg130 : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainTip.tipBodyOf d) = true)
    (hgpar : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainBlock129.body129 pd) = true) :
    Specie.Protocol.ChainHistory.Chained 7 Specie.RefChainPrim.Qprod
      (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
      (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
      Specie.Block.PowHeaderRel.headerIdOf
      decG
      Specie.Block.PowHeaderRel.powValidOfModel
      (ringRootM 7 Specie.Poseidon2.PZ)
      (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      ReleaseAccepted
      (Specie.RefChainChain.hdrOf 129) Specie.RefChainTip.tipState Specie.RefChainTip.tipRing
      Specie.Machines.BridgeModel.genesisBridge sc coins (accGroups 129)
      (Specie.RefChainChain.hdrOf 130)
      (Specie.RefChainTip.tipStateNextOf o1.slot o2.slot ms
        (commit Specie.RefChainPrim.H o1.coin) (commit Specie.RefChainPrim.H o2.coin) mc)
      (Specie.RefChainTip.tipRingNext d) Specie.Machines.BridgeModel.genesisBridge
      (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) sc
        (Specie.RefChainTip.tipBodyOf d)
        (Specie.Protocol.SupplyBlock.mpsOf coins
          (slotOf 7 Specie.RefChainTip.tipHdr.height) (Specie.RefChainTip.tipBodyOf d).matured))
      (Specie.Block.BlockComposition.coinsNext 7 coins Specie.RefChainTip.tipHdr.height
        (Specie.RefChainTip.tipBodyOf d).coinbase)
      (accGroups 130)
      [(Specie.RefChainChain.hdrOf 130, Specie.RefChainTip.tipBodyOf d, Tgt)] := by
  have hrelb : (Specie.RefChainTip.tipBodyOf d).releases = [] := by show d.releases = []; exact hrel
  have htxb : (Specie.RefChainTip.tipBodyOf d).txs = [tx] := by show d.txs = [tx]; exact htx
  refine Specie.Protocol.ChainHistory.Chained.step rfl rfl rfl
    (Specie.Protocol.ValidBlock.toCheckedB
      (valid_block_130 ReleaseAccepted d pd tx i0 o1 o2 mc ms hd hpd htx hrel hin hout hmat
        hspend hislot F T hpow hps hpr hrr hsr hex hbr) hg130 hgpar)
    hmaxcb ?_ ?_ hsa ⟨hnb, hdec, hwork, accChain_of_accOkB _ _ _ _ _ hacc⟩
    (Specie.Protocol.ChainHistory.Chained.nil _ _ _ _ _ _ _)
  · -- NO `subst` here. `subst ht` would eliminate `tx`, and `subst` on `i = i0` would eliminate `i0`,
    -- leaving the final term with no names to apply — which is exactly how this read `unknown
    -- identifier 'tx'` on the first run. Rewriting keeps both.
    intro k t htk i hi
    rw [htxb] at htk
    have ht : t = tx := by
      rcases k with _ | k
      · rw [Option.mem_def, List.getElem?_cons_zero, Option.some.injEq] at htk
        exact htk.symm
      · rw [Option.mem_def] at htk
        simp at htk
    rw [ht] at hi
    have hii : i = i0 := by rw [hin] at hi; simpa using hi
    rw [hii]
    exact tip_input_commit_ne_zero tx i0 hin hislot T.2.1 hnz
  · intro r hr; rw [hrelb] at hr; simp at hr

/-- **`SpendsAgree` over an EMPTY ledger, which is NOT the obligation the run leaves.** Written so
    `chained_130` can be exercised end to end while the run's outgoing ledger is still existentially
    bound. At the tip the real ledger HAS an entry at the spent slot — the coin height 1 mined and 129
    matured — so this is a weaker premise than the composition needs, and saying so is the point. -/
theorem spendsAgree_empty_ledger (txs : List (Tx Specie.Protocol.SigVerifyInst.SigWitness))
    (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) (hone : txs = [tx]) :
    ∀ k : Nat, ∀ t ∈ txs[k]?,
      Specie.Protocol.SupplyLedger.SpendsAgree (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
        (Specie.Protocol.SupplyLedger.runLedger Specie.Protocol.SupplyLedger.genesisLedger txs k) t := by
  subst hone
  intro k t ht
  cases k with
  | zero =>
    intro i _ c hc _
    exact absurd hc (by simp [Specie.Protocol.SupplyLedger.genesisLedger, Specie.Protocol.SupplyLedger.runLedger])
  | succ n =>
    rw [Option.mem_def] at ht
    simp at ht


/-! ### NAMING THE RUN'S OUTGOING LEDGER, WHICH IS WHAT THE TIP'S `SpendsAgree` NEEDS

`chained_run` binds its outgoing `StateCoins` and `RingCoins` existentially, and that is
exactly what blocks the tip: `Chained.step`'s `hsa` is a statement ABOUT the entering ledger, so an
existential endpoint leaves nothing to decide. The remedy is to name it. `ledgerRun` is the same threading
the `Chained` indices already perform, written as a function, so the run's far endpoint is a TERM.

With the endpoint named, the tip's obligation becomes arithmetic over real data:

  * nothing matures and no transaction runs below 129, so the STATE ledger is untouched across the whole
    uniform run — `ledgerRun_fst`, an induction over the same `runOkB` the run itself consumes;
  * the RING record is not untouched: every height writes its own slot. Slot 1 is written at height 1 and
    at no other height from 2 to 128, because `slotOf` is `height % 128` — so the coins the run leaves at
    slot 1 are height 1's coinbase, and `ledgerRun_snd_off` carries that through the remaining 127 steps;
  * height 129 pops slot 1 into the state ledger, so the ledger entering the tip holds exactly that coin
    at exactly the slot the tip's transaction spends;
  * and then `SpendsAgree` reduces to ONE integer comparison — the matured coin's amount against the
    amount the transaction claims for it.
-/

/-- the ledger pair a run threads: `k` steps from height `m`. This is not a new rule — it is the same
    `nextLedger` / `coinsNext` the `Chained` indices carry, named so the endpoint can be computed. -/
def ledgerRun : Nat → Nat →
    Specie.Protocol.SupplyLedger.StateCoins × Specie.Block.BlockComposition.RingCoins →
    Specie.Protocol.SupplyLedger.StateCoins × Specie.Block.BlockComposition.RingCoins
  | _, 0, p => p
  | m, k + 1, p =>
      ledgerRun (m + 1) k
        (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) p.1 (bodyAtD (m + 1))
           (Specie.Protocol.SupplyBlock.mpsOf p.2
             (slotOf 7 (Specie.RefChainChain.hdrOf (m + 1)).height) (bodyAtD (m + 1)).matured),
         Specie.Block.BlockComposition.coinsNext 7 p.2 (Specie.RefChainChain.hdrOf (m + 1)).height
           (bodyAtD (m + 1)).coinbase)

/-- ONE step of the threading, as a rewrite. `simp only [ledgerRun]` would unfold it to the bottom and
    build a 128-deep term; this unfolds exactly once. -/
theorem ledgerRun_succ (m k : Nat)
    (p : Specie.Protocol.SupplyLedger.StateCoins × Specie.Block.BlockComposition.RingCoins) :
    ledgerRun m (k + 1) p
      = ledgerRun (m + 1) k
        (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) p.1 (bodyAtD (m + 1))
           (Specie.Protocol.SupplyBlock.mpsOf p.2
             (slotOf 7 (Specie.RefChainChain.hdrOf (m + 1)).height) (bodyAtD (m + 1)).matured),
         Specie.Block.BlockComposition.coinsNext 7 p.2 (Specie.RefChainChain.hdrOf (m + 1)).height
           (bodyAtD (m + 1)).coinbase) := rfl

/-- **THE RUN, WITH ITS LEDGER NAMED.** Identical to `chained_run` except that the outgoing ledger and
    ring record are `ledgerRun`'s value rather than existential variables. -/
theorem chained_run_L (Tgt : Nat) : ∀ (k m N : Nat), m + k = N → N ≤ 128 → runOkB Tgt m k = true →
    ∀ (sc : Specie.Protocol.SupplyLedger.StateCoins) (coins : Specie.Block.BlockComposition.RingCoins)
      (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop),
      Specie.Protocol.ChainHistory.Chained 7 Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
        (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
        Specie.Block.PowHeaderRel.headerIdOf
        decG
        Specie.Block.PowHeaderRel.powValidOfModel
        (ringRootM 7 Specie.Poseidon2.PZ)
        (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
          (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
        ReleaseAccepted
        (Specie.RefChainChain.hdrOf m) stEmpty (ringAt (m + 1)) Specie.Machines.BridgeModel.genesisBridge
        sc coins (accGroups m)
        (Specie.RefChainChain.hdrOf N) stEmpty (ringAt (N + 1))
        Specie.Machines.BridgeModel.genesisBridge
        (ledgerRun m k (sc, coins)).1 (ledgerRun m k (sc, coins)).2 (accGroups N)
        (blocksFrom Tgt m k) := by
  intro k
  induction k with
  | zero =>
    intro m N hN _ _ sc coins RA
    have : N = m := by omega
    subst this
    exact Specie.Protocol.ChainHistory.Chained.nil _ _ _ _ _ _ _
  | succ n ih =>
    intro m N hN hle hrun sc coins RA
    have hstep : stepOkB Tgt m = true := by
      unfold runOkB at hrun
      have := (List.all_eq_true.mp hrun) 0 (List.mem_range.mpr (by omega))
      simpa using this
    have hrest : runOkB Tgt (m + 1) n = true := by
      unfold runOkB at hrun ⊢
      refine List.all_eq_true.mpr (fun j hj => ?_)
      have hj' : j < n := List.mem_range.mp hj
      have h2 := (List.all_eq_true.mp hrun) (j + 1) (List.mem_range.mpr (by omega))
      have hidx : m + (j + 1) = m + 1 + j := by omega
      rw [hidx] at h2
      exact h2
    have head := chained_step_of_B Tgt m (by omega) hstep sc coins RA
    have tail := ih (m + 1) N (by omega) hle hrest
      (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) sc (bodyAtD (m + 1))
        (Specie.Protocol.SupplyBlock.mpsOf coins
          (slotOf 7 (Specie.RefChainChain.hdrOf (m + 1)).height) (bodyAtD (m + 1)).matured))
      (Specie.Block.BlockComposition.coinsNext 7 coins (Specie.RefChainChain.hdrOf (m + 1)).height
        (bodyAtD (m + 1)).coinbase) RA
    have glued := Specie.Protocol.ChainHistory.chained_append 7 head tail
    show Specie.Protocol.ChainHistory.Chained 7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (blocksFrom Tgt m (n + 1))
    show Specie.Protocol.ChainHistory.Chained 7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ([(Specie.RefChainChain.hdrOf (m + 1), bodyAtD (m + 1), Tgt)] ++ blocksFrom Tgt (m + 1) n)
    exact glued

/-! ### WHAT THE UNIFORM BODIES LEAVE BEHIND -/

/-- a uniform body carries no transaction, no release and nothing matured — read off the step's own
    Boolean rather than restated -/
theorem uniform_body_empty (Tgt m : Nat) (h : stepOkB Tgt m = true) :
    (bodyAtD (m + 1)).txs = [] ∧ (bodyAtD (m + 1)).releases = []
      ∧ (bodyAtD (m + 1)).matured = [] := by
  unfold stepOkB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdec0, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  cases hA : decAt (m + 1) with
  | none => rw [hA] at hdec0; exact absurd hdec0 (by simp)
  | some d =>
    cases hB : decAt m with
    | none => rw [hA, hB] at hdec0; exact absurd hdec0 (by simp)
    | some pd =>
      rw [hA, hB] at hdec0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdec0
      obtain ⟨hE, F⟩ := hdec0
      obtain ⟨htx, hrel⟩ := uniformEmpty_of_B d hE
      have hms : d.maturedSlots = [] := F.1.2
      rw [bodyAtD_eq (m + 1) d hA]
      refine ⟨htx, hrel, ?_⟩
      simp [bodyAt, Specie.RefChainTip.bodyOfDecodedMatured, hms]

/-- **the STATE ledger does not move across the uniform run.** Nothing matures below 129 and no uniform
    body carries a transaction or a release, so every `nextLedger` in the run is the identity on it. -/
theorem ledgerRun_fst (Tgt : Nat) : ∀ (k m : Nat), runOkB Tgt m k = true →
    ∀ p, (ledgerRun m k p).1 = p.1 := by
  intro k
  induction k with
  | zero => intro m _ p; rfl
  | succ n ih =>
    intro m hrun p
    have hstep : stepOkB Tgt m = true := by
      unfold runOkB at hrun
      have := (List.all_eq_true.mp hrun) 0 (List.mem_range.mpr (by omega))
      simpa using this
    have hrest : runOkB Tgt (m + 1) n = true := by
      unfold runOkB at hrun ⊢
      refine List.all_eq_true.mpr (fun j hj => ?_)
      have hj' : j < n := List.mem_range.mp hj
      have h2 := (List.all_eq_true.mp hrun) (j + 1) (List.mem_range.mpr (by omega))
      have hidx : m + (j + 1) = m + 1 + j := by omega
      rw [hidx] at h2
      exact h2
    obtain ⟨htx, hrel, hmat⟩ := uniform_body_empty Tgt m hstep
    have hmps : Specie.Protocol.SupplyBlock.mpsOf p.2
        (slotOf 7 (Specie.RefChainChain.hdrOf (m + 1)).height) (bodyAtD (m + 1)).matured
          = ([] : List (Coin × Nat)) := by
      unfold Specie.Protocol.SupplyBlock.mpsOf Specie.Protocol.SupplyLedger.maturedPairs
      rw [hmat]
      simp
    rw [ledgerRun_succ, ih (m + 1) hrest, hmps]
    unfold Specie.Protocol.SupplyLedger.nextLedger
    rw [hrel, htx]
    rfl

/-! ### THE RING RECORD AT SLOT 1

`slotOf` is `height % 128`, so slot 1 is written at height 1 and again only at height 129. Over heights 2
to 128 it is untouched, which is what carries height 1's coinbase all the way to the maturation block. -/

/-- a bounded `∀` needs its instance named, and BEFORE the definition that uses it -/
instance : Decidable
    (∀ i, i < 129 → 2 ≤ i → slotOf 7 (Specie.RefChainChain.hdrOf i).height ≠ 1) :=
  Nat.decidableBallLT 129 _

/-- the three slot facts the ledger argument needs, as one Boolean -/
def slotsOkB : Bool :=
  decide (slotOf 7 (Specie.RefChainChain.hdrOf 1).height = 1)
  && decide (slotOf 7 Specie.RefChainBlock129.hdr129.height = 1)
  && decide (∀ i, i < 129 → 2 ≤ i → slotOf 7 (Specie.RefChainChain.hdrOf i).height ≠ 1)

/-- **the ring record at a slot no step writes is carried through unchanged** -/
theorem ledgerRun_snd_off (j : Nat) : ∀ (k m : Nat),
    (∀ i, m + 1 ≤ i → i ≤ m + k → slotOf 7 (Specie.RefChainChain.hdrOf i).height ≠ j) →
    ∀ p, (ledgerRun m k p).2 j = p.2 j := by
  intro k
  induction k with
  | zero => intro m _ p; rfl
  | succ n ih =>
    intro m hne p
    rw [ledgerRun_succ, ih (m + 1) (fun i h1 h2 => hne i (by omega) (by omega))]
    show (Specie.Block.BlockComposition.coinsNext 7 p.2 (Specie.RefChainChain.hdrOf (m + 1)).height
      (bodyAtD (m + 1)).coinbase) j = p.2 j
    unfold Specie.Block.BlockComposition.coinsNext
    exact if_neg (fun hj => hne (m + 1) (by omega) (by omega) hj.symm)

/-! ### THE RUN'S ENDPOINT, WRITTEN SO ITS FIRST STEP IS VISIBLE

`L128` is `ledgerRun 0 128` from the genesis ledger — but stated as 127 steps from height 1's own result,
so the one step that writes slot 1 is a term rather than something to be dug out of a literal. The two
spellings are the same by the function's defining equation, which `L128_eq` records. -/

/-- what height 1 alone leaves -/
def L1 : Specie.Protocol.SupplyLedger.StateCoins × Specie.Block.BlockComposition.RingCoins :=
  (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
     Specie.Protocol.SupplyLedger.genesisLedger (bodyAtD 1)
     (Specie.Protocol.SupplyBlock.mpsOf (fun _ => [])
       (slotOf 7 (Specie.RefChainChain.hdrOf 1).height) (bodyAtD 1).matured),
   Specie.Block.BlockComposition.coinsNext 7 (fun _ => []) (Specie.RefChainChain.hdrOf 1).height
     (bodyAtD 1).coinbase)

/-- the ledger pair the uniform run leaves -/
def L128 : Specie.Protocol.SupplyLedger.StateCoins × Specie.Block.BlockComposition.RingCoins := ledgerRun 1 127 L1

theorem L128_eq :
    ledgerRun 0 128 (Specie.Protocol.SupplyLedger.genesisLedger, fun _ => []) = L128 := rfl

theorem L128_fst (Tgt : Nat) (hrun : runOkB Tgt 0 128 = true) :
    L128.1 = Specie.Protocol.SupplyLedger.genesisLedger := by
  rw [← L128_eq]
  exact ledgerRun_fst Tgt 128 0 hrun _

/-- **the coins the run leaves at slot 1 ARE height 1's coinbase.** Written at height 1 and at no height
    from 2 to 128. -/
theorem L128_snd_one (hs : slotsOkB = true) : L128.2 1 = (bodyAtD 1).coinbase := by
  have h1 : slotOf 7 (Specie.RefChainChain.hdrOf 1).height = 1 := by
    unfold slotsOkB at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs.1.1
  have hoff : ∀ i, i < 129 → 2 ≤ i → slotOf 7 (Specie.RefChainChain.hdrOf i).height ≠ 1 := by
    unfold slotsOkB at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs.2
  show (ledgerRun 1 127 L1).2 1 = _
  rw [ledgerRun_snd_off 1 127 1 (fun i hi1 hi2 => hoff i (by omega) (by omega)) L1]
  show (Specie.Block.BlockComposition.coinsNext 7 (fun _ => ([] : List Coin))
    (Specie.RefChainChain.hdrOf 1).height (bodyAtD 1).coinbase) 1 = _
  unfold Specie.Block.BlockComposition.coinsNext
  exact if_pos h1.symm

/-! ### THE LEDGER ENTERING THE TIP, AND `SpendsAgree` OVER IT -/

/-- the ledger pair the height-129 step leaves — the state ledger with the matured coin written in -/
def L129 (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Specie.Protocol.SupplyLedger.StateCoins × Specie.Block.BlockComposition.RingCoins :=
  (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) L128.1
     (Specie.RefChainBlock129.body129 d)
     (Specie.Protocol.SupplyBlock.mpsOf L128.2
       (slotOf 7 Specie.RefChainBlock129.hdr129.height) (Specie.RefChainBlock129.body129 d).matured),
   Specie.Block.BlockComposition.coinsNext 7 L128.2 Specie.RefChainBlock129.hdr129.height
     (Specie.RefChainBlock129.body129 d).coinbase)

/-- **the ledger entering the tip holds height 1's coinbase at the slot the tip spends.** -/
theorem L129_fst (Tgt : Nat) (hrun : runOkB Tgt 0 128 = true) (hs : slotsOkB = true)
    (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) (c1 : Coin)
    (hcb1 : (bodyAtD 1).coinbase = [c1])
    (htx : (Specie.RefChainBlock129.body129 d).txs = [])
    (hrel : (Specie.RefChainBlock129.body129 d).releases = [])
    (hmat : (Specie.RefChainBlock129.body129 d).matured
              = [(Specie.RefChainTip.tipInCommit, Specie.RefChainTip.tipInSlot)]) :
    (L129 d).1
      = Specie.Protocol.SupplyLedger.writeL Specie.Protocol.SupplyLedger.genesisLedger Specie.RefChainTip.tipInSlot c1 := by
  have h129 : slotOf 7 Specie.RefChainBlock129.hdr129.height = 1 := by
    unfold slotsOkB at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs.1.2
  unfold L129
  show Specie.Protocol.SupplyLedger.nextLedger _ L128.1 _ _ = _
  rw [L128_fst Tgt hrun]
  unfold Specie.Protocol.SupplyLedger.nextLedger
  rw [hrel, htx]
  have hmps : Specie.Protocol.SupplyBlock.mpsOf L128.2
      (slotOf 7 Specie.RefChainBlock129.hdr129.height) (Specie.RefChainBlock129.body129 d).matured
        = [(c1, Specie.RefChainTip.tipInSlot)] := by
    unfold Specie.Protocol.SupplyBlock.mpsOf Specie.Protocol.SupplyLedger.maturedPairs
    rw [hmat, h129, L128_snd_one hs, hcb1]
    rfl
  rw [hmps]
  rfl

/-- **`SpendsAgree` AT THE TIP, DISCHARGED.** One integer comparison: the amount the chain minted at
    height 1 against the amount the tip's transaction claims for the coin it spends. -/
theorem tip_spendsAgree (dT : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness) (c1 : Coin) (sc : Specie.Protocol.SupplyLedger.StateCoins)
    (hsc : sc = Specie.Protocol.SupplyLedger.writeL Specie.Protocol.SupplyLedger.genesisLedger Specie.RefChainTip.tipInSlot c1)
    (htxb : (Specie.RefChainTip.tipBodyOf dT).txs = [tx]) (hin : tx.inputs = [i0])
    (hislot : i0.slot = Specie.RefChainTip.tipInSlot)
    (hamt : c1.amount = i0.coin.amount) :
    ∀ k : Nat, ∀ t ∈ (Specie.RefChainTip.tipBodyOf dT).txs[k]?,
      Specie.Protocol.SupplyLedger.SpendsAgree (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
        (Specie.Protocol.SupplyLedger.runLedger sc (Specie.RefChainTip.tipBodyOf dT).txs k) t := by
  intro k t ht
  rw [htxb] at ht
  cases k with
  | zero =>
    -- NO `subst`: it would eliminate one of `t`/`tx` and one of `i`/`i0`, and the closing term names
    -- both. Rewriting keeps every name alive.
    rw [Option.mem_def, List.getElem?_cons_zero, Option.some.injEq] at ht
    intro i hi c hc _
    rw [← ht, hin] at hi
    have hii : i = i0 := by simpa using hi
    have hslot : i.slot = Specie.RefChainTip.tipInSlot := by rw [hii]; exact hislot
    have hred : Specie.Protocol.SupplyLedger.runLedger sc (Specie.RefChainTip.tipBodyOf dT).txs 0 = sc := rfl
    rw [hred, hsc, hslot] at hc
    have hcc : c1 = c := by simpa [Specie.Protocol.SupplyLedger.writeL] using hc
    rw [← hcc, hii]
    exact hamt
  | succ n =>
    rw [Option.mem_def] at ht
    simp at ht

/-! ### GENESIS TO THE TIP

The three pieces joined: the 128-height uniform run with its ledger named, the maturation block at 129,
and the tip. `chained_append` twice. Nothing here is existential and nothing is assumed — `hsa` at the tip
comes from `tip_spendsAgree` over the ledger `L129_fst` computes. -/

theorem chained_to_tip (Tgt : Nat)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (hrun : runOkB Tgt 0 128 = true) (hs : slotsOkB = true)
    -- height 129
    (d gpd : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : Specie.RefChainTip.parentDecoded = some d)
    (hgp : Specie.RefChainBlock129.gpDecoded = some gpd)
    (htx : d.txs = []) (hrel : d.releases = [])
    (F : facts129 d gpd)
    (hpow : Specie.RefChainBlock129.powOkBAt 129 = true)
    (hst : powDigestBytesA Specie.RefChainBlock129.st129RootA
             = Specie.RefChainBlock129.raw128.stateRoot)
    (hrg : powDigestBytesA Specie.RefChainBlock129.ring129RootA
             = Specie.RefChainBlock129.raw128.ringRoot)
    (hsr : powDigestBytesA Specie.RefChainTip.tipStateRootA = Specie.RefChainTip.parentRaw.stateRoot)
    (hrr : powDigestBytesA Specie.RefChainTip.tipRingRootA = Specie.RefChainTip.parentRaw.ringRoot)
    (hex : powDigestBytesA (Specie.RefChainBlock129.exec129A Specie.RefChainTip.tipInSlot
             (toA12 Specie.RefChainTip.tipInCommit)) = Specie.RefChainBlock129.raw129.executionRoot)
    (hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
             (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
           = Specie.RefChainBlock129.raw129.bridgeRoot)
    (hrb : ringAt129_eq_ring129B = true)
    (hnb : 0 ≤ Specie.RefChainBlock129.hdr129.nBits)
    (hdec : Specie.Machines.PowSpec.targetOfNBits Specie.RefChainBlock129.hdr129.nBits.toNat = some Tgt)
    (hwork : Specie.Machines.WorkSpec.ofGroups workGroups = Specie.Machines.WorkSpec.workFromTarget Tgt)
    (hacc : accOkB (accGroups 128) workGroups (accGroups 129) 0 0 = true)
    (hmaxcb : Specie.RefChainPrim.Qprod.MAXCB = 2)
    -- the maturation block's own body shape, which the ledger argument reads
    (c1 : Coin) (hcb1 : (bodyAtD 1).coinbase = [c1])
    (htx129 : (Specie.RefChainBlock129.body129 d).txs = [])
    (hrel129 : (Specie.RefChainBlock129.body129 d).releases = [])
    (hmat129 : (Specie.RefChainBlock129.body129 d).matured
                 = [(Specie.RefChainTip.tipInCommit, Specie.RefChainTip.tipInSlot)])
    -- the tip
    (dT : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness)
    (o1 o2 : Specie.Protocol.Output) (mc : Word) (ms : Nat)
    (hdT : Specie.RefChainTip.tipDecoded = some dT)
    (htxT : dT.txs = [tx]) (hrelT : dT.releases = [])
    (hinT : tx.inputs = [i0]) (houtT : tx.outputs = [o1, o2])
    (hmatT : (Specie.RefChainTip.tipBodyOf dT).matured = [(mc, ms)])
    (hspendT : tx.kind = Kind.spend) (hislotT : i0.slot = Specie.RefChainTip.tipInSlot)
    (FT : facts130 dT d) (TT : txFacts130 tx i0)
    (hpowT : Specie.RefChainTip.powOkB = true)
    (hrrT : powDigestBytesA (Specie.RefChainTip.tipRingNextRootA dT)
              = (Specie.RefChainChain.rawAt 130).ringRoot)
    (hsrT : powDigestBytesA (Specie.RefChainTip.tipStateNextRootA o1.slot o2.slot ms
              (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) mc)
            = (Specie.RefChainChain.rawAt 130).stateRoot)
    (hexT : powDigestBytesA (Specie.RefChainTip.tipExecA ms i0.slot o1.slot o2.slot (toA12 mc)
              (Specie.DigEval.commitA i0.coin) (Specie.DigEval.commitA o1.coin)
              (Specie.DigEval.commitA o2.coin)) = (Specie.RefChainChain.rawAt 130).executionRoot)
    (hbrT : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
              (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
              (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
            = (Specie.RefChainChain.rawAt 130).bridgeRoot)
    (hnzT : Specie.RefChainTip.tipInCommit ≠ ZERO)
    (hnbT : 0 ≤ Specie.RefChainTip.tipHdr.nBits)
    (hdecT : Specie.Machines.PowSpec.targetOfNBits Specie.RefChainTip.tipHdr.nBits.toNat = some Tgt)
    (haccT : accOkB (accGroups 129) workGroups (accGroups 130) 0 0 = true)
    -- the ONE arithmetic fact `SpendsAgree` reduces to
    (hamt : c1.amount = i0.coin.amount)
    -- the production decoder's gate on the three bodies the heights 129 and 130 read
    (hggp : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainBlock129.gpBodyOf gpd) = true)
    (hg129 : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainBlock129.body129 d) = true)
    (hg130 : Specie.Block.GatedDecode.bodyGateB (Specie.RefChainTip.tipBodyOf dT) = true) :
    Specie.Protocol.ChainHistory.Chained 7 Specie.RefChainPrim.Qprod
      (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
      (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
      Specie.Block.PowHeaderRel.headerIdOf
      decG
      Specie.Block.PowHeaderRel.powValidOfModel
      (ringRootM 7 Specie.Poseidon2.PZ)
      (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod
        (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod))
      ReleaseAccepted
      (Specie.RefChainChain.hdrOf 0) stEmpty (ringAt 1) Specie.Machines.BridgeModel.genesisBridge
      Specie.Protocol.SupplyLedger.genesisLedger (fun _ => []) (accGroups 0)
      (Specie.RefChainChain.hdrOf 130)
      (Specie.RefChainTip.tipStateNextOf o1.slot o2.slot ms
        (commit Specie.RefChainPrim.H o1.coin) (commit Specie.RefChainPrim.H o2.coin) mc)
      (Specie.RefChainTip.tipRingNext dT) Specie.Machines.BridgeModel.genesisBridge
      (Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) (L129 d).1
        (Specie.RefChainTip.tipBodyOf dT)
        (Specie.Protocol.SupplyBlock.mpsOf (L129 d).2
          (slotOf 7 Specie.RefChainTip.tipHdr.height) (Specie.RefChainTip.tipBodyOf dT).matured))
      (Specie.Block.BlockComposition.coinsNext 7 (L129 d).2 Specie.RefChainTip.tipHdr.height
        (Specie.RefChainTip.tipBodyOf dT).coinbase)
      (accGroups 130)
      ((blocksFrom Tgt 0 128
          ++ [(Specie.RefChainChain.hdrOf 129, Specie.RefChainBlock129.body129 d, Tgt)])
        ++ [(Specie.RefChainChain.hdrOf 130, Specie.RefChainTip.tipBodyOf dT, Tgt)]) := by
  have run := chained_run_L Tgt 128 0 128 (by omega) (by omega) hrun
    Specie.Protocol.SupplyLedger.genesisLedger (fun _ => []) ReleaseAccepted
  -- the run's endpoint and the `L128` named above are the same term; said once, so `chained_append` has nothing
  -- to unfold at the seam
  rw [L128_eq] at run
  have step129 := chained_129 Tgt L128.1 L128.2 ReleaseAccepted d gpd hd hgp htx hrel F hpow
    hst hrg hsr hrr hex hbr hrb hnb hdec hwork hacc hmaxcb hg129 hggp
  have hL : (L129 d).1
      = Specie.Protocol.SupplyLedger.writeL Specie.Protocol.SupplyLedger.genesisLedger Specie.RefChainTip.tipInSlot c1 :=
    L129_fst Tgt hrun hs d c1 hcb1 htx129 hrel129 hmat129
  have hsa := tip_spendsAgree dT tx i0 c1 (L129 d).1 hL
    (by show dT.txs = [tx]; exact htxT) hinT hislotT hamt
  have step130 := chained_130 Tgt (L129 d).1 (L129 d).2 ReleaseAccepted dT d tx i0 o1 o2 mc ms
    hdT hd htxT hrelT hinT houtT hmatT hspendT hislotT FT TT hpowT hsr hrr hrrT hsrT hexT hbrT
    hnzT hsa hnbT hdecT hwork haccT hmaxcb hg130 hg129
  exact Specie.Protocol.ChainHistory.chained_append 7
    (Specie.Protocol.ChainHistory.chained_append 7 run step129) step130

end Specie.RefChainUniform
