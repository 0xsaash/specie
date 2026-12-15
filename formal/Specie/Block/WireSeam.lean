
import Specie.Block.DoubleSpendSeam
import Specie.Block.ConservationSeam
import Specie.Block.FloorSeam
import Specie.Block.CanonSeam
import Specie.Block.ExpirySeam
import Specie.Block.CoinbaseSeam
import Specie.Machines.SigSeam

/-!
Assembles the per-check seam lemmas into one theorem: a provable block is node-valid.

A single structured wire block `WBlock` (inputs, outputs, expiry, fee ceiling; not bytes)
is the shared input. Decoder functions extract each seam fragment's view of it, and
`provable_implies_node_valid` composes the fragment lemmas into `Provable c b -> NodeValid c b`.
`NodeValid` is the conjunction of ten modeled node checks: no double spend, no chained spend,
conservation, floor, amount canonicity, expiry, fee ceiling, emission (tied to the height
schedule), unknown-input (membership in the previous root) and signatures. Each conjunct follows
from an explicit premise in `Provable`. Checks outside this model (coinbase salt, bridge checks,
the byte decoder) are separate seams, so this is a coverage map, not a totality claim.
-/

set_option linter.unusedVariables false

namespace Specie.Wire

open Specie.DoubleSpend Specie.Expiry Specie.Coinbase Specie.Sig


structure WInput where
  leaf   : Leaf
  amount : Nat
structure WOutput where
  leaf   : Leaf
  amount : Nat
structure WTx where
  version : Nat
  inputs  : List WInput
  outputs : List WOutput
  expiry  : Nat
  feeMax  : Nat
/-- A block as a list of structured wire transactions. -/
structure WBlock where
  txs : List WTx


def spentLeaves (b : WBlock) : List Leaf := (b.txs.flatMap (fun t => t.inputs)).map (·.leaf)
def createdLeaves (b : WBlock) : List Leaf := (b.txs.flatMap (fun t => t.outputs)).map (·.leaf)
def sinOf  (b : WBlock) : Nat := (b.txs.flatMap (fun t => t.inputs)).foldr  (fun i acc => i.amount + acc) 0
def soutOf (b : WBlock) : Nat := (b.txs.flatMap (fun t => t.outputs)).foldr (fun o acc => o.amount + acc) 0
def createdFn (b : WBlock) : Live := fun x => (createdLeaves b).contains x


structure Ctx where
  Rprev      : Live
  realized   : Nat
  sec        : Nat
  floorVal   : Nat
  height     : Nat
  realizedOf : WTx → Nat
  cbSum      : Nat
  e0         : Nat
  hi         : Nat
  sigMsgOf   : WTx → Nat
  txMsgOf    : WTx → Nat
  wotsOf     : WTx → Bool

/-- The conjunction of the ten modeled node validity checks on block `b`. -/
structure NodeValid (c : Ctx) (b : WBlock) : Prop where
  no_double_spend  : nodeNoDoubleSpend (spentLeaves b)
  no_chained_spend : nodeNoChainedSpend (createdFn b) (spentLeaves b)
  conserves        : nodeConservationOk (sinOf b) (soutOf b) c.realized c.sec
  floor_ok         : ∀ t ∈ b.txs, nodeFloorOk c.floorVal (t.outputs.map (·.amount))
  amount_ok        : ∀ t ∈ b.txs, (∀ i ∈ t.inputs, nodeAmountOk i.amount)
                                   ∧ (∀ o ∈ t.outputs, nodeAmountOk o.amount)
  expiry_ok        : ∀ t ∈ b.txs, nodeExpiryOk t.expiry c.height
  fee_ceiling_ok   : ∀ t ∈ b.txs, nodeFeeCeilingOk (c.realizedOf t) t.feeMax
  emission_ok      : nodeEmissionOk c.cbSum (emissionSchedule c.e0 c.hi c.height)
  no_unknown_input : nodeNoUnknownInput c.Rprev (spentLeaves b)
  sig_ok           : ∀ t ∈ b.txs, nodeSigOk (c.sigMsgOf t) (c.txMsgOf t) (c.wotsOf t)

/-- The explicit per-check premises a proof of block `b` supplies. -/
structure Provable (c : Ctx) (b : WBlock) : Prop where
  ds_threaded : ∃ S : Live, applyDeletes S (spentLeaves b) = true
  cs_in_rprev : allInRprev c.Rprev (spentLeaves b) = true
  cs_fresh    : freshCreated c.Rprev (createdFn b)
  cons_air    : ∃ fee, sinOf b = soutOf b + fee ∧ fee = c.realized + c.sec
  floor_air   : ∀ t ∈ b.txs, nodeFloorOk c.floorVal (t.outputs.map (·.amount))
  amount_canon : ∀ t ∈ b.txs, (∀ i ∈ t.inputs, nodeAmountOk i.amount)
                              ∧ (∀ o ∈ t.outputs, nodeAmountOk o.amount)
  expiry_air  : ∀ t ∈ b.txs, nodeExpiryOk t.expiry c.height
  fee_air     : ∀ t ∈ b.txs, nodeFeeCeilingOk (c.realizedOf t) t.feeMax
  emission_air : ∃ acb em era, acb = c.cbSum ∧ acb = em ∧ era = c.height / c.hi
                                ∧ em = c.e0 >>> era
  sig_air     : ∀ t ∈ b.txs, c.wotsOf t = true ∧ c.sigMsgOf t = c.txMsgOf t


/-- Every provable block satisfies all modeled node checks. -/
theorem provable_implies_node_valid (c : Ctx) (b : WBlock)
    (h : Provable c b) : NodeValid c b where
  no_double_spend := by
    obtain ⟨S, hS⟩ := h.ds_threaded
    exact threaded_no_double_spend (spentLeaves b) S hS
  no_chained_spend :=
    rprev_membership_forbids_chained_spend c.Rprev (createdFn b) (spentLeaves b) h.cs_fresh h.cs_in_rprev
  conserves := by
    obtain ⟨fee, hsplit, hweld⟩ := h.cons_air
    unfold nodeConservationOk
    omega
  floor_ok := h.floor_air
  amount_ok := h.amount_canon
  expiry_ok := h.expiry_air
  fee_ceiling_ok := h.fee_air
  emission_ok := by
    obtain ⟨acb, em, era, hacc, hbind, hera, hsched⟩ := h.emission_air
    exact provable_emission_seam_scheduled acb c.cbSum em c.e0 c.hi c.height era hacc hbind hera hsched
  no_unknown_input :=
    allInRprev_forbids_unknown c.Rprev (spentLeaves b) h.cs_in_rprev
  sig_ok := fun t ht =>
    provable_sig_seam (c.sigMsgOf t) (c.txMsgOf t) (c.wotsOf t) (h.sig_air t ht).1 (h.sig_air t ht).2

end Specie.Wire
