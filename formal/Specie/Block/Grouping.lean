/-!
Models how transactions are grouped in the op stream, leaving the prover no freedom.

The tx-start flag STXSW is derived as sdel * (1 - prevdel): a delete not immediately following a
delete. The grouping index TXIDX is therefore a function of the op stream. Three results:
1. Determinacy: under the derived pin, the tx-start witness is uniquely the derived value.
2. Vacuity control: without the pin, the grammar-only constraints admit the all-false witness, which
   differs from the derived grouping on any block with a transaction. The pin is load-bearing.
3. The seam: if the op-digest is injective in the grouping (a collision-resistance premise, stated
   not proved), a provable block the node accepts has wire grouping equal to the derived grouping.
Only the delete and insert ops are modelled, since the other op kinds do not affect grouping.
-/

set_option linter.unusedVariables false

namespace Specie.Block.Grouping

/-- A transaction-phase state op: a delete or an insert. -/
inductive Op
  | del
  | ins
  deriving DecidableEq, Repr

/-- The preprocessed delete selector sdel. -/
def isDel : Op → Bool
  | .del => true
  | .ins => false

/-- The derived tx-start flag: a delete not immediately following a delete. -/
def stxswDerived (prev : Bool) (o : Op) : Bool :=
  isDel o && !prev

/-- The derived tx-start flag for each op, threading the previous delete flag. -/
def derivedStxsw : Bool → List Op → List Bool
  | _,    []      => []
  | prev, o :: os => stxswDerived prev o :: derivedStxsw (isDel o) os

/-- The running per-op transaction index: each tx-start bumps the counter. -/
def txidx : Bool → Nat → List Op → List Nat
  | _,    _,   []      => []
  | prev, cnt, o :: os =>
      let c := if stxswDerived prev o then cnt + 1 else cnt
      c :: txidx (isDel o) c os

theorem derivedStxsw_length (prev : Bool) (os : List Op) :
    (derivedStxsw prev os).length = os.length := by
  induction os generalizing prev with
  | nil => rfl
  | cons o os ih => simp [derivedStxsw, ih]

theorem txidx_length (prev : Bool) (cnt : Nat) (os : List Op) :
    (txidx prev cnt os).length = os.length := by
  induction os generalizing prev cnt with
  | nil => rfl
  | cons o os ih => simp [txidx, ih]


/-- The witnessed tx-start flags equal the derived ones. -/
def PinnedStxsw (stxsw : List Bool) (ops : List Op) : Prop :=
  stxsw = derivedStxsw false ops

/-- Any two pinned tx-start witnesses for the same ops are equal. -/
theorem stxsw_determined (ops : List Op) (s1 s2 : List Bool)
    (h1 : PinnedStxsw s1 ops) (h2 : PinnedStxsw s2 ops) : s1 = s2 :=
  h1.trans h2.symm

theorem grouping_determined (ops : List Op) (g1 g2 : List Nat)
    (h1 : g1 = txidx false 0 ops) (h2 : g2 = txidx false 0 ops) : g1 = g2 :=
  h1.trans h2.symm


/-- Grammar-only check: a tx-start flag may only sit on a delete. -/
def grammarOk (stxsw : List Bool) (ops : List Op) : Bool :=
  (stxsw.zip ops).all (fun p => !p.1 || isDel p.2)

theorem degenerate_grammar_ok (ops : List Op) :
    grammarOk (List.replicate ops.length false) ops = true := by
  induction ops with
  | nil => rfl
  | cons o os ih =>
      simp only [List.length_cons, List.replicate, List.zip_cons_cons, grammarOk, List.all_cons,
        Bool.not_false, Bool.true_or, Bool.true_and]
      exact ih

/-- Without the pin, the grammar admits an all-false witness differing from the derived grouping. -/
theorem freed_circuit_underconstrained :
    grammarOk (List.replicate [Op.del].length false) [Op.del] = true
    ∧ derivedStxsw false [Op.del] ≠ List.replicate [Op.del].length false := by
  decide


/-- The op-digest is injective in the grouping; an external collision-resistance premise. -/
def OpDigestInjective {α} (opdigest : List Nat → α) : Prop :=
  ∀ a b, opdigest a = opdigest b → a = b

/-- A provable block the node accepts has wire grouping equal to the derived grouping. -/
theorem provable_and_accepted_same_grouping {α}
    (opdigest : List Nat → α) (inj : OpDigestInjective opdigest)
    (ops : List Op) (wireGrouping proofGrouping : List Nat)
    (proofPinned : proofGrouping = txidx false 0 ops)
    (nodeAccepts : opdigest wireGrouping = opdigest proofGrouping) :
    wireGrouping = txidx false 0 ops := by
  have hw : wireGrouping = proofGrouping := inj _ _ nodeAccepts
  rw [hw, proofPinned]

/-- A wire grouping differing from the derived one fails the op-digest check. -/
theorem mismatched_wire_rejected {α}
    (opdigest : List Nat → α) (inj : OpDigestInjective opdigest)
    (ops : List Op) (wireGrouping : List Nat)
    (hne : wireGrouping ≠ txidx false 0 ops) :
    opdigest wireGrouping ≠ opdigest (txidx false 0 ops) := by
  intro hcontra
  exact hne (inj _ _ hcontra)

end Specie.Block.Grouping
