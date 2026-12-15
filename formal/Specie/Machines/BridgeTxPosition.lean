import Specie.Protocol.ValidBlock
import Specie.Machines.TxWindows
import Specie.Machines.BridgeSuffix
import Mathlib.Tactic

/-!
Bridge transaction position. Bridge transactions (locks and registrations) form a suffix of the
decoded transaction list: once one occurs, every later transaction is also a bridge transaction.
`BridgeTxLast` is the stricter single-bridge fixture shape; shape lemmas show it accepts the
honest producer layout, rejects any transaction after a bridge transaction, and is not implied by
the one-bridge-operation count rule. The suffix rule itself is derived from the block trace.
-/

namespace Specie.Machines.BridgeTxPosition

open Specie.Protocol

/-- A bridge-bearing transaction kind: a lock or a registration, stated on the constructors. -/
def IsBridgeKind : Kind → Prop
  | .spend => False
  | .lock _ _ _ => True
  | .register _ _ => True

instance : DecidablePred IsBridgeKind := fun k =>
  match k with
  | .spend => isFalse (by simp [IsBridgeKind])
  | .lock _ _ _ => isTrue (by simp [IsBridgeKind])
  | .register _ _ => isTrue (by simp [IsBridgeKind])

/-- A kind is a bridge kind exactly when its version is not 1. -/
theorem isBridgeKind_iff_version_ne_one (k : Kind) : IsBridgeKind k ↔ k.version ≠ 1 := by
  cases k <;> simp [IsBridgeKind, Kind.version]

/-- Once a lock or registration occurs, every later transaction is a bridge transaction. -/
def BridgeTxSuffix {Sig : Type} (b : Body Sig) : Prop :=
  ∀ (j k : Nat) (txj txk : Tx Sig), b.txs[j]? = some txj → b.txs[k]? = some txk →
    j < k → txj.kind.version ≠ 1 → txk.kind.version ≠ 1

/-- Single-bridge fixture shape: no transaction follows a bridge transaction. -/
def BridgeTxLast {Sig : Type} (body : Body Sig) : Prop :=
  ∀ (k : Nat) (tx : Tx Sig), body.txs[k]? = some tx → IsBridgeKind tx.kind → k + 1 = body.txs.length

/-- `l[i]? = some a` implies `i < l.length`. -/
theorem lt_length_of_getElem? {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) :
    i < l.length := by
  by_contra hge
  rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hge)] at h
  cases h


/-- A body with no transactions satisfies the rule vacuously. -/
theorem bridgeTxLast_of_txs_nil {Sig : Type} (body : Body Sig) (h : body.txs = []) :
    BridgeTxLast body := by
  intro k tx hk _
  rw [h] at hk
  simp at hk

/-- A body of only spends satisfies the rule. -/
theorem bridgeTxLast_of_all_spend {Sig : Type} (body : Body Sig)
    (h : ∀ (k : Nat) (tx : Tx Sig), body.txs[k]? = some tx → tx.kind = Kind.spend) :
    BridgeTxLast body := by
  intro k tx hk hb
  rw [h k tx hk] at hb
  exact hb.elim

/-- A spend prefix followed by exactly one bridge transaction satisfies the rule. -/
theorem bridgeTxLast_spends_then_bridge {Sig : Type} (body : Body Sig)
    (spends : List (Tx Sig)) (btx : Tx Sig)
    (htxs : body.txs = spends ++ [btx])
    (hs : ∀ (j : Nat) (tx : Tx Sig), spends[j]? = some tx → tx.kind = Kind.spend) :
    BridgeTxLast body := by
  intro k tx hk hb
  rw [htxs] at hk ⊢
  have hklt : k < (spends ++ [btx]).length := lt_length_of_getElem? hk
  simp only [List.length_append, List.length_cons, List.length_nil] at hklt ⊢
  rcases Nat.lt_or_ge k spends.length with hlt | hge
  ·
    rw [List.getElem?_append_left hlt] at hk
    rw [hs k tx hk] at hb
    exact hb.elim
  ·
    omega

/-- A bridge transaction followed by any transaction violates the rule. -/
theorem not_bridgeTxLast_of_tx_after {Sig : Type} (body : Body Sig) (k : Nat) (tx : Tx Sig)
    (hk : body.txs[k]? = some tx) (hb : IsBridgeKind tx.kind) (hafter : k + 1 < body.txs.length) :
    ¬ BridgeTxLast body := by
  intro h
  have := h k tx hk hb
  omega

/-- A `[bridge, spend]` body has one bridge operation yet violates the position rule. -/
theorem count_one_not_last {Sig : Type} (body : Body Sig) (btx stx : Tx Sig)
    (hb : IsBridgeKind btx.kind) (hs : stx.kind = Kind.spend)
    (htxs : body.txs = [btx, stx]) :
    countKind body btx.kind.version = 1 ∧ ¬ BridgeTxLast body := by
  constructor
  ·
    cases hbk : btx.kind with
    | spend => rw [hbk] at hb; exact hb.elim
    | lock a o m => simp [countKind, htxs, hs, hbk, Kind.version]
    | register c p => simp [countKind, htxs, hs, hbk, Kind.version]
  · refine not_bridgeTxLast_of_tx_after body 0 btx ?_ hb ?_
    · simp [htxs]
    · simp [htxs]

/-- The rule is decidable on a concrete body, so a native validator can implement it directly. -/
instance {Sig : Type} (body : Body Sig) : Decidable (BridgeTxLast body) := by
  unfold BridgeTxLast
  exact decidable_of_iff
    (∀ k ∈ List.range body.txs.length, ∀ tx, body.txs[k]? = some tx → IsBridgeKind tx.kind →
      k + 1 = body.txs.length)
    (by
      constructor
      · intro h k tx hk hbk
        exact h k (List.mem_range.mpr (lt_length_of_getElem? hk)) tx hk hbk
      · intro h k _ tx hk hbk
        exact h k tx hk hbk)

section Trace
-- `LockAuth` supplies `Word`; without it Lean auto-binds `Word` as an implicit type variable
-- and `ModPremises t segs h E P` silently fails to match on `E` and `P`.
open Specie.Trace Specie.Machines.LockAuth Specie.Layout Specie.Machines.TxParse Specie.Machines.LiftCore Specie.Machines.StateSeq
open Specie.AuthModP Specie.Machines.TxWindows
variable {Sig : Type} {t : Trace} {P : Word → Word → Word} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}

/-- A bridge transaction's op segment: in range, index at least 1, bridge-flagged, own TXIDX. -/
theorem bridge_seg_of_tx (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) (hbr : IsBridgeKind tx.kind) :
    ∃ jb, (jb + 1) * h ≤ segs * h ∧ 1 ≤ jb
      ∧ (t.main (jb * h) 4374 = 1 ∨ t.main (jb * h) 4376 = 1)
      ∧ t.main (jb * h) 4373 = (k : Int) + 1 := by
  cases hk : tx.kind with
  | spend => rw [hk] at hbr; exact hbr.elim
  | lock a cid mc =>
    obtain ⟨jb, hjb, hg, hw, _⟩ :=
      spec_segment M H hP b hlink hncl _ (lock_spec_mem H b k tx htx a cid mc hk)
    refine ⟨jb, hjb, (op_seg_class M jb hjb hg).2.2.2,
      Or.inl ((seg_class_of_spec M jb hjb hg _ hw).2.2.2.1 rfl), ?_⟩
    have := txidx_seg_of_spec M Gr jb hjb hg _ hw
    rw [this]; push_cast; ring
  | register cid p =>
    obtain ⟨jb, hjb, hg, hw, _⟩ :=
      spec_segment M H hP b hlink hncl _ (register_spec_mem H b k tx htx cid p hk)
    refine ⟨jb, hjb, (op_seg_class M jb hjb hg).2.2.2,
      Or.inr ((seg_class_of_spec M jb hjb hg _ hw).2.2.2.2.1 rfl), ?_⟩
    have := txidx_seg_of_spec M Gr jb hjb hg _ hw
    rw [this]; push_cast; ring

/-- A transaction input's delete segment: in range, DEL set, carrying the transaction's index. -/
theorem del_seg_of_input (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) (inp : Input Sig) (hinp : inp ∈ tx.inputs) :
    ∃ ja, (ja + 1) * h ≤ segs * h ∧ t.main (ja * h) 2954 = 1
      ∧ t.main (ja * h) 4373 = (k : Int) + 1 := by
  obtain ⟨ja, hja, hg, hw, _⟩ :=
    spec_segment M H hP b hlink hncl _ (input_spec_mem H b k tx htx inp hinp)
  refine ⟨ja, hja, (seg_class_of_spec M ja hja hg _ hw).2.1 rfl, ?_⟩
  have := txidx_seg_of_spec M Gr ja hja hg _ hw
  rw [this]; push_cast; ring

/-- The block trace forces bridge transactions to form a suffix of the body. -/
theorem bridgeSuffix_of_trace (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b)
    (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (air : Specie.Lift.SatAllModP t Specie.Machines.BridgeSuffix.gates)
    (nonempty : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → tx.inputs ≠ [] ∧ (tx.kind = .spend → tx.outputs ≠ [])) :
    BridgeTxSuffix b := by
  intro j k txj txk tj tk ordered bridge
  cases kind : txk.kind with
  | lock => simp [Kind.version]
  | register => simp [Kind.version]
  | spend =>
    exfalso
    obtain ⟨jb, jbReal, _, cls, xb⟩ := bridge_seg_of_tx M Gr H hP b hlink hncl j txj tj
      ((isBridgeKind_iff_version_ne_one _).mpr bridge)
    obtain ⟨j0, jd, je, Sh, jeReal, x0, _, _⟩ := spend_window M Gr H hP b hlink hncl k txk tk kind
      (nonempty k txk tk).1 ((nonempty k txk tk).2 kind)
    have h19 := M.h19
    have j0je : j0 ≤ je := by have := Sh.j0_le; have := Sh.jd_lt; omega
    have startReal : (j0+1)*h ≤ segs*h := (Nat.mul_le_mul_right h (Nat.succ_le_succ j0je)).trans jeReal
    have order : jb < j0 := by
      by_contra! hle
      have idx := txidx_mono M Gr (jb-j0) j0 (by simpa [Nat.add_sub_of_le hle] using jbReal)
      rw [Nat.add_sub_of_le hle, x0, xb] at idx
      omega
    let e := (jb+1)*h-1
    let f := j0*h+1
    have jbEnd : (jb+1)*h = jb*h+h := Nat.succ_mul jb h
    have j0End : (j0+1)*h = j0*h+h := Nat.succ_mul j0 h
    have stride : (jb+1)*h ≤ j0*h := Nat.mul_le_mul_right h order
    have hk : e < f := by dsimp [e,f]; omega
    have ht := hT M
    have fT : f < t.T := by dsimp [f]; omega
    have pin := V1.smlast_of M.layout jb jbReal
    have Lk := Specie.Machines.Grammar.lock_const M.layout (parseSat M).hold_lock jb jbReal ht e
      (by dsimp [e]; omega) (by dsimp [e]; omega)
    have Rg := Specie.Machines.Grammar.reg_const M.layout (parseSat M).hold_reg jb jbReal ht e
      (by dsimp [e]; omega) (by dsimp [e]; omega)
    have one : t.main e 4374 + t.main e 4376 = 1 := by
      rw [Lk, Rg]
      have rT : jb*h < t.T := by omega
      obtain ⟨ba, bd, bi, bm, bl, _, br⟩ := Specie.Machines.Grammar.class_bools (parseSat M).bools (jb*h) rT
      have eq := Specie.Machines.Grammar.partition (parseSat M).partition (jb*h) rT
      omega
    have start := (V1.v1_tx_start M.layout (parseSat M) Sh jeReal ht).1
    have startF : t.main f 2962 = 1 := by
      rw [stxsw_const M.layout (parseSat M).stxsw_def ((parseSat M).carries _ (by simp))
        (parseSat M).hold_prevdel j0 startReal ht f (by dsimp [f]; omega) (by dsimp [f]; omega)]
      exact start
    have v := (V1.v1_version M.layout (parseSat M) (pinSat M) (v1Sat M)
      (SatAll.of_sub (sat_tx_version M) (by simp [Specie.Gen.LiftTxVersion.gates, Specie.Gen.LiftTxVersion.gates0]))
      Sh jeReal ht (jeReal.trans_lt M.hpad)).2
    have bounds : f ≤ (je+1)*h-1 := by
      have := Nat.mul_le_mul_right h j0je
      rw [Nat.succ_mul]; dsimp [f]; omega
    obtain ⟨lk,rg⟩ := v f le_rfl bounds
    exact Specie.Machines.BridgeSuffix.later_start_ne_spend M.layout M.canon air
      e f hk fT pin one startF lk rg

end Trace
end Specie.Machines.BridgeTxPosition
