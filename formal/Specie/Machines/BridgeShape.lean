import Specie.Machines.BridgeModel
import Specie.Machines.DigestStructural
import Specie.Machines.SigSeam
import Specie.Machines.StateSeq
import Specie.Machines.TxWindows
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Derives bridge-operation uniqueness from the block body. A bridge-gate row is an op row whose op
word carries op type 3, 4 or 5 (lock, release, register), so through the execution link it sits
at the position of a bridge spec in the wire op table. A body with at most one such spec
therefore has at most one bridge-gate row, and a body with none has no bridge-gate row; this
discharges the uniqueness premise of the lock, release and register corollaries.
It also fixes the per-block bridge caps and proves the three single-operation body shapes.
This module deliberately does not import `BlockComposition`, so the release chain built on it
stays independent of that module.
-/

set_option linter.unusedVariables false

namespace Specie.Machines.BridgeShape

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
-- An `open` names a namespace, not a declaration, so usage scans cannot see it; Lean rejects
-- the whole list if one name is dead, with errors that point elsewhere.
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Protocol

variable {Sig : Type}

/-- Maximum combined locks, registrations and releases per block, checked against production. -/
def MAX_BRIDGE_PROOFS : Nat := 32

-- spec: def:relayedextra
/-- Per-block cap on independent relayer release-proof batches, separate from the operation cap. -/
def MAX_RELEASE_BATCHES : Nat := 4

/-- The body's bridge operations are within the production cap. -/
def BridgeOpsWithinLimit (H : Prim) (b : Body Sig) : Prop :=
  ((Specie.Protocol.ExecLink.opSpecs H b).filter (fun s => decide (3 ≤ s.op))).length ≤ MAX_BRIDGE_PROOFS

/-- Shape property of fixtures or dispatch cases with at most one bridge operation. -/
def OneBridgeOp (H : Prim) (b : Body Sig) : Prop :=
  ((Specie.Protocol.ExecLink.opSpecs H b).filter (fun s => decide (3 ≤ s.op))).length ≤ 1

/-- Two distinct positions satisfying `p` put two elements in the filter. -/
theorem filter_two {α : Type} (p : α → Bool) : ∀ (l : List α) (i j : Nat) (hi : i < l.length) (hj : j < l.length), i < j →
    p (l[i]'hi) = true → p (l[j]'hj) = true → 2 ≤ (l.filter p).length
  | [], i, j, hi, _, _, _, _ => by simp at hi
  | x :: xs, 0, j + 1, _, hj, _, hip, hjp => by
    simp only [List.getElem_cons_zero] at hip
    simp only [List.getElem_cons_succ] at hjp
    rw [List.filter_cons_of_pos hip]
    have hj' : j < xs.length := by simpa using hj
    have : 1 ≤ (xs.filter p).length := by
      have hm : xs[j] ∈ xs.filter p := List.mem_filter.mpr ⟨List.getElem_mem _, hjp⟩
      exact List.length_pos_of_mem hm
    simp; omega
  | x :: xs, i + 1, j + 1, hi, hj, hij, hip, hjp => by
    simp only [List.getElem_cons_succ] at hip hjp
    have := filter_two p xs i j (by simpa using hi) (by simpa using hj) (by omega) hip hjp
    by_cases hx : p x = true
    · rw [List.filter_cons_of_pos hx]; simp; omega
    · rw [List.filter_cons_of_neg (by simpa using hx)]; exact this

/-- A bridge-gate row is an op row of a bridge class (one of SLOCKW, SRELW, SREGW is set). -/
theorem bdGate_row {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    (M : ModPremises t segs h E P) (r : Nat) (hr : r < t.T) (hg : Specie.Machines.BridgeOpFold.bdGate t r ≠ 0) :
    ∃ j, r = j * h + 1 ∧ (j + 1) * h ≤ segs * h ∧ Specie.Machines.OpDigest.opGate t r ≠ 0
      ∧ (t.main r c_SLOCKW = 1 ∨ t.main r c_SRELW = 1 ∨ t.main r c_SREGW = 1) := by
  have L := M.layout
  have S := parseSat M
  have h2 := L.two_le
  simp only [Specie.Machines.BridgeOpFold.bdGate] at hg
  have hsc1 : t.pp r 1 = 1 ∧ r < segs * h ∧ r % h = 1 := by
    have := L.sc1 r
    by_cases hc : r < segs * h ∧ r % h = 1
    · exact ⟨by rw [this, if_pos hc], hc.1, hc.2⟩
    · rw [if_neg hc] at this; rw [this] at hg; simp at hg
  obtain ⟨hs1, hlt, hmod⟩ := hsc1
  refine ⟨r / h, ?_, ?_, ?_, ?_⟩
  · have := Nat.div_add_mod' r h; omega
  · have hdiv : r / h < segs := by
      by_contra hge; push_neg at hge
      have h1 : segs * h ≤ r / h * h := Nat.mul_le_mul_right h hge
      have h2 : r / h * h ≤ r := Nat.div_mul_le_self r h
      omega
    exact Nat.mul_le_mul_right h hdiv
  ·
    obtain ⟨ba, bd, bi, bm, bl, brel, bg⟩ := Specie.Machines.Grammar.class_bools S.bools r hr
    have hpart := Specie.Machines.Grammar.partition S.partition r hr
    have hrelg := (Specie.Machines.DerivedRanges.ins_impl (canon M) (bools M) M.deriv r hr).2
    rw [hs1, one_mul] at hg
    have hsel : t.main r c_SLOCKW = 1 ∨ t.main r c_SRELW = 1 ∨ t.main r c_SREGW = 1 := by
      rcases bl with x | x <;> rcases brel with y | y <;> rcases bg with z | z <;> simp only [x, y, z] at hg ⊢ <;> first | exact absurd rfl hg | simp
    have hact : t.main r c_ISACT = 1 := by
      rcases ba with h0 | h1
      · exfalso; rw [h0] at hpart
        rcases hsel with x | x | x
        · linarith [Specie.Machines.TxWindows.b01 bd, Specie.Machines.TxWindows.b01 bi, Specie.Machines.TxWindows.b01 bm, Specie.Machines.TxWindows.b01 bg]
        · rw [x] at hrelg; have : t.main r c_INS = 1 := by linarith
          linarith [Specie.Machines.TxWindows.b01 bd, Specie.Machines.TxWindows.b01 bl, Specie.Machines.TxWindows.b01 bm, Specie.Machines.TxWindows.b01 bg]
        · linarith [Specie.Machines.TxWindows.b01 bd, Specie.Machines.TxWindows.b01 bi, Specie.Machines.TxWindows.b01 bm, Specie.Machines.TxWindows.b01 bl]
      · exact h1
    have hcb : t.pp r 6 = 0 := by
      by_contra hne
      have h6 : t.pp r 6 = 1 := by
        have := L.scb r; rw [this] at hne ⊢; split_ifs at hne ⊢ <;> simp_all
      obtain ⟨a, b, c, _⟩ := Specie.Machines.TxParse.pin_cb_not_bridge (pinSat M).cb_not_bridge S.bools r hr h6
      rcases hsel with x | x | x <;> linarith
    have hs32 : t.pp r 32 = 0 := by
      have := L.scbc1 r; rw [this]; split_ifs with hc
      · exfalso
        have h6 : t.pp r 6 = 1 := by rw [L.scb r, if_pos (by omega)]
        rw [h6] at hcb; exact absurd hcb (by norm_num)
      · rfl
    have hs2 : t.main r c_SCB2 = 0 := by
      have hg2 := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc473
        (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row r hr
      simp only [Specie.Extracted.OpStructure.ogc473] at hg2
      have hb2 := Specie.Machines.LemmasCore.bool_of (by have := (pinSat M).scb2_bool.row r hr; simp only [Specie.Extracted.OpStructure.ogc476] at this; linear_combination this)
      rcases hb2 with z | o
      · exact z
      · exfalso; rw [o] at hg2
        rcases hsel with x | x | x <;> linarith [Specie.Machines.TxWindows.b01 brel, Specie.Machines.TxWindows.b01 bm, Specie.Machines.TxWindows.b01 bd, Specie.Machines.TxWindows.b01 bl, Specie.Machines.TxWindows.b01 bg]
    have h4824 : t.main r c_SCB2C1 = 0 := by
      have hg3 := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc477
        (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row r hr
      simp only [Specie.Extracted.OpStructure.ogc477, hs1, hs2] at hg3; linarith
    simp only [Specie.Machines.OpDigest.opGate, hs1, hs32, h4824, hact]; norm_num
  · obtain ⟨_, _, _, _, bl, brel, bg⟩ := Specie.Machines.Grammar.class_bools S.bools r hr
    rw [hs1, one_mul] at hg
    rcases bl with x | x <;> rcases brel with y | y <;> rcases bg with z | z <;> simp only [x, y, z] at hg ⊢ <;> first | exact absurd rfl hg | simp

/-- A bridge-gate row's spec has op type 3, 4 or 5. -/
theorem bdGate_spec_op {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0)
    (hsel : t.main (j * h + 1) c_SLOCKW = 1 ∨ t.main (j * h + 1) c_SRELW = 1 ∨ t.main (j * h + 1) c_SREGW = 1) :
    ∃ hi : (Specie.Machines.StateSeq.opSegs t h j).length < (Specie.Protocol.ExecLink.opSpecs H b).length,
      3 ≤ ((Specie.Protocol.ExecLink.opSpecs H b)[(Specie.Machines.StateSeq.opSegs t h j).length]'hi).op := by
  obtain ⟨hi, hw, _⟩ := Specie.Machines.DigestStructural.spec_at_segment M H hP b hlink hncl j hj hg
  refine ⟨hi, ?_⟩
  have S := parseSat M
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hpad := M.hpad
  have hr1 : j * h + 1 < t.T := Specie.Machines.TxWindows.row1_lt M j hj
  obtain ⟨ha, hp6, hs2, _⟩ := Specie.Machines.StateSeq.op_seg_class M j hj hg
  obtain ⟨hop, _, _⟩ := Specie.Machines.StateSeq.opWord_limbs t (j * h + 1) _ hw
  obtain ⟨_, bd, bi, bm, bl, brel, bg⟩ := Specie.Machines.Grammar.class_bools S.bools (j * h + 1) hr1
  have hoh := Specie.Machines.Grammar.one_hot S.bools S.partition (j * h + 1) hr1
  have hsum := hoh.2.1 ha
  have hrelg := (Specie.Machines.DerivedRanges.ins_impl (canon M) (bools M) M.deriv (j * h + 1) hr1).2
  simp only [Specie.Machines.OpDigest.opType, hp6, hs2] at hop
  have hdec := Specie.Machines.StateSeq.optype_lemma _ _ _ _ _ _ bi bm bl brel bg bd hsum hrelg
    (((Specie.Protocol.ExecLink.opSpecs H b)[(Specie.Machines.StateSeq.opSegs t h j).length]'hi).op : Int) (by rw [← hop]; ring)
  rcases hdec with ⟨o, _, _, _, l, g, r⟩ | ⟨o, _, r, _, _, l, g⟩ | ⟨o, _, _, _, l, g, r⟩ | ⟨o, _⟩ | ⟨o, _⟩ | ⟨o, _⟩
  · exfalso; rcases hsel with x | x | x <;> linarith
  · exfalso; rcases hsel with x | x | x <;> linarith
  · exfalso; rcases hsel with x | x | x <;> linarith
  · have : ((Specie.Protocol.ExecLink.opSpecs H b)[(Specie.Machines.StateSeq.opSegs t h j).length]'hi).op = 3 := by exact_mod_cast o
    omega
  · have : ((Specie.Protocol.ExecLink.opSpecs H b)[(Specie.Machines.StateSeq.opSegs t h j).length]'hi).op = 4 := by exact_mod_cast o
    omega
  · have : ((Specie.Protocol.ExecLink.opSpecs H b)[(Specie.Machines.StateSeq.opSegs t h j).length]'hi).op = 5 := by exact_mod_cast o
    omega

/-- With at most one bridge spec in the wire op table, any two bridge-gate rows coincide. -/
theorem bd_unique_of_body {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (hone : OneBridgeOp H b) : Specie.Machines.BridgeOpFold.BdUnique t := by
  intro r r' hr hr' hg hg'
  obtain ⟨j, rfl, hj, hog, hsel⟩ := bdGate_row M r hr hg
  obtain ⟨j', rfl, hj', hog', hsel'⟩ := bdGate_row M r' hr' hg'
  obtain ⟨hi, ho⟩ := bdGate_spec_op M H hP b hlink hncl j hj hog hsel
  obtain ⟨hi', ho'⟩ := bdGate_spec_op M H hP b hlink hncl j' hj' hog' hsel'
  have hpos : (Specie.Machines.StateSeq.opSegs t h j).length = (Specie.Machines.StateSeq.opSegs t h j').length := by
    by_contra hne
    have h2 : 2 ≤ ((Specie.Protocol.ExecLink.opSpecs H b).filter (fun s => decide (3 ≤ s.op))).length := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact filter_two _ (Specie.Protocol.ExecLink.opSpecs H b) _ _ hi hi' hlt (by simpa using ho) (by simpa using ho')
      · exact filter_two _ (Specie.Protocol.ExecLink.opSpecs H b) _ _ hi' hi hgt (by simpa using ho') (by simpa using ho)
    exact absurd hone (by unfold OneBridgeOp; omega)
  rw [Specie.Machines.DigestStructural.pos_inj M j j' hj hj' hog hog' hpos]

/-- With no bridge spec in the wire op table there is no bridge-gate row. -/
theorem no_bridge_row {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (hnone : ((Specie.Protocol.ExecLink.opSpecs H b).filter (fun s => decide (3 ≤ s.op))).length = 0) :
    ∀ r, r < t.T → Specie.Machines.BridgeOpFold.bdGate t r = 0 := by
  intro r hr
  by_contra hg
  obtain ⟨j, rfl, hj, hog, hsel⟩ := bdGate_row M r hr hg
  obtain ⟨hi, ho⟩ := bdGate_spec_op M H hP b hlink hncl j hj hog hsel
  have hm : (Specie.Protocol.ExecLink.opSpecs H b)[(Specie.Machines.StateSeq.opSegs t h j).length] ∈ (Specie.Protocol.ExecLink.opSpecs H b).filter (fun s => decide (3 ≤ s.op)) :=
    List.mem_filter.mpr ⟨List.getElem_mem _, by simpa using ho⟩
  have := List.length_pos_of_mem hm; omega

theorem txSpecs_filter_spend (H : Prim) (m : Nat) (tx : Tx Sig) (hk : tx.kind = .spend) :
    (Specie.Protocol.ExecLink.txSpecs H m tx).filter (fun s => decide (3 ≤ s.op)) = [] := by
  simp [Specie.Protocol.ExecLink.txSpecs, hk, List.filter_append, List.filter_map, Function.comp_def]

theorem txSpecs_filter_lock (H : Prim) (m : Nat) (tx : Tx Sig) (a : Int) (o : MintOpening) (mc : Word) (hk : tx.kind = .lock a o mc) :
    (Specie.Protocol.ExecLink.txSpecs H m tx).filter (fun s => decide (3 ≤ s.op)) = [⟨3, m, 0, H.P (amountWord a) mc, ZERO, 0⟩] := by
  simp [Specie.Protocol.ExecLink.txSpecs, hk, List.filter_append, List.filter_map, Function.comp_def]

theorem txSpecs_filter_register (H : Prim) (m : Nat) (tx : Tx Sig) (cid : Word) (p : RegParams) (hk : tx.kind = .register cid p) :
    (Specie.Protocol.ExecLink.txSpecs H m tx).filter (fun s => decide (3 ≤ s.op)) = [⟨5, m, 0, H.P cid cid, ZERO, 0⟩] := by
  simp [Specie.Protocol.ExecLink.txSpecs, hk, List.filter_append, List.filter_map, Function.comp_def]

theorem opSpecs_filter (H : Prim) (b : Body Sig) :
    (Specie.Protocol.ExecLink.opSpecs H b).filter (fun s => decide (3 ≤ s.op))
      = (List.range b.txs.length).flatMap (fun k => match b.txs[k]? with
          | some tx => (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).filter (fun s => decide (3 ≤ s.op)) | none => [])
        ++ b.releases.map (fun r => ⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩) := by
  unfold Specie.Protocol.ExecLink.opSpecs
  rw [List.filter_append, List.filter_append, List.filter_flatMap, List.filter_map, List.filter_map]
  have hm : List.filter ((fun s : Specie.Protocol.ExecLink.OpSpec => decide (3 ≤ s.op)) ∘ fun m : Word × Nat => (⟨2, 0, m.2, m.1, m.1, 0⟩ : Specie.Protocol.ExecLink.OpSpec)) b.matured = [] := by
    apply List.filter_eq_nil_iff.mpr; intro m _; simp
  have hr : List.filter ((fun s : Specie.Protocol.ExecLink.OpSpec => decide (3 ≤ s.op)) ∘ fun r : Release =>
      (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : Specie.Protocol.ExecLink.OpSpec)) b.releases = b.releases := by
    apply List.filter_eq_self.mpr; intro r _; simp
  rw [hm, hr, List.map_nil, List.nil_append]
  congr 1
  apply congrArg (fun f => List.flatMap f (List.range b.txs.length)); funext k
  cases b.txs[k]? <;> simp

/-- The op-table bridge count used by the verifier agrees with the ledger count. -/
theorem wire_bridge_count (H : Prim) (b : Body Sig) :
    ((Specie.Protocol.ExecLink.opSpecs H b).filter (fun s => decide (3 ≤ s.op))).length = bridgeOpCount b := by
  have one (k : Nat) (tx : Tx Sig) :
      ((Specie.Protocol.ExecLink.txSpecs H k tx).filter (fun s => decide (3 ≤ s.op))).length =
        if tx.kind.version = 1 then 0 else 1 := by
    cases hk : tx.kind with
    | spend => simp [txSpecs_filter_spend H k tx hk,hk,Kind.version]
    | lock a cid mc => simp [txSpecs_filter_lock H k tx a cid mc hk,hk,Kind.version]
    | register cid p => simp [txSpecs_filter_register H k tx cid p hk,hk,Kind.version]
  have txCount (l : List (Tx Sig)) (off : Nat) :
      ((List.range l.length).flatMap (fun k => match l[k]? with
        | some tx => (Specie.Protocol.ExecLink.txSpecs H (k+off) tx).filter (fun s => decide (3 ≤ s.op))
        | none => [])).length = (l.map (fun tx => if tx.kind.version = 1 then 0 else 1)).sum := by
    induction l generalizing off with
    | nil => simp
    | cons x xs ih =>
      rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
      simp only [List.length_append, List.getElem?_cons_zero,List.getElem?_cons_succ,List.map_cons,List.sum_cons,one,
        Function.comp_def,show ∀ k, k+1+off=k+(off+1) from fun k => by omega,ih]
  rw [opSpecs_filter,List.length_append,List.length_map,txCount]
  rfl

/-- Each wire release uses one operation of the block's bridge budget. -/
theorem releases_le_K (H : Prim) (b : Body Sig) (hcap : BridgeOpsWithinLimit H b) :
    b.releases.length ≤ MAX_BRIDGE_PROOFS := by
  unfold BridgeOpsWithinLimit at hcap
  rw [opSpecs_filter H b, List.length_append, List.length_map] at hcap
  omega

/-- A body of spend transactions with no release has no bridge operation. -/
theorem no_bridge_body (H : Prim) (b : Body Sig) (hrel : b.releases = [])
    (hspend : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → tx.kind = .spend) :
    ((Specie.Protocol.ExecLink.opSpecs H b).filter (fun s => decide (3 ≤ s.op))).length = 0 := by
  rw [opSpecs_filter, hrel, Specie.Machines.BridgeModel.flatMap_range_nil _ b.txs.length (fun k hk => by
    have htx : b.txs[k]? = some b.txs[k] := List.getElem?_eq_getElem hk
    simp only [htx, txSpecs_filter_spend H (k + 1) _ (hspend k _ htx)])]
  simp

/-- A body of spend transactions with one release has one bridge operation. -/
theorem one_bridge_release (H : Prim) (b : Body Sig) (rl : Release) (hrel : b.releases = [rl])
    (hspend : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → tx.kind = .spend) : OneBridgeOp H b := by
  unfold OneBridgeOp
  rw [opSpecs_filter, hrel, Specie.Machines.BridgeModel.flatMap_range_nil _ b.txs.length (fun k hk => by
    have htx : b.txs[k]? = some b.txs[k] := List.getElem?_eq_getElem hk
    simp only [htx, txSpecs_filter_spend H (k + 1) _ (hspend k _ htx)])]
  simp

/-- A body whose only bridge operation is the lock transaction `k`. -/
theorem one_bridge_lock (H : Prim) (b : Body Sig) (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx)
    (a : Int) (o : MintOpening) (mc : Word) (hk : tx.kind = .lock a o mc)
    (hshape : b.releases = [] ∧ ∀ k' tx', b.txs[k']? = some tx' → k' ≠ k → tx'.kind = .spend) : OneBridgeOp H b := by
  unfold OneBridgeOp
  have hk' : k < b.txs.length := by
    by_contra hge; push_neg at hge; rw [List.getElem?_eq_none hge] at htx; exact absurd htx (by simp)
  rw [opSpecs_filter, hshape.1, Specie.Machines.BridgeModel.flatMap_range_single _ k [⟨3, k + 1, 0, H.P (amountWord a) mc, ZERO, 0⟩]
    (by simp only [htx, txSpecs_filter_lock H (k + 1) tx a o mc hk]) b.txs.length hk' (fun k' hk'' hne => by
      have htx' : b.txs[k']? = some b.txs[k'] := List.getElem?_eq_getElem hk''
      simp only [htx', txSpecs_filter_spend H (k' + 1) _ (hshape.2 k' _ htx' hne)])]
  simp

/-- A body whose only bridge operation is the register transaction `k`. -/
theorem one_bridge_register (H : Prim) (b : Body Sig) (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx)
    (cid : Word) (p : RegParams) (hk : tx.kind = .register cid p)
    (hshape : b.releases = [] ∧ ∀ k' tx', b.txs[k']? = some tx' → k' ≠ k → tx'.kind = .spend) : OneBridgeOp H b := by
  unfold OneBridgeOp
  have hk' : k < b.txs.length := by
    by_contra hge; push_neg at hge; rw [List.getElem?_eq_none hge] at htx; exact absurd htx (by simp)
  rw [opSpecs_filter, hshape.1, Specie.Machines.BridgeModel.flatMap_range_single _ k [⟨5, k + 1, 0, H.P cid cid, ZERO, 0⟩]
    (by simp only [htx, txSpecs_filter_register H (k + 1) tx cid p hk]) b.txs.length hk' (fun k' hk'' hne => by
      have htx' : b.txs[k']? = some b.txs[k'] := List.getElem?_eq_getElem hk''
      simp only [htx', txSpecs_filter_spend H (k' + 1) _ (hshape.2 k' _ htx' hne)])]
  simp

end Specie.Machines.BridgeShape
