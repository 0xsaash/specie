import Specie.Gen.AirColumns
import Specie.Machines.TxWindows
import Specie.Machines.DigestLink
import Specie.Gen.AirColumnSymbols
import Specie.Machines.GetDLemmas

/-!
Proves the structural digest: a transaction's trace window folds exactly the wire's signed words.
The execution link is positional: the trace's op segments, in order, are the wire op table's
specs, in order. Counting firing segments gives each segment a position, and the op table's
block layout gives each transaction an offset (`txBase`). Together, the p-th input of a
transaction is delete segment `j0 + p` of its window and the q-th output is insert segment
`jd + 1 + q`, so the window's segment words are the wire's signed words. The seed agrees with
the wire seed in every limb except the four signed head limbs (fee ceiling, expiry), so the fold
message is the wire transaction's message with the trace's head. Nothing in the executed content
binds the head limbs; the signature does. The transaction index of every window is read out of
the op table rather than assumed, for spend, lock and register transactions alike.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.DigestStructural

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Layout Specie.Machines.TxParse Specie.Protocol Specie.Machines.LiftCore Specie.Machines.StateSeq Specie.Machines.TxWindows

variable {Sig : Type}
variable {t : Trace} {P : Word → Word → Word} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}


theorem opSegs_length_succ (t : Trace) (h n : Nat) :
    (opSegs t h (n + 1)).length = (opSegs t h n).length + (if Specie.Machines.OpDigest.opGate t (n * h + 1) = 0 then 0 else 1) := by
  simp only [opSegs, List.length_append]; split_ifs <;> simp

/-- An op segment `j` sits at position `(opSegs t h j).length`, the count of op segments before it. -/
theorem opSegs_getElem_self (t : Trace) (h : Nat) : ∀ n j, j < n → Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0 →
    ∃ hlt : (opSegs t h j).length < (opSegs t h n).length, (opSegs t h n)[(opSegs t h j).length] = j := by
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj hg
    rcases Nat.lt_or_ge j n with hlt | hge
    · obtain ⟨hl, he⟩ := ih j hlt hg
      have hl' : (opSegs t h j).length < (opSegs t h (n + 1)).length := by rw [opSegs_length_succ]; split_ifs <;> omega
      refine ⟨hl', ?_⟩
      simp only [opSegs]; rw [List.getElem_append_left hl]; exact he
    · have hjn : j = n := by omega
      subst hjn
      have hl' : (opSegs t h j).length < (opSegs t h (j + 1)).length := by rw [opSegs_length_succ, if_neg hg]; omega
      refine ⟨hl', ?_⟩
      have e : opSegs t h (j + 1) = opSegs t h j ++ [j] := by simp only [opSegs, if_neg hg]
      simp [e]

/-- The op segment at position `i` has exactly `i` op segments before it. -/
theorem opSegs_index_inv (t : Trace) (h : Nat) : ∀ n i (hi : i < (opSegs t h n).length), (opSegs t h ((opSegs t h n)[i])).length = i := by
  intro n
  induction n with
  | zero => intro i hi; simp [opSegs] at hi
  | succ n ih =>
    intro i hi
    by_cases hg : Specie.Machines.OpDigest.opGate t (n * h + 1) = 0
    · have hi' : i < (opSegs t h n).length := by rw [opSegs_length_succ, if_pos hg] at hi; omega
      have : (opSegs t h (n + 1))[i] = (opSegs t h n)[i] := by simp only [opSegs]; rw [List.getElem_append_left hi']
      rw [this]; exact ih i hi'
    · rcases Nat.lt_or_ge i (opSegs t h n).length with hlt | hge
      · have : (opSegs t h (n + 1))[i] = (opSegs t h n)[i] := by simp only [opSegs]; rw [List.getElem_append_left hlt]
        rw [this]; exact ih i hlt
      · have hi' : i = (opSegs t h n).length := by rw [opSegs_length_succ, if_neg hg] at hi; omega
        have e : opSegs t h (n + 1) = opSegs t h n ++ [n] := by simp only [opSegs, if_neg hg]
        have : (opSegs t h (n + 1))[i] = n := by simp [e, hi']
        rw [this]; exact hi'.symm

theorem opSegs_length_mono (t : Trace) (h : Nat) : ∀ d j, (opSegs t h j).length ≤ (opSegs t h (j + d)).length := by
  intro d; induction d with
  | zero => intro j; simp
  | succ d ih => intro j; rw [show j + (d + 1) = (j + d) + 1 by omega, opSegs_length_succ]; have := ih j; split_ifs <;> omega

/-- Position is strictly monotone over firing segments. -/
theorem pos_mono (t : Trace) (h : Nat) (j j' : Nat) (hlt : j < j')
    (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0) :
    (opSegs t h j).length < (opSegs t h j').length := by
  have hstep := opSegs_length_succ t h j
  rw [if_neg hg] at hstep
  have hmono := opSegs_length_mono t h (j' - (j + 1)) (j + 1)
  rw [show j + 1 + (j' - (j + 1)) = j' from by omega] at hmono
  omega

/-- Consecutive firing segments occupy consecutive positions. -/
theorem opSegs_length_add (t : Trace) (h j0 : Nat) : ∀ m, (∀ i, i < m → Specie.Machines.OpDigest.opGate t ((j0 + i) * h + 1) ≠ 0) →
    (opSegs t h (j0 + m)).length = (opSegs t h j0).length + m := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hall
    rw [show j0 + (m + 1) = (j0 + m) + 1 by omega, opSegs_length_succ, if_neg (hall m (by omega)), ih (fun i hi => hall i (by omega))]
    omega

/-- An op segment pairs, at its position, with the wire op-table spec at that position. -/
theorem spec_at_segment (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0) :
    ∃ hi : (opSegs t h j).length < (Specie.Protocol.ExecLink.opSpecs H b).length,
      Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord (Specie.Protocol.ExecLink.opSpecs H b)[(opSegs t h j).length]
      ∧ word t (j * h + 1) 1018 = ((Specie.Protocol.ExecLink.opSpecs H b)[(opSegs t h j).length]).right := by
  obtain ⟨hlen, hpt⟩ := Specie.Protocol.ExecLink.op_components H hP b hlink hncl
  have hrows : Specie.Protocol.ExecLink.opRows t (t.T - 1) = (opSegs t h segs).map (fun j => j * h + 1) := by
    rw [opRows_real M, opRows_eq_opSegs M segs le_rfl]
  obtain ⟨hl, he⟩ := opSegs_getElem_self t h segs j (by have := seg_le M hj; omega) hg
  have h1' : (opSegs t h j).length < (Specie.Protocol.ExecLink.opRows t (t.T - 1)).length := by rw [hrows, List.length_map]; exact hl
  have h2 : (opSegs t h j).length < (Specie.Protocol.ExecLink.opSpecs H b).length := by rw [← hlen]; exact h1'
  obtain ⟨hword, hright⟩ := hpt _ h1' h2
  have hrow : (Specie.Protocol.ExecLink.opRows t (t.T - 1))[(opSegs t h j).length] = j * h + 1 := by simp only [hrows, List.getElem_map, he]
  rw [hrow] at hword hright
  exact ⟨h2, hword, hright⟩

/-- A firing segment's TXIDX cell holds the transaction index of its spec. -/
theorem txi_of_segment (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0) :
    ∃ hi : (opSegs t h j).length < (Specie.Protocol.ExecLink.opSpecs H b).length,
      t.main (j * h + 1) c_TXIDX = ((((Specie.Protocol.ExecLink.opSpecs H b)[(opSegs t h j).length]'hi).txi : Nat) : Int) := by
  obtain ⟨hi, hword, _⟩ := spec_at_segment M H hP b hlink hncl j hj hg
  exact ⟨hi, Specie.Machines.StateSeq.opWord_txi t (j * h + 1) _ hword⟩

/-- The wire spec at position `i` is the op word of the op segment at position `i`. -/
theorem segment_at_position (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (i : Nat) (hi : i < (Specie.Protocol.ExecLink.opSpecs H b).length) :
    ∃ j, (j + 1) * h ≤ segs * h ∧ Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0 ∧ (opSegs t h j).length = i
      ∧ Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord (Specie.Protocol.ExecLink.opSpecs H b)[i]
      ∧ word t (j * h + 1) 1018 = ((Specie.Protocol.ExecLink.opSpecs H b)[i]).right := by
  obtain ⟨hlen, hpt⟩ := Specie.Protocol.ExecLink.op_components H hP b hlink hncl
  have hrows : Specie.Protocol.ExecLink.opRows t (t.T - 1) = (opSegs t h segs).map (fun j => j * h + 1) := by
    rw [opRows_real M, opRows_eq_opSegs M segs le_rfl]
  have h1' : i < (Specie.Protocol.ExecLink.opRows t (t.T - 1)).length := by rw [hlen]; exact hi
  have h1 : i < (opSegs t h segs).length := by rw [hrows, List.length_map] at h1'; exact h1'
  obtain ⟨hword, hright⟩ := hpt i h1' hi
  have hrow : (Specie.Protocol.ExecLink.opRows t (t.T - 1))[i] = (opSegs t h segs)[i] * h + 1 := by simp only [hrows, List.getElem_map]
  rw [hrow] at hword hright
  obtain ⟨hjlt, hg⟩ := opSegs_mem t h segs _ (List.getElem_mem h1)
  exact ⟨(opSegs t h segs)[i], Nat.mul_le_mul_right h hjlt, hg, opSegs_index_inv t h segs i h1, hword, hright⟩


def txSpecsOf (H : Prim) (b : Body Sig) (k' : Nat) : List Specie.Protocol.ExecLink.OpSpec :=
  match b.txs[k']? with | some tx => Specie.Protocol.ExecLink.txSpecs H (k' + 1) tx | none => []
def maturedSpecs (H : Prim) (b : Body Sig) : List Specie.Protocol.ExecLink.OpSpec := b.matured.map (fun m => ⟨2, 0, m.2, m.1, m.1, 0⟩)
def releaseSpecs (H : Prim) (b : Body Sig) : List Specie.Protocol.ExecLink.OpSpec :=
  b.releases.map (fun r => ⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩)
def txPrefix (H : Prim) (b : Body Sig) (k : Nat) : List Specie.Protocol.ExecLink.OpSpec := (List.range k).flatMap (txSpecsOf H b)
def txSuffix (H : Prim) (b : Body Sig) (k : Nat) : List Specie.Protocol.ExecLink.OpSpec :=
  ((List.range (b.txs.length - (k + 1))).map (fun i => k + (1 + i))).flatMap (txSpecsOf H b) ++ releaseSpecs H b
/-- Position of transaction `k`'s first spec in the op table. -/
def txBase (H : Prim) (b : Body Sig) (k : Nat) : Nat := (maturedSpecs H b).length + (txPrefix H b k).length

theorem range_split (n k : Nat) (hk : k < n) :
    List.range n = List.range k ++ [k] ++ (List.range (n - (k + 1))).map (fun i => k + (1 + i)) := by
  conv_lhs => rw [show n = k + (1 + (n - (k + 1))) by omega]
  rw [List.range_add, List.range_add]
  simp [List.map_map, Function.comp_def, List.append_assoc, List.range_succ]

theorem opSpecs_split (H : Prim) (b : Body Sig) (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) :
    Specie.Protocol.ExecLink.opSpecs H b = maturedSpecs H b ++ txPrefix H b k ++ Specie.Protocol.ExecLink.txSpecs H (k + 1) tx ++ txSuffix H b k := by
  have hk := tx_index_lt htx
  change maturedSpecs H b ++ (List.range b.txs.length).flatMap (txSpecsOf H b) ++ releaseSpecs H b = _
  rw [range_split b.txs.length k hk, List.flatMap_append, List.flatMap_append]
  have e2 : [k].flatMap (txSpecsOf H b) = Specie.Protocol.ExecLink.txSpecs H (k + 1) tx := by simp [txSpecsOf, htx]
  rw [e2]
  simp only [txPrefix, txSuffix, List.append_assoc]

theorem txSpecs_txi (H : Prim) (m : Nat) (tx : Tx Sig) : ∀ s ∈ Specie.Protocol.ExecLink.txSpecs H m tx, s.txi = m := by
  intro s hs
  simp only [Specie.Protocol.ExecLink.txSpecs, List.mem_append, List.mem_map] at hs
  rcases hs with (⟨i, _, hi⟩ | ⟨o, _, ho⟩) | hb
  · subst hi; rfl
  · subst ho; rfl
  · cases hk : tx.kind <;> rw [hk] at hb <;> simp at hb
    · subst hb; rfl
    · subst hb; rfl

theorem txSpecsOf_txi (H : Prim) (b : Body Sig) (k' : Nat) : ∀ s ∈ txSpecsOf H b k', s.txi = k' + 1 := by
  intro s hs; simp only [txSpecsOf] at hs
  cases htx : b.txs[k']? with
  | none => rw [htx] at hs; simp at hs
  | some tx => rw [htx] at hs; exact txSpecs_txi H (k' + 1) tx s hs

theorem matured_txi (H : Prim) (b : Body Sig) : ∀ s ∈ maturedSpecs H b, s.txi = 0 := by
  intro s hs; simp only [maturedSpecs, List.mem_map] at hs; obtain ⟨m, _, hm⟩ := hs; subst hm; rfl

theorem prefix_txi (H : Prim) (b : Body Sig) (k : Nat) : ∀ s ∈ txPrefix H b k, s.txi ≤ k := by
  intro s hs; simp only [txPrefix, List.mem_flatMap, List.mem_range] at hs
  obtain ⟨k', hk', hs⟩ := hs; have := txSpecsOf_txi H b k' s hs; omega

theorem suffix_not_tx (H : Prim) (b : Body Sig) (k : Nat) : ∀ s ∈ txSuffix H b k, s.txi ≠ k + 1 ∨ s.op = 4 := by
  intro s hs; simp only [txSuffix, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, releaseSpecs] at hs
  rcases hs with ⟨k', ⟨i, _, hi⟩, hs⟩ | ⟨r, _, hr⟩
  · left; have := txSpecsOf_txi H b k' s hs; omega
  · right; subst hr; rfl

/-- A position holding an op-0 or op-1 spec of index `k + 1` lies in transaction `k`'s block. -/
theorem pos_in_tx_block (H : Prim) (b : Body Sig) (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx)
    (i : Nat) (hi : i < (Specie.Protocol.ExecLink.opSpecs H b).length)
    (hop : (Specie.Protocol.ExecLink.opSpecs H b)[i].op = 0 ∨ (Specie.Protocol.ExecLink.opSpecs H b)[i].op = 1) (htxi : (Specie.Protocol.ExecLink.opSpecs H b)[i].txi = k + 1) :
    txBase H b k ≤ i ∧ i < txBase H b k + (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length := by
  have hs := opSpecs_split H b k tx htx
  have hi' : i < (maturedSpecs H b ++ txPrefix H b k ++ Specie.Protocol.ExecLink.txSpecs H (k + 1) tx ++ txSuffix H b k).length := by rw [← hs]; exact hi
  have he : (Specie.Protocol.ExecLink.opSpecs H b)[i] = (maturedSpecs H b ++ txPrefix H b k ++ Specie.Protocol.ExecLink.txSpecs H (k + 1) tx ++ txSuffix H b k)[i] := List.getElem_of_eq hs hi
  rw [he] at hop htxi
  simp only [txBase]
  set A := maturedSpecs H b; set B := txPrefix H b k; set C := Specie.Protocol.ExecLink.txSpecs H (k + 1) tx; set D := txSuffix H b k
  simp only [List.length_append] at hi'
  rcases Nat.lt_or_ge i (A.length + B.length + C.length) with hlt | hge
  · have hl1 : i < (A ++ B ++ C).length := by simp only [List.length_append]; omega
    rw [List.getElem_append_left hl1] at hop htxi
    rcases Nat.lt_or_ge i (A.length + B.length) with hlt2 | hge2
    · exfalso
      have hl2 : i < (A ++ B).length := by simp only [List.length_append]; omega
      rw [List.getElem_append_left hl2] at htxi
      rcases Nat.lt_or_ge i A.length with hlt3 | hge3
      · rw [List.getElem_append_left hlt3] at htxi
        have := matured_txi H b _ (List.getElem_mem hlt3); omega
      · rw [List.getElem_append_right hge3] at htxi
        have hb : i - A.length < B.length := by omega
        have := prefix_txi H b k _ (List.getElem_mem hb); omega
    · have hl2 : (A ++ B).length ≤ i := by simp only [List.length_append]; omega
      rw [List.getElem_append_right hl2] at hop htxi
      exact ⟨hge2, hlt⟩
  · exfalso
    have hl1 : (A ++ B ++ C).length ≤ i := by simp only [List.length_append]; omega
    rw [List.getElem_append_right hl1] at hop htxi
    have hd : i - (A ++ B ++ C).length < D.length := by simp only [List.length_append]; omega
    rcases suffix_not_tx H b k _ (List.getElem_mem hd) with h1 | h1
    · exact h1 htxi
    · rw [h1] at hop; rcases hop with h0 | h0 <;> norm_num at h0

/-- A transaction's block lists its inputs' specs, then its outputs' specs (a spend has no tail). -/
theorem txSpecs_getElem_input (H : Prim) (m : Nat) (tx : Tx Sig) (p : Nat) (hp : p < tx.inputs.length) :
    ∃ hlt : p < (Specie.Protocol.ExecLink.txSpecs H m tx).length,
      (Specie.Protocol.ExecLink.txSpecs H m tx)[p] = ⟨0, m, tx.inputs[p].slot, commit H tx.inputs[p].coin, commit H tx.inputs[p].coin, 0⟩ := by
  have hlt : p < (Specie.Protocol.ExecLink.txSpecs H m tx).length := by
    simp only [Specie.Protocol.ExecLink.txSpecs, List.length_append, List.length_map]; omega
  refine ⟨hlt, ?_⟩
  simp only [Specie.Protocol.ExecLink.txSpecs]
  rw [List.getElem_append_left (by simp only [List.length_append, List.length_map]; omega),
      List.getElem_append_left (by simp only [List.length_map]; omega), List.getElem_map]

theorem txSpecs_getElem_output (H : Prim) (m : Nat) (tx : Tx Sig) (q : Nat) (hq : q < tx.outputs.length) :
    ∃ hlt : tx.inputs.length + q < (Specie.Protocol.ExecLink.txSpecs H m tx).length,
      (Specie.Protocol.ExecLink.txSpecs H m tx)[tx.inputs.length + q] = ⟨1, m, tx.outputs[q].slot, commit H tx.outputs[q].coin, commit H tx.outputs[q].coin, 0⟩ := by
  have hlt : tx.inputs.length + q < (Specie.Protocol.ExecLink.txSpecs H m tx).length := by
    simp only [Specie.Protocol.ExecLink.txSpecs, List.length_append, List.length_map]; omega
  refine ⟨hlt, ?_⟩
  simp only [Specie.Protocol.ExecLink.txSpecs]
  rw [List.getElem_append_left (by simp only [List.length_append, List.length_map]; omega),
      List.getElem_append_right (by simp only [List.length_map]; omega)]
  simp only [List.length_map, List.getElem_map, Nat.add_sub_cancel_left]

theorem txSpecs_length_spend (H : Prim) (m : Nat) (tx : Tx Sig) (hk : tx.kind = .spend) :
    (Specie.Protocol.ExecLink.txSpecs H m tx).length = tx.inputs.length + tx.outputs.length := by
  simp only [Specie.Protocol.ExecLink.txSpecs, List.length_append, List.length_map, hk, List.length_nil, Nat.add_zero]


/-- A delete or output segment fires the op gate. -/
theorem opGate_of_del_out (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hj1 : 1 ≤ j)
    (hb : t.main (j * h) c_DEL = 1 ∨ t.main (j * h) c_OUT = 1) : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0 := by
  have L := M.layout; have hT := hT M; have hhs := succ_mul_h (h := h) j; have h2 := L.two_le
  have hr1 : j * h + 1 < t.T := row1_lt M j hj
  have hsc1 : t.pp (j * h + 1) 1 = 1 := by
    rw [L.sc1]; rw [if_pos ⟨by omega, by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩]
  have hs32 : t.pp (j * h + 1) 32 = 0 := by
    rw [L.scbc1]; rw [if_neg]; intro ⟨h1, _⟩
    have : 1 * h ≤ j * h := Nat.mul_le_mul_right h hj1; omega
  have hp6 : t.pp (j * h + 1) 6 = 0 := by rw [L.scb]; rw [if_neg]; have : 1 * h ≤ j * h := Nat.mul_le_mul_right h hj1; omega
  have hbr : t.main (j * h + 1) c_DEL = 1 ∨ t.main (j * h + 1) c_OUT = 1 := by
    rcases hb with hd | ho
    · left; rw [Specie.Machines.Grammar.del_const L ((parseSat M).carries Specie.Extracted.OpStructure.ogc305 (by simp)) j hj hT (j * h + 1) (by omega) (by omega)]; exact hd
    · right; rw [out_const L (parseSat M) (pinSat M) j hj hT (j * h + 1) (by omega) (by omega)]; exact ho
  obtain ⟨ba, bd, bi, bm, bl, brel, bg⟩ := Specie.Machines.Grammar.class_bools (parseSat M).bools (j * h + 1) hr1
  have hpart := Specie.Machines.Grammar.partition (parseSat M).partition (j * h + 1) hr1
  have hod := Specie.Machines.Grammar.out_def (parseSat M).out_def (j * h + 1) hr1
  rw [hp6] at hod
  have hb2 := Specie.Machines.LemmasCore.bool_of (by have := (pinSat M).scb2_bool.row (j * h + 1) hr1; simp only [Specie.Extracted.OpStructure.ogc476] at this; linear_combination this)
  have hclass : (t.main (j * h + 1) c_DEL = 1 ∧ t.main (j * h + 1) c_SCB2 = 0)
      ∨ (t.main (j * h + 1) c_INS = 1 ∧ t.main (j * h + 1) c_SCB2 = 0) := by
    rcases hbr with hd | ho
    · left; refine ⟨hd, ?_⟩
      have hg := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc473
        (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row (j * h + 1) hr1
      simp only [Specie.Extracted.OpStructure.ogc473] at hg
      rcases hb2 with z | o
      · exact z
      · exfalso; rw [o, hd] at hg; linarith [b01 brel, b01 bm, b01 bl, b01 bg]
    · right
      rcases bi with i0 | i1
      · exfalso; rw [i0] at hod; rw [ho] at hod; norm_num at hod
      · refine ⟨i1, ?_⟩
        rw [i1, ho] at hod
        rcases hb2 with z | o
        · exact z
        · exfalso; rw [o] at hod; linarith [b01 brel]
  have hact : t.main (j * h + 1) c_ISACT = 1 := by
    rcases ba with h0 | h1
    · exfalso; rw [h0] at hpart
      rcases hclass with ⟨x, _⟩ | ⟨x, _⟩ <;> linarith [b01 bd, b01 bi, b01 bm, b01 bl, b01 bg]
    · exact h1
  have hs2 : t.main (j * h + 1) c_SCB2 = 0 := by rcases hclass with ⟨_, x⟩ | ⟨_, x⟩ <;> exact x
  have h4824 : t.main (j * h + 1) c_SCB2C1 = 0 := by
    have hg := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc477
      (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row (j * h + 1) hr1
    simp only [Specie.Extracted.OpStructure.ogc477, hsc1, hs2] at hg; linarith
  simp only [Specie.Machines.OpDigest.opGate, hsc1, hs32, h4824, hact]; norm_num

/-- The spec of a delete segment has op 0; that of an output segment has op 1. -/
theorem spec_op_of_class (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h)
    (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0) (sp : Specie.Protocol.ExecLink.OpSpec) (hword : Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord sp) :
    (t.main (j * h) c_DEL = 1 → sp.op = 0) ∧ (t.main (j * h) c_OUT = 1 → sp.op = 1) := by
  have L := M.layout; have hT := hT M; have hhs := succ_mul_h (h := h) j; have h2 := L.two_le
  have hr1 : j * h + 1 < t.T := row1_lt M j hj
  obtain ⟨ha, hp6, hs2, hj1⟩ := op_seg_class M j hj hg
  obtain ⟨hopt, _, _⟩ := opWord_limbs t (j * h + 1) sp hword
  obtain ⟨_, bd, bi, bm, bl, brel, bg⟩ := Specie.Machines.Grammar.class_bools (parseSat M).bools (j * h + 1) hr1
  have hsum := (Specie.Machines.Grammar.one_hot (parseSat M).bools (parseSat M).partition (j * h + 1) hr1).2.1 ha
  have hrel := (Specie.Machines.DerivedRanges.ins_impl (canon M) (bools M) M.deriv (j * h + 1) hr1).2
  simp only [Specie.Machines.OpDigest.opType, hp6, hs2] at hopt
  have hdec := optype_lemma _ _ _ _ _ _ bi bm bl brel bg bd hsum hrel (sp.op : Int) (by rw [← hopt]; ring)
  have hdelc := Specie.Machines.Grammar.del_const L ((parseSat M).carries Specie.Extracted.OpStructure.ogc305 (by simp)) j hj hT (j * h + 1) (by omega) (by omega)
  have houtc := out_const L (parseSat M) (pinSat M) j hj hT (j * h + 1) (by omega) (by omega)
  have hod := Specie.Machines.Grammar.out_def (parseSat M).out_def (j * h + 1) hr1
  rw [hp6, hs2] at hod
  constructor
  · intro hd; have hd1 : t.main (j * h + 1) c_DEL = 1 := by rw [hdelc]; exact hd
    rcases hdec with ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩
      | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩
    all_goals first | exact_mod_cast o | (exfalso; linarith)
  · intro ho; have ho1 : t.main (j * h + 1) c_OUT = 1 := by rw [houtc]; exact ho
    rw [hod] at ho1
    have hi1 : t.main (j * h + 1) c_INS = 1 := by
      rcases bi with i0 | i1
      · exfalso; rw [i0] at ho1; norm_num at ho1
      · exact i1
    have hr0 : t.main (j * h + 1) c_SRELW = 0 := by rw [hi1] at ho1; linarith
    rcases hdec with ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩
      | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩
    all_goals first | exact_mod_cast o | (exfalso; linarith)


def dummySpec : Specie.Protocol.ExecLink.OpSpec := ⟨0, 0, 0, ZERO, ZERO, 0⟩


theorem opSpecs_getElem_block (H : Prim) (b : Body Sig) (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx)
    (p : Nat) (hp : p < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length) :
    ∃ hlt : txBase H b k + p < (Specie.Protocol.ExecLink.opSpecs H b).length, (Specie.Protocol.ExecLink.opSpecs H b)[txBase H b k + p] = (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx)[p] := by
  have hs := opSpecs_split H b k tx htx
  have hlen : (Specie.Protocol.ExecLink.opSpecs H b).length = (maturedSpecs H b).length + (txPrefix H b k).length + (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length + (txSuffix H b k).length := by
    rw [hs]; simp only [List.length_append]
  have hlt : txBase H b k + p < (Specie.Protocol.ExecLink.opSpecs H b).length := by rw [hlen]; simp only [txBase]; omega
  refine ⟨hlt, ?_⟩
  rw [List.getElem_of_eq hs hlt]
  have h1 : txBase H b k + p < (maturedSpecs H b ++ txPrefix H b k ++ Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length := by
    simp only [List.length_append, txBase]; omega
  rw [List.getElem_append_left h1]
  have h2 : (maturedSpecs H b ++ txPrefix H b k).length ≤ txBase H b k + p := by simp only [List.length_append, txBase]; omega
  rw [List.getElem_append_right h2]
  simp only [List.length_append, txBase, Nat.add_sub_cancel_left]

/-- The op table is matured inserts, then the transactions' blocks in order, then the releases. -/
theorem opSpecs_three (H : Prim) (b : Body Sig) :
    Specie.Protocol.ExecLink.opSpecs H b
      = maturedSpecs H b ++ (List.range b.txs.length).flatMap (txSpecsOf H b) ++ releaseSpecs H b := rfl

theorem maturedSpecs_op (H : Prim) (b : Body Sig) : ∀ sp ∈ maturedSpecs H b, sp.op = 2 := by
  intro sp hsp; simp only [maturedSpecs, List.mem_map] at hsp; obtain ⟨m, _, hm⟩ := hsp; rw [← hm]

theorem releaseSpecs_op (H : Prim) (b : Body Sig) : ∀ sp ∈ releaseSpecs H b, sp.op = 4 := by
  intro sp hsp; simp only [releaseSpecs, List.mem_map] at hsp; obtain ⟨r, _, hr⟩ := hsp; rw [← hr]

/-- An op-0 or op-1 spec lies in the transaction region, between matured and release specs. -/
theorem op_in_tx_region (H : Prim) (b : Body Sig) (p : Nat) (sp : Specie.Protocol.ExecLink.OpSpec)
    (hsp : (Specie.Protocol.ExecLink.opSpecs H b)[p]? = some sp) (hop : sp.op = 0 ∨ sp.op = 1) :
    (maturedSpecs H b).length ≤ p
      ∧ p - (maturedSpecs H b).length < ((List.range b.txs.length).flatMap (txSpecsOf H b)).length := by
  rw [opSpecs_three] at hsp
  by_cases h1 : p < (maturedSpecs H b).length
  · exfalso
    rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
        List.getElem?_append_left h1] at hsp
    have := maturedSpecs_op H b sp (List.mem_of_getElem? hsp); omega
  · refine ⟨by omega, ?_⟩
    by_contra h2
    rw [List.getElem?_append_right (by simp only [List.length_append]; omega)] at hsp
    have := releaseSpecs_op H b sp (List.mem_of_getElem? hsp); omega

/-- An offset into `(range n).flatMap f` splits uniquely into a block and an offset inside it. -/
theorem flatMap_range_split {α : Type} (f : Nat → List α) :
    ∀ n off, off < ((List.range n).flatMap f).length →
      ∃ k, k < n ∧ ∃ q, q < (f k).length ∧ off = ((List.range k).flatMap f).length + q := by
  intro n
  induction n with
  | zero => intro off h; simp at h
  | succ n ih =>
    intro off h
    rw [List.range_succ, List.flatMap_append] at h
    simp only [List.length_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
    by_cases hlt : off < ((List.range n).flatMap f).length
    · obtain ⟨k, hk, q, hq, he⟩ := ih off hlt
      exact ⟨k, by omega, q, hq, he⟩
    · exact ⟨n, by omega, off - ((List.range n).flatMap f).length, by omega, by omega⟩

theorem flatMap_range_len_succ {α : Type} (f : Nat → List α) (n : Nat) :
    ((List.range (n + 1)).flatMap f).length = ((List.range n).flatMap f).length + (f n).length := by
  rw [List.range_succ, List.flatMap_append]
  simp

theorem flatMap_range_len_mono {α : Type} (f : Nat → List α) :
    ∀ n m, n ≤ m → ((List.range n).flatMap f).length ≤ ((List.range m).flatMap f).length := by
  intro n m hnm
  obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show n + (d + 1) = (n + d) + 1 from by omega, flatMap_range_len_succ]
    omega

/-- A later transaction's block starts after an earlier one's ends. -/
theorem txBase_mono (H : Prim) (b : Body Sig) (k k' : Nat) (hk : k < k')
    (tx : Tx Sig) (htx : b.txs[k]? = some tx) :
    txBase H b k + (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length ≤ txBase H b k' := by
  have hf : txSpecsOf H b k = Specie.Protocol.ExecLink.txSpecs H (k + 1) tx := by simp only [txSpecsOf, htx]
  have h1 : ((List.range (k + 1)).flatMap (txSpecsOf H b)).length
      = ((List.range k).flatMap (txSpecsOf H b)).length + (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length := by
    rw [flatMap_range_len_succ, hf]
  have h2 := flatMap_range_len_mono (txSpecsOf H b) (k + 1) k' (by omega)
  simp only [txBase, txPrefix]
  omega

/-- Firing segments whose positions lie in blocks of transactions `k < k'` satisfy `j < j'`. -/
theorem seg_order_of_block (H : Prim) (b : Body Sig)
    (j j' : Nat) (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0) (hg' : Specie.Machines.OpDigest.opGate t (j' * h + 1) ≠ 0)
    (k k' : Nat) (hkk : k < k') (tx : Tx Sig) (htx : b.txs[k]? = some tx)
    (q q' : Nat) (hq : q < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length)
    (hp : (opSegs t h j).length = txBase H b k + q)
    (hp' : (opSegs t h j').length = txBase H b k' + q') : j < j' := by
  have hb := txBase_mono H b k k' hkk tx htx
  rcases Nat.lt_or_ge j j' with hlt | hge
  · exact hlt
  · exfalso
    rcases Nat.lt_or_ge j' j with hlt' | hge'
    · have := pos_mono t h j' j hlt' hg'; omega
    · have heq : j = j' := by omega
      rw [heq] at hp; omega

/-- A position in the transaction region names its transaction and the offset in that block. -/
theorem block_of_pos (H : Prim) (b : Body Sig) (p : Nat)
    (hp : p - (maturedSpecs H b).length < ((List.range b.txs.length).flatMap (txSpecsOf H b)).length)
    (hp1 : (maturedSpecs H b).length ≤ p) :
    ∃ k, ∃ tx, b.txs[k]? = some tx ∧ ∃ q, q < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length
      ∧ p = txBase H b k + q := by
  obtain ⟨k, hk, q, hq, he⟩ := flatMap_range_split (txSpecsOf H b) b.txs.length _ hp
  have htx : b.txs[k]? = some b.txs[k] := List.getElem?_eq_getElem hk
  have hf : txSpecsOf H b k = Specie.Protocol.ExecLink.txSpecs H (k + 1) b.txs[k] := by simp only [txSpecsOf, htx]
  refine ⟨k, b.txs[k], htx, q, by rw [← hf]; exact hq, ?_⟩
  simp only [txBase, txPrefix]
  omega

/-- A spec inside transaction `k`'s block carries index `k + 1`. -/
theorem txi_at_tx_block (H : Prim) (b : Body Sig) (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx)
    (q : Nat) (hq : q < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length) :
    ∃ hlt : txBase H b k + q < (Specie.Protocol.ExecLink.opSpecs H b).length,
      ((Specie.Protocol.ExecLink.opSpecs H b)[txBase H b k + q]'hlt).txi = k + 1 := by
  obtain ⟨hlt, he⟩ := opSpecs_getElem_block H b k tx htx q hq
  exact ⟨hlt, by rw [he]; exact txSpecs_txi H (k + 1) tx _ (List.getElem_mem hq)⟩

/-- A firing delete or output segment's TXIDX is `k + 1` for the transaction whose block holds it. -/
theorem txi_names_tx (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0)
    (hcls : t.main (j * h) c_DEL = 1 ∨ t.main (j * h) c_OUT = 1) :
    ∃ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx
      ∧ t.main (j * h + 1) c_TXIDX = ((k : Nat) : Int) + 1
      ∧ ∃ q, q < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length
          ∧ (opSegs t h j).length = txBase H b k + q := by
  obtain ⟨hi, hword, _⟩ := spec_at_segment M H hP b hlink hncl j hj hg
  have hsp : (Specie.Protocol.ExecLink.opSpecs H b)[(opSegs t h j).length]?
      = some ((Specie.Protocol.ExecLink.opSpecs H b)[(opSegs t h j).length]'hi) := List.getElem?_eq_getElem hi
  have hop : ((Specie.Protocol.ExecLink.opSpecs H b)[(opSegs t h j).length]'hi).op = 0
      ∨ ((Specie.Protocol.ExecLink.opSpecs H b)[(opSegs t h j).length]'hi).op = 1 := by
    obtain ⟨hd, ho⟩ := spec_op_of_class M j hj hg _ hword
    rcases hcls with hc | hc
    · exact Or.inl (hd hc)
    · exact Or.inr (ho hc)
  obtain ⟨h1, h2⟩ := op_in_tx_region H b _ _ hsp hop
  obtain ⟨k, tx, htx, q, hq, he⟩ := block_of_pos H b _ h2 h1
  obtain ⟨hlt, htxi⟩ := txi_at_tx_block H b k tx htx q hq
  refine ⟨k, tx, htx, ?_, q, hq, he⟩
  have h3 : (Specie.Protocol.ExecLink.opSpecs H b)[txBase H b k + q]?
      = some ((Specie.Protocol.ExecLink.opSpecs H b)[txBase H b k + q]'hlt) := List.getElem?_eq_getElem hlt
  have h4 : (Specie.Protocol.ExecLink.opSpecs H b)[txBase H b k + q]?
      = some ((Specie.Protocol.ExecLink.opSpecs H b)[(opSegs t h j).length]'hi) := by rw [← he]; exact hsp
  have hsame : ((Specie.Protocol.ExecLink.opSpecs H b)[(opSegs t h j).length]'hi)
      = (Specie.Protocol.ExecLink.opSpecs H b)[txBase H b k + q]'hlt := Option.some.inj (h4.symm.trans h3)
  rw [Specie.Machines.StateSeq.opWord_txi t (j * h + 1) _ hword, hsame, htxi]
  push_cast; ring

/-- An op-0 spec makes its segment a delete and an op-1 spec an output, read at row 0. -/
theorem class_of_spec_op (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h)
    (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0) (sp : Specie.Protocol.ExecLink.OpSpec)
    (hword : Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord sp) :
    (sp.op = 0 → t.main (j * h) c_DEL = 1) ∧ (sp.op = 1 → t.main (j * h) c_OUT = 1) := by
  have L := M.layout
  have hT := hT M
  have hhs := succ_mul_h (h := h) j
  have h2 := L.two_le
  have hr1 : j * h + 1 < t.T := row1_lt M j hj
  obtain ⟨ha, hp6, hs2, hj1⟩ := op_seg_class M j hj hg
  obtain ⟨hopt, _, _⟩ := opWord_limbs t (j * h + 1) sp hword
  obtain ⟨_, bd, bi, bm, bl, brel, bg⟩ := Specie.Machines.Grammar.class_bools (parseSat M).bools (j * h + 1) hr1
  have hsum := (Specie.Machines.Grammar.one_hot (parseSat M).bools (parseSat M).partition (j * h + 1) hr1).2.1 ha
  have hrel := (Specie.Machines.DerivedRanges.ins_impl (canon M) (bools M) M.deriv (j * h + 1) hr1).2
  simp only [Specie.Machines.OpDigest.opType, hp6, hs2] at hopt
  have hdec := optype_lemma _ _ _ _ _ _ bi bm bl brel bg bd hsum hrel (sp.op : Int) (by rw [← hopt]; ring)
  have hdelc := Specie.Machines.Grammar.del_const L ((parseSat M).carries Specie.Extracted.OpStructure.ogc305 (by simp)) j hj hT
    (j * h + 1) (by omega) (by omega)
  have houtc := out_const L (parseSat M) (pinSat M) j hj hT (j * h + 1) (by omega) (by omega)
  have hod := Specie.Machines.Grammar.out_def (parseSat M).out_def (j * h + 1) hr1
  rw [hp6, hs2] at hod
  constructor
  · intro h0
    rw [← hdelc]
    rcases hdec with ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩
      | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ <;> omega
  · intro h1
    rw [← houtc]
    rcases hdec with ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩
      | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ <;>
      (try simp only [a1, a2, a3, a4, a5, a6] at hod) <;> omega

/-- Every position in transaction `k`'s block has an op segment whose TXIDX reads `k + 1`. -/
theorem seg_of_tx_pos (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx)
    (q : Nat) (hq : q < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length) :
    ∃ j, ∃ hlt : txBase H b k + q < (Specie.Protocol.ExecLink.opSpecs H b).length,
      (j + 1) * h ≤ segs * h ∧ Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0
      ∧ (opSegs t h j).length = txBase H b k + q
      ∧ t.main (j * h + 1) c_TXIDX = ((k : Nat) : Int) + 1
      ∧ Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord ((Specie.Protocol.ExecLink.opSpecs H b)[txBase H b k + q]'hlt) := by
  obtain ⟨hlt, htxi⟩ := txi_at_tx_block H b k tx htx q hq
  obtain ⟨j, hj, hg, hlen, hword, _⟩ := segment_at_position M H hP b hlink hncl (txBase H b k + q) hlt
  refine ⟨j, hlt, hj, hg, hlen, ?_, hword⟩
  rw [Specie.Machines.StateSeq.opWord_txi t (j * h + 1) _ hword, htxi]
  push_cast; ring

/-- A transaction's `p`-th input has a delete segment at a known position, tagged with `k`. -/
theorem del_seg_of_input (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx)
    (p : Nat) (hp : p < tx.inputs.length) :
    ∃ j, (j + 1) * h ≤ segs * h ∧ Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0
      ∧ (opSegs t h j).length = txBase H b k + p
      ∧ t.main (j * h) c_DEL = 1
      ∧ t.main (j * h + 1) c_TXIDX = ((k : Nat) : Int) + 1 := by
  obtain ⟨hlt0, hspec⟩ := txSpecs_getElem_input H (k + 1) tx p hp
  obtain ⟨j, hlt, hj, hg, hlen, htxi, hword⟩ := seg_of_tx_pos M H hP b hlink hncl k tx htx p hlt0
  obtain ⟨_, heq⟩ := opSpecs_getElem_block H b k tx htx p hlt0
  have hop : ((Specie.Protocol.ExecLink.opSpecs H b)[txBase H b k + p]'hlt).op = 0 := by rw [heq, hspec]
  exact ⟨j, hj, hg, hlen, (class_of_spec_op M j hj hg _ hword).1 hop, htxi⟩

/-- A transaction's `q`-th output has an output segment at a known position, tagged with `k`. -/
theorem out_seg_of_output (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx)
    (q : Nat) (hq : q < tx.outputs.length) :
    ∃ j, (j + 1) * h ≤ segs * h ∧ Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0
      ∧ (opSegs t h j).length = txBase H b k + (tx.inputs.length + q)
      ∧ t.main (j * h) c_OUT = 1
      ∧ t.main (j * h + 1) c_TXIDX = ((k : Nat) : Int) + 1 := by
  obtain ⟨hlt0, hspec⟩ := txSpecs_getElem_output H (k + 1) tx q hq
  obtain ⟨j, hlt, hj, hg, hlen, htxi, hword⟩ :=
    seg_of_tx_pos M H hP b hlink hncl k tx htx (tx.inputs.length + q) hlt0
  obtain ⟨_, heq⟩ := opSpecs_getElem_block H b k tx htx (tx.inputs.length + q) hlt0
  have hop : ((Specie.Protocol.ExecLink.opSpecs H b)[txBase H b k + (tx.inputs.length + q)]'hlt).op = 1 := by rw [heq, hspec]
  exact ⟨j, hj, hg, hlen, (class_of_spec_op M j hj hg _ hword).2 hop, htxi⟩

/-- Segment zero (the coinbase) carries no transaction end. -/
theorem stxe_zero_at_seg0 (M : ModPremises t segs h E P) (hpos : 0 < segs) :
    t.main (h - 1) c_STXEW = 0 := by
  have L := M.layout
  have hT := hT M
  have h2 := L.two_le
  have h19 := M.h19
  have hrT : h - 1 < t.T := by have := M.hpad; have : 1 * h ≤ segs * h := Nat.mul_le_mul_right h hpos; omega
  obtain ⟨hd0, ho0⟩ := Specie.Machines.TxParse.seg0_neither L (parseSat M) (pinSat M) hT hpos
  have hd := Specie.Machines.Grammar.del_const L ((parseSat M).carries Specie.Extracted.OpStructure.ogc305 (by simp)) 0
    (by have : 1 * h ≤ segs * h := Nat.mul_le_mul_right h hpos; omega) hT (h - 1) (by omega) (by omega)
  have ho := Specie.Machines.TxParse.out_const L (parseSat M) (pinSat M) 0
    (by have : 1 * h ≤ segs * h := Nat.mul_le_mul_right h hpos; omega) hT (h - 1) (by omega) (by omega)
  simp only [Nat.zero_mul, Nat.zero_add] at hd ho
  rcases (dranges M).b01 2963 (by decide) (h - 1) hrT with e | e
  · exact e
  · have hcl := Specie.Machines.TxParse.pin_end_class (pinSat M).end_class (h - 1) hrT e
    exact absurd (by omega : t.main 0 2959 = 1) ho0

/-- A transaction end marked `SLKTX` is the segment right before its lock segment. -/
theorem lock_seg_of_slktx (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h)
    (hstxe : t.main (j * h + h - 1) c_STXEW = 1) (hlk : t.main (j * h + h - 1) c_SLKTX = 1) :
    t.main ((j + 1) * h) 4374 = 1 := by
  have L := M.layout
  have h2 := L.two_le
  have hpad := M.hpad
  have hhs := succ_mul_h (h := h) j
  have hmem : Specie.Extracted.TxVersion.ogc68 ∈ Specie.Gen.LiftTxVersion.gates := by
    show Specie.Extracted.TxVersion.ogc68 ∈ Specie.Gen.LiftTxVersion.gates0
    simp only [Specie.Gen.LiftTxVersion.gates0, List.mem_cons]
    tauto
  have g := (sat_tx_version M Specie.Extracted.TxVersion.ogc68 hmem).interior (j * h + h - 1) (by omega)
  have hn := Specie.Machines.TxVersion.lock_next _ _ _ _ _ _ _ _ rfl hstxe hlk g
  rw [show j * h + h - 1 + 1 = (j + 1) * h by omega] at hn
  exact hn

/-- A transaction end marked `SRGTX` is the segment right before its register segment. -/
theorem register_seg_of_srgtx (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h)
    (hstxe : t.main (j * h + h - 1) c_STXEW = 1) (hrg : t.main (j * h + h - 1) c_SRGTX = 1) :
    t.main ((j + 1) * h) 4376 = 1 := by
  have L := M.layout
  have h2 := L.two_le
  have hpad := M.hpad
  have hhs := succ_mul_h (h := h) j
  have hmem : Specie.Extracted.TxVersion.ogc69 ∈ Specie.Gen.LiftTxVersion.gates := by
    show Specie.Extracted.TxVersion.ogc69 ∈ Specie.Gen.LiftTxVersion.gates0
    simp only [Specie.Gen.LiftTxVersion.gates0, List.mem_cons]
    tauto
  have g := (sat_tx_version M Specie.Extracted.TxVersion.ogc69 hmem).interior (j * h + h - 1) (by omega)
  have hn := Specie.Machines.TxVersion.register_next _ _ _ _ _ _ _ _ rfl hstxe hrg g
  rw [show j * h + h - 1 + 1 = (j + 1) * h by omega] at hn
  exact hn

/-- A transaction end without a marker is not followed by a bridge segment. -/
theorem no_bridge_next_of_clear (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h)
    (hstxe : t.main (j * h + h - 1) c_STXEW = 1)
    (hlk : t.main (j * h + h - 1) c_SLKTX = 0) (hrg : t.main (j * h + h - 1) c_SRGTX = 0) :
    t.main ((j + 1) * h) 4374 = 0 ∧ t.main ((j + 1) * h) 4376 = 0 := by
  have L := M.layout
  have h2 := L.two_le
  have hpad := M.hpad
  have hhs := succ_mul_h (h := h) j
  have hrn : (j + 1) * h < t.T := by omega
  have hmem70 : Specie.Extracted.TxVersion.ogc70 ∈ Specie.Gen.LiftTxVersion.gates := by
    show Specie.Extracted.TxVersion.ogc70 ∈ Specie.Gen.LiftTxVersion.gates0
    simp only [Specie.Gen.LiftTxVersion.gates0, List.mem_cons]
    tauto
  have hmem71 : Specie.Extracted.TxVersion.ogc71 ∈ Specie.Gen.LiftTxVersion.gates := by
    show Specie.Extracted.TxVersion.ogc71 ∈ Specie.Gen.LiftTxVersion.gates0
    simp only [Specie.Gen.LiftTxVersion.gates0, List.mem_cons]
    tauto
  refine ⟨?_, ?_⟩
  · rcases (bools M).b 4374 (by decide) ((j + 1) * h) hrn with e | e
    · exact e
    · exfalso
      have g := (sat_tx_version M Specie.Extracted.TxVersion.ogc70 hmem70).interior (j * h + h - 1) (by omega)
      have hl := Specie.Machines.TxVersion.lock_converse _ _ _ _ _ _ _ _ rfl hstxe
        (by rw [show j * h + h - 1 + 1 = (j + 1) * h by omega]; exact e) g
      omega
  · rcases (bools M).b 4376 (by decide) ((j + 1) * h) hrn with e | e
    · exact e
    · exfalso
      have g := (sat_tx_version M Specie.Extracted.TxVersion.ogc71 hmem71).interior (j * h + h - 1) (by omega)
      have hr := Specie.Machines.TxVersion.register_converse _ _ _ _ _ _ _ _ rfl hstxe
        (by rw [show j * h + h - 1 + 1 = (j + 1) * h by omega]; exact e) g
      omega

/-- A transaction-end segment fires the op gate and names a transaction of the body. -/
theorem stxe_segment_names_tx (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hj1 : 1 ≤ j)
    (hstxe : t.main (j * h + h - 1) c_STXEW = 1) :
    ∃ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx
      ∧ t.main (j * h + 1) c_TXIDX = ((k : Nat) : Int) + 1
      ∧ (∃ q, q < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length
          ∧ (opSegs t h j).length = txBase H b k + q)
      ∧ Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0 := by
  have L := M.layout
  have hT := hT M
  have h2 := L.two_le
  have hhs := succ_mul_h (h := h) j
  have heT : j * h + h - 1 < t.T := by omega
  have hcl := Specie.Machines.TxParse.pin_end_class (pinSat M).end_class (j * h + h - 1) heT hstxe
  have hd := Specie.Machines.Grammar.del_const L ((parseSat M).carries Specie.Extracted.OpStructure.ogc305 (by simp)) j hj hT
    (j * h + h - 1) (by omega) (by omega)
  have ho := Specie.Machines.TxParse.out_const L (parseSat M) (pinSat M) j hj hT (j * h + h - 1) (by omega) (by omega)
  have hcls : t.main (j * h) c_DEL = 1 ∨ t.main (j * h) c_OUT = 1 := by
    rcases (bools M).b 2954 (by decide) (j * h) (by omega) with e | e
    · right; omega
    · left; exact e
  have hg := opGate_of_del_out M j hj hj1 hcls
  obtain ⟨k, tx, htx, hn, hq⟩ := txi_names_tx M H hP b hlink hncl j hj hg hcls
  exact ⟨k, tx, htx, hn, hq, hg⟩

/-- Every segment of a v1 window fires the op gate. -/
theorem win_seg_fires (M : ModPremises t segs h E P) {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je)
    (hje : (je + 1) * h ≤ segs * h) (j : Nat) (h1 : j0 ≤ j) (h2 : j ≤ je) :
    Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0 := by
  have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hje
  have hj1 : 1 ≤ j := le_trans Sh.j0_pos h1
  rcases Nat.lt_or_ge j (jd + 1) with hle | hlt
  · exact opGate_of_del_out M j hj hj1 (Or.inl (Sh.del j h1 (by omega)))
  · exact opGate_of_del_out M j hj hj1 (Or.inr (Sh.out j (by omega) h2).2)

/-- A window's segments occupy consecutive op-table positions. -/
theorem win_pos_interval (M : ModPremises t segs h E P) {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je)
    (hje : (je + 1) * h ≤ segs * h) :
    ∀ i, j0 + i ≤ je → (opSegs t h (j0 + i)).length = (opSegs t h j0).length + i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hle
    have hfire := win_seg_fires M Sh hje (j0 + i) (by omega) (by omega)
    have hstep := opSegs_length_succ t h (j0 + i)
    rw [if_neg hfire] at hstep
    rw [show j0 + (i + 1) = j0 + i + 1 from by omega, hstep, ih (by omega)]
    omega

/-- An active release row carries neither the lock nor the register selector. -/
theorem lock_reg_zero_of_rel (M : ModPremises t segs h E P) (r : Nat) (hr : r < t.T)
    (ha : t.main r c_ISACT = 1) (hrel : t.main r c_SRELW = 1) :
    t.main r c_SLOCKW = 0 ∧ t.main r c_SREGW = 0 := by
  have hsum := (Specie.Machines.Grammar.one_hot (parseSat M).bools (parseSat M).partition r hr).2.1 ha
  have hins := (Specie.Machines.DerivedRanges.ins_impl (canon M) (bools M) M.deriv r hr).2
  obtain ⟨_, bd, bi, bm, bl, _, bg⟩ := Specie.Machines.Grammar.class_bools (parseSat M).bools r hr
  have b1 := b01_range bd; have b2 := b01_range bi; have b3 := b01_range bm
  have b4 := b01_range bl; have b5 := b01_range bg
  rw [hrel] at hins
  have hi : t.main r c_INS = 1 := by
    rcases bi with e | e
    · rw [e] at hins; omega
    · exact e
  omega

/-- With no lock or register selector anywhere, every transaction end has both markers clear. -/
theorem markers_clear_of_no_lock_reg (M : ModPremises t segs h E P)
    (hlr : ∀ j', (j' + 1) * h ≤ segs * h →
        t.main (j' * h + 1) c_SLOCKW = 0 ∧ t.main (j' * h + 1) c_SREGW = 0)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h)
    (hstxe : t.main (j * h + h - 1) c_STXEW = 1) :
    t.main (j * h + h - 1) c_SLKTX = 0 ∧ t.main (j * h + h - 1) c_SRGTX = 0 := by
  have L := M.layout
  have hT := hT M
  have hpad := M.hpad
  have h19 := M.h19
  have hhs := succ_mul_h (h := h) j
  have hpos : 0 < segs * h := by omega
  have he1 : j * h + h - 1 + 1 = (j + 1) * h := by omega
  have heT : j * h + h - 1 < t.T := by omega
  have hnext : t.main ((j + 1) * h) 4374 = 0 ∧ t.main ((j + 1) * h) 4376 = 0 := by
    by_cases hreal : (j + 1 + 1) * h ≤ segs * h
    · have hhs2 := succ_mul_h (h := h) (j + 1)
      obtain ⟨hl1, hg1⟩ := hlr (j + 1) hreal
      have hlc := Specie.Machines.Grammar.lock_const L (parseSat M).hold_lock (j + 1) hreal hT
        ((j + 1) * h + 1) (by omega) (by omega)
      have hrc := Specie.Machines.Grammar.reg_const L (parseSat M).hold_reg (j + 1) hreal hT
        ((j + 1) * h + 1) (by omega) (by omega)
      omega
    ·
      have hseg : (j + 1) * h = segs * h := by
        have h1 : j + 1 + 1 > segs := by
          by_contra hc; exact hreal (Nat.mul_le_mul_right h (by omega))
        have h2 : j + 1 ≤ segs := Nat.le_of_mul_le_mul_right hj (by omega)
        have : j + 1 = segs := by omega
        rw [this]
      have hia : t.main ((j + 1) * h) 2953 = 0 := by
        rw [hseg, show segs * h = segs * h + 0 from by omega]
        exact Specie.Machines.DerivedRanges.isact_tail (canon M) L M.deriv hpos 0 (by omega)
      obtain ⟨hz, _, _⟩ := Specie.Machines.Grammar.one_hot (parseSat M).bools (parseSat M).partition ((j + 1) * h) (by omega)
      exact ⟨(hz hia).2.2.1, (hz hia).2.2.2.1⟩
  constructor
  · have g := (v1Sat M).end_lock_pin.interior (j * h + h - 1) (by omega)
    simp only [Specie.Extracted.TxVersion.ogc68, nextRow_of_lt (by omega : j * h + h - 1 + 1 < t.T),
               trans_of_lt (by omega : j * h + h - 1 + 1 < t.T), he1, hstxe, hnext.1] at g
    have b78 := b01_range ((bools M).b 4378 (by decide) (j * h + h - 1) heT)
    nlinarith [g]
  · have g := (v1Sat M).end_reg_pin.interior (j * h + h - 1) (by omega)
    simp only [Specie.Extracted.TxVersion.ogc69, nextRow_of_lt (by omega : j * h + h - 1 + 1 < t.T),
               trans_of_lt (by omega : j * h + h - 1 + 1 < t.T), he1, hstxe, hnext.2] at g
    have b80 := b01_range ((bools M).b 4380 (by decide) (j * h + h - 1) heT)
    nlinarith [g]

/-- A dead bridge gate implies the markers are clear at every transaction end. -/
theorem markers_clear_of_no_bridge (M : ModPremises t segs h E P)
    (hno : ∀ r, r < t.T → Specie.Machines.BridgeOpFold.bdGate t r = 0)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h)
    (hstxe : t.main (j * h + h - 1) c_STXEW = 1) :
    t.main (j * h + h - 1) c_SLKTX = 0 ∧ t.main (j * h + h - 1) c_SRGTX = 0 := by
  have L := M.layout
  have h19 := M.h19
  have hpad := M.hpad
  refine markers_clear_of_no_lock_reg M (fun j' hj' => ?_) j hj hstxe
  have hhs' := succ_mul_h (h := h) j'
  have hsc : t.pp (j' * h + 1) 1 = 1 := by
    rw [L.sc1]
    rw [if_pos ⟨by omega, by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩]
  have hbd := hno (j' * h + 1) (by omega)
  simp only [Specie.Machines.BridgeOpFold.bdGate, hsc, one_mul] at hbd
  have b74 := b01_range ((bools M).b 4374 (by decide) (j' * h + 1) (by omega))
  have b75 := b01_range ((bools M).b 4375 (by decide) (j' * h + 1) (by omega))
  have b76 := b01_range ((bools M).b 4376 (by decide) (j' * h + 1) (by omega))
  omega

/-- A clear transaction-end segment carries a v1 window tagged with its transaction index. -/
theorem v1_window_of_stxe (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hj1 : 1 ≤ j)
    (hstxe : t.main (j * h + h - 1) c_STXEW = 1)
    (hlk : t.main (j * h + h - 1) c_SLKTX = 0) (hrg : t.main (j * h + h - 1) c_SRGTX = 0) :
    ∃ (k : Nat) (tx : Tx Sig) (j0 jd : Nat), b.txs[k]? = some tx
      ∧ V1.ShapeV1 t h j0 jd j
      ∧ t.main (j * h + 1) c_TXIDX = ((k : Nat) : Int) + 1 := by
  have hhs := succ_mul_h (h := h) j
  have hrw : (j + 1) * h - 1 = j * h + h - 1 := by omega
  obtain ⟨k, tx, htx, htxi, _, _⟩ := stxe_segment_names_tx M H hP b hlink hncl j hj hj1 hstxe
  obtain ⟨j0, jd, Sh, _⟩ := AuthModP.v1_head_fields_modp_of_end M j hj
    (by rw [hrw]; exact hstxe) (by rw [hrw]; exact hlk) (by rw [hrw]; exact hrg)
  exact ⟨k, tx, j0, jd, htx, Sh, htxi⟩

/-- A window as long as its transaction's block starts at the block's base position. -/
theorem win_starts_block (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx)
    (hx0 : t.main (j0 * h) c_TXIDX = ((k : Nat) : Int) + 1)
    (hlen : (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length = je - j0 + 1) :
    (opSegs t h j0).length = txBase H b k := by
  have h19 := M.h19
  have hpad := M.hpad
  have hs1 := Sh.j0_le
  have hs2 := Sh.jd_lt
  have hj0le : (j0 + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hje
  have hg0 := win_seg_fires M Sh hje j0 le_rfl (by omega)
  have hge := win_seg_fires M Sh hje je (by omega) le_rfl
  obtain ⟨k0, tx0, htx0, hn0, q0, hq0, hp0⟩ :=
    txi_names_tx M H hP b hlink hncl j0 hj0le hg0 (Or.inl (Sh.del j0 le_rfl hs1))
  obtain ⟨ke, txe, htxe, hne, qe, hqe, hpe⟩ :=
    txi_names_tx M H hP b hlink hncl je hje hge (Or.inr (Sh.out je (by omega) le_rfl).2)
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  have hm0 : j0 * h ≤ je * h := Nat.mul_le_mul_right h (by omega)
  have hc0 := Specie.Machines.TxToState.txidx_const M Gr Sh hje j0 le_rfl (by omega)
  have hce := Specie.Machines.TxToState.txidx_const M Gr Sh hje je (by omega) le_rfl
  have hk0 : k0 = k := by omega
  have hke : ke = k := by omega
  have htx0' : tx0 = tx := by
    have h1 : b.txs[k]? = some tx0 := by rw [← hk0]; exact htx0
    rw [htx] at h1; exact (Option.some.inj h1).symm
  have htxe' : txe = tx := by
    have h1 : b.txs[k]? = some txe := by rw [← hke]; exact htxe
    rw [htx] at h1; exact (Option.some.inj h1).symm
  rw [hk0, htx0'] at hq0
  rw [hk0] at hp0
  rw [hke, htxe'] at hqe
  rw [hke] at hpe
  have hint := win_pos_interval M Sh hje (je - j0) (by omega)
  rw [show j0 + (je - j0) = je from by omega] at hint
  omega

/-- For a transaction-end segment, the window's first row carries `k + 1` in TXIDX. -/
theorem hx0_of_stxe (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hj1 : 1 ≤ j)
    (hstxe : t.main (j * h + h - 1) c_STXEW = 1)
    (hlk : t.main (j * h + h - 1) c_SLKTX = 0) (hrg : t.main (j * h + h - 1) c_SRGTX = 0) :
    ∃ (k : Nat) (tx : Tx Sig) (j0 jd : Nat), b.txs[k]? = some tx
      ∧ V1.ShapeV1 t h j0 jd j
      ∧ t.main (j0 * h) c_TXIDX = ((k : Nat) : Int) + 1
      ∧ t.main (j * h + 1) c_TXIDX = ((k : Nat) : Int) + 1 := by
  have h19 := M.h19
  have hhs := succ_mul_h (h := h) j
  obtain ⟨k, tx, j0, jd, htx, Sh, htxi⟩ :=
    v1_window_of_stxe M H hP b hlink hncl j hj hj1 hstxe hlk hrg
  have hconst := Specie.Machines.TxToState.txidx_const M Gr Sh hj j (le_trans Sh.j0_le (le_of_lt Sh.jd_lt)) le_rfl
  exact ⟨k, tx, j0, jd, htx, Sh, by rw [← hconst]; exact htxi, htxi⟩

/-- Spend window: input `p` is delete segment `j0 + p`, output `q` is segment `jd + 1 + q`. -/
theorem spend_positions (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) (hk : tx.kind = .spend)
    (hin : tx.inputs ≠ []) (hout : tx.outputs ≠ [])
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) (hx0 : t.main (j0 * h) c_TXIDX = k + 1) :
    jd + 1 - j0 = tx.inputs.length ∧ je - jd = tx.outputs.length
    ∧ (∀ p (hp : p < tx.inputs.length),
        Specie.Machines.OpDigest.opWord t ((j0 + p) * h + 1) = Specie.Protocol.ExecLink.specWord ⟨0, k + 1, tx.inputs[p].slot, commit H tx.inputs[p].coin, commit H tx.inputs[p].coin, 0⟩
        ∧ word t ((j0 + p) * h + 1) 1018 = commit H tx.inputs[p].coin)
    ∧ (∀ q (hq : q < tx.outputs.length),
        Specie.Machines.OpDigest.opWord t ((jd + 1 + q) * h + 1) = Specie.Protocol.ExecLink.specWord ⟨1, k + 1, tx.outputs[q].slot, commit H tx.outputs[q].coin, commit H tx.outputs[q].coin, 0⟩
        ∧ word t ((jd + 1 + q) * h + 1) 1018 = commit H tx.outputs[q].coin) := by
  have h2 := M.layout.two_le
  have hs1 := Sh.j0_pos; have hs2 := Sh.j0_le; have hs3 := Sh.jd_lt
  have hnin : 0 < tx.inputs.length := List.length_pos_of_ne_nil hin
  have hnout : 0 < tx.outputs.length := List.length_pos_of_ne_nil hout
  set nin := tx.inputs.length with hnin_def
  set nout := tx.outputs.length with hnout_def
  set B := txBase H b k with hB
  have hlenC : (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length = nin + nout := txSpecs_length_spend H (k + 1) tx hk
  have hjh : ∀ j, j ≤ je → (j + 1) * h ≤ segs * h := fun j hj => le_trans (Nat.mul_le_mul_right h (by omega)) hje
  have hdel1 : t.main ((jd + 1) * h) 2954 = 0 := (Sh.out (jd + 1) (by omega) (by omega)).1
  have hplace : ∀ j, (j + 1) * h ≤ segs * h → t.main (j * h) c_TXIDX = t.main (j0 * h) c_TXIDX →
      (t.main (j * h) c_DEL = 1 → j0 ≤ j ∧ j ≤ jd) ∧ (t.main (j * h) c_OUT = 1 → jd < j ∧ j ≤ je) :=
    fun j hj hx => seg_placed M Gr j0 jd je j hje hj hs1 hs2 (by omega) Sh.del hdel1 Sh.out Sh.next_not_out Sh.prev_not_del hx
  have hop : ∀ j, j0 ≤ j → j ≤ je → Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0 := by
    intro j h1 h3
    apply opGate_of_del_out M j (hjh j h3) (by omega)
    rcases Nat.lt_or_ge jd j with hlt | hge
    · exact Or.inr (Sh.out j hlt h3).2
    · exact Or.inl (Sh.del j h1 hge)
  have hspec_seg : ∀ m, m < nin + nout → ∀ j, (j + 1) * h ≤ segs * h → Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0 →
      Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord ((Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).getD m dummySpec) →
      j0 ≤ j ∧ j ≤ je ∧ (m < nin → j ≤ jd) ∧ (nin ≤ m → jd < j) := by
    intro m hm j hj hg hw
    rw [Specie.GetD.eq_getElem _ _ (by omega : m < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length)] at hw
    have hx : t.main (j * h) c_TXIDX = t.main (j0 * h) c_TXIDX := by
      rw [hx0, txidx_seg_of_spec M Gr j hj hg _ hw]
      have := txSpecs_txi H (k + 1) tx _ (List.getElem_mem (by omega : m < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length))
      rw [this]; push_cast; ring
    rcases Nat.lt_or_ge m nin with hlt | hge
    · obtain ⟨_, he⟩ := txSpecs_getElem_input H (k + 1) tx m hlt
      rw [he] at hw
      have hd := (seg_class_of_spec M j hj hg _ hw).2.1 rfl
      obtain ⟨a, c⟩ := (hplace j hj hx).1 hd
      exact ⟨a, by omega, fun _ => c, fun h => by omega⟩
    · obtain ⟨_, he⟩ := txSpecs_getElem_output H (k + 1) tx (m - nin) (by omega)
      have hm_nin : tx.inputs.length + (m - nin) = m := by
        have : nin = tx.inputs.length := rfl
        omega
      try simp only [show nin + (m - nin) = m by omega] at he
      try simp only [hm_nin] at he
      rw [he] at hw
      have ho := (seg_class_of_spec M j hj hg _ hw).2.2.1 rfl
      obtain ⟨a, c⟩ := (hplace j hj hx).2 ho
      exact ⟨by omega, c, fun h => by omega, fun _ => a⟩
  have hposB : (opSegs t h j0).length = B := by
    obtain ⟨hi0, hw0, _⟩ := spec_at_segment M H hP b hlink hncl j0 (hjh j0 (by omega)) (hop j0 le_rfl (by omega))
    have hop0 := (spec_op_of_class M j0 (hjh j0 (by omega)) (hop j0 le_rfl (by omega)) _ hw0).1 (Sh.del j0 le_rfl hs2)
    have htxi0 : ((Specie.Protocol.ExecLink.opSpecs H b)[(opSegs t h j0).length]).txi = k + 1 := by
      have := txidx_seg_of_spec M Gr j0 (hjh j0 (by omega)) (hop j0 le_rfl (by omega)) _ hw0
      rw [hx0] at this; exact_mod_cast this.symm
    have hge := (pos_in_tx_block H b k tx htx _ hi0 (Or.inl hop0) htxi0).1
    obtain ⟨hltB, heB⟩ := opSpecs_getElem_block H b k tx htx 0 (by omega)
    obtain ⟨jA, hjA, hgA, hposA, hwA, _⟩ := segment_at_position M H hP b hlink hncl B (by simpa using hltB)
    simp only [Nat.add_zero] at heB
    rw [heB] at hwA
    rw [← Specie.GetD.eq_getElem _ _ (by omega : 0 < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length)] at hwA
    obtain ⟨a, _, _, _⟩ := hspec_seg 0 (by omega) jA hjA hgA hwA
    have hmono := opSegs_length_mono t h (jA - j0) j0
    rw [show j0 + (jA - j0) = jA by omega, hposA] at hmono
    omega
  have hind : ∀ m, m < nin + nout → j0 + m ≤ je ∧ (opSegs t h (j0 + m)).length = B + m := by
    intro m
    induction m with
    | zero => intro _; exact ⟨by omega, by simpa using hposB⟩
    | succ m ih =>
      intro hm
      obtain ⟨hle, hpos⟩ := ih (by omega)
      have hpos' : (opSegs t h (j0 + m + 1)).length = B + m + 1 := by
        rw [opSegs_length_succ, if_neg (hop (j0 + m) (by omega) hle), hpos]
      refine ⟨?_, by rw [show j0 + (m + 1) = j0 + m + 1 by omega]; exact hpos'⟩
      obtain ⟨hltm, hem⟩ := opSpecs_getElem_block H b k tx htx (m + 1) (by omega)
      obtain ⟨j', hj', hg', hpos'', hw', _⟩ := segment_at_position M H hP b hlink hncl (B + (m + 1)) hltm
      rw [hem] at hw'
      rw [← Specie.GetD.eq_getElem _ _ (by omega : m + 1 < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length)] at hw'
      obtain ⟨_, hje', _, _⟩ := hspec_seg (m + 1) hm j' hj' hg' hw'
      by_contra hgt; push_neg at hgt
      have hlt' : j' ≤ j0 + m := by omega
      have hmono := opSegs_length_mono t h (j0 + m - j') j'
      rw [show j' + (j0 + m - j') = j0 + m by omega, hpos, hpos''] at hmono
      omega
  have hpair : ∀ m (hm : m < nin + nout),
      Specie.Machines.OpDigest.opWord t ((j0 + m) * h + 1) = Specie.Protocol.ExecLink.specWord ((Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).getD m dummySpec)
      ∧ word t ((j0 + m) * h + 1) 1018 = ((Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).getD m dummySpec).right := by
    intro m hm
    obtain ⟨hle, hpos⟩ := hind m hm
    obtain ⟨hi, hw, hr⟩ := spec_at_segment M H hP b hlink hncl (j0 + m) (hjh _ hle) (hop _ (by omega) hle)
    obtain ⟨hltm, hem⟩ := opSpecs_getElem_block H b k tx htx m (by omega)
    simp only [hpos] at hw hr
    rw [hem] at hw hr
    rw [Specie.GetD.eq_getElem _ _ (by omega : m < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length)]
    exact ⟨hw, hr⟩
  have hjd : jd + 1 - j0 = nin := by
    obtain ⟨hle1, hpos1⟩ := hind (nin - 1) (by omega)
    obtain ⟨hw1, _⟩ := hpair (nin - 1) (by omega)
    obtain ⟨_, _, c1, _⟩ := hspec_seg (nin - 1) (by omega) (j0 + (nin - 1)) (hjh _ hle1) (hop _ (by omega) hle1) hw1
    obtain ⟨hle2, hpos2⟩ := hind nin (by omega)
    obtain ⟨hw2, _⟩ := hpair nin (by omega)
    obtain ⟨_, _, _, c2⟩ := hspec_seg nin (by omega) (j0 + nin) (hjh _ hle2) (hop _ (by omega) hle2) hw2
    have := c1 (by omega); have := c2 le_rfl; omega
  have hje_eq : je - jd = nout := by
    obtain ⟨hle1, _⟩ := hind (nin + nout - 1) (by omega)
    by_contra hne
    have hlt : j0 + (nin + nout) ≤ je := by omega
    have hposx : (opSegs t h (j0 + (nin + nout))).length = B + (nin + nout) := by
      rw [opSegs_length_add t h j0 (nin + nout) (fun i hi => hop (j0 + i) (by omega) (by have := (hind i hi).1; omega)), hposB]
    have hgx := hop (j0 + (nin + nout)) (by omega) hlt
    obtain ⟨hix, hwx, _⟩ := spec_at_segment M H hP b hlink hncl (j0 + (nin + nout)) (hjh _ hlt) hgx
    simp only [hposx] at hix hwx
    have hclass := spec_op_of_class M (j0 + (nin + nout)) (hjh _ hlt) hgx _ hwx
    have hcls : t.main ((j0 + (nin + nout)) * h) 2954 = 1 ∨ t.main ((j0 + (nin + nout)) * h) 2959 = 1 := by
      rcases Nat.lt_or_ge jd (j0 + (nin + nout)) with hl | hg
      · exact Or.inr (Sh.out _ hl hlt).2
      · exact Or.inl (Sh.del _ (by omega) hg)
    have hopx : ((Specie.Protocol.ExecLink.opSpecs H b)[B + (nin + nout)]).op = 0 ∨ ((Specie.Protocol.ExecLink.opSpecs H b)[B + (nin + nout)]).op = 1 := by
      rcases hcls with x | x
      · exact Or.inl (hclass.1 x)
      · exact Or.inr (hclass.2 x)
    have htxix : ((Specie.Protocol.ExecLink.opSpecs H b)[B + (nin + nout)]).txi = k + 1 := by
      have := txidx_seg_of_spec M Gr (j0 + (nin + nout)) (hjh _ hlt) hgx _ hwx
      rw [txidx_const_of_no_start M Gr j0 (j0 + (nin + nout)) (hjh _ hlt) (by omega)
        (fun j' h1 h2 => Specie.Machines.TxEconomics.win_txidx_window M (Specie.Machines.TxEconomics.v1_win M Sh hje) hje (j0 + (nin + nout)) hlt j' h1 h2), hx0] at this
      exact_mod_cast this.symm
    have := (pos_in_tx_block H b k tx htx _ hix hopx htxix).2
    rw [hlenC] at this; omega
  refine ⟨hjd, hje_eq, fun p hp => ?_, fun q hq => ?_⟩
  · obtain ⟨hw, hr⟩ := hpair p (by omega)
    obtain ⟨_, he⟩ := txSpecs_getElem_input H (k + 1) tx p hp
    rw [Specie.GetD.eq_getElem _ _ (by omega : p < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length), he] at hw hr
    exact ⟨hw, hr⟩
  · obtain ⟨hw, hr⟩ := hpair (nin + q) (by omega)
    obtain ⟨_, he⟩ := txSpecs_getElem_output H (k + 1) tx q hq
    rw [Specie.GetD.eq_getElem _ _ (by omega : nin + q < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length), he] at hw hr
    rw [show jd + 1 + q = j0 + (nin + q) by omega]
    exact ⟨hw, hr⟩



theorem segWords_length (t : Trace) (h j0 : Nat) : ∀ n, (V1.segWords t h j0 n).length = n := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => simp only [V1.segWords, List.length_append, List.length_singleton, ih]

theorem segWords_getElem (t : Trace) (h j0 : Nat) : ∀ n m (hm : m < n) (hm' : m < (V1.segWords t h j0 n).length),
    (V1.segWords t h j0 n)[m] = word t ((j0 + m) * h + 1) 3431 := by
  intro n; induction n with
  | zero => intro m hm; omega
  | succ n ih =>
    intro m hm hm'
    rcases Nat.lt_or_ge m n with hlt | hge
    · have hl : m < (V1.segWords t h j0 n).length := by rw [segWords_length]; exact hlt
      simp only [V1.segWords]; rw [List.getElem_append_left hl]; exact ih m hlt hl
    · have hmn : m = n := by omega
      subst hmn
      have hl : (V1.segWords t h j0 m).length ≤ m := by rw [segWords_length]
      simp only [V1.segWords]; rw [List.getElem_append_right hl]; simp [segWords_length]

/-- The transaction with its signed head fields (fee ceiling, expiry) replaced. -/
def withHead (tx : Tx Sig) (f x : Int) : Tx Sig := { tx with feeMax := f, expiry := x }

theorem withHead_self (tx : Tx Sig) : withHead tx tx.feeMax tx.expiry = tx := rfl

/-- Changing only the signed head fields leaves the executed ops unchanged. -/
theorem txOps_withHead (H : Prim) (k : Nat) (tx : Tx Sig) (f x : Int) :
    -- The signature message still depends on both head limits (seed limbs 2 to 5): a variant
    -- differing in the head executes identically but is signed differently.
    Specie.Protocol.txOps H k (withHead tx f x) = Specie.Protocol.txOps H k tx := rfl


theorem signedWords_withHead (H : Prim) (tx : Tx Sig) (f x : Int) : signedWords Q H (withHead tx f x) = signedWords Q H tx := rfl

/-- The transaction with a lock's chain id replaced; identity on other kinds. -/
def withCid (tx : Tx Sig) (c : Word) : Tx Sig :=
  { tx with kind := match tx.kind with | .lock a o mc => .lock a { o with chainId := c } mc | k => k }

/-- Same executed content, with the signed-only fields (head, lock chain-id word) free. -/
def Variant (tx tx' : Tx Sig) : Prop :=
  tx'.inputs = tx.inputs ∧ tx'.outputs = tx.outputs
  ∧ (tx.kind = .spend → tx'.kind = .spend)
  ∧ (∀ a (o : MintOpening) mc, tx.kind = .lock a o mc → ∃ c, tx'.kind = .lock a { o with chainId := c } mc)
  ∧ (∀ cid p, tx.kind = .register cid p → tx'.kind = .register cid p)

theorem variant_head (tx : Tx Sig) (f x : Int) : Variant tx (withHead tx f x) :=
  ⟨rfl, rfl, fun h => h, fun a o mc h => ⟨o.chainId, h⟩, fun cid p h => h⟩

theorem variant_lock (tx : Tx Sig) (a : Int) (cid : MintOpening) (mc : Word) (hk : tx.kind = .lock a cid mc) (c : Word) (f x : Int) :
    Variant tx (withHead (withCid tx c) f x) := by
  refine ⟨rfl, rfl, (fun h => by rw [hk] at h; cases h), (fun a' cid' mc' h => ?_), (fun cid' p' h => by rw [hk] at h; cases h)⟩
  rw [hk] at h; cases h
  exact ⟨c, by simp [withHead, withCid, hk]⟩

/-- A spend window's segment words are the wire transaction's signed words. -/
theorem spend_words (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hncout : ¬ Specie.Protocol.ExecLink.OutCommitCollision t P H h segs b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) (hk : tx.kind = .spend)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    (hnin : jd + 1 - j0 = tx.inputs.length) (hnout : je - jd = tx.outputs.length)
    (hrin : ∀ p (hp : p < tx.inputs.length), word t ((j0 + p) * h + 1) 1018 = commit H tx.inputs[p].coin)
    (hrout : ∀ q (hq : q < tx.outputs.length), word t ((jd + 1 + q) * h + 1) 1018 = commit H tx.outputs[q].coin)
    (hlasttag : Q.DOM_LAST_OUTPUT = 1279349588)
    (hrb : ∀ j, j0 ≤ j → j ≤ je → word t (j * h + 1) 1018 = P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)) :
    V1.segWords t h j0 (je - j0 + 1) = signedWords Q H tx := by
  have h3 := M.h19
  have hs1 := Sh.j0_pos; have hs2 := Sh.j0_le; have hs3 := Sh.jd_lt
  have hjeT : (je + 1) * h < t.T := lt_of_le_of_lt hje M.hpad
  obtain ⟨_, hmid, hlast, hlastC, _⟩ := V1.v1_authorized_fields (premises M) (parseSat M) (pinSat M) (v1Sat M) (hostSat M)
    (sat_w0 M) (sat_cw M) (AuthModP.perm_cw M) (AuthModP.perm_rail M) (railSat M) (by omega) Sh hje hjeT
  have hnout0 : 0 < tx.outputs.length := by omega
  have hlastq : tx.outputs.getLast? = some tx.outputs[tx.outputs.length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  have hlen : (signedWords Q H tx).length = je - j0 + 1 := by
    simp only [signedWords, hk, hlastq, List.length_append, List.length_map, List.length_dropLast, List.length_singleton, List.length_nil]
    omega
  apply List.ext_getElem (by rw [segWords_length, hlen])
  intro m hm1 hm2
  rw [segWords_length] at hm1
  rw [segWords_getElem t h j0 _ m hm1 (by rw [segWords_length]; exact hm1)]
  have hjm : j0 ≤ j0 + m := by omega
  have hjmle : j0 + m ≤ je := by omega
  simp only [signedWords, hk, hlastq, List.append_nil]
  rcases Nat.lt_or_ge m tx.inputs.length with hlt | hge
  ·
    have hl1 : m < (tx.inputs.map (fun i => commit H i.coin) ++ tx.outputs.dropLast.map (fun o => commit H o.coin)).length := by
      simp only [List.length_append, List.length_map]; omega
    rw [List.getElem_append_left hl1, List.getElem_append_left (by simp only [List.length_map]; omega), List.getElem_map]
    rw [(hmid (j0 + m) hjm (by omega)).1, ← hrb (j0 + m) hjm hjmle, hrin m hlt]
  · rcases Nat.lt_or_ge m (tx.inputs.length + tx.outputs.length - 1) with hlt2 | hge2
    ·
      have hl1 : m < (tx.inputs.map (fun i => commit H i.coin) ++ tx.outputs.dropLast.map (fun o => commit H o.coin)).length := by
        simp only [List.length_append, List.length_map, List.length_dropLast]; omega
      rw [List.getElem_append_left hl1, List.getElem_append_right (by simp only [List.length_map]; omega), List.getElem_map, List.getElem_dropLast]
      simp only [List.length_map]
      have e : j0 + m = jd + 1 + (m - tx.inputs.length) := by omega
      rw [(hmid (j0 + m) hjm (by omega)).1, ← hrb (j0 + m) hjm hjmle, e, hrout (m - tx.inputs.length) (by omega)]
    ·
      have hl1 : (tx.inputs.map (fun i => commit H i.coin) ++ tx.outputs.dropLast.map (fun o => commit H o.coin)).length ≤ m := by
        simp only [List.length_append, List.length_map, List.length_dropLast]; omega
      rw [List.getElem_append_right hl1]
      simp only [List.length_append, List.length_map, List.length_dropLast, List.getElem_singleton]
      have hje_m : j0 + m = je := by omega
      rw [hje_m, hlast]
      have hC : P (P (word t (je * h) 0) (word t (je * h) 12)) (word t (je * h + 1) 12) = commit H tx.outputs[tx.outputs.length - 1].coin := by
        rw [← hrb je (by omega) le_rfl, show je = jd + 1 + (tx.outputs.length - 1) by omega]; exact hrout (tx.outputs.length - 1) (by omega)
      have hown := Specie.Protocol.ExecLink.owner_of_output_commit H hP h segs b hncout je k hje tx _ htx (List.getElem_mem (by omega)) hC
      have hsalt := Specie.Protocol.ExecLink.salt_of_output_commit H hP h segs b hncout je k hje tx _ htx (List.getElem_mem (by omega)) hC
      rw [hown, hsalt]; simp only [changeWord, hP, lastOutTag_eq Q hlasttag]

/-- `lo16` and `hi16` recover a canonical limb pair. -/
theorem lo16_hi16_of_limbs (a b : Int) (ha : 0 ≤ a ∧ a ≤ 65535) : lo16 (a + 65536 * b) = a ∧ hi16 (a + 65536 * b) = b := by
  constructor
  · simp only [lo16]; rw [show a + 65536 * b = a + b * 65536 by ring, Int.add_mul_emod_self_right]; exact Int.emod_eq_of_lt ha.1 (by omega)
  · simp only [hi16]; rw [show a + 65536 * b = a + b * 65536 by ring, Int.add_mul_ediv_right _ _ (by norm_num)]
    rw [Int.ediv_eq_zero_of_lt ha.1 (by omega)]; ring

/-- The head-substituted wire seed equals the trace's W0 seed, given network and fork limbs. -/
theorem spend_seed (Q : Params) (hdom : Q.DOM_DIGEST = 1397773400) (tx : Tx Sig) (hk : tx.kind = .spend)
    (w0f netLimb forkLimb : Nat → Int) (h0 : w0f 0 = tx.inputs.length) (h1 : w0f 1 = tx.outputs.length)
    (c2 : 0 ≤ w0f 2 ∧ w0f 2 ≤ 65535) (c4 : 0 ≤ w0f 4 ∧ w0f 4 ≤ 65535)
    (hnet : netLimb 0 = lo16 Q.netId ∧ netLimb 1 = hi16 Q.netId)
    (hfork : forkLimb 0 = lo16 (Q.forkIdAt hgt) ∧ forkLimb 1 = hi16 (Q.forkIdAt hgt)) :
    seed Q hgt (withHead tx (w0f 2 + 65536 * w0f 3) (w0f 4 + 65536 * w0f 5))
      = V1.seedV1 w0f netLimb forkLimb := by
  obtain ⟨f2, f3⟩ := lo16_hi16_of_limbs (w0f 2) (w0f 3) c2
  obtain ⟨x4, x5⟩ := lo16_hi16_of_limbs (w0f 4) (w0f 5) c4
  funext i
  rcases i with ⟨i, hi⟩
  obtain ⟨n0, n1⟩ := hnet
  obtain ⟨d0, d1⟩ := hfork
  simp only [seed, V1.seedV1, w, withHead, hk, hdom]
  interval_cases i <;> simp [h0, h1, f2, f3, x4, x5, n0, n1, d0, d1, hk, Kind.version]

/-- The executed fee ceiling: the window's W0 fee limbs, enforced by the fee-ceiling gate. -/
def traceFee (t : Trace) (h j0 : Nat) : Int := t.main (j0 * h + 1) c_W0F_2 + 65536 * t.main (j0 * h + 1) c_W0F_3
def traceExp (t : Trace) (h j0 : Nat) : Int := t.main (j0 * h + 1) c_W0F_4 + 65536 * t.main (j0 * h + 1) c_W0F_5

/-- The trace window's fold message is the wire transaction's message with the trace's head. -/
theorem spend_message (Q : Params) (H : Prim) (hP : H.P = P) (hM : H.txMessage = Specie.Machines.MsgLane.txMessage E P)
    (hdom : Q.DOM_DIGEST = 1397773400) (tx : Tx Sig) (hk : tx.kind = .spend)
    {j0 je : Nat} (hwords : V1.segWords t h j0 (je - j0 + 1) = signedWords Q H tx)
    (h0 : t.main (j0 * h + 1) c_W0F = tx.inputs.length) (h1 : t.main (j0 * h + 1) c_W0F_1 = tx.outputs.length)
    (c2 : 0 ≤ t.main (j0 * h + 1) c_W0F_2 ∧ t.main (j0 * h + 1) c_W0F_2 ≤ 65535) (c4 : 0 ≤ t.main (j0 * h + 1) c_W0F_4 ∧ t.main (j0 * h + 1) c_W0F_4 ≤ 65535)
    (hda : Specie.Protocol.DomainAgrees t Q hgt)
    :
    message Q hgt H (withHead tx (traceFee t h j0) (traceExp t h j0))
      = Specie.Machines.MsgLane.txMessage E P ((V1.segWords t h j0 (je - j0 + 1)).foldl P (V1.seedV1 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i)))) := by
  have hseed := spend_seed Q hdom tx hk (fun i => t.main (j0 * h + 1) (2971 + i))
    (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i)) h0 h1 c2 c4 ⟨hda.netLo, hda.netHi⟩ ⟨(hda.fork _).1, (hda.fork _).2⟩
  simp only [traceFee, traceExp, message, dig, hM, hP, signedWords_withHead, hwords, hseed]



/-- Positions are injective on op segments. -/
theorem pos_inj (M : ModPremises t segs h E P) (j j' : Nat) (hj : (j + 1) * h ≤ segs * h) (hj' : (j' + 1) * h ≤ segs * h)
    (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0) (hg' : Specie.Machines.OpDigest.opGate t (j' * h + 1) ≠ 0)
    (he : (opSegs t h j).length = (opSegs t h j').length) : j = j' := by
  obtain ⟨_, e1⟩ := opSegs_getElem_self t h segs j (by have := seg_le M hj; omega) hg
  obtain ⟨_, e2⟩ := opSegs_getElem_self t h segs j' (by have := seg_le M hj'; omega) hg'
  rw [← e1, ← e2]; simp only [he]

/-- Generic window: inputs and outputs map to consecutive segments; the block tail follows them. -/
theorem window_positions (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) (hin : tx.inputs ≠ [])
    {j0 jd je : Nat} (hje : (je + 1) * h ≤ segs * h) (hj0 : 1 ≤ j0) (hjd : j0 ≤ jd) (hjde : jd ≤ je)
    (hdel : ∀ i, j0 ≤ i → i ≤ jd → t.main (i * h) c_DEL = 1) (hdel1 : t.main ((jd + 1) * h) 2954 = 0)
    (hout : ∀ i, jd < i → i ≤ je → t.main (i * h) c_DEL = 0 ∧ t.main (i * h) c_OUT = 1) (hout1 : t.main ((je + 1) * h) 2959 = 0)
    (hprev : t.main ((j0 - 1) * h) 2954 = 0) (hx0 : t.main (j0 * h) c_TXIDX = k + 1)
    (tl : Nat) (hlenC : (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length = tx.inputs.length + tx.outputs.length + tl)
    (htail : ∀ m (hm : m < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length), tx.inputs.length + tx.outputs.length ≤ m →
        (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx)[m].op ≠ 0 ∧ (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx)[m].op ≠ 1) :
    jd + 1 - j0 = tx.inputs.length ∧ je + 1 - j0 = tx.inputs.length + tx.outputs.length
    ∧ (∀ p (hp : p < tx.inputs.length),
        Specie.Machines.OpDigest.opWord t ((j0 + p) * h + 1) = Specie.Protocol.ExecLink.specWord ⟨0, k + 1, tx.inputs[p].slot, commit H tx.inputs[p].coin, commit H tx.inputs[p].coin, 0⟩
        ∧ word t ((j0 + p) * h + 1) 1018 = commit H tx.inputs[p].coin)
    ∧ (∀ q (hq : q < tx.outputs.length),
        Specie.Machines.OpDigest.opWord t ((jd + 1 + q) * h + 1) = Specie.Protocol.ExecLink.specWord ⟨1, k + 1, tx.outputs[q].slot, commit H tx.outputs[q].coin, commit H tx.outputs[q].coin, 0⟩
        ∧ word t ((jd + 1 + q) * h + 1) 1018 = commit H tx.outputs[q].coin)
    ∧ (opSegs t h (je + 1)).length = txBase H b k + (tx.inputs.length + tx.outputs.length) := by
  have h2 := M.layout.two_le
  have hnin : 0 < tx.inputs.length := List.length_pos_of_ne_nil hin
  set nin := tx.inputs.length with hnin_def
  set nout := tx.outputs.length with hnout_def
  set B := txBase H b k with hB
  have hjh : ∀ j, j ≤ je → (j + 1) * h ≤ segs * h := fun j hj => le_trans (Nat.mul_le_mul_right h (by omega)) hje
  have hplace : ∀ j, (j + 1) * h ≤ segs * h → t.main (j * h) c_TXIDX = t.main (j0 * h) c_TXIDX →
      (t.main (j * h) c_DEL = 1 → j0 ≤ j ∧ j ≤ jd) ∧ (t.main (j * h) c_OUT = 1 → jd < j ∧ j ≤ je) :=
    fun j hj hx => seg_placed M Gr j0 jd je j hje hj hj0 hjd hjde hdel hdel1 hout hout1 hprev hx
  have hop : ∀ j, j0 ≤ j → j ≤ je → Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0 := by
    intro j h1 h3
    apply opGate_of_del_out M j (hjh j h3) (by omega)
    rcases Nat.lt_or_ge jd j with hlt | hge
    · exact Or.inr (hout j hlt h3).2
    · exact Or.inl (hdel j h1 hge)
  have hspec_seg : ∀ m, m < nin + nout → ∀ j, (j + 1) * h ≤ segs * h → Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0 →
      Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord ((Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).getD m dummySpec) →
      j0 ≤ j ∧ j ≤ je ∧ (m < nin → j ≤ jd) ∧ (nin ≤ m → jd < j) := by
    intro m hm j hj hg hw
    rw [Specie.GetD.eq_getElem _ _ (by omega : m < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length)] at hw
    have hx : t.main (j * h) c_TXIDX = t.main (j0 * h) c_TXIDX := by
      rw [hx0, txidx_seg_of_spec M Gr j hj hg _ hw]
      have := txSpecs_txi H (k + 1) tx _ (List.getElem_mem (by omega : m < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length))
      rw [this]; push_cast; ring
    rcases Nat.lt_or_ge m nin with hlt | hge
    · obtain ⟨_, he⟩ := txSpecs_getElem_input H (k + 1) tx m hlt
      rw [he] at hw
      have hd := (seg_class_of_spec M j hj hg _ hw).2.1 rfl
      obtain ⟨a, c⟩ := (hplace j hj hx).1 hd
      exact ⟨a, by omega, fun _ => c, fun h => by omega⟩
    · obtain ⟨_, he⟩ := txSpecs_getElem_output H (k + 1) tx (m - nin) (by omega)
      have hm_nin : tx.inputs.length + (m - nin) = m := by
        have : nin = tx.inputs.length := rfl
        omega
      try simp only [show nin + (m - nin) = m by omega] at he
      try simp only [hm_nin] at he
      rw [he] at hw
      have ho := (seg_class_of_spec M j hj hg _ hw).2.2.1 rfl
      obtain ⟨a, c⟩ := (hplace j hj hx).2 ho
      exact ⟨by omega, c, fun h => by omega, fun _ => a⟩
  have hposB : (opSegs t h j0).length = B := by
    obtain ⟨hi0, hw0, _⟩ := spec_at_segment M H hP b hlink hncl j0 (hjh j0 (by omega)) (hop j0 le_rfl (by omega))
    have hop0 := (spec_op_of_class M j0 (hjh j0 (by omega)) (hop j0 le_rfl (by omega)) _ hw0).1 (hdel j0 le_rfl hjd)
    have htxi0 : ((Specie.Protocol.ExecLink.opSpecs H b)[(opSegs t h j0).length]).txi = k + 1 := by
      have := txidx_seg_of_spec M Gr j0 (hjh j0 (by omega)) (hop j0 le_rfl (by omega)) _ hw0
      rw [hx0] at this; exact_mod_cast this.symm
    have hge := (pos_in_tx_block H b k tx htx _ hi0 (Or.inl hop0) htxi0).1
    obtain ⟨hltB, heB⟩ := opSpecs_getElem_block H b k tx htx 0 (by omega)
    obtain ⟨jA, hjA, hgA, hposA, hwA, _⟩ := segment_at_position M H hP b hlink hncl B (by simpa using hltB)
    simp only [Nat.add_zero] at heB
    rw [heB] at hwA
    rw [← Specie.GetD.eq_getElem _ _ (by omega : 0 < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length)] at hwA
    obtain ⟨a, _, _, _⟩ := hspec_seg 0 (by omega) jA hjA hgA hwA
    have hmono := opSegs_length_mono t h (jA - j0) j0
    rw [show j0 + (jA - j0) = jA by omega, hposA] at hmono
    omega
  have hind : ∀ m, m < nin + nout → j0 + m ≤ je ∧ (opSegs t h (j0 + m)).length = B + m := by
    intro m
    induction m with
    | zero => intro _; exact ⟨by omega, by simpa using hposB⟩
    | succ m ih =>
      intro hm
      obtain ⟨hle, hpos⟩ := ih (by omega)
      have hpos' : (opSegs t h (j0 + m + 1)).length = B + m + 1 := by
        rw [opSegs_length_succ, if_neg (hop (j0 + m) (by omega) hle), hpos]
      refine ⟨?_, by rw [show j0 + (m + 1) = j0 + m + 1 by omega]; exact hpos'⟩
      obtain ⟨hltm, hem⟩ := opSpecs_getElem_block H b k tx htx (m + 1) (by omega)
      obtain ⟨j', hj', hg', hpos'', hw', _⟩ := segment_at_position M H hP b hlink hncl (B + (m + 1)) hltm
      rw [hem] at hw'
      rw [← Specie.GetD.eq_getElem _ _ (by omega : m + 1 < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length)] at hw'
      obtain ⟨_, hje', _, _⟩ := hspec_seg (m + 1) hm j' hj' hg' hw'
      by_contra hgt; push_neg at hgt
      have hmono := opSegs_length_mono t h (j0 + m - j') j'
      rw [show j' + (j0 + m - j') = j0 + m by omega, hpos, hpos''] at hmono
      omega
  have hpair : ∀ m (hm : m < nin + nout),
      Specie.Machines.OpDigest.opWord t ((j0 + m) * h + 1) = Specie.Protocol.ExecLink.specWord ((Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).getD m dummySpec)
      ∧ word t ((j0 + m) * h + 1) 1018 = ((Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).getD m dummySpec).right := by
    intro m hm
    obtain ⟨hle, hpos⟩ := hind m hm
    obtain ⟨hi, hw, hr⟩ := spec_at_segment M H hP b hlink hncl (j0 + m) (hjh _ hle) (hop _ (by omega) hle)
    obtain ⟨hltm, hem⟩ := opSpecs_getElem_block H b k tx htx m (by omega)
    simp only [hpos] at hw hr
    rw [hem] at hw hr
    rw [Specie.GetD.eq_getElem _ _ (by omega : m < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length)]
    exact ⟨hw, hr⟩
  have hlast : j0 + (nin + nout) - 1 ≤ je := (hind (nin + nout - 1) (by omega)).1.trans' (by omega)
  have hposx : (opSegs t h (j0 + (nin + nout))).length = B + (nin + nout) := by
    rw [opSegs_length_add t h j0 (nin + nout) (fun i hi => hop (j0 + i) (by omega) (by have := (hind i hi).1; omega)), hposB]
  have hje_lt : je < j0 + (nin + nout) := by
    by_contra hne; push_neg at hne
    have hgx := hop (j0 + (nin + nout)) (by omega) hne
    obtain ⟨hix, hwx, _⟩ := spec_at_segment M H hP b hlink hncl (j0 + (nin + nout)) (hjh _ hne) hgx
    simp only [hposx] at hix hwx
    have hclass := spec_op_of_class M (j0 + (nin + nout)) (hjh _ hne) hgx _ hwx
    have hcls : t.main ((j0 + (nin + nout)) * h) 2954 = 1 ∨ t.main ((j0 + (nin + nout)) * h) 2959 = 1 := by
      rcases Nat.lt_or_ge jd (j0 + (nin + nout)) with hl | hg
      · exact Or.inr (hout _ hl hne).2
      · exact Or.inl (hdel _ (by omega) hg)
    have hopx : ((Specie.Protocol.ExecLink.opSpecs H b)[B + (nin + nout)]).op = 0 ∨ ((Specie.Protocol.ExecLink.opSpecs H b)[B + (nin + nout)]).op = 1 := by
      rcases hcls with x | x
      · exact Or.inl (hclass.1 x)
      · exact Or.inr (hclass.2 x)
    have htxix : ((Specie.Protocol.ExecLink.opSpecs H b)[B + (nin + nout)]).txi = k + 1 := by
      have := txidx_seg_of_spec M Gr (j0 + (nin + nout)) (hjh _ hne) hgx _ hwx
      have hno : ∀ j', j0 < j' → j' ≤ j0 + (nin + nout) → t.main (j' * h) c_STXSW = 0 := by
        intro j' h1 h3
        have hj'h : (j' + 1) * h ≤ segs * h := hjh j' (by omega)
        rcases stxsw_bool M j' hj'h with z | o
        · exact z
        · exfalso
          obtain ⟨d1, d2⟩ := (start_iff M j' hj'h (by omega)).1 o
          rcases Nat.lt_or_ge j' (jd + 1) with hlt' | hge'
          · have := hdel (j' - 1) (by omega) (by omega); linarith
          · have := (hout j' (by omega) (by omega)).1; linarith
      rw [txidx_const_of_no_start M Gr j0 (j0 + (nin + nout)) (hjh _ hne) (by omega) hno, hx0] at this
      exact_mod_cast this.symm
    have hbound := (pos_in_tx_block H b k tx htx _ hix hopx htxix).2
    obtain ⟨hltm, hem⟩ := opSpecs_getElem_block H b k tx htx (nin + nout) (by omega)
    rw [hem] at hopx
    have := htail (nin + nout) (by omega) le_rfl
    rcases hopx with x | x
    · exact this.1 x
    · exact this.2 x
  have hjd_eq : jd + 1 - j0 = nin := by
    obtain ⟨hle1, _⟩ := hind (nin - 1) (by omega)
    obtain ⟨hw1, _⟩ := hpair (nin - 1) (by omega)
    obtain ⟨_, _, c1, _⟩ := hspec_seg (nin - 1) (by omega) (j0 + (nin - 1)) (hjh _ hle1) (hop _ (by omega) hle1) hw1
    have := c1 (by omega)
    rcases Nat.eq_zero_or_pos nout with hz | hz
    ·
      have : jd ≤ je := hjde
      omega
    · obtain ⟨hle2, _⟩ := hind nin (by omega)
      obtain ⟨hw2, _⟩ := hpair nin (by omega)
      obtain ⟨_, _, _, c2⟩ := hspec_seg nin (by omega) (j0 + nin) (hjh _ hle2) (hop _ (by omega) hle2) hw2
      have := c2 le_rfl; omega
  refine ⟨hjd_eq, by omega, fun p hp => ?_, fun q hq => ?_, ?_⟩
  · obtain ⟨hw, hr⟩ := hpair p (by omega)
    obtain ⟨_, he⟩ := txSpecs_getElem_input H (k + 1) tx p hp
    rw [Specie.GetD.eq_getElem _ _ (by omega : p < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length), he] at hw hr
    exact ⟨hw, hr⟩
  · obtain ⟨hw, hr⟩ := hpair (nin + q) (by omega)
    obtain ⟨_, he⟩ := txSpecs_getElem_output H (k + 1) tx q hq
    rw [Specie.GetD.eq_getElem _ _ (by omega : nin + q < (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length), he] at hw hr
    rw [show jd + 1 + q = j0 + (nin + q) by omega]
    exact ⟨hw, hr⟩
  · rw [show je + 1 = j0 + (nin + nout) by omega]; exact hposx

theorem txSpecs_length_lock (H : Prim) (m : Nat) (tx : Tx Sig) (a : Int) (cid : MintOpening) (mc : Word) (hk : tx.kind = .lock a cid mc) :
    (Specie.Protocol.ExecLink.txSpecs H m tx).length = tx.inputs.length + tx.outputs.length + 1 := by
  simp only [Specie.Protocol.ExecLink.txSpecs, List.length_append, List.length_map, hk, List.length_singleton]

theorem txSpecs_length_register (H : Prim) (m : Nat) (tx : Tx Sig) (cid : Word) (p : RegParams) (hk : tx.kind = .register cid p) :
    (Specie.Protocol.ExecLink.txSpecs H m tx).length = tx.inputs.length + tx.outputs.length + 1 := by
  simp only [Specie.Protocol.ExecLink.txSpecs, List.length_append, List.length_map, hk, List.length_singleton]

theorem txSpecs_getElem_tail_lock (H : Prim) (m : Nat) (tx : Tx Sig) (a : Int) (cid : MintOpening) (mc : Word) (hk : tx.kind = .lock a cid mc)
    (hlt : tx.inputs.length + tx.outputs.length < (Specie.Protocol.ExecLink.txSpecs H m tx).length) :
    (Specie.Protocol.ExecLink.txSpecs H m tx)[tx.inputs.length + tx.outputs.length] = ⟨3, m, 0, H.P (amountWord a) mc, ZERO, 0⟩ := by
  simp only [Specie.Protocol.ExecLink.txSpecs, hk]
  rw [List.getElem_append_right (by simp only [List.length_append, List.length_map]; omega)]
  simp only [List.length_append, List.length_map, Nat.sub_self, List.getElem_singleton]

theorem txSpecs_getElem_tail_register (H : Prim) (m : Nat) (tx : Tx Sig) (cid : Word) (p : RegParams) (hk : tx.kind = .register cid p)
    (hlt : tx.inputs.length + tx.outputs.length < (Specie.Protocol.ExecLink.txSpecs H m tx).length) :
    (Specie.Protocol.ExecLink.txSpecs H m tx)[tx.inputs.length + tx.outputs.length] = ⟨5, m, 0, H.P cid cid, ZERO, 0⟩ := by
  simp only [Specie.Protocol.ExecLink.txSpecs, hk]
  rw [List.getElem_append_right (by simp only [List.length_append, List.length_map]; omega)]
  simp only [List.length_append, List.length_map, Nat.sub_self, List.getElem_singleton]

/-- On a row with SLOCKW or SREGW set, the row is active with INS = SREL = 0. -/
theorem bridge_row_facts (M : ModPremises t segs h E P) (r : Nat) (hr : r < t.T)
    (hb : t.main r c_SLOCKW = 1 ∨ t.main r c_SREGW = 1) : t.main r c_ISACT = 1 ∧ t.main r c_INS = 0 ∧ t.main r c_SRELW = 0 := by
  obtain ⟨ba, bd, bi, bm, bl, brel, bg⟩ := Specie.Machines.Grammar.class_bools (parseSat M).bools r hr
  have hpart := Specie.Machines.Grammar.partition (parseSat M).partition r hr
  have hact : t.main r c_ISACT = 1 := by
    rcases ba with h0 | h1
    · exfalso; rw [h0] at hpart; rcases hb with x | x <;> linarith [b01 bd, b01 bi, b01 bm, b01 bl, b01 bg]
    · exact h1
  have hins : t.main r c_INS = 0 := by rw [hact] at hpart; rcases hb with x | x <;> linarith [b01 bd, b01 bi, b01 bm, b01 bl, b01 bg]
  have hrel := (Specie.Machines.DerivedRanges.ins_impl (canon M) (bools M) M.deriv r hr).2
  rw [hins] at hrel
  exact ⟨hact, hins, by linarith⟩

/-- A bridge segment's op row names a lock or register transaction of the body. -/
theorem bridge_seg_names (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hj1 : 1 ≤ js)
    (hb : t.main (js * h) c_SLOCKW = 1 ∨ t.main (js * h) c_SREGW = 1) :
    ∃ (k' : Nat) (tx' : Tx Sig), b.txs[k']? = some tx' ∧ tx'.kind ≠ .spend
      ∧ t.main (js * h + 1) c_TXIDX = ((k' : Nat) : Int) + 1 := by
  have hg := Specie.Machines.TxWindows.opGate_of_bridge M js hjs hj1 hb
  obtain ⟨hi, hw, _⟩ := spec_at_segment M H hP b hlink hncl js hjs hg
  obtain ⟨htxi, _, _, _, _, h3, h5⟩ :=
    Specie.Machines.TxWindows.seg_class_of_spec M js hjs hg (Specie.Protocol.ExecLink.opSpecs H b)[(opSegs t h js).length] hw
  have hmem : (Specie.Protocol.ExecLink.opSpecs H b)[(opSegs t h js).length] ∈ Specie.Protocol.ExecLink.opSpecs H b := List.getElem_mem hi
  rcases hb with hl | hr
  · obtain ⟨k', tx', htx', a, cid, mc, hkind, hspeq⟩ := Specie.Protocol.ExecLink.spec_of_op3 H b _ hmem (h3 hl)
    refine ⟨k', tx', htx', by rw [hkind]; simp, ?_⟩
    rw [htxi, hspeq]; push_cast; ring
  · obtain ⟨k', tx', htx', cid, pr, hkind, hspeq⟩ := Specie.Protocol.ExecLink.spec_of_op5 H b _ hmem (h5 hr)
    refine ⟨k', tx', htx', by rw [hkind]; simp, ?_⟩
    rw [htxi, hspeq]; push_cast; ring

/-- A bridge segment lies inside the real trace, not the padding. -/
theorem bridge_seg_real (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h)
    (hb : t.main ((j + 1) * h) 4374 = 1 ∨ t.main ((j + 1) * h) 4376 = 1) :
    (j + 1 + 1) * h ≤ segs * h := by
  have L := M.layout
  have h2 := L.two_le
  have hpad := M.hpad
  have hhs := succ_mul_h (h := h) j
  have hr1 : (j + 1) * h < t.T := by omega
  have hact := (bridge_row_facts M ((j + 1) * h) hr1 hb).1
  have hreal := Specie.Machines.DerivedRanges.real_of_active (canon M) L M.deriv (by omega) ((j + 1) * h) hr1 (by omega)
  have hlt : j + 1 < segs := by
    by_contra hge
    have : segs * h ≤ (j + 1) * h := Nat.mul_le_mul_right h (by omega)
    omega
  exact Nat.mul_le_mul_right h (by omega)

/-- Every transaction-end segment has a window, whatever its transaction version. -/
theorem end_window (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hj1 : 1 ≤ j)
    (hstxe : t.main (j * h + h - 1) c_STXEW = 1) :
    ∃ j0 jd, j0 ≤ jd ∧ jd ≤ j
      ∧ (∀ i, j0 ≤ i → i ≤ jd → t.main (i * h) c_DEL = 1)
      ∧ (∀ i, jd < i → i ≤ j → t.main (i * h) c_DEL = 0 ∧ t.main (i * h) c_OUT = 1)
      ∧ t.main ((j + 1) * h) 2959 = 0
      ∧ (jd < j ∨ t.main ((j + 1) * h) 2954 = 0)
      ∧ (j0 + 1) * h ≤ segs * h
      ∧ t.main (j0 * h) c_STXSW = 1
      ∧ t.main (j * h + 1) c_TXIDX = t.main (j0 * h) c_TXIDX := by
  have L := M.layout
  have h2 := L.two_le
  have hpad := M.hpad
  have hhs := succ_mul_h (h := h) j
  have hrw : (j + 1) * h - 1 = j * h + h - 1 := by omega
  have hgate : SatAll t [Specie.Extracted.TxVersion.ogc74] :=
    fun g hg => (premises M).sat_tx_version g (by simp at hg; simp [hg])
  rcases (bools M).b 4378 (by decide) (j * h + h - 1) (by omega) with hlk | hlk
  · rcases (bools M).b 4380 (by decide) (j * h + h - 1) (by omega) with hrg | hrg
    ·
      obtain ⟨j0, jd, Sh, _⟩ := AuthModP.v1_head_fields_modp_of_end M j hj
        (by rw [hrw]; exact hstxe) (by rw [hrw]; exact hlk) (by rw [hrw]; exact hrg)
      have hs1 := Sh.j0_pos; have hs2 := Sh.j0_le; have hs3 := Sh.jd_lt
      refine ⟨j0, jd, hs2, by omega, Sh.del, Sh.out, Sh.next_not_out, Or.inl hs3,
        le_trans (Nat.mul_le_mul_right h (by omega)) hj,
        (V1.v1_tx_start L (parseSat M) Sh hj (hT M)).1,
        Specie.Machines.TxToState.txidx_const M Gr Sh hj j (by omega) le_rfl⟩
    ·
      have hreg := register_seg_of_srgtx M j hj hstxe hrg
      have hjb := bridge_seg_real M j hj (Or.inr hreg)
      obtain ⟨hd0, ho0⟩ := Specie.Machines.TxWindows.class_of_bridge M ((j + 1) * h) (by omega) (Or.inr hreg)
      obtain ⟨j0, jd, Sh⟩ := V3.shape_of_register L (parseSat M) (pinSat M) (hostSat M).reg_pred
        (hT M) (j + 1) hjb (by omega) hreg
      have hs1 := Sh.j0_pos; have hs2 := Sh.j0_le; have hs3 := Sh.jd_lt
      refine ⟨j0, jd, hs2, by omega, Sh.del, fun i hi1 hi2 => Sh.out i hi1 (by omega), ho0, Or.inr hd0,
        le_trans (Nat.mul_le_mul_right h (by omega)) hjb,
        (V3.v3_tx_start L (parseSat M) Sh hjb (hT M)).1, ?_⟩
      rw [← Specie.Machines.TxWindows.txidx_bridge_next M Gr j hj (Or.inr hreg)]
      exact Specie.Machines.TxWindows.txidx_const_of_no_start M Gr j0 (j + 1) hjb (by omega)
        (Specie.Machines.TxWindows.no_start_register M Sh hjb)
  ·
    have hlock := lock_seg_of_slktx M j hj hstxe hlk
    have hjb := bridge_seg_real M j hj (Or.inl hlock)
    obtain ⟨hd0, ho0⟩ := Specie.Machines.TxWindows.class_of_bridge M ((j + 1) * h) (by omega) (Or.inl hlock)
    obtain ⟨j0, jd, Sh⟩ := Specie.Machines.TxParse.shape_of_lock L (parseSat M) (pinSat M) hgate (j + 1) hjb
      (hT M) (by omega) hlock
    have hs1 := Sh.j0_pos; have hs2 := Sh.j0_le; have hs3 := Sh.jd_lt
    refine ⟨j0, jd, hs2, by omega, Sh.del, fun i hi1 hi2 => Sh.out i hi1 (by omega), ho0, Or.inr hd0,
      le_trans (Nat.mul_le_mul_right h (by omega)) hjb,
      (Specie.Machines.TxParse.tx_start L (parseSat M) Sh hjb (hT M)).1, ?_⟩
    rw [← Specie.Machines.TxWindows.txidx_bridge_next M Gr j hj (Or.inl hlock)]
    exact Specie.Machines.TxWindows.txidx_const_of_no_start M Gr j0 (j + 1) hjb (by omega)
      (Specie.Machines.TxWindows.no_start_lock M Sh hjb)

/-- Two transaction-end segments carrying the same index are the same segment. -/
theorem stxe_end_unique (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    (j j' : Nat) (hj : (j + 1) * h ≤ segs * h) (hj1 : 1 ≤ j)
    (hstxe : t.main (j * h + h - 1) c_STXEW = 1)
    (hj' : (j' + 1) * h ≤ segs * h) (hj1' : 1 ≤ j')
    (hstxe' : t.main (j' * h + h - 1) c_STXEW = 1)
    (hsame : t.main (j * h + 1) c_TXIDX = t.main (j' * h + 1) c_TXIDX) : j = j' := by
  obtain ⟨j0, jd, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := end_window M Gr j hj hj1 hstxe
  obtain ⟨j0', jd', b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := end_window M Gr j' hj' hj1' hstxe'
  have he0 : j0 = j0' := Specie.Machines.TxWindows.start_unique M Gr j0 j0' a7 b7 a8 b8 (by rw [← a9, ← b9, hsame])
  rw [he0] at a1 a3
  exact Specie.Machines.TxWindows.window_end_unique M a1 a2 b1 b2 a3 a4 a5 a6 b3 b4 b5 b6

/-- If `kb` is the only non-spend transaction, every other transaction end carries no marker. -/
theorem markers_clear_of_other_tx (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (kb : Nat) (hsp : ∀ (k' : Nat) (tx' : Tx Sig), b.txs[k']? = some tx' → k' ≠ kb → tx'.kind = .spend)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hj1 : 1 ≤ j)
    (hstxe : t.main (j * h + h - 1) c_STXEW = 1)
    (k : Nat) (hname : t.main (j * h + 1) c_TXIDX = ((k : Nat) : Int) + 1) (hkne : k ≠ kb) :
    t.main (j * h + h - 1) c_SLKTX = 0 ∧ t.main (j * h + h - 1) c_SRGTX = 0 := by
  have L := M.layout
  have h2 := L.two_le
  have hpad := M.hpad
  have hhs := succ_mul_h (h := h) j
  have key : (t.main ((j + 1) * h) 4374 = 1 ∨ t.main ((j + 1) * h) 4376 = 1) → False := by
    intro hb
    have hjb : (j + 1 + 1) * h ≤ segs * h := bridge_seg_real M j hj hb
    obtain ⟨k', tx', htx', hns, hnm⟩ := bridge_seg_names M H hP b hlink hncl (j + 1) hjb (by omega) hb
    have hkb : k' = kb := by by_contra hne; exact hns (hsp k' tx' htx' hne)
    have hnadv := Specie.Machines.TxWindows.txidx_bridge_next M Gr j hj hb
    have hhold3 := Specie.Machines.TxWindows.txidx_hold M Gr (j + 1) hjb ((j + 1) * h + 1) (by omega)
      (by have := succ_mul_h (h := h) (j + 1); omega)
    rw [hkb] at hnm
    have heq : t.main (j * h + 1) c_TXIDX = t.main ((j + 1) * h + 1) 4373 := by
      rw [hhold3, hnadv]
    rw [hname, hnm] at heq
    exact hkne (by omega)
  refine ⟨?_, ?_⟩
  · by_contra hne
    have hlk : t.main (j * h + h - 1) c_SLKTX = 1 := by
      rcases (bools M).b 4378 (by decide) (j * h + h - 1) (by omega) with e | e
      · exact absurd e hne
      · exact e
    exact key (Or.inl (lock_seg_of_slktx M j hj hstxe hlk))
  · by_contra hne
    have hrg : t.main (j * h + h - 1) c_SRGTX = 1 := by
      rcases (bools M).b 4380 (by decide) (j * h + h - 1) (by omega) with e | e
      · exact absurd e hne
      · exact e
    exact key (Or.inr (register_seg_of_srgtx M j hj hstxe hrg))

/-- A bridge segment's right operand is its inner hash of row-0 words 0 and 12. -/
theorem bridge_rightb (M : ModPremises t segs h E P) (h3 : 3 ≤ h) (Od : Specie.Machines.OpDigest.OdSat t)
    (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hb : t.main (js * h + 1) c_SLOCKW = 1 ∨ t.main (js * h + 1) c_SREGW = 1)
    (hb' : t.main (js * h + 1) c_SLOCKW + t.main (js * h + 1) c_SREGW = 1) :
    word t (js * h + 1) 1018 = P (word t (js * h) 0) (word t (js * h) 12) := by
  have hr1 : js * h + 1 < t.T := row1_lt M js hjs
  obtain ⟨_, _, hrel⟩ := bridge_row_facts M (js * h + 1) hr1 hb
  have hsel := Specie.Machines.OpDigest.rightb_sel Od (js * h + 1) hr1
  have lc := Specie.Machines.StateRail.leaf_commitments M.layout (AuthModP.perm_rail M) (railSat M) h3 js hjs (hT M)
  rw [hsel]; funext i
  simp only [hrel, hb', zero_mul, one_mul, zero_add, sub_zero, sub_self, add_zero]
  have := congrFun lc.2.1 i
  simp only [word] at this ⊢; exact this

/-- A lock segment's inner hash equals its spec's right operand with a different preimage. -/
def LockRightCollision (t : Trace) (P : Word → Word → Word) (H : Prim) (h segs : Nat) (b : Body Sig) : Prop :=
  ∃ (js k : Nat) (tx : Tx Sig) (a : Int) (cid : MintOpening) (mc : Word), (js + 1) * h ≤ segs * h ∧ b.txs[k]? = some tx ∧ tx.kind = .lock a cid mc
    ∧ P (word t (js * h) 0) (word t (js * h) 12) = H.P (amountWord a) mc
    ∧ (word t (js * h) 0 ≠ amountWord a ∨ word t (js * h) 12 ≠ mc)

/-- A register segment's inner hash equals `h2(cid ‖ cid)` with a different preimage. -/
def RegRightCollision (t : Trace) (P : Word → Word → Word) (H : Prim) (h segs : Nat) (b : Body Sig) : Prop :=
  ∃ (js k : Nat) (tx : Tx Sig) (cid : Word) (p : RegParams), (js + 1) * h ≤ segs * h ∧ b.txs[k]? = some tx ∧ tx.kind = .register cid p
    ∧ P (word t (js * h) 0) (word t (js * h) 12) = H.P cid cid
    ∧ (word t (js * h) 0 ≠ cid ∨ word t (js * h) 12 ≠ cid)

/-- Lock window: counts, pairings, and (absent a collision) the lock word and mint commitment. -/
theorem lock_positions (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates) (h3 : 3 ≤ h) (Od : Specie.Machines.OpDigest.OdSat t)
    (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (hncr : ¬ LockRightCollision t P H h segs b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) (a : Int) (cid : MintOpening) (mc : Word) (hk : tx.kind = .lock a cid mc) (hin : tx.inputs ≠ [])
    {j0 jd js : Nat} (Sh : Specie.Machines.TxParse.Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) (hx0 : t.main (j0 * h) c_TXIDX = k + 1) :
    jd + 1 - j0 = tx.inputs.length ∧ js - j0 = tx.inputs.length + tx.outputs.length
    ∧ (∀ p (hp : p < tx.inputs.length), word t ((j0 + p) * h + 1) 1018 = commit H tx.inputs[p].coin)
    ∧ (∀ q (hq : q < tx.outputs.length), word t ((jd + 1 + q) * h + 1) 1018 = commit H tx.outputs[q].coin)
    ∧ word t (js * h) 0 = amountWord a ∧ word t (js * h) 12 = mc
    ∧ Specie.Machines.OpDigest.opWord t (js * h + 1) = Specie.Protocol.ExecLink.specWord ⟨3, k + 1, 0, H.P (amountWord a) mc, ZERO, 0⟩ := by
  have h2 := M.layout.two_le
  have hs1 := Sh.j0_pos; have hs2 := Sh.j0_le; have hs3 := Sh.jd_lt
  have hjs1 : (js - 1 + 1) * h ≤ segs * h := by rw [show js - 1 + 1 = js by omega]; exact le_trans (Nat.mul_le_mul_right h (by omega)) hjs
  have hrows := row_lt M js hjs
  obtain ⟨hdjs, hojs⟩ := class_of_bridge M (js * h) hrows (Or.inl (Sh.lock))
  have hdel1 : t.main ((jd + 1) * h) 2954 = 0 := by
    rcases Nat.lt_or_ge (jd + 1) js with hlt | hge
    · exact (Sh.out (jd + 1) (by omega) hlt).1
    · rw [show jd + 1 = js by omega]; exact hdjs
  have hout1 : t.main ((js - 1 + 1) * h) 2959 = 0 := by rw [show js - 1 + 1 = js by omega]; exact hojs
  have hlenC := txSpecs_length_lock H (k + 1) tx a cid mc hk
  obtain ⟨hcin, hce, hpin, hpout, hposx⟩ := window_positions M Gr H hP b hlink hncl k tx htx hin hjs1 hs1 hs2 (by omega)
    Sh.del hdel1 (fun i h1 h2' => Sh.out i h1 (by omega)) hout1 Sh.prev_not_del hx0 1 hlenC
    (by intro m hm hge; have hm' : m = tx.inputs.length + tx.outputs.length := by omega
        subst hm'; rw [txSpecs_getElem_tail_lock H (k + 1) tx a cid mc hk hm]; exact ⟨by simp, by simp⟩)
  rw [show js - 1 + 1 = js by omega] at hposx
  have hgjs := opGate_of_bridge M js hjs (by omega) (Or.inl Sh.lock)
  obtain ⟨hi, hw, hr⟩ := spec_at_segment M H hP b hlink hncl js hjs hgjs
  simp only [hposx] at hi hw hr
  obtain ⟨hltm, hem⟩ := opSpecs_getElem_block H b k tx htx (tx.inputs.length + tx.outputs.length) (by omega)
  rw [hem, txSpecs_getElem_tail_lock H (k + 1) tx a cid mc hk (by omega)] at hr hw
  have hrb := bridge_rightb M h3 Od js hjs (Or.inl ((Specie.Machines.TxParse.lock_rows M.layout (parseSat M) Sh hjs (hT M) 1 (by omega)).1))
    (by have := Specie.Machines.TxParse.lock_rows M.layout (parseSat M) Sh hjs (hT M) 1 (by omega); linarith [this.1, this.2])
  have hinner : P (word t (js * h) 0) (word t (js * h) 12) = H.P (amountWord a) mc := by rw [← hrb]; exact hr
  have hnc : word t (js * h) 0 = amountWord a ∧ word t (js * h) 12 = mc := by
    by_contra hne
    exact hncr ⟨js, k, tx, a, cid, mc, hjs, htx, hk, hinner, by tauto⟩
  refine ⟨hcin, by omega, fun p hp => (hpin p hp).2, fun q hq => (hpout q hq).2, hnc.1, hnc.2, hw⟩

/-- Register window: the register segment's row-0 owner slot is the chain id. -/
theorem register_positions (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates) (h3 : 3 ≤ h) (Od : Specie.Machines.OpDigest.OdSat t)
    (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (hncr : ¬ RegRightCollision t P H h segs b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) (cid : Word) (p : RegParams) (hk : tx.kind = .register cid p) (hin : tx.inputs ≠ [])
    {j0 jd js : Nat} (Sh : V3.ShapeV3 t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) (hx0 : t.main (j0 * h) c_TXIDX = k + 1) :
    jd + 1 - j0 = tx.inputs.length ∧ js - j0 = tx.inputs.length + tx.outputs.length
    ∧ (∀ p (hp : p < tx.inputs.length), word t ((j0 + p) * h + 1) 1018 = commit H tx.inputs[p].coin)
    ∧ (∀ q (hq : q < tx.outputs.length), word t ((jd + 1 + q) * h + 1) 1018 = commit H tx.outputs[q].coin)
    ∧ word t (js * h) 12 = cid := by
  have h2 := M.layout.two_le
  have hs1 := Sh.j0_pos; have hs2 := Sh.j0_le; have hs3 := Sh.jd_lt
  have hjs1 : (js - 1 + 1) * h ≤ segs * h := by rw [show js - 1 + 1 = js by omega]; exact le_trans (Nat.mul_le_mul_right h (by omega)) hjs
  have hrows := row_lt M js hjs
  obtain ⟨hdjs, hojs⟩ := class_of_bridge M (js * h) hrows (Or.inr (Sh.reg))
  have hdel1 : t.main ((jd + 1) * h) 2954 = 0 := by
    rcases Nat.lt_or_ge (jd + 1) js with hlt | hge
    · exact (Sh.out (jd + 1) (by omega) hlt).1
    · rw [show jd + 1 = js by omega]; exact hdjs
  have hout1 : t.main ((js - 1 + 1) * h) 2959 = 0 := by rw [show js - 1 + 1 = js by omega]; exact hojs
  have hlenC := txSpecs_length_register H (k + 1) tx cid p hk
  obtain ⟨hcin, hce, hpin, hpout, hposx⟩ := window_positions M Gr H hP b hlink hncl k tx htx hin hjs1 hs1 hs2 (by omega)
    Sh.del hdel1 (fun i h1 h2' => Sh.out i h1 (by omega)) hout1 Sh.prev_not_del hx0 1 hlenC
    (by intro m hm hge; have hm' : m = tx.inputs.length + tx.outputs.length := by omega
        subst hm'; rw [txSpecs_getElem_tail_register H (k + 1) tx cid p hk hm]; exact ⟨by simp, by simp⟩)
  rw [show js - 1 + 1 = js by omega] at hposx
  have hgjs := opGate_of_bridge M js hjs (by omega) (Or.inr Sh.reg)
  obtain ⟨hi, hw, hr⟩ := spec_at_segment M H hP b hlink hncl js hjs hgjs
  simp only [hposx] at hi hw hr
  obtain ⟨hltm, hem⟩ := opSpecs_getElem_block H b k tx htx (tx.inputs.length + tx.outputs.length) (by omega)
  rw [hem, txSpecs_getElem_tail_register H (k + 1) tx cid p hk (by omega)] at hr
  have hrb := bridge_rightb M h3 Od js hjs (Or.inr ((V3.register_rows M.layout (parseSat M) Sh hjs (hT M) 1 (by omega)).1))
    (by have := V3.register_rows M.layout (parseSat M) Sh hjs (hT M) 1 (by omega); linarith [this.1, this.2])
  have hinner : P (word t (js * h) 0) (word t (js * h) 12) = H.P cid cid := by rw [← hrb]; exact hr
  have hnc : word t (js * h) 0 = cid ∧ word t (js * h) 12 = cid := by
    by_contra hne
    exact hncr ⟨js, k, tx, cid, p, hjs, htx, hk, hinner, by tauto⟩
  refine ⟨hcin, by omega, fun p hp => (hpin p hp).2, fun q hq => (hpout q hq).2, hnc.2⟩



/-- Executed content's signed words: inputs, non-last outputs, then the last output's change word. -/
def bodyWords (Q : Params) (H : Prim) (tx : Tx Sig) : List Word :=
  tx.inputs.map (fun i => commit H i.coin) ++ tx.outputs.dropLast.map (fun o => commit H o.coin)
  ++ (match tx.outputs.getLast? with | some o => [changeWord Q H o.coin] | none => [])

theorem signedWords_spend (H : Prim) (tx : Tx Sig) (hk : tx.kind = .spend) : signedWords Q H tx = bodyWords Q H tx := by
  unfold signedWords bodyWords; rw [hk]; simp
  first | done | (cases tx.outputs.getLast? <;> rfl)
theorem signedWords_lock (H : Prim) (tx : Tx Sig) (a : Int) (cid : MintOpening) (mc : Word) (hk : tx.kind = .lock a cid mc) :
    signedWords Q H tx = bodyWords Q H tx ++ [mc, cid.chainId, amountWord a] := by
  unfold signedWords bodyWords; rw [hk]; simp [List.append_assoc]
  first | done | (cases tx.outputs.getLast? <;> rfl)
theorem signedWords_register (H : Prim) (tx : Tx Sig) (cid : Word) (p : RegParams) (hk : tx.kind = .register cid p) :
    signedWords Q H tx = bodyWords Q H tx ++ [cid] := by
  unfold signedWords bodyWords; rw [hk]; simp [List.append_assoc]
  first | done | (cases tx.outputs.getLast? <;> rfl)

theorem signedWords_lock_withCid (H : Prim) (tx : Tx Sig) (a : Int) (cid : MintOpening) (mc : Word) (hk : tx.kind = .lock a cid mc) (c : Word) (f x : Int) :
    signedWords Q H (withHead (withCid tx c) f x) = bodyWords Q H tx ++ [mc, c, amountWord a] := by
  unfold signedWords bodyWords withHead withCid; rw [hk]; simp [List.append_assoc]
  first | done | (cases tx.outputs.getLast? <;> rfl)

theorem seed_withCid (Q : Params) (tx : Tx Sig) (c : Word) (f x : Int) (a : Int) (cid : MintOpening) (mc : Word) (hk : tx.kind = .lock a cid mc) (hgt : Int)
    :
    seed Q hgt (withHead (withCid tx c) f x) = seed Q hgt (withHead tx f x) := by
  funext i; simp [seed, withHead, withCid, hk, Kind.version]
/-- A window's segment words are the executed content's signed words. -/
theorem window_words (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hncout : ¬ Specie.Protocol.ExecLink.OutCommitCollision t P H h segs b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx)
    {j0 jd je : Nat} (hje : (je + 1) * h ≤ segs * h) (hj0 : 1 ≤ j0) (hjd : j0 ≤ jd) (hjde : jd ≤ je)
    (hcin : jd + 1 - j0 = tx.inputs.length) (hce : je + 1 - j0 = tx.inputs.length + tx.outputs.length)
    (hties : ∀ j, j0 ≤ j → j ≤ je →
      word t (j * h + 1) 3431 = if j = je ∧ jd < j then Specie.Machines.BridgeFields.changeW t P h j else Specie.Machines.BridgeFields.leafC t P h j)
    (hrin : ∀ p (hp : p < tx.inputs.length), word t ((j0 + p) * h + 1) 1018 = commit H tx.inputs[p].coin)
    (hrout : ∀ q (hq : q < tx.outputs.length), word t ((jd + 1 + q) * h + 1) 1018 = commit H tx.outputs[q].coin)
    (hlasttag : Q.DOM_LAST_OUTPUT = 1279349588)
    (hrb : ∀ j, j0 ≤ j → j ≤ je → word t (j * h + 1) 1018 = Specie.Machines.BridgeFields.leafC t P h j) :
    V1.segWords t h j0 (je - j0 + 1) = bodyWords Q H tx := by
  have hlen : (bodyWords Q H tx).length = je - j0 + 1 := by
    rcases Nat.eq_zero_or_pos tx.outputs.length with hz | hz
    · have he : tx.outputs = [] := List.length_eq_zero_iff.mp hz
      simp only [bodyWords, he, List.dropLast_nil, List.map_nil, List.getLast?_nil, List.append_nil, List.length_map]; omega
    · have hlastq : tx.outputs.getLast? = some tx.outputs[tx.outputs.length - 1] := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      simp only [bodyWords, hlastq, List.length_append, List.length_map, List.length_dropLast, List.length_singleton]; omega
  apply List.ext_getElem (by rw [segWords_length, hlen])
  intro m hm1 hm2
  rw [segWords_length] at hm1
  rw [segWords_getElem t h j0 _ m hm1 (by rw [segWords_length]; exact hm1)]
  have hjm : j0 ≤ j0 + m := by omega
  have hjmle : j0 + m ≤ je := by omega
  rcases Nat.lt_or_ge m tx.inputs.length with hlt | hge
  ·
    have hne : ¬ (j0 + m = je ∧ jd < j0 + m) := by omega
    rw [hties (j0 + m) hjm hjmle, if_neg hne, ← hrb (j0 + m) hjm hjmle, hrin m hlt]
    simp only [bodyWords]
    have hl1 : m < (tx.inputs.map (fun i => commit H i.coin) ++ tx.outputs.dropLast.map (fun o => commit H o.coin)).length := by
      simp only [List.length_append, List.length_map]; omega
    rw [List.getElem_append_left hl1, List.getElem_append_left (by simp only [List.length_map]; omega), List.getElem_map]
  · have hz : 0 < tx.outputs.length := by omega
    have hlastq : tx.outputs.getLast? = some tx.outputs[tx.outputs.length - 1] := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp only [bodyWords, hlastq]
    rcases Nat.lt_or_ge m (tx.inputs.length + tx.outputs.length - 1) with hlt2 | hge2
    ·
      have hne : ¬ (j0 + m = je ∧ jd < j0 + m) := by omega
      rw [hties (j0 + m) hjm hjmle, if_neg hne, ← hrb (j0 + m) hjm hjmle]
      have hl1 : m < (tx.inputs.map (fun i => commit H i.coin) ++ tx.outputs.dropLast.map (fun o => commit H o.coin)).length := by
        simp only [List.length_append, List.length_map, List.length_dropLast]; omega
      rw [List.getElem_append_left hl1, List.getElem_append_right (by simp only [List.length_map]; omega), List.getElem_map, List.getElem_dropLast]
      simp only [List.length_map]
      have e : j0 + m = jd + 1 + (m - tx.inputs.length) := by omega
      rw [e, hrout (m - tx.inputs.length) (by omega)]
    ·
      have hyes : j0 + m = je ∧ jd < j0 + m := by omega
      rw [hties (j0 + m) hjm hjmle, if_pos hyes]
      have hl1 : (tx.inputs.map (fun i => commit H i.coin) ++ tx.outputs.dropLast.map (fun o => commit H o.coin)).length ≤ m := by
        simp only [List.length_append, List.length_map, List.length_dropLast]; omega
      rw [List.getElem_append_right hl1]
      simp only [List.length_append, List.length_map, List.length_dropLast, List.getElem_singleton]
      have hje_m : j0 + m = je := hyes.1
      rw [hje_m]
      have hC : Specie.Machines.BridgeFields.leafC t P h je = commit H tx.outputs[tx.outputs.length - 1].coin := by
        rw [← hrb je (by omega) le_rfl, show je = jd + 1 + (tx.outputs.length - 1) by omega]; exact hrout (tx.outputs.length - 1) (by omega)
      simp only [Specie.Machines.BridgeFields.leafC] at hC
      have hown := Specie.Protocol.ExecLink.owner_of_output_commit H hP h segs b hncout je k hje tx _ htx (List.getElem_mem (by omega)) hC
      have hsalt := Specie.Protocol.ExecLink.salt_of_output_commit H hP h segs b hncout je k hje tx _ htx (List.getElem_mem (by omega)) hC
      simp only [Specie.Machines.BridgeFields.changeW]; rw [hown, hsalt]
      simp only [changeWord, hP, lastOutTag_eq Q hlasttag]

/-- The seeds of head-substituted lock and register transactions. -/
theorem bridge_seed (Q : Params) (hdom : Q.DOM_DIGEST = 1397773400) (tx : Tx Sig)
    (w0f netLimb forkLimb : Nat → Int) (h0 : w0f 0 = tx.inputs.length) (h1 : w0f 1 = tx.outputs.length)
    (c2 : 0 ≤ w0f 2 ∧ w0f 2 ≤ 65535) (c4 : 0 ≤ w0f 4 ∧ w0f 4 ≤ 65535)
    (hnet : netLimb 0 = lo16 Q.netId ∧ netLimb 1 = hi16 Q.netId)
    (hfork : forkLimb 0 = lo16 (Q.forkIdAt hgt) ∧ forkLimb 1 = hi16 (Q.forkIdAt hgt)) :
    (∀ a cid mc, tx.kind = .lock a cid mc → seed Q hgt (withHead tx (w0f 2 + 65536 * w0f 3) (w0f 4 + 65536 * w0f 5)) = LockSeq.seedV2 w0f netLimb forkLimb)
    ∧ (∀ cid p, tx.kind = .register cid p → seed Q hgt (withHead tx (w0f 2 + 65536 * w0f 3) (w0f 4 + 65536 * w0f 5)) = LockSeq.seedV3 w0f netLimb forkLimb) := by
  obtain ⟨f2, f3⟩ := lo16_hi16_of_limbs (w0f 2) (w0f 3) c2
  obtain ⟨x4, x5⟩ := lo16_hi16_of_limbs (w0f 4) (w0f 5) c4
  obtain ⟨n0, n1⟩ := hnet
  obtain ⟨d0, d1⟩ := hfork
  constructor
  · intro a cid mc hk
    funext i; rcases i with ⟨i, hi⟩
    simp only [seed, LockSeq.seedV2, w, withHead, hk, hdom, Kind.version]
    interval_cases i <;> simp [h0, h1, f2, f3, x4, x5, hk, Kind.version, n0, n1, d0, d1]
  · intro cid p hk
    funext i; rcases i with ⟨i, hi⟩
    simp only [seed, LockSeq.seedV3, w, withHead, hk, hdom, Kind.version]
    interval_cases i <;> simp [h0, h1, f2, f3, x4, x5, hk, Kind.version, n0, n1, d0, d1]

/-- The lock window's fold message is the wire transaction's message with the trace's head. -/
theorem lock_message (Q : Params) (H : Prim) (hP : H.P = P) (hM : H.txMessage = Specie.Machines.MsgLane.txMessage E P)
    (hdom : Q.DOM_DIGEST = 1397773400) (tx : Tx Sig) (a : Int) (cid : MintOpening) (mc : Word) (hk : tx.kind = .lock a cid mc)
    {j0 js : Nat} (hwords : V1.segWords t h j0 (js - j0) = bodyWords Q H tx)
    (hmc : word t (js * h) 12 = mc) (ha : word t (js * h) 0 = amountWord a)
    (h0 : t.main (j0 * h + 1) c_W0F = tx.inputs.length) (h1 : t.main (j0 * h + 1) c_W0F_1 = tx.outputs.length)
    (c2 : 0 ≤ t.main (j0 * h + 1) c_W0F_2 ∧ t.main (j0 * h + 1) c_W0F_2 ≤ 65535) (c4 : 0 ≤ t.main (j0 * h + 1) c_W0F_4 ∧ t.main (j0 * h + 1) c_W0F_4 ≤ 65535)
    (hda : Specie.Protocol.DomainAgrees t Q hgt)
    :
    message Q hgt H (withHead (withCid tx (word t (js * h + 1) 12)) (traceFee t h j0) (traceExp t h j0))
      = Specie.Machines.MsgLane.txMessage E P ((V1.segWords t h j0 (js - j0) ++ [word t (js * h) 12, word t (js * h + 1) 12, word t (js * h) 0]).foldl P
          (LockSeq.seedV2 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i)))) := by
  have hseed := (bridge_seed Q hdom tx (fun i => t.main (j0 * h + 1) (2971 + i))
    (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i)) h0 h1 c2 c4 ⟨hda.netLo, hda.netHi⟩ ⟨(hda.fork _).1, (hda.fork _).2⟩).1 a cid mc hk
  have hseed' := seed_withCid Q tx (word t (js * h + 1) 12) (traceFee t h j0) (traceExp t h j0) a cid mc hk
  simp only [traceFee, traceExp] at hseed'
  simp only [traceFee, traceExp, message, dig, hM, hP, signedWords_lock_withCid H tx a cid mc hk, hwords, hseed', hseed, hmc, ha]

/-- The register window's fold message is the wire transaction's message with the trace's head. -/
theorem register_message (Q : Params) (H : Prim) (hP : H.P = P) (hM : H.txMessage = Specie.Machines.MsgLane.txMessage E P)
    (hdom : Q.DOM_DIGEST = 1397773400) (tx : Tx Sig) (cid : Word) (p : RegParams) (hk : tx.kind = .register cid p)
    {j0 js : Nat} (hwords : V1.segWords t h j0 (js - j0) = bodyWords Q H tx) (hcid : word t (js * h) 12 = cid)
    (h0 : t.main (j0 * h + 1) c_W0F = tx.inputs.length) (h1 : t.main (j0 * h + 1) c_W0F_1 = tx.outputs.length)
    (c2 : 0 ≤ t.main (j0 * h + 1) c_W0F_2 ∧ t.main (j0 * h + 1) c_W0F_2 ≤ 65535) (c4 : 0 ≤ t.main (j0 * h + 1) c_W0F_4 ∧ t.main (j0 * h + 1) c_W0F_4 ≤ 65535)
    (hda : Specie.Protocol.DomainAgrees t Q hgt)
    :
    message Q hgt H (withHead tx (traceFee t h j0) (traceExp t h j0))
      = Specie.Machines.MsgLane.txMessage E P ((V1.segWords t h j0 (js - j0) ++ [word t (js * h) 12]).foldl P
          (LockSeq.seedV3 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i)))) := by
  have hseed := (bridge_seed Q hdom tx (fun i => t.main (j0 * h + 1) (2971 + i))
    (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i)) h0 h1 c2 c4 ⟨hda.netLo, hda.netHi⟩ ⟨(hda.fork _).1, (hda.fork _).2⟩).2 cid p hk
  simp only [traceFee, traceExp, message, dig, hM, hP, signedWords_withHead, signedWords_register H tx cid p hk, hwords, hseed, hcid]

end Specie.Machines.DigestStructural
