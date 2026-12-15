import Specie.Machines.SegGrammar
import Specie.Machines.TxiTrace
import Mathlib.Tactic

/-!
Transaction index of the segment list.

Each segment's tx index is the previous one's plus one exactly when a delete run starts (this
segment is a delete and the previous one is not). The segment grammar leaves the first
transaction's index and the release's index open; this file proves the exact recurrence that the
AIR's TXIDX counter implements for a valid block's segment specs, piece by piece: inputs,
outputs, tails, the junction between transactions, and the coinbase, matured and release ends.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.TxiChain

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SegGrammar

variable {Sig : Type}

/-- The counter step: the index grows by one on the first delete after a non-delete. -/
def TR (a b : OpSpec) : Prop := b.txi = a.txi + (if b.op = 0 ∧ a.op ≠ 0 then 1 else 0)

theorem chain_ins_tr (H : Prim) (k : Nat) (l : List (Input Sig)) : List.IsChain TR (l.map (inSpec H k)) := by
  rw [List.isChain_map]; apply chain_of_all; intro x y; simp [TR, inSpec]

theorem chain_outs_tr (H : Prim) (k : Nat) (l : List Output) : List.IsChain TR (l.map (outSpec H k)) := by
  rw [List.isChain_map]; apply chain_of_all; intro x y; simp [TR, outSpec]

theorem chain_tx_tr (H : Prim) (k : Nat) (tx : Tx Sig) (hs : TxShape tx) : List.IsChain TR (txSpecs H k tx) := by
  obtain ⟨hin, hout, hone⟩ := hs
  have c1 := chain_ins_tr H k tx.inputs
  have c2 := chain_outs_tr H k tx.outputs
  unfold txSpecs
  have j12 : ∀ x ∈ (tx.inputs.map (inSpec H k)).getLast?, ∀ y ∈ (tx.outputs.map (outSpec H k)).head?, TR x y := by
    intro x hx y hy
    obtain ⟨i, -, rfl⟩ := mem_map_of_last hx
    obtain ⟨o, -, rfl⟩ := mem_map_of_head hy
    simp [TR, inSpec, outSpec]
  have c12 : List.IsChain TR (tx.inputs.map (inSpec H k) ++ tx.outputs.map (outSpec H k)) :=
    List.isChain_append.2 ⟨c1, c2, j12⟩
  cases hkd : tx.kind with
  | spend => first | (unfold inSpec outSpec at c12; simpa using c12) | (simp only [inSpec, outSpec] at c12 ⊢; exact c12) | (convert c12 using 2)
  | lock a cid mc =>
    simp only [hkd]
    refine List.isChain_append.2 ⟨c12, List.isChain_singleton _, ?_⟩
    intro x hx y hy
    have hy' : y = ⟨3, k, 0, H.P (amountWord a) mc, Specie.Machines.LockAuth.ZERO, 0⟩ := List.mem_singleton.1 (List.mem_of_mem_head? hy)
    subst hy'
    have ho : tx.outputs ≠ [] := fun h => by simp [h] at hout
    rw [List.getLast?_append_of_ne_nil _ (by simpa using ho)] at hx
    obtain ⟨o, -, rfl⟩ := mem_map_of_last hx
    simp [TR, outSpec]
  | register cid p =>
    simp only [hkd]
    refine List.isChain_append.2 ⟨c12, List.isChain_singleton _, ?_⟩
    intro x hx y hy
    have hy' : y = ⟨5, k, 0, H.P cid cid, Specie.Machines.LockAuth.ZERO, 0⟩ := List.mem_singleton.1 (List.mem_of_mem_head? hy)
    subst hy'
    have ho : tx.outputs ≠ [] := fun h => by simp [h] at hout
    rw [List.getLast?_append_of_ne_nil _ (by simpa using ho)] at hx
    obtain ⟨o, -, rfl⟩ := mem_map_of_last hx
    simp [TR, outSpec]

theorem chain_T_tr (H : Prim) (txs : List (Tx Sig)) (hv : ∀ tx ∈ txs, TxShape tx) : List.IsChain TR (Tpart H txs) := by
  unfold Tpart
  show List.IsChain TR (List.flatten ((List.range txs.length).map (gk H txs)))
  have hex : ∀ k, k < txs.length → ∃ tx, txs[k]? = some tx ∧ TxShape tx := by
    intro k hk
    have : txs[k]? = some txs[k] := List.getElem?_eq_getElem hk
    exact ⟨txs[k], this, hv _ (List.getElem_mem hk)⟩
  have hne : [] ∉ (List.range txs.length).map (gk H txs) := by
    intro hm
    obtain ⟨k, hk, hk0⟩ := List.mem_map.1 hm
    obtain ⟨tx, ht, hs⟩ := hex k (List.mem_range.1 hk)
    rw [gk_of H txs k tx ht] at hk0
    exact txSpecs_ne_nil H (k + 1) tx hs hk0
  rw [List.isChain_flatten hne]
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
    obtain ⟨tx, ht, hs⟩ := hex k (List.mem_range.1 hk)
    rw [gk_of H txs k tx ht]
    exact chain_tx_tr H (k + 1) tx hs
  · rw [List.isChain_map]
    cases hn : txs.length with
    | zero => exact List.isChain_nil
    | succ n =>
      rw [List.isChain_range_succ]
      intro m hm x hx y hy
      obtain ⟨tx1, h1, s1⟩ := hex m (by omega)
      obtain ⟨tx2, h2, s2⟩ := hex (m + 1) (by omega)
      rw [gk_of H txs m tx1 h1] at hx
      rw [gk_of H txs (m + 1) tx2 h2] at hy
      obtain ⟨hxc, hxt⟩ := txSpecs_last H (m + 1) tx1 s1 x hx
      obtain ⟨hyo, hyt⟩ := txSpecs_head H (m + 1 + 1) tx2 s2 y hy
      have hxo : x.op ≠ 0 := by rcases hxc with ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩ <;> omega
      simp only [TR, hyo, hxt, hyt]
      simp [hxo]

theorem T_head1 (H : Prim) (txs : List (Tx Sig)) (hv : ∀ tx ∈ txs, TxShape tx) :
    ∀ y ∈ (Tpart H txs).head?, y.op = 0 ∧ y.txi = 1 := by
  intro y hy
  unfold Tpart at hy
  cases hn : txs.length with
  | zero => simp [hn] at hy
  | succ n =>
    rw [hn, List.range_succ_eq_map] at hy
    have h0 : txs[0]? = some txs[0] := List.getElem?_eq_getElem (by omega)
    have hs := hv _ (List.getElem_mem (by omega : 0 < txs.length))
    rw [List.flatMap_cons] at hy
    have hne : gk H txs 0 ≠ [] := by
      rw [gk_of H txs 0 _ h0]; exact txSpecs_ne_nil H _ _ hs
    have hy2 := head_append_ne hne hy
    rw [gk_of H txs 0 _ h0] at hy2
    exact txSpecs_head H (0 + 1) _ hs y hy2

theorem T_nil (H : Prim) (txs : List (Tx Sig)) (hv : ∀ tx ∈ txs, TxShape tx) (h : Tpart H txs = []) : txs.length = 0 := by
  cases hn : txs.length with
  | zero => rfl
  | succ n =>
    exfalso
    unfold Tpart at h
    rw [hn, List.range_succ_eq_map, List.flatMap_cons] at h
    have h0 : txs[0]? = some txs[0] := List.getElem?_eq_getElem (by omega)
    have hs := hv _ (List.getElem_mem (by omega : 0 < txs.length))
    have hne : gk H txs 0 ≠ [] := by
      rw [gk_of H txs 0 _ h0]; exact txSpecs_ne_nil H _ _ hs
    exact hne (List.append_eq_nil_iff.1 h).1

theorem T_last1 (H : Prim) (txs : List (Tx Sig)) (hv : ∀ tx ∈ txs, TxShape tx) :
    ∀ x ∈ (Tpart H txs).getLast?, x.txi = txs.length := by
  intro x hx
  unfold Tpart at hx
  cases hn : txs.length with
  | zero => simp [hn] at hx
  | succ n =>
    rw [hn, List.range_succ, List.flatMap_append, List.flatMap_singleton] at hx
    have h0 : txs[n]? = some txs[n] := List.getElem?_eq_getElem (by omega)
    have hs := hv _ (List.getElem_mem (by omega : n < txs.length))
    have hne : gk H txs n ≠ [] := by
      rw [gk_of H txs n _ h0]; exact txSpecs_ne_nil H _ _ hs
    rw [List.getLast?_append_of_ne_nil _ hne, gk_of H txs n _ h0] at hx
    have := (txSpecs_last H (n + 1) _ hs x hx).2
    omega

/-- The whole segment list steps the transaction index exactly as the counter does. -/
theorem chain_segSpecs_tr (H : Prim) (b : Body Sig) (hv : ∀ tx ∈ b.txs, TxShape tx) :
    List.IsChain TR (segSpecsOf H b) := by
  unfold segSpecsOf opSpecs
  change List.IsChain TR (b.coinbase.map _ ++ (b.matured.map _ ++ Tpart H b.txs ++ b.releases.map _))
  have hT := chain_T_tr H b.txs hv
  have cbC : List.IsChain TR (b.coinbase.map (fun c => (⟨1, 0, 0, commit H c, commit H c, 0⟩ : OpSpec))) := by
    rw [List.isChain_map]; apply chain_of_all; intro x y; simp [TR]
  have matC : List.IsChain TR (b.matured.map (fun m => (⟨2, 0, m.2, m.1, m.1, 0⟩ : OpSpec))) := by
    rw [List.isChain_map]; apply chain_of_all; intro x y; simp [TR]
  have relC : List.IsChain TR (b.releases.map (fun r => (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : OpSpec))) := by
    rw [List.isChain_map]; apply chain_of_all; intro x y; simp [TR]
  have midC : List.IsChain TR (b.matured.map (fun m => (⟨2, 0, m.2, m.1, m.1, 0⟩ : OpSpec)) ++ Tpart H b.txs) := by
    refine List.isChain_append.2 ⟨matC, hT, ?_⟩
    intro x hx y hy
    obtain ⟨m, -, rfl⟩ := mem_map_of_last hx
    obtain ⟨hyo, hyt⟩ := T_head1 H b.txs hv y hy
    simp [TR, hyo, hyt]
  have restC : List.IsChain TR (b.matured.map (fun m => (⟨2, 0, m.2, m.1, m.1, 0⟩ : OpSpec)) ++ Tpart H b.txs
      ++ b.releases.map (fun r => (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : OpSpec))) := by
    refine List.isChain_append.2 ⟨midC, relC, ?_⟩
    intro x hx y hy
    obtain ⟨r, -, rfl⟩ := mem_map_of_head hy
    have hxt : x.txi = b.txs.length := by
      rcases last_append hx with h1 | ⟨h1, h2⟩
      · exact T_last1 H b.txs hv x h1
      · have := T_nil H b.txs hv h1
        obtain ⟨m, -, rfl⟩ := mem_map_of_last h2
        simp [this]
    simp [TR, hxt]
  refine List.isChain_append.2 ⟨cbC, restC, ?_⟩
  intro x hx y hy
  obtain ⟨c, -, rfl⟩ := mem_map_of_last hx
  rcases head_append hy with h1 | ⟨h1, h2⟩
  · rcases head_append h1 with h3 | ⟨h3, h4⟩
    · obtain ⟨m, -, rfl⟩ := mem_map_of_head h3; simp [TR]
    · obtain ⟨hyo, hyt⟩ := T_head1 H b.txs hv y h4; simp [TR, hyo, hyt]
  · obtain ⟨r, -, rfl⟩ := mem_map_of_head h2
    have : b.txs.length = 0 := T_nil H b.txs hv (by
      have := h1; exact (List.append_eq_nil_iff.1 this).2)
    simp [TR, this]

/-- The counter equals the transaction index: cntS of the delete indicator reads txi. -/
theorem cntS_eq_txi (H : Prim) (b : Body Sig) (hv : ∀ tx ∈ b.txs, TxShape tx) (hcb : b.coinbase ≠ []) :
    ∀ j a, (segSpecsOf H b)[j]? = some a →
      Specie.Machines.TxiTrace.cntS (fun k => decide (((segSpecsOf H b)[k]?.map (·.op)) = some 0)) j = a.txi := by
  have hc := chain_segSpecs_tr H b hv
  intro j
  induction j with
  | zero =>
    intro a ha
    obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hcb
    have : (segSpecsOf H b)[0]? = some ⟨1, 0, 0, commit H c, commit H c, 0⟩ := by
      unfold segSpecsOf; rw [hcs]; simp
    rw [this] at ha; cases ha; simp [Specie.Machines.TxiTrace.cntS]
  | succ j ih =>
    intro a ha
    have hlt : j + 1 < (segSpecsOf H b).length := (List.getElem?_eq_some_iff.1 ha).1
    have hj : (segSpecsOf H b)[j]? = some (segSpecsOf H b)[j] := List.getElem?_eq_getElem (by omega)
    have htr := adj_of_chain _ hc j _ _ hj ha
    have := ih _ hj
    simp only [Specie.Machines.TxiTrace.cntS, this, hj, ha, Option.map_some]
    simp only [TR] at htr
    rw [htr]
    by_cases h1 : a.op = 0 <;> by_cases h2 : (segSpecsOf H b)[j].op = 0 <;> simp [h1, h2]

end Specie.Machines.TxiChain
