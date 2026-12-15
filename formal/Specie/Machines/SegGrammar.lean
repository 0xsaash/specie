import Specie.Machines.WitnessSel
import Mathlib.Tactic

/-!
Adjacency grammar of the segment list, proved for a valid block.
`WitnessSel.GR` says what may sit next to what in `segSpecsOf H b`: an output follows an input or
output of its own transaction, an input follows the previous transaction's output (or the coinbase
or a matured coin), the transaction index never decreases, and so on. This module proves the whole
segment list is a chain of that relation, from two facts about valid transactions:
every transaction has an input, and a spend or register has an output; and a bridge transaction
is the last one, so the junction between transactions is always output to input.
It also derives the index forms the gate proofs use and characterizes the lock and register
transaction versions as the version of the segment's own transaction.
-/

namespace Specie.Machines.SegGrammar

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel

theorem chain_of_all {α : Type} (R : α → α → Prop) (h : ∀ x y, R x y) :
    ∀ l : List α, List.IsChain R l
  | [] => List.isChain_nil
  | [_] => List.isChain_singleton _
  | a :: b :: t => List.isChain_cons_cons.2 ⟨h a b, chain_of_all R h (b :: t)⟩

variable {Sig : Type}

def inSpec (H : Prim) (k : Nat) (i : Input Sig) : OpSpec := ⟨0, k, i.slot, commit H i.coin, commit H i.coin, 0⟩
def outSpec (H : Prim) (k : Nat) (o : Output) : OpSpec := ⟨1, k, o.slot, commit H o.coin, commit H o.coin, 0⟩

theorem mem_map_of_last {α β : Type} {f : α → β} {l : List α} {x : β} (h : x ∈ (l.map f).getLast?) :
    ∃ i ∈ l, f i = x :=
  List.mem_map.1 (List.mem_of_mem_getLast? h)

theorem mem_map_of_head {α β : Type} {f : α → β} {l : List α} {x : β} (h : x ∈ (l.map f).head?) :
    ∃ i ∈ l, f i = x :=
  List.mem_map.1 (List.mem_of_mem_head? h)

theorem chain_ins (ver : Nat → Nat) (H : Prim) (k : Nat) (l : List (Input Sig)) :
    List.IsChain (GR ver) (l.map (inSpec H k)) := by
  rw [List.isChain_map]
  apply chain_of_all
  intro x y
  refine ⟨fun h => by simp [inSpec] at h, fun h => by simp [inSpec] at h, fun _ => by simp [inSpec],
    fun _ => Or.inl (by simp [inSpec]), by simp [inSpec], fun h => by simp [inSpec] at h,
    fun _ _ _ h => absurd (by simp [inSpec]) h, ⟨fun h => by simp [inSpec] at h, fun h => by simp [inSpec] at h⟩,
    fun h => by simp [inSpec] at h, fun h => by simp [inSpec] at h⟩

theorem chain_outs (ver : Nat → Nat) (H : Prim) (k : Nat) (hk : 1 ≤ k) (l : List Output)
    (hv : ver k = 1 ∨ l.length ≤ 1) :
    List.IsChain (GR ver) (l.map (outSpec H k)) := by
  rcases hv with hv | hl
  · rw [List.isChain_map]
    apply chain_of_all
    intro x y
    refine ⟨fun _ _ => by simp [outSpec, hk], fun _ _ _ _ => by simp [outSpec], fun h => by simp [outSpec] at h,
      fun h => by simp [outSpec] at h, by simp [outSpec], fun h => by simp [outSpec] at h,
      fun _ _ _ h => absurd (by simp [outSpec]) h, ⟨fun h => by simp [outSpec] at h, fun h => by simp [outSpec] at h⟩,
      fun _ _ _ _ => by simpa [outSpec] using hv, fun h => by simp [outSpec] at h⟩
  · match l, hl with
    | [], _ => exact List.isChain_nil
    | [_], _ => exact List.isChain_singleton _

/-- The shape a valid transaction must have for its segments to chain. -/
def TxShape (tx : Tx Sig) : Prop :=
  1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length ∧ (match tx.kind with
    | .spend => True
    | .lock _ _ _ => tx.outputs.length = 1
    | .register _ _ => tx.outputs.length = 1)

theorem chain_tx (ver : Nat → Nat) (H : Prim) (k : Nat) (hk : 1 ≤ k) (tx : Tx Sig) (hs : TxShape tx)
    (hver : ver k = tx.kind.version) :
    List.IsChain (GR ver) (txSpecs H k tx) := by
  obtain ⟨hin, hout, hone⟩ := hs
  have c1 := chain_ins ver H k tx.inputs
  have c2 := chain_outs ver H k hk tx.outputs (by
    cases hkd : tx.kind with
    | spend => left; rw [hkd] at hver; simpa [Kind.version] using hver
    | lock a cid mc => right; rw [hkd] at hone; simp at hone; omega
    | register cid p => right; rw [hkd] at hone; simp at hone; omega)
  unfold txSpecs
  have j12 : ∀ x ∈ (tx.inputs.map (inSpec H k)).getLast?, ∀ y ∈ (tx.outputs.map (outSpec H k)).head?, GR ver x y := by
    intro x hx y hy
    obtain ⟨i, -, rfl⟩ := mem_map_of_last hx
    obtain ⟨o, -, rfl⟩ := mem_map_of_head hy
    refine ⟨fun _ _ => ?_, fun h => by simp [inSpec, hk] at h, fun _ => ?_, fun h => by simp [outSpec, hk] at h,
      by simp [inSpec, outSpec, hk], fun h => by simp [outSpec, hk] at h, ?_, ⟨fun h => by simp [outSpec, hk] at h, fun h => by simp [outSpec, hk] at h⟩,
      fun h => by simp [inSpec] at h, fun h => by simp [outSpec] at h⟩
    · simp [inSpec, outSpec, hk]
    · simp [inSpec, outSpec, hk]
    · intro _ _ _ h; exact absurd (by simp [inSpec, outSpec, hk]) h
  have c12 : List.IsChain (GR ver) (tx.inputs.map (inSpec H k) ++ tx.outputs.map (outSpec H k)) :=
    List.isChain_append.2 ⟨c1, c2, j12⟩
  cases hkd : tx.kind with
  | spend =>
    first | (unfold inSpec outSpec at c12; simpa using c12) | (simp only [inSpec, outSpec] at c12 ⊢; exact c12) | (convert c12 using 2)
  | lock a cid mc =>
    simp only [hkd]
    rw [hkd] at hver
    refine List.isChain_append.2 ⟨c12, List.isChain_singleton _, ?_⟩
    intro x hx y hy
    have hy' : y = ⟨3, k, 0, H.P (amountWord a) mc, Specie.Machines.LockAuth.ZERO, 0⟩ := by
      have := List.mem_singleton.1 (List.mem_of_mem_head? hy)
      exact this
    subst hy'
    have hv2 : ver k = 2 := by simpa [Kind.version] using hver
    have ho : tx.outputs ≠ [] := fun h => by simp [h] at hout
    rw [List.getLast?_append_of_ne_nil _ (by simpa using ho)] at hx
    obtain ⟨o, -, rfl⟩ := mem_map_of_last hx
    refine ⟨fun h => by simp at h, fun _ _ _ _ => by simp, fun h => by simp [outSpec, hk] at h,
      fun h => by simp at h, by simp [outSpec, hk], fun _ => ?_, fun _ _ _ _ => ?_,
      ⟨fun _ => by simpa using hv2, fun h => by simp at h⟩, fun _ h => by simp at h, fun _ => by simp [outSpec]⟩
    · simp [outSpec, hk]
    · simp [outSpec, hv2]
  | register cid p =>
    simp only [hkd]
    rw [hkd] at hver
    refine List.isChain_append.2 ⟨c12, List.isChain_singleton _, ?_⟩
    intro x hx y hy
    have hy' : y = ⟨5, k, 0, H.P cid cid, Specie.Machines.LockAuth.ZERO, 0⟩ := by
      have := List.mem_singleton.1 (List.mem_of_mem_head? hy)
      exact this
    subst hy'
    have hv3 : ver k = 3 := by simpa [Kind.version] using hver
    have ho : tx.outputs ≠ [] := fun h => by simp [h] at hout
    rw [List.getLast?_append_of_ne_nil _ (by simpa using ho)] at hx
    obtain ⟨o, -, rfl⟩ := mem_map_of_last hx
    refine ⟨fun h => by simp at h, fun _ _ _ _ => by simp, fun h => by simp [outSpec, hk] at h,
      fun h => by simp at h, by simp [outSpec, hk], fun _ => ?_, fun _ _ _ _ => ?_,
      ⟨fun h => by simp at h, fun _ => by simpa using hv3⟩, fun _ h => by simp at h, fun _ => by simp [outSpec]⟩
    · simp [outSpec, hk]
    · simp [outSpec, hv3]

theorem txSpecs_head (H : Prim) (k : Nat) (tx : Tx Sig) (hs : TxShape tx) :
    ∀ y ∈ (txSpecs H k tx).head?, y.op = 0 ∧ y.txi = k := by
  obtain ⟨hin, -⟩ := hs
  intro y hy
  unfold txSpecs at hy
  have hne : tx.inputs ≠ [] := fun h => by simp [h] at hin
  cases hi : tx.inputs with
  | nil => exact absurd hi hne
  | cons i is =>
    cases tx.kind <;> simp [hi] at hy <;> (subst hy; simp)

theorem txSpecs_last (H : Prim) (k : Nat) (tx : Tx Sig) (hs : TxShape tx) :
    ∀ x ∈ (txSpecs H k tx).getLast?,
      ((x.op = 1 ∧ tx.kind.version = 1) ∨ (x.op = 3 ∧ tx.kind.version = 2) ∨ (x.op = 5 ∧ tx.kind.version = 3))
      ∧ x.txi = k := by
  obtain ⟨hin, hout⟩ := hs
  intro x hx
  unfold txSpecs at hx
  cases hkd : tx.kind with
  | spend =>
    simp only [hkd] at hout hx
    rw [List.append_nil] at hx
    have ho : tx.outputs ≠ [] := fun h => by simp [h] at hout
    rw [List.getLast?_append_of_ne_nil _ (by simpa using ho)] at hx
    obtain ⟨o, -, rfl⟩ := mem_map_of_last hx
    simp [outSpec, Kind.version]
  | lock a cid mc =>
    simp only [hkd] at hx
    have := List.mem_singleton.1 (List.mem_of_mem_getLast? (by simpa using hx))
    subst this; simp [Kind.version]
  | register cid p =>
    simp only [hkd] at hx
    have := List.mem_singleton.1 (List.mem_of_mem_getLast? (by simpa using hx))
    subst this; simp [Kind.version]

theorem txSpecs_ne_nil (H : Prim) (k : Nat) (tx : Tx Sig) (hs : TxShape tx) : txSpecs H k tx ≠ [] := by
  intro h
  obtain ⟨hin, -⟩ := hs
  unfold txSpecs at h
  have hne : tx.inputs ≠ [] := fun h' => by simp [h'] at hin
  cases hi : tx.inputs with
  | nil => exact hne hi
  | cons i is => simp [hi] at h

def gk (H : Prim) (txs : List (Tx Sig)) (k : Nat) : List OpSpec :=
  match txs[k]? with | some tx => txSpecs H (k + 1) tx | none => []

theorem gk_of (H : Prim) (txs : List (Tx Sig)) (k : Nat) (tx : Tx Sig) (h : txs[k]? = some tx) :
    gk H txs k = txSpecs H (k + 1) tx := by unfold gk; rw [h]

def Tpart (H : Prim) (txs : List (Tx Sig)) : List OpSpec := (List.range txs.length).flatMap (gk H txs)

theorem chain_T (ver : Nat → Nat) (H : Prim) (txs : List (Tx Sig)) (hv : ∀ tx ∈ txs, TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix txs)
    (hver : ∀ k tx, txs[k]? = some tx → ver (k + 1) = tx.kind.version) :
    List.IsChain (GR ver) (Tpart H txs) := by
  unfold Tpart
  show List.IsChain (GR ver) (List.flatten ((List.range txs.length).map (gk H txs)))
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
    exact chain_tx ver H (k + 1) (by omega) tx hs (hver k tx ht)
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
      obtain ⟨last, idx⟩ := txSpecs_last H (m + 1) tx1 s1 x hx
      obtain ⟨first, next⟩ := txSpecs_head H (m + 2) tx2 s2 y hy
      have version := hver m tx1 h1
      rcases last with ⟨op,v⟩ | ⟨op,v⟩ | ⟨op,v⟩ <;>
        simp_all [GR] <;> omega

theorem head_append {α : Type} {a b : List α} {y : α} (h : y ∈ (a ++ b).head?) :
    y ∈ a.head? ∨ (a = [] ∧ y ∈ b.head?) := by
  cases a with
  | nil => right; exact ⟨rfl, by simpa using h⟩
  | cons x xs => left; simpa using h

theorem last_append {α : Type} {a b : List α} {x : α} (h : x ∈ (a ++ b).getLast?) :
    x ∈ b.getLast? ∨ (b = [] ∧ x ∈ a.getLast?) := by
  by_cases hb : b = []
  · right; subst hb; exact ⟨rfl, by simpa using h⟩
  · left; rwa [List.getLast?_append_of_ne_nil _ hb] at h

theorem head_append_ne {α : Type} {a b : List α} (ha : a ≠ []) {y : α} (h : y ∈ (a ++ b).head?) :
    y ∈ a.head? := by
  rcases head_append h with h1 | ⟨h1, -⟩
  · exact h1
  · exact absurd h1 ha

theorem T_head (H : Prim) (txs : List (Tx Sig)) (hv : ∀ tx ∈ txs, TxShape tx) :
    ∀ y ∈ (Tpart H txs).head?, y.op = 0 ∧ 1 ≤ y.txi := by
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
    have := txSpecs_head H (0 + 1) _ hs y hy2
    exact ⟨this.1, by omega⟩

/-- The last transaction segment is an ordinary output or a bridge tail of the last transaction. -/
theorem T_last (ver : Nat → Nat) (H : Prim) (txs : List (Tx Sig)) (hv : ∀ tx ∈ txs, TxShape tx)
    (hver : ∀ k tx, txs[k]? = some tx → ver (k + 1) = tx.kind.version) :
    ∀ x ∈ (Tpart H txs).getLast?,
      ((x.op = 1 ∧ ver x.txi = 1) ∨ x.op = 3 ∨ x.op = 5) ∧ x.txi = txs.length := by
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
    obtain ⟨hc, ht⟩ := txSpecs_last H (n + 1) _ hs x hx
    have hvv := hver n _ h0
    refine ⟨?_, by omega⟩
    rcases hc with ⟨ho, hk⟩ | ⟨ho, hk⟩ | ⟨ho, hk⟩
    · left; refine ⟨ho, ?_⟩; rw [ht, hvv]; exact hk
    · right; left; exact ho
    · right; right; exact ho

/-- The whole segment list is a chain of the adjacency relation. -/
theorem chain_segSpecs (ver : Nat → Nat) (H : Prim) (b : Body Sig) (hv : ∀ tx ∈ b.txs, TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hver : ∀ k tx, b.txs[k]? = some tx → ver (k + 1) = tx.kind.version) :
    List.IsChain (GR ver) (segSpecsOf H b) := by
  unfold segSpecsOf opSpecs
  change List.IsChain (GR ver) (b.coinbase.map _ ++ (b.matured.map _ ++ Tpart H b.txs ++ b.releases.map _))
  have hT := chain_T ver H b.txs hv hbr hver
  have cbC : List.IsChain (GR ver) (b.coinbase.map (fun c => (⟨1, 0, 0, commit H c, commit H c, 0⟩ : OpSpec))) := by
    rw [List.isChain_map]; apply chain_of_all; intro x y
    exact ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun h => by simp at h, fun h => by simp at h,
      by simp, fun h => by simp at h, fun _ h => by simp at h, ⟨fun h => by simp at h, fun h => by simp at h⟩, (by intro h1 h2 h3 h4; first | omega | simp_all), (by intro h; first | omega | simp_all)⟩
  have matC : List.IsChain (GR ver) (b.matured.map (fun m => (⟨2, 0, m.2, m.1, m.1, 0⟩ : OpSpec))) := by
    rw [List.isChain_map]; apply chain_of_all; intro x y
    exact ⟨fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h,
      by simp, fun h => by simp at h, fun h => by simp at h, ⟨fun h => by simp at h, fun h => by simp at h⟩, (by intro h1 h2 h3 h4; first | omega | simp_all), (by intro h; first | omega | simp_all)⟩
  have relC : List.IsChain (GR ver) (b.releases.map (fun r => (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : OpSpec))) := by
    rw [List.isChain_map]; apply chain_of_all; intro x y
    exact ⟨fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h,
      by simp, fun h => by simp at h, fun h => by simp at h, ⟨fun h => by simp at h, fun h => by simp at h⟩, (by intro h1 h2 h3 h4; first | omega | simp_all), (by intro h; first | omega | simp_all)⟩
  have midC : List.IsChain (GR ver) (b.matured.map (fun m => (⟨2, 0, m.2, m.1, m.1, 0⟩ : OpSpec)) ++ Tpart H b.txs) := by
    refine List.isChain_append.2 ⟨matC, hT, ?_⟩
    intro x hx y hy
    obtain ⟨m, -, rfl⟩ := mem_map_of_last hx
    have := T_head H b.txs hv y hy
    refine ⟨fun h => by omega, fun h => by simp at h, fun h => by simp at h, fun _ => Or.inr (Or.inl (by simp)),
      by simp, fun h => by omega, fun h => by simp at h, ⟨fun h => by omega, fun h => by omega⟩, (by intro h1 h2 h3 h4; first | omega | simp_all), (by intro h; first | omega | simp_all)⟩
  have restC : List.IsChain (GR ver) (b.matured.map (fun m => (⟨2, 0, m.2, m.1, m.1, 0⟩ : OpSpec)) ++ Tpart H b.txs
      ++ b.releases.map (fun r => (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : OpSpec))) := by
    refine List.isChain_append.2 ⟨midC, relC, ?_⟩
    intro x hx y hy
    obtain ⟨r, -, rfl⟩ := mem_map_of_head hy
    have hxinfo : x.op ≠ 0 ∧ x.txi ≤ b.txs.length ∧ (x.op = 1 → x.txi = 0 ∨ ver x.txi = 1) := by
      rcases last_append hx with h1 | ⟨h1, h2⟩
      · have := T_last ver H b.txs hv hver x h1
        rcases this.1 with ⟨ho, hv1⟩ | ho | ho
        · exact ⟨by omega, by omega, fun _ => Or.inr hv1⟩
        · exact ⟨by omega, by omega, fun h => by omega⟩
        · exact ⟨by omega, by omega, fun h => by omega⟩
      · obtain ⟨m, -, rfl⟩ := mem_map_of_last h2; simp
    obtain ⟨hx0, hx1, hx2⟩ := hxinfo
    refine ⟨fun h => by simp at h, fun _ _ _ h => by simp at h, fun h => absurd h hx0, fun h => by simp at h, ?_,
      fun h => by simp at h, fun hxo hx1' hxv _ => ?_, ⟨fun h => by simp at h, fun h => by simp at h⟩, (by intro h1 h2 h3 h4; first | omega | simp_all), (by intro h; first | omega | simp_all)⟩
    · simpa using hx1
    · exfalso
      rcases hxo with h0 | h1
      · exact hx0 h0
      · rcases hx2 h1 with h | h
        · omega
        · exact hxv h
  refine List.isChain_append.2 ⟨cbC, restC, ?_⟩
  intro x hx y hy
  obtain ⟨c, -, rfl⟩ := mem_map_of_last hx
  have hyop : y.op = 2 ∨ y.op = 0 ∨ y.op = 4 := by
    rcases head_append hy with h1 | ⟨h1, h2⟩
    · rcases head_append h1 with h3 | ⟨h3, h4⟩
      · obtain ⟨m, -, rfl⟩ := mem_map_of_head h3; simp
      · have := T_head H b.txs hv y h4; omega
    · obtain ⟨r, -, rfl⟩ := mem_map_of_head h2; simp
  refine ⟨fun h => by omega, fun _ h => by simp at h, fun h => by simp at h, fun h => Or.inr (Or.inl (by simp)),
    by simp, fun h => by omega, fun _ h => by simp at h, ⟨fun h => by omega, fun h => by omega⟩, (by intro h1 h2 h3 h4; first | omega | simp_all), (by intro h; first | omega | simp_all)⟩

theorem adj_of_chain {α : Type} {R : α → α → Prop} :
    ∀ (l : List α), List.IsChain R l → ∀ k a b, l[k]? = some a → l[k + 1]? = some b → R a b
  | [], _, k, a, b, h, _ => by simp at h
  | [x], _, k, a, b, _, h2 => by simp at h2
  | x :: y :: t, hc, 0, a, b, h1, h2 => by
    simp at h1 h2
    subst h1; subst h2
    exact (List.isChain_cons_cons.1 hc).1
  | x :: y :: t, hc, k + 1, a, b, h1, h2 =>
    adj_of_chain (y :: t) (List.isChain_cons_cons.1 hc).2 k a b (by simpa using h1) (by simpa using h2)

theorem mono_of_chain {α : Type} {R : α → α → Prop} (f : α → Nat) (hR : ∀ a b, R a b → f a ≤ f b)
    (l : List α) (hc : List.IsChain R l) :
    ∀ (k j : Nat) (a b : α), j ≤ k → l[j]? = some a → l[k]? = some b → f a ≤ f b := by
  intro k
  induction k with
  | zero => intro j a b hj h1 h2; have : j = 0 := by omega
            subst this; rw [h1] at h2; cases h2; exact le_refl _
  | succ k ih =>
    intro j a b hj h1 h2
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · rw [h1] at h2; cases h2; exact le_refl _
    · have hk : k < l.length := by
        have := (List.getElem?_eq_some_iff.1 h2).1; omega
      obtain ⟨c, hc'⟩ : ∃ c, l[k]? = some c := ⟨l[k], List.getElem?_eq_getElem hk⟩
      exact le_trans (ih j a c (by omega) h1 hc') (hR _ _ (adj_of_chain l hc k c b hc' h2))


/-- Version of the 1-based transaction index; 0 for the coinbase, matured index or out of range. -/
def verOf (b : Body Sig) (t : Nat) : Nat :=
  if t = 0 then 0 else ((b.txs[t - 1]?).map (fun tx => tx.kind.version)).getD 0

theorem verOf_spec (b : Body Sig) (k : Nat) (tx : Tx Sig) (h : b.txs[k]? = some tx) :
    verOf b (k + 1) = tx.kind.version := by simp [verOf, h]

theorem txSpecs_txi (H : Prim) (k : Nat) (tx : Tx Sig) : ∀ x ∈ txSpecs H k tx, x.txi = k := by
  intro x hx
  unfold txSpecs at hx
  cases hkd : tx.kind with
  | spend =>
    simp only [hkd, List.append_nil, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨i, -, rfl⟩ | ⟨o, -, rfl⟩ <;> rfl
  | lock a cid mc =>
    simp only [hkd, List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with (⟨i, -, rfl⟩ | ⟨o, -, rfl⟩) | rfl <;> rfl
  | register cid p =>
    simp only [hkd, List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with (⟨i, -, rfl⟩ | ⟨o, -, rfl⟩) | rfl <;> rfl

theorem seg_txi_le (H : Prim) (b : Body Sig) :
    ∀ a ∈ segSpecsOf H b, a.txi ≤ b.txs.length := by
  intro a ha
  unfold segSpecsOf opSpecs at ha
  rcases List.mem_append.1 ha with h1 | h2
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 h1; simp
  · rcases List.mem_append.1 h2 with h3 | h4
    · rcases List.mem_append.1 h3 with h5 | h6
      · obtain ⟨m, -, rfl⟩ := List.mem_map.1 h5; simp
      · obtain ⟨k, hk, hak⟩ := List.mem_flatMap.1 h6
        have hk' := List.mem_range.1 hk
        have ht : b.txs[k]? = some b.txs[k] := List.getElem?_eq_getElem hk'
        have : gk H b.txs k = txSpecs H (k + 1) b.txs[k] := gk_of H b.txs k _ ht
        have h7 : a ∈ gk H b.txs k := hak
        rw [this] at h7
        have := txSpecs_txi H (k + 1) _ a h7
        omega
    · obtain ⟨r, -, rfl⟩ := List.mem_map.1 h4; simp

/-- The segment list ends on something other than a delete. -/
theorem seg_last_nd (ver : Nat → Nat) (H : Prim) (b : Body Sig) (hv : ∀ tx ∈ b.txs, TxShape tx)
    (hver : ∀ k tx, b.txs[k]? = some tx → ver (k + 1) = tx.kind.version) :
    ∀ x ∈ (segSpecsOf H b).getLast?, x.op ≠ 0 ∧ (x.op = 1 → x.txi = 0 ∨ ver x.txi = 1) := by
  intro x hx
  unfold segSpecsOf opSpecs at hx
  change x ∈ (b.coinbase.map _ ++ (b.matured.map _ ++ Tpart H b.txs ++ b.releases.map _)).getLast? at hx
  rcases last_append hx with h1 | ⟨-, h2⟩
  · rcases last_append h1 with h3 | ⟨-, h4⟩
    · obtain ⟨r, -, rfl⟩ := mem_map_of_last h3; simp
    · rcases last_append h4 with h5 | ⟨-, h6⟩
      · have := T_last ver H b.txs hv hver x h5
        rcases this.1 with ⟨ho, hv1⟩ | ho | ho
        · exact ⟨by omega, fun _ => Or.inr hv1⟩
        · exact ⟨by omega, fun h => by omega⟩
        · exact ⟨by omega, fun h => by omega⟩
      · obtain ⟨m, -, rfl⟩ := mem_map_of_last h6; simp
  · obtain ⟨c, -, rfl⟩ := mem_map_of_last h2; simp

theorem lastnd_idx {P : OpSpec → Prop} (l : List OpSpec) (hl : ∀ x ∈ l.getLast?, P x) (k : Nat) (a : OpSpec)
    (h1 : l[k]? = some a) (h2 : l[k + 1]? = none) : P a := by
  apply hl
  have hlen : l.length = k + 1 := by
    have a1 := (List.getElem?_eq_some_iff.1 h1).1
    have a2 := List.getElem?_eq_none_iff.1 h2
    omega
  rw [List.getLast?_eq_getElem?, hlen]
  simpa using h1

/-- A segment's decoded version is its own transaction's; none for coinbase, matured, release. -/
theorem txVersion_dec (H : Prim) (b : Body Sig) (h r c : Nat) (a : OpSpec) (ha : (segSpecsOf H b)[r / h]? = some a) :
    decide (txVersionOf (segSpecsOf H b) h b r = some c)
      = decide (1 ≤ a.txi ∧ a.op ≠ 4 ∧ verOf b a.txi = c) := by
  unfold txVersionOf
  rw [ha]
  by_cases hc : 1 ≤ a.txi ∧ a.op ≠ 4
  · simp only [if_pos hc]
    have hle := seg_txi_le H b a (List.mem_of_getElem? ha)
    have hlt : a.txi - 1 < b.txs.length := by omega
    have ht : b.txs[a.txi - 1]? = some b.txs[a.txi - 1] := List.getElem?_eq_getElem hlt
    have hv : verOf b a.txi = b.txs[a.txi - 1].kind.version := by
      have := verOf_spec b (a.txi - 1) _ ht
      rwa [show a.txi - 1 + 1 = a.txi by omega] at this
    rw [ht, hv]
    simp [hc]
  · simp only [if_neg hc]
    have : ¬ (1 ≤ a.txi ∧ a.op ≠ 4 ∧ verOf b a.txi = c) := fun h' => hc ⟨h'.1, h'.2.1⟩
    simp [this]

theorem txSpecs_ops (H : Prim) (k : Nat) (tx : Tx Sig) :
    ∀ x ∈ txSpecs H k tx, x.op ≤ 5 ∧ (x.op = 0 ∨ x.op = 1 ∨ x.op = 3 ∨ x.op = 5) := by
  intro x hx
  unfold txSpecs at hx
  cases hkd : tx.kind with
  | spend =>
    simp only [hkd, List.append_nil, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨i, -, rfl⟩ | ⟨o, -, rfl⟩ <;> simp
  | lock a cid mc =>
    simp only [hkd, List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with (⟨i, -, rfl⟩ | ⟨o, -, rfl⟩) | rfl <;> simp
  | register cid p =>
    simp only [hkd, List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with (⟨i, -, rfl⟩ | ⟨o, -, rfl⟩) | rfl <;> simp

/-- Every operation code is at most 5, and a delete belongs to a real transaction. -/
theorem seg_ops (H : Prim) (b : Body Sig) :
    ∀ a ∈ segSpecsOf H b, a.op ≤ 5 ∧ (a.op = 0 → 1 ≤ a.txi) := by
  intro a ha
  unfold segSpecsOf opSpecs at ha
  rcases List.mem_append.1 ha with h1 | h2
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 h1; simp
  · rcases List.mem_append.1 h2 with h3 | h4
    · rcases List.mem_append.1 h3 with h5 | h6
      · obtain ⟨m, -, rfl⟩ := List.mem_map.1 h5; simp
      · obtain ⟨k, hk, hak⟩ := List.mem_flatMap.1 h6
        have hk' := List.mem_range.1 hk
        have ht : b.txs[k]? = some b.txs[k] := List.getElem?_eq_getElem hk'
        have h7 : a ∈ gk H b.txs k := hak
        rw [gk_of H b.txs k _ ht] at h7
        have := txSpecs_txi H (k + 1) _ a h7
        exact ⟨(txSpecs_ops H (k + 1) _ a h7).1, fun _ => by omega⟩
    · obtain ⟨r, -, rfl⟩ := List.mem_map.1 h4; simp

/-- Nothing after the coinbase looks like a coinbase segment. -/
theorem opSpecs_not_cb (H : Prim) (b : Body Sig) : ∀ a ∈ opSpecs H b, ¬(a.op = 1 ∧ a.txi = 0) := by
  intro a ha ⟨h1, h2⟩
  unfold opSpecs at ha
  rcases List.mem_append.1 ha with h3 | h4
  · rcases List.mem_append.1 h3 with h5 | h6
    · obtain ⟨m, -, rfl⟩ := List.mem_map.1 h5; simp at h1
    · obtain ⟨k, hk, hak⟩ := List.mem_flatMap.1 h6
      have hk' := List.mem_range.1 hk
      have ht : b.txs[k]? = some b.txs[k] := List.getElem?_eq_getElem hk'
      have h7 : a ∈ gk H b.txs k := hak
      rw [gk_of H b.txs k _ ht] at h7
      have := txSpecs_txi H (k + 1) _ a h7
      omega
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 h4; simp at h1

/-- A coinbase-like segment sits inside the coinbase block. -/
theorem seg_cb_pos (H : Prim) (b : Body Sig) (k : Nat) (a : OpSpec) (ha : (segSpecsOf H b)[k]? = some a)
    (hop : a.op = 1) (htxi : a.txi = 0) : k < b.coinbase.length := by
  unfold segSpecsOf at ha
  by_contra hk
  have hk' : (b.coinbase.map (fun c => (⟨1, 0, 0, commit H c, commit H c, 0⟩ : OpSpec))).length ≤ k := by simpa using hk
  rw [List.getElem?_append_right hk'] at ha
  exact opSpecs_not_cb H b a (List.mem_of_getElem? ha) ⟨hop, htxi⟩

theorem seg_of_block (H : Prim) (b : Body Sig) (hv : ∀ tx ∈ b.txs, TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hcb2 : b.coinbase.length ≤ 2) :
    ∃ ver : Nat → Nat,
      (∀ (k : Nat) (a b' : OpSpec), (segSpecsOf H b)[k]? = some a → (segSpecsOf H b)[k + 1]? = some b' → GR ver a b')
      ∧ (∀ (j k : Nat) (a b' : OpSpec), j ≤ k → (segSpecsOf H b)[j]? = some a → (segSpecsOf H b)[k]? = some b' →
          a.txi ≤ b'.txi)
      ∧ (∀ (k : Nat) (a : OpSpec), (segSpecsOf H b)[k]? = some a → (segSpecsOf H b)[k + 1]? = none →
          a.op ≠ 0 ∧ (a.op = 1 → a.txi = 0 ∨ ver a.txi = 1))
      ∧ (∀ (h r : Nat) (a : OpSpec), (segSpecsOf H b)[r / h]? = some a →
          decide (txVersionOf (segSpecsOf H b) h b r = some 2) = decide (1 ≤ a.txi ∧ a.op ≠ 4 ∧ ver a.txi = 2))
      ∧ (∀ (h r : Nat) (a : OpSpec), (segSpecsOf H b)[r / h]? = some a →
          decide (txVersionOf (segSpecsOf H b) h b r = some 3) = decide (1 ≤ a.txi ∧ a.op ≠ 4 ∧ ver a.txi = 3))
      ∧ (∀ (k : Nat) (a : OpSpec), (segSpecsOf H b)[k]? = some a → a.op ≤ 5 ∧ (a.op = 0 → 1 ≤ a.txi))
      ∧ (∀ (k : Nat) (a : OpSpec), (segSpecsOf H b)[k]? = some a → a.op = 1 → a.txi = 0 → k ≤ 1)
      ∧ (∀ (a : OpSpec), (segSpecsOf H b)[1]? = some a → a.op = 1 → a.txi = 0 → 2 ≤ b.coinbase.length) := by
  refine ⟨verOf b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc := chain_segSpecs (verOf b) H b hv hbr (fun k tx h => verOf_spec b k tx h)
    exact fun k a b' h1 h2 => adj_of_chain _ hc k a b' h1 h2
  · have hc := chain_segSpecs (verOf b) H b hv hbr (fun k tx h => verOf_spec b k tx h)
    exact fun j k a b' hjk h1 h2 =>
      mono_of_chain (fun x => x.txi) (fun x y hxy => hxy.2.2.2.2.1) _ hc k j a b' hjk h1 h2
  · exact fun k a h1 h2 => lastnd_idx (P := fun x => x.op ≠ 0 ∧ (x.op = 1 → x.txi = 0 ∨ verOf b x.txi = 1)) _
      (seg_last_nd (verOf b) H b hv (fun k tx h => verOf_spec b k tx h)) k a h1 h2
  · exact fun h r a ha => txVersion_dec H b h r 2 a ha
  · exact fun h r a ha => txVersion_dec H b h r 3 a ha
  · exact fun k a ha => seg_ops H b a (List.mem_of_getElem? ha)
  · exact fun k a ha hop htxi => by have := seg_cb_pos H b k a ha hop htxi; omega
  · exact fun a ha hop htxi => by have := seg_cb_pos H b 1 a ha hop htxi; omega

theorem txShape_of (tx : Tx Sig) {M : Nat} (hin : 1 ≤ tx.inputs.length)
    (hout : match tx.kind with
      | .spend => 1 ≤ tx.outputs.length ∧ tx.outputs.length ≤ M
      | .lock _ _ _ => tx.outputs.length = 1
      | .register _ _ => tx.outputs.length = 1) : TxShape tx := by
  refine ⟨hin, ?_, ?_⟩
  · cases hk : tx.kind with
    | spend => rw [hk] at hout; exact hout.1
    | lock a c m => rw [hk] at hout; omega
    | register c p => rw [hk] at hout; omega
  · cases hk : tx.kind with
    | spend => trivial
    | lock a c m => rw [hk] at hout; exact hout
    | register c p => rw [hk] at hout; exact hout

theorem txShape_of_nth {txs : List (Tx Sig)} (h : ∀ (k : Nat) (tx : Tx Sig), txs[k]? = some tx → TxShape tx) :
    ∀ tx ∈ txs, TxShape tx := by
  intro tx htx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem htx
  exact h k _ (List.getElem?_eq_getElem hk)

end Specie.Machines.SegGrammar
