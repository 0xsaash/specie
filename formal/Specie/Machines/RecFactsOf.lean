import Specie.Machines.SegGrammar
import Specie.Machines.DecodeRefinement

/-!
List facts about the segment specs of a valid block body, derived rather than assumed.

For `segSpecsOf H b`: every op code is at most 5; a placing non-coinbase output has a real tx
index (at least 1); a lock or register tail has slot 0; and every slot a path is read from is
below `CAPACITY = 2^30 = 2^(classH - 2)`.
-/

namespace Specie.Machines.RecFactsOf

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel

variable {Sig : Type}

/-- Every op code in a body's segment specs is at most 5. -/
theorem hops_of (H : Prim) (b : Body Sig) (j : Nat) (a : OpSpec) (ha : (segSpecsOf H b)[j]? = some a) : a.op ≤ 5 :=
  (Specie.Machines.SegGrammar.seg_ops H b a (List.mem_of_getElem? ha)).1

/-- A non-coinbase insert spec has a tx index of at least 1. -/
theorem hcb1_of (H : Prim) (b : Body Sig) (j : Nat) (a : OpSpec) (ha : (segSpecsOf H b)[j]? = some a)
    (hn : b.coinbase.length ≤ j) (h1 : a.op = 1) : 1 ≤ a.txi := by
  by_contra hc
  have := Specie.Machines.SegGrammar.seg_cb_pos H b j a ha h1 (by omega)
  omega

/-- A lock or register tail spec of a transaction has slot 0. -/
theorem txSpecs_slot35 (H : Prim) (k : Nat) (tx : Tx Sig) :
    ∀ x ∈ txSpecs H k tx, (x.op = 3 ∨ x.op = 5) → x.slot = 0 := by
  intro x hx h35
  unfold txSpecs at hx
  cases hkd : tx.kind with
  | spend =>
    simp only [hkd, List.append_nil, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨i, -, rfl⟩ | ⟨o, -, rfl⟩ <;> simp at h35
  | lock a cid mc =>
    simp only [hkd, List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with (⟨i, -, rfl⟩ | ⟨o, -, rfl⟩) | rfl <;> simp at h35 ⊢
  | register cid p =>
    simp only [hkd, List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with (⟨i, -, rfl⟩ | ⟨o, -, rfl⟩) | rfl <;> simp at h35 ⊢

/-- Every op-3 or op-5 spec in a body's segment specs has slot 0. -/
theorem hs35_of (H : Prim) (b : Body Sig) (j : Nat) (a : OpSpec) (ha : (segSpecsOf H b)[j]? = some a)
    (h35 : a.op = 3 ∨ a.op = 5) : a.slot = 0 := by
  have hm := List.mem_of_getElem? ha
  unfold segSpecsOf opSpecs at hm
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hm
  rcases hm with ⟨c, -, rfl⟩ | ((⟨m, -, rfl⟩ | ⟨k, hk, hak⟩) | ⟨r, -, rfl⟩)
  · simp at h35
  · simp at h35
  · cases htx : b.txs[k]? with
    | none => rw [htx] at hak; simp at hak
    | some tx => rw [htx] at hak; exact txSpecs_slot35 H (k + 1) tx a hak h35
  · simp at h35

/-- Every path-read slot is below 2^(h-2) at class height 32 (capacity 2^30). -/
theorem hcap_of (H : Prim) (b : Body Sig) (W : Specie.Machines.DecodeRefinement.BodyRanges b) (h : Nat) (hh : h = 32)
    (j : Nat) (a : OpSpec) (ha : (segSpecsOf H b)[j]? = some a) : a.slot < 2 ^ (h - 2) := by
  subst hh
  have hm := List.mem_of_getElem? ha
  unfold segSpecsOf at hm
  rcases List.mem_append.1 hm with h1 | h2
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 h1; simp
  · have := Specie.Machines.DecodeRefinement.opSpecs_slots_lt (H := H) W a h2
    norm_num; omega

end Specie.Machines.RecFactsOf
