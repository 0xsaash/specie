import Aeneas
import Wp.Funs

/-!
Specification theorems about the Aeneas translation of the coinbase prefix decoder.

Covers the prefix of `tx_wire::deserialize_producer_body_with_releases_and_witnesses_v2` as
translated from the probe crate (`wireprobe.prefix_rec`). Kani harnesses check `prefix_rec`
equivalent to the production loop, so the theorems concern the Rust, not a matching Lean decoder.
They do not relate the translation to the model's `decodeBody` (the `integration/` development
does), and they rely on the trusted models in `FunsExternal.lean`.
-/

namespace wireprobe

open Aeneas Aeneas.Std Result

private theorem spec_apply {α : Type} {m : Result α} {P : Std.WP.Post α} {v : α}
    (h : Std.WP.spec m P) (hm : m = Result.ok v) : P v := by
  rw [hm] at h
  exact (Std.WP.spec_ok v).mp h

private theorem result_ne_ok_of_div {α : Type} {v : α} : (Result.div : Result α) ≠ Result.ok v := by
  intro h
  have := congrArg Result.match h
  simp at this

private theorem result_ne_ok_of_vis {α : Type} {v : α} {e k} :
    (Result.vis e k : Result α) ≠ Result.ok v := by
  intro h
  have := congrArg Result.match h
  simp at this

private theorem a_max_ok {x : Std.U64} (h : A_MAX = Result.ok x) : x.val = 4294967295 := by
  have hspec : Std.WP.spec A_MAX (fun y : Std.U64 => y.val = 4294967295) := by
    unfold A_MAX
    step*
  have hv := spec_apply (P := fun y : Std.U64 => y.val = 4294967295) hspec h
  exact hv

private theorem mul_two_amax_fits (amax : Std.U64) (hav : amax.val = 4294967295) :
    (↑(UScalar.cast .U64 (2#usize)) : Nat) * (↑amax : Nat) ≤ UScalar.max .U64 := by
  simp [UScalar.cast_val_eq, UScalar.max_UScalarTy_U64_eq, U64.max_eq, hav]

private theorem mul_cap_val {amax i2 : Std.U64}
    (hav : amax.val = 4294967295)
    (hmul : UScalar.cast .U64 (2#usize) * amax = Result.ok i2) :
    i2.val = 2 * amax.val := by
  have hprod := mul_two_amax_fits amax hav
  have hv := spec_apply (UScalar.mul_bv_spec (x := UScalar.cast .U64 (2#usize))
    (y := amax) hprod) hmul
  have hx : (↑(UScalar.cast .U64 (2#usize)) : Nat) = 2 := by simp [UScalar.cast_val_eq]
  simpa [hx] using hv.1

/-- `MAXCB as u64 * A_MAX` succeeds and equals `2 * A_MAX`. -/
private theorem mul_two_amax_eq_ok {amax : Std.U64} (hav : amax.val = 4294967295) :
    ∃ cap : Std.U64,
      UScalar.cast .U64 (2#usize) * amax = Result.ok cap ∧
      cap.val = 2 * amax.val := by
  cases hm : (UScalar.cast .U64 (2#usize) * amax).match with
  | ok cap =>
    exact ⟨cap, Result.match.isOk.mp hm, mul_cap_val hav (Result.match.isOk.mp hm)⟩
  | div =>
    have hx : UScalar.cast .U64 (2#usize) * amax = Result.div := Result.match.isDiv.mp hm
    have hprod := mul_two_amax_fits amax hav
    have hspec := UScalar.mul_bv_spec (x := UScalar.cast .U64 (2#usize)) (y := amax) hprod
    rw [hx] at hspec
    exact (Std.WP.spec_div.mp hspec).elim
  | vis e k =>
    have hx : UScalar.cast .U64 (2#usize) * amax = Result.vis e k := Result.match.isVis.mp hm
    have hprod := mul_two_amax_fits amax hav
    have hspec := UScalar.mul_bv_spec (x := UScalar.cast .U64 (2#usize)) (y := amax) hprod
    rw [hx] at hspec
    exact (Std.WP.spec_vis e k |>.mp hspec).elim

/-- An emission above `MAXCB * A_MAX` makes `prefix_rec` return `none`. -/
theorem prefix_rec_rejects_large_emission
    (bytes : Slice Std.U8) (e amax : Std.U64) (c : Cur)
    (hread : Cur.u64 { b := bytes, i := 0#usize } = .ok (.Ok e, c))
    (hamax : A_MAX = .ok amax)
    (hbig : 2 * amax.val < e.val) :
    prefix_rec bytes = .ok none := by
  have hav := a_max_ok hamax
  obtain ⟨cap, hmul, hval⟩ := mul_two_amax_eq_ok hav
  have hnot : ¬ (e.val ≤ cap.val) := by
    rw [hval]
    exact Nat.not_le_of_gt hbig
  simp [prefix_rec, MAXCB, hread, hamax, hmul, hnot, lift, Std.bind_ok,
        core.result.Result.ok,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch]

/-- An input too short for the 8-byte emission makes `prefix_rec` return `none`. -/
theorem prefix_rec_rejects_short_emission
    (bytes : Slice Std.U8) (c : Cur)
    (hread : Cur.u64 { b := bytes, i := 0#usize } = .ok (.Err .Short, c)) :
    prefix_rec bytes = .ok none := by
  simp [prefix_rec, hread, core.result.Result.ok,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

/-- `sum_amounts` over an empty coinbase returns the accumulator. -/
theorem sum_amounts_empty (v : Slice (Std.U64 × (Std.Array Std.U8 48#usize))) (acc : Std.U128)
    (hlen : v.len = 0#usize) :
    sum_amounts v 0#usize acc = .ok acc := by
  rw [sum_amounts.eq_1]
  simp [hlen]

/-- `parse_coinbase_items` with zero items left succeeds and leaves cursor and vector unchanged. -/
theorem parse_coinbase_items_zero (c : Cur)
    (v : alloc.vec.Vec (Std.U64 × (Std.Array Std.U8 48#usize))) :
    parse_coinbase_items c 0#usize v = .ok (some (), c, v) := by
  rw [parse_coinbase_items.eq_1]
  simp

/-- An accepted body with no coinbase entries declares zero emission. -/
theorem prefix_rec_zero_coinbase_forces_zero_emission
    (bytes : Slice Std.U8) (e amax : Std.U64) (c c1 : Cur)
    (v : alloc.vec.Vec (Std.U64 × (Std.Array Std.U8 48#usize)))
    (hread : Cur.u64 { b := bytes, i := 0#usize } = .ok (.Ok e, c))
    (hamax : A_MAX = .ok amax)
    (hsmall : e.val ≤ amax.val)
    (hcount : Cur.u8 c = .ok (.Ok 0#u8, c1))
    (hacc : prefix_rec bytes = .ok (some (e, v))) :
    e.val = 0 := by
  have hav := a_max_ok hamax
  obtain ⟨cap, hmul, hval⟩ := mul_two_amax_eq_ok hav
  have hnot : ¬ (cap.val < e.val) := by
    rw [hval]
    omega
  have hempty : (alloc.vec.Vec.new (Std.U64 × (Std.Array Std.U8 48#usize))).deref.len = 0#usize := by rfl
  have hz : UScalar.cast .Usize (0#u8) = 0#usize := by
    simp [UScalar.cast]; rfl
  simp [prefix_rec, MAXCB, hread, hamax, hmul, hnot, hcount, hz, lift, Std.bind_ok,
        core.result.Result.ok,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        parse_coinbase_items_zero, sum_amounts_empty _ _ hempty] at hacc
  split at hacc
  · rename_i hg
    exact hg
  · simp at hacc

end wireprobe
