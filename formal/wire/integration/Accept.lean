import Aeneas
import FullV2W.Canon
import FullV2W.Compose

/-!
Proves accepted_shape: if the translated wire decoder accepts a block body, the body has the
shape AcceptedShape describes (emission, ceiling, count byte, coinbase contents, canonicity).
The proof peels the decoder's binds one at a time, turns proved reader specs into facts at the
observed outcome, and shows every branch that returns none contradicts acceptance.
The theorem depends on propext, Classical.choice, Quot.sound, the two field types and the five
opaque Rust functions (word_from_bytes_checked_12, parse_tx, parse_matured, parse_releases,
parse_release_witnesses); the expected set is recorded in expected_axioms.txt.
-/

namespace Specie.AeneasWire
open Aeneas Aeneas.Std Result
open specie_prover

syntax "close_none" : tactic
macro_rules
  | `(tactic| close_none) =>
    `(tactic| first
        | assumption
        | (exact absurd ‹_› (by simp))
        | simp_all only [core.result.Result.ok,
                         core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                         core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual])


private theorem u8_le_usize_max (x : Std.U8) : x.val ≤ Std.UScalar.max .Usize := by
  scalar_tac

private theorem drop_zero_usize {α : Type} (l : List α) : l.drop (0#usize).val = l := by
  simp

private theorem u64_le_u128_max (x : Std.U64) : x.val ≤ Std.UScalar.max .U128 := by
  scalar_tac

private theorem leaf_ids {A B C : Type} {a a' : A} {b b' : B} {c c' : C}
    (h : (Result.ok (some (a, b, c)) : Result (Option (A × B × C))) = .ok (some (a', b', c'))) :
    a = a' ∧ b = b' := by
  simp only [Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1, h.2.1⟩

private theorem vec_ne_nil_of_is_empty_false {T : Type} {v : alloc.vec.Vec T} {emp : Bool}
    (hemp : alloc.vec.Vec.is_empty alloc.alloc.Global v = Aeneas.Std.Result.ok emp)
    (hne : ¬ emp = true) : v.val ≠ [] := by
  simp only [alloc.vec.Vec.is_empty] at hemp
  have h := result_ok_inj hemp
  subst h
  simpa using hne

private theorem vec_nil_of_len_eq_new {T U : Type} {v : alloc.vec.Vec U}
    (h : (alloc.vec.Vec.new T).len = v.len) : v.val = [] := by
  simp only [alloc.vec.Vec.new, Aeneas.Std.alloc.vec.Vec.from_val, alloc.vec.Vec.len,
             List.length_nil] at h
  have h0 : v.val.length = 0 := by scalar_tac
  exact List.eq_nil_of_length_eq_zero h0

private theorem usize_zero_val : (0#usize).val = 0 := by
  simp

private theorem u128_zero_val : (0#u128).val = 0 := by
  simp

private theorem u8_le_255 (x : Std.U8) : x.val ≤ 255 := by
  scalar_tac

private theorem vec_deref_val {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]

private theorem drop_eq_cons_of_getElem? {α : Type} {l : List α} {i : Nat} {x : α}
    (h : l[i]? = some x) : l.drop i = x :: l.drop (i + 1) := by
  obtain ⟨hlt, hx⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hlt, hx]

private theorem a_max_val {x : Std.U64} (h : hash.A_MAX = Aeneas.Std.Result.ok x) :
    x.val = 4294967295 := by
  have hspec : Std.WP.spec hash.A_MAX (fun y => y.val = 4294967295) := by
    unfold hash.A_MAX
    step* by omega
  have hv := spec_apply hspec h
  exact hv

private theorem maxcb_val : state_machine.MAXCB.val = 2 := by
  unfold state_machine.MAXCB
  simp

/-- The translated `MAXCB as u64 * A_MAX` bind equals production's emission cap. -/
private theorem emission_cap_of_binds {maxcb64 amax cap : Std.U64}
    (hcast : lift (UScalar.cast .U64 state_machine.MAXCB) = Aeneas.Std.Result.ok maxcb64)
    (hamax : hash.A_MAX = Aeneas.Std.Result.ok amax)
    (hmul : maxcb64 * amax = Aeneas.Std.Result.ok cap) :
    cap.val = 8589934590 := by
  have hmaxcb_fits : state_machine.MAXCB.val ≤ Std.UScalar.max .U64 := by
    unfold state_machine.MAXCB
    scalar_tac
  have hcv := spec_apply
    (Std.UScalar.cast_inBounds_spec .U64 state_machine.MAXCB hmaxcb_fits) hcast
  have hav : amax.val = 4294967295 := a_max_val hamax
  have h2 : maxcb64.val = 2 := by
    rw [hcv, maxcb_val]
  have hx : (↑maxcb64 : Nat) = 2 := h2
  have hy : (↑amax : Nat) = 4294967295 := hav
  have hprod : (↑maxcb64 : Nat) * (↑amax : Nat) ≤ Std.UScalar.max .U64 := by
    rw [hx, hy, Std.UScalar.max]
    norm_num
  have hmv := spec_apply (Std.UScalar.mul_bv_spec hprod) hmul
  have hcap : (↑cap : Nat) = (↑maxcb64 : Nat) * (↑amax : Nat) := hmv.1
  have hcapv : cap.val = 2 * 4294967295 := by
    change (↑cap : Nat) = 2 * 4294967295
    rw [hcap, hx, hy]
  exact hcapv

private theorem le_of_not_gt_u64 {x y : Std.U64} (h : ¬x > y) : x.val ≤ y.val := by
  scalar_tac

private theorem eq_of_not_bne_u128 {x y : Std.U128} (h : ¬(x != y) = true) : x = y := by
  simp only [bne_iff_ne, ne_eq] at h
  exact Decidable.not_not.mp h

private theorem usize_zero_le {α : Type} (l : List α) : (0#usize).val ≤ l.length := by
  simp

private theorem contents_conjunct
    (wordOfBytes : List Std.U8 → Std.Array (p3_monty_31.monty_31.MontyField31
      p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize)
    {b : Slice Std.U8} {coinbase : alloc.vec.Vec CbPair} {n_cb : Std.Usize}
    {rest : List Std.U8} {suffix : List CbPair}
    (hpref : coinbase.val = (alloc.vec.Vec.new CbPair).val ++ suffix)
    (hlen0 : coinbase.val.length = n_cb.val)
    (hdec : decodeCoinbaseLocal wordOfBytes (1 <<< 32 - 1) n_cb.val (b.val.drop 9)
              = some (suffix.map (fun q => (q.1.val, q.2)), rest)) :
    decodeCoinbaseLocal wordOfBytes 4294967295 coinbase.val.length (b.val.drop 9)
      = some (coinbase.val.map (fun q => (q.1.val, q.2)), b.val.drop (tailStart coinbase)) := by
  have hsuf : suffix = coinbase.val := by
    rw [alloc.vec.Vec.new, Aeneas.Std.alloc.vec.Vec.from_val, List.nil_append] at hpref
    exact hpref.symm
  subst hsuf
  have hrest := decodeCoinbaseLocal_rest wordOfBytes (1 <<< 32 - 1) n_cb.val (b.val.drop 9) _ _ hdec
  have htail : b.val.drop (tailStart coinbase) = rest := by
    rw [hrest, List.drop_drop, tailStart, hlen0]
  have hamax : (1 <<< 32 - 1 : Nat) = 4294967295 := by norm_num
  rw [hlen0, htail, ← hamax]
  exact hdec

/-- If the translated decoder accepts a body, the body has the AcceptedShape described. -/
theorem accepted_shape
    (wordOf : Std.Array Std.U8 48#usize → Std.Array (p3_monty_31.monty_31.MontyField31
      p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize)
    (wordOfBytes : List Std.U8 → Std.Array (p3_monty_31.monty_31.MontyField31
      p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize)
    (hwordok : ∀ a, ∃ o, tx_wire.word_from_bytes_checked_12 a = Aeneas.Std.Result.ok o)
    (hfaith : ∀ a w, tx_wire.word_from_bytes_checked_12 a = Aeneas.Std.Result.ok (some w) →
      w = wordOf a)
    (hagree : ∀ a : Std.Array Std.U8 48#usize, wordOfBytes a.val = wordOf a)
    (b : Slice Std.U8) (hb : b.length + 56 ≤ Std.Usize.max)
    (e : Std.U64) (cb : alloc.vec.Vec CbPair) (mat : alloc.vec.Vec Std.U32)
    (txs : alloc.vec.Vec tx_wire.WireTx) (rels : alloc.vec.Vec tx_wire.WireRelease)
    (wits : alloc.vec.Vec tx_wire.WireReleaseWitness)
    (hacc : Accepts b e cb mat txs rels wits) :
    AcceptedShape wordOfBytes b e cb := by
  unfold Accepts at hacc
  rw [Result.match.isOk] at hacc
  unfold tx_wire.producer_body_v2_rec at hacc
  obtain ⟨⟨r1, c1⟩, hu64, hacc⟩ := bind_eq_ok_inv hacc
  have hval := spec_apply
    (cur_u64_both_value { b := b, i := 0#usize } (by simp; scalar_tac)) hu64
  obtain ⟨hbeq, hok | hshort⟩ := hval
  have hbeq' : c1.b = b := hbeq
  · obtain ⟨amt, hamt, hadv, hfit, hamtval⟩ := hok
    have hamt' : r1 = core.result.Result.Ok amt := hamt
    obtain ⟨opt, hopt, hA⟩ := bind_eq_ok_inv hacc
    rw [hamt'] at hopt
    simp only [core.result.Result.ok] at hopt
    obtain ⟨cflow, hcflow, hB⟩ := bind_eq_ok_inv hA
    have hoptv : opt = some amt := (result_ok_inj hopt).symm
    subst hoptv
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch] at hcflow
    have hcf : cflow = core.ops.control_flow.ControlFlow.Continue amt :=
      (result_ok_inj hcflow).symm
    subst hcf
    simp only [] at hB
    obtain ⟨maxcb64, hMaxcb, hB2⟩ := bind_eq_ok_inv hB
    obtain ⟨amax, hAmax, hB3⟩ := bind_eq_ok_inv hB2
    obtain ⟨cap, hCap, hC⟩ := bind_eq_ok_inv hB3
    by_cases hgt : amt > cap
    · simp only [hgt, ite_true] at hC
      exact absurd (result_ok_inj hC) (by simp)
    · simp only [hgt, ite_false] at hC
      obtain ⟨⟨rc, c2⟩, hu8, hD⟩ := bind_eq_ok_inv hC
      have hcnt := spec_apply (cur_u8_both_value c1 (by scalar_tac)) hu8
      obtain ⟨hcbeq, hcok | hcshort⟩ := hcnt
      · obtain ⟨nb, hnb, hnadv, hnfit, hnbyte⟩ := hcok
        have hnadv' : c2.i.val = c1.i.val + 1 := hnadv
        have hnfit' : c1.i.val + 1 ≤ c1.b.length := hnfit
        have hcbeq' : c2.b = c1.b := hcbeq
        have hnb' : rc = core.result.Result.Ok nb := hnb
        obtain ⟨opt1, hopt1, hE⟩ := bind_eq_ok_inv hD
        rw [hnb'] at hopt1
        simp only [core.result.Result.ok] at hopt1
        have hopt1v : opt1 = some nb := (result_ok_inj hopt1).symm
        subst hopt1v
        obtain ⟨cf1, hcf1, hF⟩ := bind_eq_ok_inv hE
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch] at hcf1
        have hcf1v : cf1 = core.ops.control_flow.ControlFlow.Continue nb :=
          (result_ok_inj hcf1).symm
        subst hcf1v
        simp only [] at hF
        obtain ⟨n_cb, hcast, hG⟩ := bind_eq_ok_inv hF
        obtain ⟨⟨o2, c3, coinbase⟩, hloop, hH⟩ := bind_eq_ok_inv hG
        clear hacc hA hB hB2 hB3 hC hD hE hF hG
        have hp1 : c2.b.length + 56 ≤ Std.Usize.max := by
          rw [hcbeq', hbeq']
          exact hb
        have hp2 : c2.i.val ≤ c2.b.length := by
          rw [hcbeq']
          omega
        have hp3 : (alloc.vec.Vec.new CbPair).val.length + n_cb.val ≤ Std.Usize.max := by
          simp only [alloc.vec.Vec.new, Aeneas.Std.alloc.vec.Vec.from_val, List.length_nil,
                     Nat.zero_add]
          scalar_tac
        have hcontents := dspec_apply
          (coinbase_contents wordOf wordOfBytes hwordok hfaith hagree c2 n_cb _
            ⟨hp1, hp2, hp3⟩) hloop
        cases ho2 : o2 with
        | none =>
          rw [ho2] at hH
          obtain ⟨cf2, hcf2, hJ⟩ := bind_eq_ok_inv hH
          simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch] at hcf2
          have hcf2v : cf2 = core.ops.control_flow.ControlFlow.Break none :=
            (result_ok_inj hcf2).symm
          subst hcf2v
          simp only [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
            at hJ
          exact absurd (result_ok_inj hJ) (by simp)
        | some u =>
          rw [ho2] at hH
          obtain ⟨cf2, hcf2, hI⟩ := bind_eq_ok_inv hH
          have hcf2v : cf2 = core.ops.control_flow.ControlFlow.Continue u :=
            (result_ok_inj hcf2).symm
          subst hcf2v
          simp only [] at hI
          obtain ⟨i1, hi1, hK⟩ := bind_eq_ok_inv hI
          obtain ⟨i2, hi2, hL⟩ := bind_eq_ok_inv hK
          by_cases hne : (i1 != i2) = true
          · simp only [hne, if_true] at hL
            exact absurd (result_ok_inj hL) (by simp)
          · simp only [hne, if_false] at hL
            have hgrow := dspec_apply
              (coinbase_grows c2 n_cb (alloc.vec.Vec.new CbPair)
                ⟨hwordok, hp1, hp2, hp3⟩) hloop
            have hb' : c1.b = b := hbeq
            have hi' : c1.i.val = 8 := by rw [hadv, usize_zero_val]
            have hsome : (o2, c3, coinbase).1 = some () := by rw [ho2]
            have hlen0 : coinbase.val.length = n_cb.val := by
              have hg := hgrow hsome
              rw [alloc.vec.Vec.new, Aeneas.Std.alloc.vec.Vec.from_val,
                  List.length_nil, Nat.zero_add] at hg
              exact hg
            have hnbfits := u8_le_usize_max nb
            have hnbv := spec_apply
              (Std.UScalar.cast_inBounds_spec .Usize nb hnbfits) hcast
            have hcblen : coinbase.val.length ≤ 255 := by
              rw [hlen0, hnbv]
              exact u8_le_255 nb
            have hsumv := dspec_apply (sum_coinbase coinbase.deref 0#usize 0#u128
              ⟨usize_zero_le _, by
                rw [u128_zero_val, drop_zero_usize, Nat.zero_add, vec_deref_val]
                exact sum_lt_u128 _ hcblen⟩) hi2
            have hshape : AcceptedShape wordOfBytes b amt coinbase := by
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              ·
                simpa only [drop_zero_usize] using hamtval
              ·
                have h1 := le_of_not_gt_u64 hgt
                have h2 := emission_cap_of_binds hMaxcb hAmax hCap
                omega
              ·
                refine ⟨nb, ?_, ?_⟩
                ·
                  rw [hb', hi'] at hnbyte
                  exact drop_eq_cons_of_getElem? hnbyte
                · rw [hlen0, hnbv]
              ·
                obtain ⟨rest, suffix, hpref, hdec⟩ := hcontents hsome
                have hc2b : c2.b = b := by rw [hcbeq, hb']
                have hc2i : c2.i.val = 9 := by rw [hnadv, hi']
                rw [hc2b, hc2i] at hdec
                exact contents_conjunct wordOfBytes hpref hlen0 hdec
              ·
                have heq := eq_of_not_bne_u128 hne
                have hi1v := spec_apply
                  (Std.UScalar.cast_inBounds_spec .U128 amt (by exact u64_le_u128_max amt)) hi1
                rw [← heq] at hsumv
                rw [u128_zero_val, drop_zero_usize, vec_deref_val] at hsumv
                omega
            all_goals try close_none
            simp only [Bool.false_eq_true, if_false] at hL
            obtain ⟨⟨r2, c3'⟩, hmat, hM⟩ := bind_eq_ok_inv hL
            obtain ⟨o3, ho3, hM2⟩ := bind_eq_ok_inv hM
            cases hr2 : r2 with
            | Err e2 =>
              rw [hr2] at ho3
              simp only [core.result.Result.ok] at ho3
              have ho3v : o3 = none := (result_ok_inj ho3).symm
              subst ho3v
              simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                         core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
                at hM2
              exact absurd hM2 (by simp)
            | Ok mat =>
              rw [hr2] at ho3
              simp only [core.result.Result.ok] at ho3
              have ho3v : o3 = some mat := (result_ok_inj ho3).symm
              subst ho3v
              obtain ⟨cf3, hcf3, hM3⟩ := bind_eq_ok_inv hM2
              simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch] at hcf3
              have hcf3v := result_ok_inj hcf3
              subst hcf3v
              dsimp only at hM3
              obtain ⟨⟨r3, c4⟩, hu32, hN⟩ := bind_eq_ok_inv hM3
              obtain ⟨o4, ho4, hN2⟩ := bind_eq_ok_inv hN
              cases hr3 : r3 with
              | Err e3 =>
                rw [hr3] at ho4
                simp only [core.result.Result.ok] at ho4
                have ho4v : o4 = none := (result_ok_inj ho4).symm
                subst ho4v
                simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                           core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
                  at hN2
                exact absurd hN2 (by simp)
              | Ok ntx =>
                rw [hr3] at ho4
                simp only [core.result.Result.ok] at ho4
                have ho4v : o4 = some ntx := (result_ok_inj ho4).symm
                subst ho4v
                obtain ⟨cf4, hcf4, hN3⟩ := bind_eq_ok_inv hN2
                simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch] at hcf4
                have hcf4v := result_ok_inj hcf4
                subst hcf4v
                dsimp only at hN3
                obtain ⟨ntxu, hntxu, hP⟩ := bind_eq_ok_inv hN3
                obtain ⟨⟨o5, c5, txs⟩, htxs, hP2⟩ := bind_eq_ok_inv hP
                obtain ⟨cf5, hcf5, hP3⟩ := bind_eq_ok_inv hP2
                cases ho5 : o5 with
                | none =>
                  rw [ho5] at hcf5
                  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch] at hcf5
                  have hcf5v := result_ok_inj hcf5
                  subst hcf5v
                  simp only
                    [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
                    at hP3
                  exact absurd hP3 (by simp)
                | some u5 =>
                  rw [ho5] at hcf5
                  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch] at hcf5
                  have hcf5v := result_ok_inj hcf5
                  subst hcf5v
                  by_cases hend : c5.i = b.len
                  ·
                    simp only [hend, ite_true] at hP3
                    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at hP3
                    obtain ⟨he, hcb⟩ := leaf_ids hP3
                    subst he
                    subst hcb
                    exact hshape
                  ·
                    simp only [hend, ite_false] at hP3
                    obtain ⟨⟨r4, c6⟩, hrel, hQ⟩ := bind_eq_ok_inv hP3
                    obtain ⟨o6, ho6, hQ2⟩ := bind_eq_ok_inv hQ
                    cases hr4 : r4 with
                    | Err e4 =>
                      rw [hr4] at ho6
                      simp only [core.result.Result.ok] at ho6
                      have ho6v : o6 = none := (result_ok_inj ho6).symm
                      subst ho6v
                      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                                 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
                        at hQ2
                      exact absurd hQ2 (by simp)
                    | Ok rels2 =>
                      rw [hr4] at ho6
                      simp only [core.result.Result.ok] at ho6
                      have ho6v : o6 = some rels2 := (result_ok_inj ho6).symm
                      subst ho6v
                      obtain ⟨cf6, hcf6, hQ3⟩ := bind_eq_ok_inv hQ2
                      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch] at hcf6
                      have hcf6v := result_ok_inj hcf6
                      subst hcf6v
                      dsimp only at hQ3
                      obtain ⟨emp, hemp, hR⟩ := bind_eq_ok_inv hQ3
                      by_cases hempv : emp = true
                      · simp only [hempv, ite_true] at hR
                        exact absurd hR (by simp)
                      ·
                        simp only [hempv, ite_false] at hR
                        simp only [Bool.false_eq_true, ite_false] at hR
                        by_cases hend2 : c6.i = b.len
                        ·
                          simp only [hend2, ite_true] at hR
                          have hrne := vec_ne_nil_of_is_empty_false hemp hempv
                          by_cases hcnt :
                              (alloc.vec.Vec.new tx_wire.WireReleaseWitness).len = rels2.len
                          · exact absurd (vec_nil_of_len_eq_new hcnt) hrne
                          ·
                            have hbne : ((alloc.vec.Vec.new tx_wire.WireReleaseWitness).len
                                != rels2.len) = true := bne_iff_ne.mpr hcnt
                            rw [hbne] at hR
                            exact absurd hR (by simp)
                        ·
                          simp only [hend2, ite_false] at hR
                          obtain ⟨⟨r5, c7⟩, hwit, hS⟩ := bind_eq_ok_inv hR
                          obtain ⟨o7, ho7, hS2⟩ := bind_eq_ok_inv hS
                          cases hr5 : r5 with
                          | Err e5 =>
                            rw [hr5] at ho7
                            simp only [core.result.Result.ok] at ho7
                            have ho7v : o7 = none := (result_ok_inj ho7).symm
                            subst ho7v
                            simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                                       core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
                              at hS2
                            exact absurd hS2 (by simp)
                          | Ok wits2 =>
                            rw [hr5] at ho7
                            simp only [core.result.Result.ok] at ho7
                            have ho7v : o7 = some wits2 := (result_ok_inj ho7).symm
                            subst ho7v
                            obtain ⟨cf7, hcf7, hS3⟩ := bind_eq_ok_inv hS2
                            simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch] at hcf7
                            have hcf7v := result_ok_inj hcf7
                            subst hcf7v
                            dsimp only at hS3
                            obtain ⟨emp2, hemp2, hT⟩ := bind_eq_ok_inv hS3
                            by_cases hempv2 : emp2 = true
                            · simp only [hempv2, ite_true] at hT
                              exact absurd hT (by simp)
                            · simp only [hempv2, ite_false] at hT
                              simp only [Bool.false_eq_true, ite_false] at hT
                              by_cases hwr : (wits2.len != rels2.len) = true
                              · rw [hwr] at hT
                                exact absurd hT (by simp)
                              · rw [Bool.not_eq_true] at hwr
                                rw [hwr] at hT
                                simp only [Bool.false_eq_true, ite_false] at hT
                                by_cases hcur : (c7.i != b.len) = true
                                · rw [hcur] at hT
                                  exact absurd hT (by simp)
                                · rw [Bool.not_eq_true] at hcur
                                  rw [hcur] at hT
                                  simp only [Bool.false_eq_true, ite_false] at hT
                                  obtain ⟨he, hcb⟩ := leaf_ids hT
                                  subst he
                                  subst hcb
                                  exact hshape

      ·
        obtain ⟨hcerr, hcieq, hclt⟩ := hcshort
        have hcerr' : rc = core.result.Result.Err tx_wire.TxError.Short := hcerr
        rw [hcerr'] at hD
        simp only [core.result.Result.ok,
                   core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                   core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
          at hD
        exact absurd hD (by simp)
  ·
    obtain ⟨herr, hieq, hlt⟩ := hshort
    have herr' : r1 = core.result.Result.Err tx_wire.TxError.Short := herr
    rw [herr'] at hacc
    simp only [core.result.Result.ok,
               core.option.Option.Insts.CoreOpsTry_traitTry.branch,
               core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
      at hacc
    exact absurd hacc (by simp)

end Specie.AeneasWire
