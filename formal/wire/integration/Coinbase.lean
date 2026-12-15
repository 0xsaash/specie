import Aeneas
import FullV2W.CursorPf
import FullV2W.Adm

/-!
The recursive coinbase parser.
`parse_coinbase_items_rec` is the recursive form of production's loop over the coinbase items;
boundary harnesses check the rewrite against the loop.
`parse_coinbase_items_zero` is the base case. `coinbase_grows` proves the length of the
accumulated vector and `coinbase_contents` its contents against the model's coinbase reader.
-/

namespace Specie.AeneasWire
open Aeneas Aeneas.Std Result
open specie_prover

/-- With nothing left to parse, succeeds with the cursor and vector unchanged. -/
@[step]
theorem parse_coinbase_items_zero
    (c : tx_wire.Cur)
    (v : alloc.vec.Vec (Std.U64 × (Std.Array (p3_monty_31.monty_31.MontyField31
      p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize))) :
    tx_wire.parse_coinbase_items_rec c 0#usize v
      ⦃ (res : (Option Unit) × tx_wire.Cur × (alloc.vec.Vec (Std.U64 × (Std.Array
          (p3_monty_31.monty_31.MontyField31
          p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize)))) =>
        res = (some (), c, v) ⦄ := by
  unfold tx_wire.parse_coinbase_items_rec
  step*

/-- An amount above `A_MAX` rejects, with the cursor where the amount ended. -/
theorem parse_coinbase_rejects_large_amount
    (c c1 : tx_wire.Cur) (n : Std.Usize) (hn : n ≠ 0#usize)
    (amt amax : Std.U64)
    (hread : tx_wire.Cur.u64 c = ok (.Ok amt, c1))
    (hamax : hash.A_MAX = ok amax)
    (hbig : amax.val < amt.val)
    (v : alloc.vec.Vec (Std.U64 × (Std.Array (p3_monty_31.monty_31.MontyField31
      p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize))) :
    tx_wire.parse_coinbase_items_rec c n v
      ⦃ (res : (Option Unit) × tx_wire.Cur × (alloc.vec.Vec (Std.U64 × (Std.Array
          (p3_monty_31.monty_31.MontyField31
          p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize)))) =>
        res = (none, c1, v) ⦄ := by
  unfold tx_wire.parse_coinbase_items_rec
  simp only [hn, ite_false]
  rw [hread]
  step*
  all_goals simp_all [core.result.Result.ok,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch]

/-- On success the accumulated vector grows by exactly the item count (partial correctness). -/
def CoinbaseGrows : Prop :=
    ∀ (c : tx_wire.Cur) (n : Std.Usize)
      (v : alloc.vec.Vec (Std.U64 × (Std.Array (p3_monty_31.monty_31.MontyField31
        p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize))),
    ((∀ a, ∃ o, tx_wire.word_from_bytes_checked_12 a = Aeneas.Std.Result.ok o)
      ∧ c.b.length + 56 ≤ Std.Usize.max ∧ c.i.val ≤ c.b.length
      ∧ v.val.length + n.val ≤ Std.Usize.max) →
    Std.WP.dspec (tx_wire.parse_coinbase_items_rec c n v)
      (fun res => res.1 = some () → res.2.2.val.length = v.val.length + n.val)

/-- `CoinbaseGrows` holds. -/
theorem coinbase_grows : CoinbaseGrows := by
  unfold CoinbaseGrows
  dspec_induction tx_wire.parse_coinbase_items_rec
  intro rec ih c n v hpre
  obtain ⟨hwordok, hb, hi, hroom⟩ := hpre
  simp only
  split
  · simp_all
  · step* by omega
    rcases r_post1 with ⟨amt, hamt, hcur, hfit, hamtval⟩ | ⟨herr, hieq, hlt⟩
    · simp only [hamt, core.result.Result.ok,
                 core.option.Option.Insts.CoreOpsTry_traitTry.branch]
      unfold hash.A_MAX
      step* by omega
      step* by (first | omega | exact hwordok)
      rcases r1_post1 with ⟨a, w, haval, hw1, hwadv, hwfit, hwrel⟩
        | ⟨a, haval, hwerr, hwadv, hwfit, hwnone⟩ | ⟨hwerr, hwieq⟩
      on_goal 2 =>
        try simp only [hwerr, core.result.Result.ok,
                       core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                       core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
        simp_all
      · simp only [hw1, core.result.Result.ok,
                   core.option.Option.Insts.CoreOpsTry_traitTry.branch]
        step* by (first
          | omega
          | exact hwordok
          | (apply And.intro hwordok
             refine ⟨?_, ?_, ?_⟩ <;> simp_all [List.length_append] <;> omega))
        all_goals simp_all [List.length_append]
        all_goals omega
      · simp only [hwerr, core.result.Result.ok,
                   core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                   core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
        simp_all
    · simp only [herr, core.result.Result.ok,
                 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
      simp_all


/-- The model's coinbase reader, restated over `Std.U8`. -/
def decodeCoinbaseLocal {W : Type} (wordOfBytes : List Std.U8 → W) (aMax : Nat) :
    Nat → List Std.U8 → Option (List (Nat × W) × List Std.U8)
  | 0,     bs => some ([], bs)
  | n + 1, bs =>
    if bs.length < 8 then none
    else
      let ab := bs.take 8
      if leNatU8 ab > aMax then none
      else
        let r1 := bs.drop 8
        if r1.length < 48 then none
        else
          match decodeCoinbaseLocal wordOfBytes aMax n (r1.drop 48) with
          | none => none
          | some (cs, r3) => some ((leNatU8 ab, wordOfBytes (r1.take 48)) :: cs, r3)

/-- The Rust coinbase element: a `u64` amount and a 12-limb word. -/
abbrev CbPair := Std.U64 × Std.Array (p3_monty_31.monty_31.MontyField31
  p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize

/-- The parsed pairs are those the model's coinbase reader produces (partial correctness). -/
def CoinbaseContents : Prop :=
  ∀ (wordOf : Std.Array Std.U8 48#usize → Std.Array (p3_monty_31.monty_31.MontyField31
        p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize)
    (wordOfBytes : List Std.U8 → Std.Array (p3_monty_31.monty_31.MontyField31
        p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize),
    (∀ a, ∃ o, tx_wire.word_from_bytes_checked_12 a = Aeneas.Std.Result.ok o) →
    (∀ a w, tx_wire.word_from_bytes_checked_12 a = Aeneas.Std.Result.ok (some w) →
      w = wordOf a) →
    (∀ a : Std.Array Std.U8 48#usize, wordOfBytes a.val = wordOf a) →
    ∀ (c : tx_wire.Cur) (n : Std.Usize)
      (v : alloc.vec.Vec CbPair),
      (c.b.length + 56 ≤ Std.Usize.max ∧ c.i.val ≤ c.b.length
        ∧ v.val.length + n.val ≤ Std.Usize.max) →
      Std.WP.dspec (tx_wire.parse_coinbase_items_rec c n v)
        (fun res => res.1 = some () →
          ∃ (rest : List Std.U8)
            (suffix : List CbPair),
            res.2.2.val = v.val ++ suffix
            ∧ decodeCoinbaseLocal wordOfBytes ((1 <<< 32) - 1) n.val (c.b.val.drop c.i.val)
                = some (suffix.map (fun q => (q.1.val, q.2)), rest))

/-- `CoinbaseContents` holds. -/
theorem coinbase_contents : CoinbaseContents := by
  unfold CoinbaseContents
  intro wordOf wordOfBytes hwordok hfaith hagree
  have hctx : True := trivial
  dspec_induction tx_wire.parse_coinbase_items_rec
  intro rec ih c n v hpre
  obtain ⟨hb, hi, hroom⟩ := hpre
  simp only
  split
  ·
    rw [Std.WP.dspec_ok]
    intro hok
    refine ⟨c.b.val.drop c.i.val, [], ?_, ?_⟩
    · simp
    · simp_all [decodeCoinbaseLocal]
  · step* by omega
    rcases r_post1 with ⟨amt, hamt, hcur, hfit, hamtval⟩ | ⟨herr, hieq, hlt⟩
    · simp only [hamt, core.result.Result.ok,
                 core.option.Option.Insts.CoreOpsTry_traitTry.branch]
      unfold hash.A_MAX
      step* by omega
      split
      · step* by (first | omega | exact hwordok)
        rcases r1_post1 with ⟨a, w, haval, hw1, hwadv, hwfit, hwrel⟩
          | ⟨a, haval, hwerr, hwadv, hwfit, hwnone⟩ | ⟨hwerr, hwieq⟩
        on_goal 2 =>
          try simp only [hwerr, core.result.Result.ok,
                         core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                         core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
          simp_all
        · try simp only [hw1, core.result.Result.ok,
                         core.option.Option.Insts.CoreOpsTry_traitTry.branch]
          step* by (first
            | omega
            | exact hwordok
            | (apply And.intro
               refine ⟨?_, ?_⟩ <;> simp_all [List.length_append] <;> omega))
          apply Std.WP.dspec_mono (ih _ _ _
            (by refine ⟨?_, ?_, ?_⟩ <;> simp_all [List.length_append] <;> omega))
          intro res h hok
          obtain ⟨rest, suffix, hpref, hrest⟩ := h hok
          refine ⟨rest, (amt, w) :: suffix, by simp_all [List.append_assoc], ?_⟩
          obtain ⟨m, hm⟩ : ∃ m, n.val = m + 1 := ⟨n.val - 1, by first | omega | simp_all⟩
          rw [hm]
          simp only [decodeCoinbaseLocal]
          have hw : w = wordOf a := hfaith a w hwrel
          try simp_all [List.drop_drop, List.length_drop, List.drop_append, hagree, hw, haval,
                        hamtval]
          have hsz : 4294967296 % Std.U64.size - 1 ≤ 4294967295 :=
            Nat.sub_le_of_le_add (by have := Nat.mod_le 4294967296 Std.U64.size; omega)
          refine ⟨?_, ?_, ?_, ?_⟩
          all_goals (first
            | omega
            | (rw [← haval]; exact hagree a)
            | (rw [← hamtval]; omega)
            | simp_all [List.drop_drop])
        ·
          try simp only [hwerr, core.result.Result.ok,
                         core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                         core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
          simp_all
      ·
        simp_all [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
                  Std.WP.dspec_ok]
    ·
      try simp only [herr, core.result.Result.ok,
                     core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                     core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
      simp_all


/-- A successful decode of `n` items consumes exactly `56 * n` bytes. -/
theorem decodeCoinbaseLocal_rest {W : Type} (wordOf : List Std.U8 → W) (aMax : Nat) (n : Nat) :
    ∀ (bs : List Std.U8) (items : List (Nat × W)) (rest : List Std.U8),
      decodeCoinbaseLocal wordOf aMax n bs = some (items, rest) →
      rest = bs.drop (56 * n) := by
  induction n with
  | zero =>
    intro bs items rest h
    simp only [decodeCoinbaseLocal, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.2]
  | succ n ih =>
    intro bs items rest h
    simp only [decodeCoinbaseLocal] at h
    by_cases h1 : bs.length < 8
    · simp only [h1, if_true] at h
      exact absurd h (by simp)
    by_cases h2 : leNatU8 (bs.take 8) > aMax
    · simp only [h1, h2, if_true, if_false] at h
      exact absurd h (by simp)
    by_cases h3 : (bs.drop 8).length < 48
    · simp only [h1, h2, h3, if_true, if_false] at h
      exact absurd h (by simp)
    simp only [h1, h2, h3, if_false] at h
    cases hrec : decodeCoinbaseLocal wordOf aMax n ((bs.drop 8).drop 48) with
    | none => rw [hrec] at h; exact absurd h (by simp)
    | some pr =>
      obtain ⟨cs, r3⟩ := pr
      rw [hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      have hr3 := ih _ _ _ hrec
      rw [← h.2, hr3, List.drop_drop, List.drop_drop]
      congr 1
      omega

end Specie.AeneasWire