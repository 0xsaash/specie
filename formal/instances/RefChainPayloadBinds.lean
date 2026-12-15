import Specie.Block.PayloadRootBindsOfCR

/-!
`PayloadRootBinds` for the real tip instance, derived from the bare SHA-256 premise.
`PayloadRootBinds (RefChainTxParse.Htx Qprod) decG` is the completeness instance's one
cryptographic premise. It is derived here from `Sha256CR`; the reduction form needs no hypothesis:
  payloadRootBinds_of_cr     : Sha256CR -> PayloadRootBinds (Htx Q) (decoder)
  payloadRootBinds_reduction : not PayloadRootBinds ... -> Sha256Collision
  hP3_of_cr / hP3_reduction  : the same at `Qprod`, spelled as `RefChainUniform.decG`
`Sha256CR` read as a closed statement is false (pigeonhole). It is the corpus's convention for a
cryptographic premise: a `def ... : Prop` taken as a hypothesis, never an `axiom`. The reduction is
the substantive part: the payload root fails to bind only by exhibiting a SHA-256 collision.
Scope: equal coinbase, matured slots, transactions and releases of two decoded bodies.
Proved here: a successful decode yields in-range values, no releases and no witnesses
(`decodeOfWordsTx_facts`); the transaction leaf is injective on decoded transactions
(`tx_leaf_inj`); and leaf lengths mod 4 separate transactions, coinbases and releases
(`encRaw_mod4`). `takeTx` rejects any version byte outside {1, 2, 3}, as production does.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

namespace Specie.RefChainPayloadBinds
open Specie.Protocol Specie.Machines.LockAuth Specie.CV2 Specie.CV2.Inst Specie.Block.BodyWireDecode Specie.RefChainTxParse Specie.HP3

theorem leNat_lt : ∀ bs : BodyBytes, leNat bs < 256 ^ bs.length
  | [] => by simp [leNat]
  | b :: t => by
    have h := leNat_lt t
    have hb := b.toNat_lt
    simp only [leNat, List.length_cons, Nat.pow_succ]
    omega

theorem take?_len {n : Nat} {bs x r : BodyBytes} (h : take? n bs = some (x, r)) : x.length = n := by
  unfold take? at h
  split at h
  · simp at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp; omega

theorem takeLE_lt {n : Nat} {bs : BodyBytes} {v : Nat} {r : BodyBytes} (h : takeLE n bs = some (v, r)) :
    v < 256 ^ n := by
  unfold takeLE at h
  rcases hh : take? n bs with _ | ⟨b, r'⟩
  · simp [hh] at h
  · simp only [hh, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    have := leNat_lt b
    rwa [take?_len hh] at this

theorem takeW_ok {bs : BodyBytes} {w : Word} {r : BodyBytes} (h : takeW bs = some (w, r)) : LimbsU32 w := by
  unfold takeW at h
  rcases hh : take? 48 bs with _ | ⟨b, r'⟩
  · simp [hh] at h
  · simp only [hh, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    intro i
    refine ⟨by simp [Specie.RefChainPrim.wordOf48], ?_⟩
    have h1 := leNat_lt ((b.drop (4 * i.val)).take 4)
    have h2 : ((b.drop (4 * i.val)).take 4).length ≤ 4 := by simp
    have h3 : 256 ^ ((b.drop (4 * i.val)).take 4).length ≤ 256 ^ 4 := Nat.pow_le_pow_right (by omega) h2
    simp only [Specie.RefChainPrim.wordOf48]
    have : leNat ((b.drop (4 * i.val)).take 4) < 4294967296 := by
      have : (256:Nat) ^ 4 = 4294967296 := by norm_num
      omega
    exact_mod_cast this

theorem takeWs_ok : ∀ (n : Nat) {bs : BodyBytes} {ws : List Word} {r : BodyBytes},
    takeWs n bs = some (ws, r) → ws.length = n ∧ ∀ w ∈ ws, LimbsU32 w
  | 0, bs, ws, r, h => by
    simp only [takeWs, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  | n + 1, bs, ws, r, h => by
    unfold takeWs at h
    rcases h1 : takeW bs with _ | ⟨w, r1⟩
    · simp [h1] at h
    · rcases h2 : takeWs n r1 with _ | ⟨ws', r2⟩
      · simp [h1, h2] at h
      · simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        obtain ⟨l, a⟩ := takeWs_ok n h2
        refine ⟨by simp [l], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact takeW_ok h1
        · exact a x hx

theorem takeU32s_ok : ∀ (n : Nat) {bs : BodyBytes} {vs : List Nat} {r : BodyBytes},
    takeU32s n bs = some (vs, r) → vs.length = n ∧ ∀ v ∈ vs, v < 4294967296
  | 0, bs, vs, r, h => by
    simp only [takeU32s, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  | n + 1, bs, vs, r, h => by
    unfold takeU32s at h
    rcases h1 : takeLE 4 bs with _ | ⟨v, r1⟩
    · simp [h1] at h
    · rcases h2 : takeU32s n r1 with _ | ⟨vs', r2⟩
      · simp [h1, h2] at h
      · simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        obtain ⟨l, a⟩ := takeU32s_ok n h2
        refine ⟨by simp [l], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · have := takeLE_lt h1; norm_num at this; exact this
        · exact a x hx

/-- A parsed matured-slot section has a 4-byte count and `u32`-ranged slots. -/
theorem takeSlots_ok : ∀ (n : Nat) {bs : BodyBytes} {ss : List Nat} {r : BodyBytes},
    Specie.RefChainPrim.takeSlots n bs = some (ss, r) → ss.length = n ∧ ∀ s ∈ ss, s < 4294967296
  | 0, bs, ss, r, h => by
    simp only [Specie.RefChainPrim.takeSlots, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  | n + 1, bs, ss, r, h => by
    unfold Specie.RefChainPrim.takeSlots at h
    rcases h1 : take? 4 bs with _ | ⟨sb, r1⟩
    · simp [h1] at h
    · rcases h2 : Specie.RefChainPrim.takeSlots n r1 with _ | ⟨ss', r2⟩
      · simp [h1, h2] at h
      · simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        obtain ⟨l, a⟩ := takeSlots_ok n h2
        refine ⟨by simp [l], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · have hlt := leNat_lt sb
          rw [take?_len h1] at hlt
          have h4 : (256:Nat) ^ 4 = 4294967296 := by norm_num
          omega
        · exact a x hx


/-- The facts a parsed signature has: exact list lengths and `u32` ranges. -/
structure SigOK (sg : RawSig) : Prop where
  sigma_len : sg.sigma.length = 133
  sigma_w : ∀ w ∈ sg.sigma, LimbsU32 w
  kp_len : sg.kp.length = 5
  kp_r : ∀ v ∈ sg.kp, v < 4294967296
  auth_len : sg.auth.length = 16
  auth_w : ∀ w ∈ sg.auth, LimbsU32 w
  li_r : sg.leafIndex < 4294967296
  kpx_len : sg.kpx.length = 4
  kpx_r : ∀ v ∈ sg.kpx, v < 4294967296

theorem takeSig_ok {bs : BodyBytes} {sg : RawSig} {r : BodyBytes} (h : takeSig bs = some (sg, r)) : SigOK sg := by
  unfold takeSig at h
  rcases h1 : takeWs 133 bs with _ | ⟨a1, r1⟩
  · simp [h1] at h
  rcases h2 : takeU32s 5 r1 with _ | ⟨a2, r2⟩
  · simp [h1, h2] at h
  rcases h3 : takeWs 16 r2 with _ | ⟨a3, r3⟩
  · simp [h1, h2, h3] at h
  rcases h4 : takeLE 4 r3 with _ | ⟨a4, r4⟩
  · simp [h1, h2, h3, h4] at h
  rcases h5 : takeU32s 4 r4 with _ | ⟨a5, r5⟩
  · simp [h1, h2, h3, h4, h5] at h
  simp only [h1, h2, h3, h4, h5, Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.1]
  obtain ⟨l1, w1⟩ := takeWs_ok _ h1
  obtain ⟨l2, w2⟩ := takeU32s_ok _ h2
  obtain ⟨l3, w3⟩ := takeWs_ok _ h3
  obtain ⟨l5, w5⟩ := takeU32s_ok _ h5
  have := takeLE_lt h4
  norm_num at this
  exact ⟨l1, w1, l2, w2, l3, w3, this, l5, w5⟩

/-- Range validity of a parsed input record. -/
def InOK (i : Int × Word × Word × Nat × RawSig) : Prop :=
  0 ≤ i.1 ∧ i.1 < 18446744073709551616 ∧ LimbsU32 i.2.1 ∧ LimbsU32 i.2.2.1 ∧ i.2.2.2.1 < 4294967296
    ∧ SigOK i.2.2.2.2

def OutOK (o : Int × Word × Word × Nat) : Prop :=
  0 ≤ o.1 ∧ o.1 < 18446744073709551616 ∧ LimbsU32 o.2.1 ∧ LimbsU32 o.2.2.1 ∧ o.2.2.2 < 4294967296

theorem takeInput_ok {bs : BodyBytes} {i : Int × Word × Word × Nat × RawSig} {r : BodyBytes}
    (h : takeInput bs = some (i, r)) : InOK i := by
  unfold takeInput at h
  rcases h1 : takeLE 8 bs with _ | ⟨amt, r1⟩
  · simp [h1] at h
  rcases h2 : takeW r1 with _ | ⟨own, r2⟩
  · simp [h1, h2] at h
  rcases h3 : takeW r2 with _ | ⟨slt, r3⟩
  · simp [h1, h2, h3] at h
  rcases h4 : takeLE 4 r3 with _ | ⟨idx, r4⟩
  · simp [h1, h2, h3, h4] at h
  rcases h5 : takeLE 4 r4 with _ | ⟨slen, r5⟩
  · simp [h1, h2, h3, h4, h5] at h
  by_cases hs : slen ≠ 7192
  · simp [h1, h2, h3, h4, h5, hs] at h
  rcases h6 : takeSig r5 with _ | ⟨sg, r6⟩
  · simp [h1, h2, h3, h4, h5, hs, h6] at h
  simp only [h1, h2, h3, h4, h5, hs, h6, Option.some.injEq, Prod.mk.injEq,
    if_false] at h
  rw [← h.1]
  have a1 := takeLE_lt h1
  have a4 := takeLE_lt h4
  norm_num at a1 a4
  refine ⟨by simp, ?_, takeW_ok h2, takeW_ok h3, a4, takeSig_ok h6⟩
  show (amt : Int) < 18446744073709551616
  exact_mod_cast a1

theorem takeOutput_ok {bs : BodyBytes} {o : Int × Word × Word × Nat} {r : BodyBytes}
    (h : takeOutput bs = some (o, r)) : OutOK o := by
  unfold takeOutput at h
  rcases h1 : takeLE 8 bs with _ | ⟨amt, r1⟩
  · simp [h1] at h
  rcases h2 : takeW r1 with _ | ⟨own, r2⟩
  · simp [h1, h2] at h
  rcases h3 : takeW r2 with _ | ⟨slt, r3⟩
  · simp [h1, h2, h3] at h
  rcases h4 : takeLE 4 r3 with _ | ⟨idx, r4⟩
  · simp [h1, h2, h3, h4] at h
  simp only [h1, h2, h3, h4, Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.1]
  have a1 := takeLE_lt h1
  have a4 := takeLE_lt h4
  norm_num at a1 a4
  refine ⟨by simp, ?_, takeW_ok h2, takeW_ok h3, a4⟩
  show (amt : Int) < 18446744073709551616
  exact_mod_cast a1

theorem takeInputs_ok : ∀ (n : Nat) {bs : BodyBytes} {is : List (Int × Word × Word × Nat × RawSig)} {r : BodyBytes},
    takeInputs n bs = some (is, r) → is.length = n ∧ ∀ i ∈ is, InOK i
  | 0, bs, is, r, h => by
    simp only [takeInputs, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  | n + 1, bs, is, r, h => by
    unfold takeInputs at h
    rcases h1 : takeInput bs with _ | ⟨i, r1⟩
    · simp [h1] at h
    · rcases h2 : takeInputs n r1 with _ | ⟨is', r2⟩
      · simp [h1, h2] at h
      · simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        obtain ⟨l, a⟩ := takeInputs_ok n h2
        refine ⟨by simp [l], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact takeInput_ok h1
        · exact a x hx

theorem takeOutputs_ok : ∀ (n : Nat) {bs : BodyBytes} {os : List (Int × Word × Word × Nat)} {r : BodyBytes},
    takeOutputs n bs = some (os, r) → os.length = n ∧ ∀ o ∈ os, OutOK o
  | 0, bs, os, r, h => by
    simp only [takeOutputs, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  | n + 1, bs, os, r, h => by
    unfold takeOutputs at h
    rcases h1 : takeOutput bs with _ | ⟨o, r1⟩
    · simp [h1] at h
    · rcases h2 : takeOutputs n r1 with _ | ⟨os', r2⟩
      · simp [h1, h2] at h
      · simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        obtain ⟨l, a⟩ := takeOutputs_ok n h2
        refine ⟨by simp [l], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact takeOutput_ok h1
        · exact a x hx


structure RawOK (t : RawTx) : Prop where
  nin : t.inputs.length < 256
  nout : t.outputs.length < 256
  fee : 0 ≤ t.feeMax ∧ t.feeMax < 18446744073709551616
  exp : 0 ≤ t.expiry ∧ t.expiry < 18446744073709551616
  ins : ∀ i ∈ t.inputs, InOK i
  outs : ∀ o ∈ t.outputs, OutOK o
  lw : ∀ w ∈ t.lockWords, LimbsU32 w
  rw_ : ∀ w ∈ t.regWords, LimbsU32 w
  ls0 : t.lockScalars.getD 0 0 < 18446744073709551616
  ls1 : t.lockScalars.getD 1 0 < 4294967296
  rs0 : t.regScalars.getD 0 0 < 4294967296
  rs1 : t.regScalars.getD 1 0 < 4294967296

theorem getD_nat_lt {l : List Nat} {N : Nat} (hN : 0 < N) (h : ∀ v ∈ l, v < N) (i : Nat) : l.getD i 0 < N := by
  rw [List.getD_eq_getElem?_getD]
  rcases hh : l[i]? with _ | v
  · simpa using hN
  · simpa using h v (List.mem_of_getElem? hh)

theorem getD_word_u32 {l : List Word} (h : ∀ w ∈ l, LimbsU32 w) (i : Nat) : LimbsU32 (l.getD i ZERO) := by
  rw [List.getD_eq_getElem?_getD]
  rcases hh : l[i]? with _ | v
  · intro j; simp [ZERO]
  · simpa using h v (List.mem_of_getElem? hh)

theorem tx_tail {ver nin nout fee exp : Nat} {vws : List Word} {vsc : List Nat} {r6 : BodyBytes}
    {t : RawTx} {r : BodyBytes}
    (hnin : nin < 256) (hnout : nout < 256) (afee : fee < 18446744073709551616) (aexp : exp < 18446744073709551616)
    (hw : ∀ w ∈ vws, LimbsU32 w)
    (hA : ver = 2 → vsc.getD 0 0 < 18446744073709551616 ∧ vsc.getD 1 0 < 4294967296)
    (hB : ver = 3 → vsc.getD 0 0 < 4294967296 ∧ vsc.getD 1 0 < 4294967296)
    (h : (match takeInputs nin r6 with
      | none => none
      | some (ins, r7) =>
        match takeOutputs nout r7 with
        | none => none
        | some (outs, r8) =>
          some
            (({ version := ver, feeMax := (fee : Int), expiry := (exp : Int), inputs := ins, outputs := outs,
                lockWords := if ver = 2 then vws else [], lockScalars := if ver = 2 then vsc else [],
                regWords := if ver = 3 then vws else [], regScalars := if ver = 3 then vsc else [] } : RawTx), r8)) =
      some (t, r)) : RawOK t := by
  rcases h1 : takeInputs nin r6 with _ | ⟨ins, r7⟩
  · simp [h1] at h
  rcases h2 : takeOutputs nout r7 with _ | ⟨outs, r8⟩
  · simp [h1, h2] at h
  simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.1]
  obtain ⟨l1, a1⟩ := takeInputs_ok _ h1
  obtain ⟨l2, a2⟩ := takeOutputs_ok _ h2
  refine ⟨by simpa [l1] using hnin, by simpa [l2] using hnout, ⟨by simp, by show (fee : Int) < _; exact_mod_cast afee⟩,
    ⟨by simp, by show (exp : Int) < _; exact_mod_cast aexp⟩, a1, a2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw'
    by_cases hv : ver = 2
    · simp only [hv, if_true] at hw'; exact hw w hw'
    · simp [hv] at hw'
  · intro w hw'
    by_cases hv : ver = 3
    · simp only [hv, if_true] at hw'; exact hw w hw'
    · simp [hv] at hw'
  · by_cases hv : ver = 2
    · simp only [hv, if_true]; exact (hA hv).1
    · simp [hv]
  · by_cases hv : ver = 2
    · simp only [hv, if_true]; exact (hA hv).2
    · simp [hv]
  · by_cases hv : ver = 3
    · simp only [hv, if_true]; exact (hB hv).1
    · simp [hv]
  · by_cases hv : ver = 3
    · simp only [hv, if_true]; exact (hB hv).2
    · simp [hv]

theorem takeTxRaw_ok {bs : BodyBytes} {t : RawTx} {r : BodyBytes}
    (h : takeTxRaw bs = some (t, r)) : RawOK t := by
  unfold takeTxRaw at h
  rcases h1 : takeLE 1 bs with _ | ⟨ver, r1⟩
  · simp [h1] at h
  rcases h2 : takeLE 1 r1 with _ | ⟨nin, r2⟩
  · simp [h1, h2] at h
  rcases h3 : takeLE 1 r2 with _ | ⟨nout, r3⟩
  · simp [h1, h2, h3] at h
  rcases h4 : takeLE 8 r3 with _ | ⟨fee, r4⟩
  · simp [h1, h2, h3, h4] at h
  rcases h5 : takeLE 8 r4 with _ | ⟨exp, r5⟩
  · simp [h1, h2, h3, h4, h5] at h
  simp only [h1, h2, h3, h4, h5] at h
  have afee := takeLE_lt h4
  have aexp := takeLE_lt h5
  have anin := takeLE_lt h2
  have anout := takeLE_lt h3
  norm_num at afee aexp anin anout
  by_cases hv2 : ver = 2
  · simp only [hv2, if_true] at h
    rcases m1 : takeW r5 with _ | ⟨cid, s1⟩
    · simp [m1] at h
    rcases m2 : takeLE 8 s1 with _ | ⟨alock, s2⟩
    · simp [m1, m2] at h
    rcases m3 : takeLE 4 s2 with _ | ⟨tok, s3⟩
    · simp [m1, m2, m3] at h
    rcases m4 : takeWs 2 s3 with _ | ⟨dn, s4⟩
    · simp [m1, m2, m3, m4] at h
    simp only [m1, m2, m3, m4] at h
    have a2 := takeLE_lt m2
    have a3 := takeLE_lt m3
    norm_num at a2 a3
    obtain ⟨ld, wd⟩ := takeWs_ok _ m4
    refine tx_tail anin anout afee aexp ?_ ?_ (fun hh => by omega) h
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact takeW_ok m1
      · exact wd w hw
    · intro _; simp [a2, a3]
  · rw [if_neg hv2] at h
    by_cases hv3 : ver = 3
    · simp only [hv3, if_true] at h
      rcases m1 : takeWs 4 r5 with _ | ⟨ws, s1⟩
      · simp [m1] at h
      rcases m2 : takeU32s 2 s1 with _ | ⟨sc, s2⟩
      · simp [m1, m2] at h
      simp only [m1, m2] at h
      obtain ⟨lw, ww⟩ := takeWs_ok _ m1
      obtain ⟨ls, ws2⟩ := takeU32s_ok _ m2
      refine tx_tail anin anout afee aexp ww (fun hh => by omega) ?_ h
      intro _
      exact ⟨getD_nat_lt (by norm_num) ws2 0, getD_nat_lt (by norm_num) ws2 1⟩
    · rw [if_neg hv3] at h
      refine tx_tail (vws := []) (vsc := []) (t := t) (r := r) (ver := ver) (fee := fee) (exp := exp) anin anout afee aexp (by simp) (fun hh => absurd hh hv2) (fun hh => absurd hh hv3) h (r6 := r5)


/-- `takeTx` only filters `takeTxRaw`'s result, so range validity carries over. -/
theorem takeTx_ok {bs : BodyBytes} {t : RawTx} {r : BodyBytes}
    (h : takeTx bs = some (t, r)) : RawOK t := by
  unfold takeTx at h
  rcases h0 : takeTxRaw bs with _ | ⟨t', r'⟩
  · simp only [h0] at h
    exact absurd h (by simp)
  · simp only [h0] at h
    by_cases hv : t'.version = 1 ∨ t'.version = 2 ∨ t'.version = 3
    · rw [if_pos hv] at h
      obtain ⟨ht, -⟩ : t' = t ∧ r' = r := by simpa using h
      exact ht ▸ takeTxRaw_ok h0
    · rw [if_neg hv] at h
      exact absurd h (by simp)

theorem takeTxs_ok : ∀ (n : Nat) {bs : BodyBytes} {ts : List RawTx} {r : BodyBytes},
    takeTxs n bs = some (ts, r) → ∀ t ∈ ts, RawOK t
  | 0, bs, ts, r, h => by
    simp only [takeTxs, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  | n + 1, bs, ts, r, h => by
    unfold takeTxs at h
    rcases h1 : takeTx bs with _ | ⟨t, r1⟩
    · simp [h1] at h
    · rcases h2 : takeTxs n r1 with _ | ⟨ts', r2⟩
      · simp [h1, h2] at h
      · simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        have a := takeTxs_ok n h2
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact takeTx_ok h1
        · exact a x hx

theorem midDecTx_ok {Q : Params} {H : Prim} {bs : BodyBytes} {ms : List Nat}
    {txs : List (Tx Specie.Protocol.SigVerifyInst.SigWitness)} {r : BodyBytes}
    (h : midDecTx Q H bs = some ((ms, txs), r)) : ∀ t ∈ txs, ∃ raw, RawOK raw ∧ t = txOf Q H raw := by
  unfold midDecTx at h
  rcases h1 : midDecTxRaw bs with _ | ⟨⟨ms', ts⟩, r'⟩
  · simp [h1] at h
  · simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨-, ht⟩, -⟩ := h
    unfold midDecTxRaw at h1
    rcases a1 : take? 4 bs with _ | ⟨mb, r1⟩
    · simp [a1] at h1
    rcases a2 : Specie.RefChainPrim.takeSlots (leNat mb) r1 with _ | ⟨ms2, r2⟩
    · simp [a1, a2] at h1
    rcases a3 : take? 4 r2 with _ | ⟨tb, r3⟩
    · simp [a1, a2, a3] at h1
    rcases a4 : takeTxs (leNat tb) r3 with _ | ⟨ts2, r4⟩
    · simp [a1, a2, a3, a4] at h1
    simp only [a1, a2, a3, a4, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨⟨-, hts⟩, -⟩ := h1
    rw [← hts] at ht
    intro t htm
    rw [← ht] at htm
    obtain ⟨raw, hr, rfl⟩ := List.mem_map.mp htm
    exact ⟨raw, takeTxs_ok _ a4 raw hr, rfl⟩

/-- The parsed matured slot list is short and every slot is `u32`-ranged. -/
theorem midDecTx_mat_ok {Q : Params} {H : Prim} {bs : BodyBytes} {ms : List Nat}
    {txs : List (Tx Specie.Protocol.SigVerifyInst.SigWitness)} {r : BodyBytes}
    (h : midDecTx Q H bs = some ((ms, txs), r)) :
    ms.length < 4294967296 ∧ ∀ s ∈ ms, s < 4294967296 := by
  unfold midDecTx at h
  rcases h1 : midDecTxRaw bs with _ | ⟨⟨ms', ts⟩, r'⟩
  · simp [h1] at h
  · simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨hm, -⟩, -⟩ := h
    unfold midDecTxRaw at h1
    rcases a1 : take? 4 bs with _ | ⟨mb, r1⟩
    · simp [a1] at h1
    rcases a2 : Specie.RefChainPrim.takeSlots (leNat mb) r1 with _ | ⟨ms2, r2⟩
    · simp [a1, a2] at h1
    rcases a3 : take? 4 r2 with _ | ⟨tb, r3⟩
    · simp [a1, a2, a3] at h1
    rcases a4 : takeTxs (leNat tb) r3 with _ | ⟨ts2, r4⟩
    · simp [a1, a2, a3, a4] at h1
    simp only [a1, a2, a3, a4, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨⟨hms, -⟩, -⟩ := h1
    rw [← hm, ← hms]
    obtain ⟨hl, ha⟩ := takeSlots_ok _ a2
    refine ⟨?_, ha⟩
    rw [hl]
    have hlt := leNat_lt mb
    rw [take?_len a1] at hlt
    have h4 : (256:Nat) ^ 4 = 4294967296 := by norm_num
    omega


theorem wordOf48_u32 (b : BodyBytes) : LimbsU32 (Specie.RefChainPrim.wordOf48 b) := by
  intro i
  refine ⟨by simp [Specie.RefChainPrim.wordOf48], ?_⟩
  have h1 := leNat_lt ((b.drop (4 * i.val)).take 4)
  have h2 : ((b.drop (4 * i.val)).take 4).length ≤ 4 := by simp
  have h3 : 256 ^ ((b.drop (4 * i.val)).take 4).length ≤ 256 ^ 4 := Nat.pow_le_pow_right (by omega) h2
  simp only [Specie.RefChainPrim.wordOf48]
  have : leNat ((b.drop (4 * i.val)).take 4) < 4294967296 := by
    have : (256:Nat) ^ 4 = 4294967296 := by norm_num
    omega
  exact_mod_cast this

theorem decodeCoinbase_ok (aMax : Nat) : ∀ (n : Nat) {bs : BodyBytes} {cs : List (Int × Word)} {r : BodyBytes},
    decodeCoinbase Specie.RefChainPrim.wordOf48 aMax n bs = some (cs, r) →
      cs.length = n ∧ ∀ c ∈ cs, 0 ≤ c.1 ∧ c.1 ≤ (aMax : Int) ∧ LimbsU32 c.2
  | 0, bs, cs, r, h => by
    simp only [decodeCoinbase, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  | n + 1, bs, cs, r, h => by
    unfold decodeCoinbase at h
    rcases h1 : take? 8 bs with _ | ⟨ab, r1⟩
    · simp [h1] at h
    by_cases hg : leNat ab > aMax
    · simp [h1, hg] at h
    rcases h2 : take? 48 r1 with _ | ⟨ob, r2⟩
    · simp [h1, hg, h2] at h
    rcases h3 : decodeCoinbase Specie.RefChainPrim.wordOf48 aMax n r2 with _ | ⟨cs', r3⟩
    · simp [h1, hg, h2, h3] at h
    simp only [h1, hg, h2, h3, Option.some.injEq, Prod.mk.injEq, if_false] at h
    rw [← h.1]
    obtain ⟨l, a⟩ := decodeCoinbase_ok aMax n h3
    refine ⟨by simp [l], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨by simp, ?_, wordOf48_u32 _⟩
      show ((leNat ab : Nat) : Int) ≤ (aMax : Int)
      exact_mod_cast (by omega : leNat ab ≤ aMax)
    · exact a x hx

theorem decodeBody_cb {Sig : Type} {aMax : Nat} {tail : BodyBytes → Option (TailDecoded Sig × BodyBytes)}
    {bs : BodyBytes} {d : Decoded Sig} {rest : BodyBytes}
    (h : decodeBody Specie.RefChainPrim.wordOf48 aMax tail bs = some (d, rest)) :
    d.coinbase.length < 256 ∧ ∀ c ∈ d.coinbase, 0 ≤ c.1 ∧ c.1 ≤ (aMax : Int) ∧ LimbsU32 c.2 := by
  unfold decodeBody at h
  rcases ht : take? 8 bs with _ | ⟨eb, r1⟩
  · simp [ht] at h
  by_cases he : leNat eb > emissionCap aMax
  · simp [ht, he] at h
  simp only [ht, if_neg he] at h
  rcases hn : take? 1 r1 with _ | ⟨nb, r2⟩
  · simp [hn] at h
  simp only [hn] at h
  rcases hc : decodeCoinbase Specie.RefChainPrim.wordOf48 aMax (leNat nb) r2 with _ | ⟨cb, r3⟩
  · simp [hc] at h
  simp only [hc] at h
  by_cases hs : (leNat eb : Int) ≠ (cb.map (·.1)).sum
  · simp [if_pos hs] at h
  simp only [if_neg hs] at h
  rcases htl : tail r3 with _ | ⟨td, r4⟩
  · simp [htl] at h
  simp only [htl, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨l, a⟩ := decodeCoinbase_ok aMax _ hc
  have hnb := leNat_lt nb
  rw [take?_len hn] at hnb
  have hd : d.coinbase = cb := by rw [← h.1]
  rw [hd]
  refine ⟨by omega, a⟩


theorem sectionOpt_none_nil {α : Type} {bs r2 : BodyBytes} {rs : List α}
    (h : sectionOpt (fun _ : BodyBytes => (none : Option (List α × BodyBytes))) bs = some (rs, r2)) : rs = [] := by
  unfold sectionOpt at h
  by_cases he : bs.isEmpty
  · simp only [he, if_true, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  · simp [he] at h

/-- What a successful `decodeOfWordsTx` delivers, unpacked. -/
theorem decodeOfWordsTx_facts {Q : Params} {Hb : Prim} {ws : List Word}
    {d : Decoded Specie.Protocol.SigVerifyInst.SigWitness} (h : decodeOfWordsTx Q Hb ws = some d) :
    d.coinbase.length < 256
    ∧ (∀ c ∈ d.coinbase, 0 ≤ c.1 ∧ c.1 < 18446744073709551616 ∧ LimbsU32 c.2)
    ∧ d.releases = [] ∧ d.witnesses = []
    ∧ d.maturedSlots.length < 4294967296 ∧ (∀ s ∈ d.maturedSlots, s < 4294967296)
    ∧ ∀ t ∈ d.txs, ∃ raw, RawOK raw ∧ t = txOf Q Hb raw := by
  unfold decodeOfWordsTx at h
  rcases hb : Specie.RefChainPrim.bytesOfWords? ws with _ | bs
  · simp [hb] at h
  simp only [hb, Option.bind_some] at h
  unfold decodeFixtureTx decodeBodyExact decodeBodyFull at h
  rcases hd : decodeBody Specie.RefChainPrim.wordOf48 4294967295
      (fullTail (midDecTx Q Hb) (fun _ => none) (fun _ => none)) bs with _ | ⟨d', rest⟩
  · simp [hd] at h
  rw [hd] at h
  rcases rest with _ | ⟨x, xs⟩
  · simp only [Option.some.injEq] at h
    subst h
    obtain ⟨c1, c2⟩ := decodeBody_cb hd
    obtain ⟨r3, td, hf, e1, e2, e3, e4⟩ := decodeBody_tail_fields hd
    unfold fullTail at hf
    rcases m : midDecTx Q Hb r3 with _ | ⟨⟨ms, txs⟩, r1⟩
    · simp [m] at hf
    simp only [m] at hf
    rcases s1 : sectionOpt (fun _ : BodyBytes => (none : Option (List Release × BodyBytes))) r1 with _ | ⟨rs, r2⟩
    · simp [s1] at hf
    simp only [s1] at hf
    rcases s2 : sectionOpt (fun _ : BodyBytes => (none : Option (List WireWitness × BodyBytes))) r2 with _ | ⟨wsx, r5⟩
    · simp [s2] at hf
    simp only [s2] at hf
    have hrs := sectionOpt_none_nil s1
    have hws := sectionOpt_none_nil s2
    subst hrs hws
    simp only [List.length_nil, ne_eq, not_true_eq_false, if_false, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨htd, -⟩ := hf
    subst htd
    refine ⟨c1, ?_, by rw [e3], by rw [e4], ?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨a, b, w⟩ := c2 c hc
      exact ⟨a, by have : c.1 ≤ 4294967295 := b; omega, w⟩
    · rw [e1]
      exact (midDecTx_mat_ok m).1
    · rw [e1]
      exact (midDecTx_mat_ok m).2
    · rw [e2]
      exact midDecTx_ok m
  · simp at h



theorem leBytesN_length (n x : Nat) : (leBytesN n x).length = n := by simp [leBytesN]

theorem leBytesN_lt (n x : Nat) : ∀ b ∈ leBytesN n x, b < 256 := by
  intro b hb
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
  exact Nat.mod_lt _ (by norm_num)

theorem leBytesN_succ (n x : Nat) : leBytesN (n + 1) x = (x % 256) :: leBytesN n (x / 256) := by
  unfold leBytesN
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Function.comp_def, Nat.pow_zero, Nat.div_one, Nat.pow_succ]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem leBytesN_inj : ∀ (n : Nat) (x y : Nat), x < 256 ^ n → y < 256 ^ n →
    leBytesN n x = leBytesN n y → x = y
  | 0, x, y, hx, hy, _ => by simp at hx hy; omega
  | n + 1, x, y, hx, hy, h => by
    rw [leBytesN_succ, leBytesN_succ] at h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    have := leBytesN_inj n (x / 256) (y / 256) (by rw [Nat.pow_succ] at hx; omega)
      (by rw [Nat.pow_succ] at hy; omega) h2
    omega

theorem wBytes_length (w : Word) : (wBytes w).length = 48 := by simp [wBytes, Specie.Block.PowHeaderRel.rootBytes48]

theorem wBytes_lt (w : Word) : ∀ b ∈ wBytes w, b < 256 := by
  intro b hb
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
  exact Nat.mod_lt _ (by norm_num)

theorem wBytes_inj {w w' : Word} (hw : LimbsU32 w) (hw' : LimbsU32 w') (h : wBytes w = wBytes w') : w = w' := by
  funext k
  have a := Specie.Block.PowHeaderRel.rootLimbs_rootBytes48 (w := w) hw k
  have b := Specie.Block.PowHeaderRel.rootLimbs_rootBytes48 (w := w') hw' k
  unfold wBytes at h
  rw [h] at a
  rw [← a, ← b]

theorem bytes_inj : ∀ (l1 l2 : List Nat), (∀ x ∈ l1, x < 256) → (∀ x ∈ l2, x < 256) →
    l1.map UInt8.ofNat = l2.map UInt8.ofNat → l1 = l2
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: t, b :: u, h1, h2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ha := h1 a (by simp)
    have hb := h2 b (by simp)
    have e : a = b := by
      have := congrArg UInt8.toNat h.1
      simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
    rw [e, bytes_inj t u (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) h.2]



def encSig (sg : RawSig) : List Nat :=
  (List.range 133).flatMap (fun i => wBytes (sg.sigma.getD i ZERO))
  ++ (List.range 5).flatMap (fun j => leBytesN 4 (sg.kp.getD j 0))
  ++ (List.range 16).flatMap (fun k => wBytes (sg.auth.getD k ZERO))
  ++ leBytesN 4 sg.leafIndex
  ++ (List.range 4).flatMap (fun j => leBytesN 4 (sg.kpx.getD j 0))

def encIn (i : Int × Word × Word × Nat × RawSig) : List Nat :=
  leBytesN 8 i.1.toNat ++ wBytes i.2.1 ++ wBytes i.2.2.1 ++ leBytesN 4 i.2.2.2.1 ++ leBytesN 4 7192
    ++ encSig i.2.2.2.2

def encOut (o : Int × Word × Word × Nat) : List Nat :=
  leBytesN 8 o.1.toNat ++ wBytes o.2.1 ++ wBytes o.2.2.1 ++ leBytesN 4 o.2.2.2

theorem sigBytes_witnessOf (sg : RawSig) (words digits : List Int) :
    sigBytes (witnessOf sg words digits) = encSig sg := by
  unfold sigBytes encSig
  simp only [witnessOf, Int.toNat_natCast]
  have e1 : (List.range 5).flatMap (fun j => leBytesN 4 (sg.kp.getD (j % 5) 0))
      = (List.range 5).flatMap (fun j => leBytesN 4 (sg.kp.getD j 0)) := by
    apply List.flatMap_congr
    intro j hj
    rw [Nat.mod_eq_of_lt (List.mem_range.mp hj)]
  have e2 : (List.range 16).flatMap (fun k => wBytes (sg.auth.getD (k % 16) ZERO))
      = (List.range 16).flatMap (fun k => wBytes (sg.auth.getD k ZERO)) := by
    apply List.flatMap_congr
    intro j hj
    rw [Nat.mod_eq_of_lt (List.mem_range.mp hj)]
  have e3 : (List.range 4).flatMap (fun j => leBytesN 4 (sg.kpx.getD (j % 4) 0))
      = (List.range 4).flatMap (fun j => leBytesN 4 (sg.kpx.getD j 0)) := by
    apply List.flatMap_congr
    intro j hj
    rw [Nat.mod_eq_of_lt (List.mem_range.mp hj)]
  rw [e1, e2, e3]


/-- The kind-dependent middle of a transaction leaf, as a function of the kind. -/
def encKindOf (k : Kind) : List Nat :=
  match k with
  | .spend => []
  | .lock a o _ => wBytes o.chainId ++ leBytesN 8 a.toNat ++ leBytesN 4 o.mintSelector.toNat
                    ++ wBytes o.dest ++ wBytes o.nonce
  | .register _ p => wBytes p.burnContract ++ wBytes p.anchorGenesis
                      ++ wBytes p.recoveryRule ++ wBytes p.releaseVkCommit
                      ++ leBytesN 4 (p.config ⟨0, by omega⟩).toNat
                      ++ leBytesN 4 (p.config ⟨1, by omega⟩).toNat

def encRaw (Q : Params) (H : Prim) (raw : RawTx) : List Nat :=
  [(kindOf Q H raw).version, raw.inputs.length, raw.outputs.length]
  ++ leBytesN 8 raw.feeMax.toNat ++ leBytesN 8 raw.expiry.toNat
  ++ encKindOf (kindOf Q H raw)
  ++ raw.inputs.flatMap encIn ++ raw.outputs.flatMap encOut

theorem txOf_inputs (Q : Params) (H : Prim) (raw : RawTx) :
    ∃ (words digits : List Int), (txOf Q H raw).inputs = raw.inputs.map (fun i =>
      ({ coin := coinOf (i.1, i.2.1, i.2.2.1, i.2.2.2.1), slot := i.2.2.2.1,
         sig := witnessOf i.2.2.2.2 words digits } : Input Specie.Protocol.SigVerifyInst.SigWitness)) :=
  ⟨_, _, rfl⟩

theorem txLeafBytes_txOf (Q : Params) (H : Prim) (raw : RawTx) :
    txLeafBytes (txOf Q H raw) = encRaw Q H raw := by
  obtain ⟨words, digits, hin⟩ := txOf_inputs Q H raw
  have hk : (txOf Q H raw).kind = kindOf Q H raw := rfl
  have ho : (txOf Q H raw).outputs = raw.outputs.map (fun o => ({ coin := coinOf o, slot := o.2.2.2 } : Output)) := rfl
  have hf : (txOf Q H raw).feeMax = raw.feeMax := rfl
  have he : (txOf Q H raw).expiry = raw.expiry := rfl
  have hI : (raw.inputs.map (fun i =>
      ({ coin := coinOf (i.1, i.2.1, i.2.2.1, i.2.2.2.1), slot := i.2.2.2.1,
         sig := witnessOf i.2.2.2.2 words digits } : Input Specie.Protocol.SigVerifyInst.SigWitness))).flatMap
      (fun i => leBytesN 8 i.coin.amount.toNat ++ wBytes i.coin.owner ++ wBytes i.coin.salt
        ++ leBytesN 4 i.slot ++ leBytesN 4 7192 ++ sigBytes i.sig) = raw.inputs.flatMap encIn := by
    rw [List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    simp only [Function.comp, encIn, coinOf, sigBytes_witnessOf]
  have hO : (raw.outputs.map (fun o => ({ coin := coinOf o, slot := o.2.2.2 } : Output))).flatMap
      (fun o => leBytesN 8 o.coin.amount.toNat ++ wBytes o.coin.owner ++ wBytes o.coin.salt
        ++ leBytesN 4 o.slot) = raw.outputs.flatMap encOut := by
    rw [List.flatMap_map]
    apply List.flatMap_congr
    intro o _
    simp only [Function.comp, encOut, coinOf]
  unfold txLeafBytes encRaw encKindOf
  rw [hk, hin, ho, hf, he, hI, hO]
  simp only [List.length_map] <;> rfl



theorem flatMap_len_const {α : Type} (f : α → List Nat) (W : Nat) (hf : ∀ x, (f x).length = W) :
    ∀ l : List α, (l.flatMap f).length = l.length * W
  | [] => by simp
  | x :: t => by
    simp only [List.flatMap_cons, List.length_append, hf, flatMap_len_const f W hf t, List.length_cons]
    ring

theorem flatMap_lt {α : Type} (f : α → List Nat) (l : List α) (h : ∀ x ∈ l, ∀ b ∈ f x, b < 256) :
    ∀ b ∈ l.flatMap f, b < 256 := by
  intro b hb
  obtain ⟨x, hx, hb'⟩ := List.mem_flatMap.mp hb
  exact h x hx b hb'

theorem encSig_length (sg : RawSig) : (encSig sg).length = 7192 := by
  have a1 := flatMap_len_const (fun i => wBytes (sg.sigma.getD i ZERO)) 48 (fun _ => wBytes_length _) (List.range 133)
  have a2 := flatMap_len_const (fun j => leBytesN 4 (sg.kp.getD j 0)) 4 (fun _ => leBytesN_length _ _) (List.range 5)
  have a3 := flatMap_len_const (fun k => wBytes (sg.auth.getD k ZERO)) 48 (fun _ => wBytes_length _) (List.range 16)
  have a5 := flatMap_len_const (fun j => leBytesN 4 (sg.kpx.getD j 0)) 4 (fun _ => leBytesN_length _ _) (List.range 4)
  simp only [encSig, List.length_append, a1, a2, a3, a5, leBytesN_length, List.length_range]

theorem encSig_lt (sg : RawSig) : ∀ b ∈ encSig sg, b < 256 := by
  intro b hb
  simp only [encSig, List.mem_append] at hb
  rcases hb with ((((hb | hb) | hb) | hb) | hb)
  · exact flatMap_lt _ _ (fun x _ => wBytes_lt _) b hb
  · exact flatMap_lt _ _ (fun x _ => leBytesN_lt _ _) b hb
  · exact flatMap_lt _ _ (fun x _ => wBytes_lt _) b hb
  · exact leBytesN_lt _ _ b hb
  · exact flatMap_lt _ _ (fun x _ => leBytesN_lt _ _) b hb

theorem encIn_length (i : Int × Word × Word × Nat × RawSig) : (encIn i).length = 7304 := by
  simp only [encIn, List.length_append, leBytesN_length, wBytes_length, encSig_length]

theorem encOut_length (o : Int × Word × Word × Nat) : (encOut o).length = 108 := by
  simp only [encOut, List.length_append, leBytesN_length, wBytes_length]

theorem encIn_lt (i : Int × Word × Word × Nat × RawSig) : ∀ b ∈ encIn i, b < 256 := by
  intro b hb
  simp only [encIn, List.mem_append] at hb
  rcases hb with ((((hb | hb) | hb) | hb) | hb) | hb
  · exact leBytesN_lt _ _ b hb
  · exact wBytes_lt _ b hb
  · exact wBytes_lt _ b hb
  · exact leBytesN_lt _ _ b hb
  · exact leBytesN_lt _ _ b hb
  · exact encSig_lt _ b hb

theorem encOut_lt (o : Int × Word × Word × Nat) : ∀ b ∈ encOut o, b < 256 := by
  intro b hb
  simp only [encOut, List.mem_append] at hb
  rcases hb with ((hb | hb) | hb) | hb
  · exact leBytesN_lt _ _ b hb
  · exact wBytes_lt _ b hb
  · exact wBytes_lt _ b hb
  · exact leBytesN_lt _ _ b hb


theorem flatMap_range_pointwise (A B : Nat → List Nat) (W : Nat) (hA : ∀ i, (A i).length = W)
    (hB : ∀ i, (B i).length = W) :
    ∀ n : Nat, (List.range n).flatMap A = (List.range n).flatMap B → ∀ i < n, A i = B i
  | 0, _, i, hi => by omega
  | n + 1, h, i, hi => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append] at h
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
    have hl : ((List.range n).flatMap A).length = ((List.range n).flatMap B).length := by
      rw [flatMap_len_const A W hA, flatMap_len_const B W hB]
    obtain ⟨e1, e2⟩ := List.append_inj h hl
    by_cases hin : i < n
    · exact flatMap_range_pointwise A B W hA hB n e1 i hin
    · have : i = n := by omega
      rw [this]; exact e2

theorem list_ext_getD {α : Type} (d : α) {l1 l2 : List α} {n : Nat} (h1 : l1.length = n) (h2 : l2.length = n)
    (h : ∀ i < n, l1.getD i d = l2.getD i d) : l1 = l2 := by
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have := h i (by omega)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] using this

theorem encSig_inj {a b : RawSig} (ha : SigOK a) (hb : SigOK b) (h : encSig a = encSig b) : a = b := by
  unfold encSig at h
  have l1 := flatMap_len_const (fun i => wBytes (a.sigma.getD i ZERO)) 48 (fun _ => wBytes_length _) (List.range 133)
  have l2 := flatMap_len_const (fun j => leBytesN 4 (a.kp.getD j 0)) 4 (fun _ => leBytesN_length _ _) (List.range 5)
  have l3 := flatMap_len_const (fun k => wBytes (a.auth.getD k ZERO)) 48 (fun _ => wBytes_length _) (List.range 16)
  have l5 := flatMap_len_const (fun j => leBytesN 4 (a.kpx.getD j 0)) 4 (fun _ => leBytesN_length _ _) (List.range 4)
  have m1 := flatMap_len_const (fun i => wBytes (b.sigma.getD i ZERO)) 48 (fun _ => wBytes_length _) (List.range 133)
  have m2 := flatMap_len_const (fun j => leBytesN 4 (b.kp.getD j 0)) 4 (fun _ => leBytesN_length _ _) (List.range 5)
  have m3 := flatMap_len_const (fun k => wBytes (b.auth.getD k ZERO)) 48 (fun _ => wBytes_length _) (List.range 16)
  have m5 := flatMap_len_const (fun j => leBytesN 4 (b.kpx.getD j 0)) 4 (fun _ => leBytesN_length _ _) (List.range 4)
  obtain ⟨h1, e5⟩ := List.append_inj' h (by rw [l5, m5])
  obtain ⟨h2, e4⟩ := List.append_inj' h1 (by simp [leBytesN_length])
  obtain ⟨h3, e3⟩ := List.append_inj' h2 (by rw [l3, m3])
  obtain ⟨e1, e2⟩ := List.append_inj' h3 (by rw [l2, m2])
  have p1 := flatMap_range_pointwise _ _ 48 (fun _ => wBytes_length _) (fun _ => wBytes_length _) 133 e1
  have p2 := flatMap_range_pointwise _ _ 4 (fun _ => leBytesN_length _ _) (fun _ => leBytesN_length _ _) 5 e2
  have p3 := flatMap_range_pointwise _ _ 48 (fun _ => wBytes_length _) (fun _ => wBytes_length _) 16 e3
  have p5 := flatMap_range_pointwise _ _ 4 (fun _ => leBytesN_length _ _) (fun _ => leBytesN_length _ _) 4 e5
  have u32 : (4294967296 : Nat) = 256 ^ 4 := by norm_num
  have hsig : a.sigma = b.sigma :=
    list_ext_getD ZERO ha.sigma_len hb.sigma_len (fun i hi =>
      wBytes_inj (getD_word_u32 ha.sigma_w i) (getD_word_u32 hb.sigma_w i) (p1 i hi))
  have hkp : a.kp = b.kp :=
    list_ext_getD 0 ha.kp_len hb.kp_len (fun i hi =>
      leBytesN_inj 4 _ _ (by rw [← u32]; exact getD_nat_lt (by norm_num) ha.kp_r i)
        (by rw [← u32]; exact getD_nat_lt (by norm_num) hb.kp_r i) (p2 i hi))
  have hau : a.auth = b.auth :=
    list_ext_getD ZERO ha.auth_len hb.auth_len (fun i hi =>
      wBytes_inj (getD_word_u32 ha.auth_w i) (getD_word_u32 hb.auth_w i) (p3 i hi))
  have hli : a.leafIndex = b.leafIndex :=
    leBytesN_inj 4 _ _ (by rw [← u32]; exact ha.li_r) (by rw [← u32]; exact hb.li_r) e4
  have hkx : a.kpx = b.kpx :=
    list_ext_getD 0 ha.kpx_len hb.kpx_len (fun i hi =>
      leBytesN_inj 4 _ _ (by rw [← u32]; exact getD_nat_lt (by norm_num) ha.kpx_r i)
        (by rw [← u32]; exact getD_nat_lt (by norm_num) hb.kpx_r i) (p5 i hi))
  cases a
  cases b
  simp only at hsig hkp hau hli hkx
  subst hsig hkp hau hli hkx
  rfl

theorem encIn_inj {i j : Int × Word × Word × Nat × RawSig} (hi : InOK i) (hj : InOK j)
    (h : encIn i = encIn j) : i = j := by
  obtain ⟨amt, own, slt, idx, sg⟩ := i
  obtain ⟨amt', own', slt', idx', sg'⟩ := j
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hi
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hj
  simp only at i1 i2 i3 i4 i5 i6 j1 j2 j3 j4 j5 j6
  unfold encIn at h
  simp only at h
  obtain ⟨h1, e6⟩ := List.append_inj' h (by simp [encSig_length])
  obtain ⟨h2, e5⟩ := List.append_inj' h1 (by simp [leBytesN_length])
  obtain ⟨h3, e4⟩ := List.append_inj' h2 (by simp [leBytesN_length])
  obtain ⟨h4, e3⟩ := List.append_inj' h3 (by simp [wBytes_length])
  obtain ⟨e1, e2⟩ := List.append_inj' h4 (by simp [wBytes_length])
  have u32 : (4294967296 : Nat) = 256 ^ 4 := by norm_num
  have u64 : (18446744073709551616 : Nat) = 256 ^ 8 := by norm_num
  have ea : amt = amt' := by
    have := leBytesN_inj 8 _ _ (by rw [← u64]; omega) (by rw [← u64]; omega) e1
    omega
  have eo : own = own' := wBytes_inj i3 j3 e2
  have es : slt = slt' := wBytes_inj i4 j4 e3
  have ei : idx = idx' := leBytesN_inj 4 _ _ (by rw [← u32]; exact i5) (by rw [← u32]; exact j5) e4
  have esg : sg = sg' := encSig_inj i6 j6 e6
  subst ea eo es ei esg
  rfl

theorem encOut_inj {i j : Int × Word × Word × Nat} (hi : OutOK i) (hj : OutOK j)
    (h : encOut i = encOut j) : i = j := by
  obtain ⟨amt, own, slt, idx⟩ := i
  obtain ⟨amt', own', slt', idx'⟩ := j
  obtain ⟨i1, i2, i3, i4, i5⟩ := hi
  obtain ⟨j1, j2, j3, j4, j5⟩ := hj
  simp only at i1 i2 i3 i4 i5 j1 j2 j3 j4 j5
  unfold encOut at h
  obtain ⟨h1, e4⟩ := List.append_inj' h (by simp [leBytesN_length])
  obtain ⟨h2, e3⟩ := List.append_inj' h1 (by simp [wBytes_length])
  obtain ⟨e1, e2⟩ := List.append_inj' h2 (by simp [wBytes_length])
  have u32 : (4294967296 : Nat) = 256 ^ 4 := by norm_num
  have u64 : (18446744073709551616 : Nat) = 256 ^ 8 := by norm_num
  have ea : amt = amt' := by
    have := leBytesN_inj 8 _ _ (by rw [← u64]; omega) (by rw [← u64]; omega) e1
    omega
  have eo : own = own' := wBytes_inj i3 j3 e2
  have es : slt = slt' := wBytes_inj i4 j4 e3
  have ei : idx = idx' := leBytesN_inj 4 _ _ (by rw [← u32]; exact i5) (by rw [← u32]; exact j5) e4
  subst ea eo es ei
  rfl



theorem kindOf_version (Q : Params) (H : Prim) (r : RawTx) :
    (kindOf Q H r).version = if r.version = 2 then 2 else if r.version = 3 then 3 else 1 := by
  unfold kindOf
  by_cases h2 : r.version = 2 <;> by_cases h3 : r.version = 3 <;> simp [h2, h3, Kind.version]

theorem encKind_lock (Q : Params) (H : Prim) (r : RawTx) (h2 : r.version = 2) :
    encKindOf (kindOf Q H r) = wBytes (r.lockWords.getD 0 ZERO) ++ leBytesN 8 (r.lockScalars.getD 0 0)
      ++ leBytesN 4 (r.lockScalars.getD 1 0) ++ wBytes (r.lockWords.getD 1 ZERO)
      ++ wBytes (r.lockWords.getD 2 ZERO) := by
  unfold kindOf
  simp only [h2, if_true, encKindOf, Int.toNat_natCast]

theorem encKind_reg (Q : Params) (H : Prim) (r : RawTx) (h2 : ¬ r.version = 2) (h3 : r.version = 3) :
    encKindOf (kindOf Q H r) = wBytes (r.regWords.getD 0 ZERO) ++ wBytes (r.regWords.getD 1 ZERO)
      ++ wBytes (r.regWords.getD 2 ZERO) ++ wBytes (r.regWords.getD 3 ZERO)
      ++ leBytesN 4 (r.regScalars.getD 0 0) ++ leBytesN 4 (r.regScalars.getD 1 0) := by
  unfold kindOf
  simp only [h2, h3, if_true, if_false, encKindOf, Int.toNat_natCast]
  simp [Specie.Protocol.w]

theorem encKind_spend (Q : Params) (H : Prim) (r : RawTx) (h2 : ¬ r.version = 2) (h3 : ¬ r.version = 3) :
    encKindOf (kindOf Q H r) = [] := by
  unfold kindOf
  simp only [h2, h3, if_false, encKindOf]


theorem encKind_length (Q : Params) (H : Prim) (r : RawTx) :
    (encKindOf (kindOf Q H r)).length = if r.version = 2 then 156 else if r.version = 3 then 200 else 0 := by
  by_cases h2 : r.version = 2
  · rw [encKind_lock Q H r h2]; simp [h2, leBytesN_length, wBytes_length]
  · by_cases h3 : r.version = 3
    · rw [encKind_reg Q H r h2 h3]; simp [h2, h3, leBytesN_length, wBytes_length]
    · rw [encKind_spend Q H r h2 h3]; simp [h2, h3]

theorem encKind_lt (Q : Params) (H : Prim) (r : RawTx) : ∀ b ∈ encKindOf (kindOf Q H r), b < 256 := by
  intro b hb
  by_cases h2 : r.version = 2
  · rw [encKind_lock Q H r h2] at hb
    simp only [List.mem_append] at hb
    rcases hb with (((hb | hb) | hb) | hb) | hb
    · exact wBytes_lt _ b hb
    · exact leBytesN_lt _ _ b hb
    · exact leBytesN_lt _ _ b hb
    · exact wBytes_lt _ b hb
    · exact wBytes_lt _ b hb
  · by_cases h3 : r.version = 3
    · rw [encKind_reg Q H r h2 h3] at hb
      simp only [List.mem_append] at hb
      rcases hb with ((((hb | hb) | hb) | hb) | hb) | hb
      · exact wBytes_lt _ b hb
      · exact wBytes_lt _ b hb
      · exact wBytes_lt _ b hb
      · exact wBytes_lt _ b hb
      · exact leBytesN_lt _ _ b hb
      · exact leBytesN_lt _ _ b hb
    · rw [encKind_spend Q H r h2 h3] at hb
      simp at hb

theorem encRaw_length (Q : Params) (H : Prim) (r : RawTx) :
    (encRaw Q H r).length
      = 19 + (if r.version = 2 then 156 else if r.version = 3 then 200 else 0)
        + r.inputs.length * 7304 + r.outputs.length * 108 := by
  have a := flatMap_len_const encIn 7304 encIn_length r.inputs
  have b := flatMap_len_const encOut 108 encOut_length r.outputs
  simp only [encRaw, List.length_append, a, b, encKind_length, leBytesN_length, List.length_cons,
    List.length_nil]

theorem encRaw_mod4 (Q : Params) (H : Prim) (r : RawTx) : (encRaw Q H r).length % 4 = 3 := by
  rw [encRaw_length]
  split <;> [skip; split] <;> omega

theorem encRaw_lt (Q : Params) (H : Prim) (r : RawTx) (ok : RawOK r) : ∀ b ∈ encRaw Q H r, b < 256 := by
  intro b hb
  simp only [encRaw, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with ((((hb | hb) | hb) | hb) | hb) | hb
  · rcases hb with rfl | rfl | rfl
    · rw [kindOf_version]; split <;> [omega; split <;> omega]
    · exact ok.nin
    · exact ok.nout
  · exact leBytesN_lt _ _ b hb
  · exact leBytesN_lt _ _ b hb
  · exact encKind_lt Q H r b hb
  · exact flatMap_lt _ _ (fun x _ => encIn_lt x) b hb
  · exact flatMap_lt _ _ (fun x _ => encOut_lt x) b hb


theorem txOf_congr (Q : Params) (H : Prim) {r1 r2 : RawTx} (hk : kindOf Q H r1 = kindOf Q H r2)
    (hi : r1.inputs = r2.inputs) (ho : r1.outputs = r2.outputs) (hf : r1.feeMax = r2.feeMax)
    (he : r1.expiry = r2.expiry) : txOf Q H r1 = txOf Q H r2 := by
  have hh : txHole Q H r1 = txHole Q H r2 := by
    unfold txHole
    rw [hk, hi, ho, hf, he]
  simp only [txOf]
  rw [hh, hi]

/-- Two parsed raw transactions with equal leaf bytes yield the same `Tx`. -/
theorem tx_leaf_inj (Q : Params) (H : Prim) {r1 r2 : RawTx} (o1 : RawOK r1) (o2 : RawOK r2)
    (h : encRaw Q H r1 = encRaw Q H r2) : txOf Q H r1 = txOf Q H r2 := by
  unfold encRaw at h
  simp only [List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h
  obtain ⟨hv, hn, hm, h⟩ := h
  rw [kindOf_version, kindOf_version] at hv
  have cls2 : (r1.version = 2 ↔ r2.version = 2) := by
    by_cases a : r1.version = 2 <;> by_cases b : r2.version = 2 <;> by_cases c : r1.version = 3 <;>
      by_cases d : r2.version = 3 <;> simp_all <;> omega
  have cls3 : (¬ r1.version = 2 → ¬ r2.version = 2 → (r1.version = 3 ↔ r2.version = 3)) := by
    intro a b
    by_cases c : r1.version = 3 <;> by_cases d : r2.version = 3 <;> simp_all <;> omega
  obtain ⟨hf1, h⟩ := List.append_inj h (by simp [leBytesN_length])
  obtain ⟨he1, h⟩ := List.append_inj h (by simp [leBytesN_length])
  have u64 : (18446744073709551616 : Nat) = 256 ^ 8 := by norm_num
  have u32 : (4294967296 : Nat) = 256 ^ 4 := by norm_num
  have hfee : r1.feeMax = r2.feeMax := by
    have := leBytesN_inj 8 _ _ (by rw [← u64]; have := o1.fee; omega) (by rw [← u64]; have := o2.fee; omega) hf1
    have := o1.fee; have := o2.fee; omega
  have hexp : r1.expiry = r2.expiry := by
    have := leBytesN_inj 8 _ _ (by rw [← u64]; have := o1.exp; omega) (by rw [← u64]; have := o2.exp; omega) he1
    have := o1.exp; have := o2.exp; omega
  have hKlen : (encKindOf (kindOf Q H r1)).length = (encKindOf (kindOf Q H r2)).length := by
    rw [encKind_length, encKind_length]
    by_cases a : r1.version = 2
    · have b := cls2.mp a; simp [a, b]
    · have b : ¬ r2.version = 2 := fun b => a (cls2.mpr b)
      have := cls3 a b
      by_cases c : r1.version = 3
      · have d := this.mp c; simp [a, b, c, d]
      · have d : ¬ r2.version = 3 := fun d => c (this.mpr d)
        simp [a, b, c, d]
  obtain ⟨hK, h⟩ := List.append_inj h hKlen
  have hI : (r1.inputs.flatMap encIn).length = (r2.inputs.flatMap encIn).length := by
    rw [flatMap_len_const encIn 7304 encIn_length, flatMap_len_const encIn 7304 encIn_length, hn]
  obtain ⟨hIn, hOut⟩ := List.append_inj h hI
  have hins : r1.inputs = r2.inputs :=
    flatMap_inj_fixed encIn 7304 (by norm_num) _ _ (fun x _ => encIn_length x) (fun x _ => encIn_length x)
      (fun x hx y hy hxy => encIn_inj (o1.ins x hx) (o2.ins y hy) hxy) hIn
  have houts : r1.outputs = r2.outputs :=
    flatMap_inj_fixed encOut 108 (by norm_num) _ _ (fun x _ => encOut_length x) (fun x _ => encOut_length x)
      (fun x hx y hy hxy => encOut_inj (o1.outs x hx) (o2.outs y hy) hxy) hOut
  have hkind : kindOf Q H r1 = kindOf Q H r2 := by
    by_cases a : r1.version = 2
    · have b := cls2.mp a
      rw [encKind_lock Q H r1 a, encKind_lock Q H r2 b] at hK
      obtain ⟨k1, e5⟩ := List.append_inj' hK (by simp [wBytes_length])
      obtain ⟨k2, e4⟩ := List.append_inj' k1 (by simp [wBytes_length])
      obtain ⟨k3, e3⟩ := List.append_inj' k2 (by simp [leBytesN_length])
      obtain ⟨e1, e2⟩ := List.append_inj' k3 (by simp [leBytesN_length])
      have w0 := wBytes_inj (getD_word_u32 o1.lw 0) (getD_word_u32 o2.lw 0) e1
      have s0 := leBytesN_inj 8 _ _ (by rw [← u64]; exact o1.ls0) (by rw [← u64]; exact o2.ls0) e2
      have s1 := leBytesN_inj 4 _ _ (by rw [← u32]; exact o1.ls1) (by rw [← u32]; exact o2.ls1) e3
      have w1 := wBytes_inj (getD_word_u32 o1.lw 1) (getD_word_u32 o2.lw 1) e4
      have w2 := wBytes_inj (getD_word_u32 o1.lw 2) (getD_word_u32 o2.lw 2) e5
      unfold kindOf
      rw [if_pos a, if_pos b]
      simp only [w0, s0, s1, w1, w2]
    · have b : ¬ r2.version = 2 := fun b => a (cls2.mpr b)
      have c3 := cls3 a b
      by_cases c : r1.version = 3
      · have d := c3.mp c
        rw [encKind_reg Q H r1 a c, encKind_reg Q H r2 b d] at hK
        obtain ⟨k1, e6⟩ := List.append_inj' hK (by simp [leBytesN_length])
        obtain ⟨k2, e5⟩ := List.append_inj' k1 (by simp [leBytesN_length])
        obtain ⟨k3, e4⟩ := List.append_inj' k2 (by simp [wBytes_length])
        obtain ⟨k4, e3⟩ := List.append_inj' k3 (by simp [wBytes_length])
        obtain ⟨e1, e2⟩ := List.append_inj' k4 (by simp [wBytes_length])
        have w0 := wBytes_inj (getD_word_u32 o1.rw_ 0) (getD_word_u32 o2.rw_ 0) e1
        have w1 := wBytes_inj (getD_word_u32 o1.rw_ 1) (getD_word_u32 o2.rw_ 1) e2
        have w2 := wBytes_inj (getD_word_u32 o1.rw_ 2) (getD_word_u32 o2.rw_ 2) e3
        have w3 := wBytes_inj (getD_word_u32 o1.rw_ 3) (getD_word_u32 o2.rw_ 3) e4
        have s0 := leBytesN_inj 4 _ _ (by rw [← u32]; exact o1.rs0) (by rw [← u32]; exact o2.rs0) e5
        have s1 := leBytesN_inj 4 _ _ (by rw [← u32]; exact o1.rs1) (by rw [← u32]; exact o2.rs1) e6
        unfold kindOf
        rw [if_neg a, if_neg b, if_pos c, if_pos d]
        simp only [w0, w1, w2, w3, s0, s1]
      · have d : ¬ r2.version = 3 := fun d => c (c3.mpr d)
        unfold kindOf
        rw [if_neg a, if_neg b, if_neg c, if_neg d]
  exact txOf_congr Q H hkind hins houts hfee hexp



open Specie.HP3

theorem leafEncTx_txLeaf (t : Tx Specie.Protocol.SigVerifyInst.SigWitness) :
    leafEncTx.txLeaf t = (txLeafBytes t).map UInt8.ofNat := rfl

theorem tx_leaf_inj_bytes (Q : Params) (H : Prim) {r1 r2 : RawTx} (o1 : RawOK r1) (o2 : RawOK r2)
    (h : leafEncTx.txLeaf (txOf Q H r1) = leafEncTx.txLeaf (txOf Q H r2)) : txOf Q H r1 = txOf Q H r2 := by
  rw [leafEncTx_txLeaf, leafEncTx_txLeaf, txLeafBytes_txOf, txLeafBytes_txOf] at h
  exact tx_leaf_inj Q H o1 o2 (bytes_inj _ _ (encRaw_lt Q H r1 o1) (encRaw_lt Q H r2 o2) h)

/-- Equal payload roots of two decoded bodies imply equal contents or a SHA-256 collision. -/
theorem decoded_binds_or_coll (Q : Params) (Hb : Prim) {ws1 ws2 : List Word}
    {d1 d2 : Decoded Specie.Protocol.SigVerifyInst.SigWitness}
    (h1 : decodeOfWordsTx Q Hb ws1 = some d1) (h2 : decodeOfWordsTx Q Hb ws2 = some d2)
    (hroot : payloadRootOf leafEncTx (mthOf Specie.RefChainPrim.embW) d1
        = payloadRootOf leafEncTx (mthOf Specie.RefChainPrim.embW) d2) :
    (d1.coinbase = d2.coinbase ∧ d1.maturedSlots = d2.maturedSlots
      ∧ d1.txs = d2.txs ∧ d1.releases = d2.releases) ∨ Sha256Collision := by
  obtain ⟨c1, a1, r1, w1, ml1, ma1, t1⟩ := decodeOfWordsTx_facts h1
  obtain ⟨c2, a2, r2, w2, ml2, ma2, t2⟩ := decodeOfWordsTx_facts h2
  refine payloadRoot_binds_or_coll leafEncTx Specie.RefChainPrim.embW
    (fun a b ha hb h => digestWord_array_inj a b ha hb h) d1 d2 (by simp [r1, w1]) (by simp [r2, w2])
    ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ hroot
  · intro hne
    show (coinbaseLeafC d1.coinbase).length % 4 = 1
    rw [coinbaseLeafC_length]; omega
  · show (maturedLeafC d1.maturedSlots).length % 4 = 0
    rw [maturedLeafC_length]; omega
  · intro t ht
    obtain ⟨raw, ok, rfl⟩ := t1 t ht
    show ((txLeafBytes (txOf Q Hb raw)).map UInt8.ofNat).length % 4 = 3
    rw [txLeafBytes_txOf, List.length_map]
    exact encRaw_mod4 Q Hb raw
  · intro p hp; simp [r1, w1] at hp
  · intro hne
    show (coinbaseLeafC d2.coinbase).length % 4 = 1
    rw [coinbaseLeafC_length]; omega
  · show (maturedLeafC d2.maturedSlots).length % 4 = 0
    rw [maturedLeafC_length]; omega
  · intro t ht
    obtain ⟨raw, ok, rfl⟩ := t2 t ht
    show ((txLeafBytes (txOf Q Hb raw)).map UInt8.ofNat).length % 4 = 3
    rw [txLeafBytes_txOf, List.length_map]
    exact encRaw_mod4 Q Hb raw
  · intro p hp; simp [r2, w2] at hp
  · intro _ _ h
    exact coinbaseLeafC_inj _ _ c1 c2 (fun p hp => let x := a1 p hp; ⟨x.1, x.2.1⟩)
      (fun p hp => let x := a2 p hp; ⟨x.1, x.2.1⟩) (fun p hp => (a1 p hp).2.2) (fun p hp => (a2 p hp).2.2) h
  · intro h
    exact maturedLeafC_inj _ _ ml1 ml2 ma1 ma2 h
  · intro t ht t' ht' h
    obtain ⟨raw, ok, rfl⟩ := t1 t ht
    obtain ⟨raw', ok', rfl⟩ := t2 t' ht'
    exact tx_leaf_inj_bytes Q Hb ok ok' h
  · intro p hp; simp [r1, w1] at hp


theorem decodeCheckedWire_base {Sig : Type}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {rv : Nat} {ws : List Word} {x : List (Int × Word) × List Nat × List (Tx Sig) × List Release}
    (h : Specie.Block.DecodeGate.decodeCheckedWire base rv ws = some x) : base rv ws = some x := by
  unfold Specie.Block.DecodeGate.decodeCheckedWire at h
  rcases hb : base rv ws with _ | ⟨cb, mat, txs, rel⟩
  · simp [hb] at h
  · simp only [hb] at h
    split at h
    · simp only [Option.some.injEq] at h
      rw [h]
    · simp at h

/-- `PayloadRootBinds` holds for the instance decoder, given `Sha256CR`. -/
theorem payloadRootBinds_of_cr (Q : Params) (hcr : Sha256CR) :
    Specie.Block.PayloadOcc.PayloadRootBinds (Htx Q)
      (Specie.Block.DecodeGate.decodeCheckedWire (decodeCTx Q Specie.RefChainPrim.H)) := by
  intro rv1 rv2 w1 w2 cb1 mat1 txs1 rel1 cb2 mat2 txs2 rel2 e1 e2 hroot
  have b1 := decodeCheckedWire_base e1
  have b2 := decodeCheckedWire_base e2
  unfold decodeCTx at b1 b2
  rcases hd1 : decodeOfWordsTx Q Specie.RefChainPrim.H w1 with _ | d1
  · simp [hd1] at b1
  rcases hd2 : decodeOfWordsTx Q Specie.RefChainPrim.H w2 with _ | d2
  · simp [hd2] at b2
  simp only [hd1, Option.map_some, Option.some.injEq] at b1
  simp only [hd2, Option.map_some, Option.some.injEq] at b2
  have hr : payloadRootOf leafEncTx (mthOf Specie.RefChainPrim.embW) d1
      = payloadRootOf leafEncTx (mthOf Specie.RefChainPrim.embW) d2 := by
    have : (Htx Q).payloadRoot w1 = (Htx Q).payloadRoot w2 := hroot
    simpa [Htx, hd1, hd2] using this
  have := (decoded_binds_or_coll Q Specie.RefChainPrim.H hd1 hd2 hr).resolve_right hcr
  simp only [Decoded.projected, Prod.mk.injEq] at b1 b2
  obtain ⟨c, m, t, r⟩ := this
  obtain ⟨b1a, b1b, b1c, b1d⟩ := b1
  obtain ⟨b2a, b2b, b2c, b2d⟩ := b2
  exact ⟨by rw [← b1a, ← b2a, c], by rw [← b1b, ← b2b, m], by rw [← b1c, ← b2c, t],
    by rw [← b1d, ← b2d, r]⟩

/-- If the payload root fails to bind, two distinct inputs share a SHA-256 digest. -/
theorem payloadRootBinds_reduction (Q : Params) :
    ¬ Specie.Block.PayloadOcc.PayloadRootBinds (Htx Q)
        (Specie.Block.DecodeGate.decodeCheckedWire (decodeCTx Q Specie.RefChainPrim.H)) → Sha256Collision := by
  intro hn
  by_contra hc
  exact hn (payloadRootBinds_of_cr Q hc)



/-- The instance's decoder, spelled exactly as `RefChainUniform.decG`. -/
noncomputable abbrev decGinst : Nat → List Word → Option (List (Int × Word) × List Nat
    × List (Specie.Protocol.Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release) :=
  Specie.Block.DecodeGate.decodeCheckedWire (Specie.RefChainTxParse.decodeCTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H)

/-- The completeness theorem's payload-binding premise, from `Sha256CR`. -/
theorem hP3_of_cr (hcr : Sha256CR) :
    Specie.Block.PayloadOcc.PayloadRootBinds (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) decGinst :=
  payloadRootBinds_of_cr Specie.RefChainPrim.Qprod hcr

/-- If the payload-binding premise fails, a SHA-256 collision exists. -/
theorem hP3_reduction :
    ¬ Specie.Block.PayloadOcc.PayloadRootBinds (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) decGinst → Sha256Collision :=
  payloadRootBinds_reduction Specie.RefChainPrim.Qprod


/-- `embW` is not injective on arbitrary arrays, since a shorter array is zero-padded. -/
theorem embW_not_injective : ∃ a b : Array UInt8, a ≠ b ∧ Specie.RefChainPrim.embW a = Specie.RefChainPrim.embW b := by
  refine ⟨#[1], #[1, 0], by decide, ?_⟩
  funext i
  fin_cases i <;> simp [Specie.RefChainPrim.embW, Specie.Block.PowHeaderRel.digestWord, Specie.Block.PowHeaderRel.digestLimb]

/-- Any version byte other than 2 or 3 gives the same `Tx`; unreachable from a decoded body. -/
theorem txOf_version_normalised (Q : Params) (H : Prim) (r : RawTx) (v w : Nat)
    (hv2 : ¬ v = 2) (hv3 : ¬ v = 3) (hw2 : ¬ w = 2) (hw3 : ¬ w = 3) :
    txOf Q H { r with version := v } = txOf Q H { r with version := w } := by
  apply txOf_congr
  · unfold kindOf
    simp only [hv2, hv3, hw2, hw3, if_false]
  all_goals rfl

/-- `takeTx` rejects version byte 0, matching production's `parse_tx`. -/
theorem takeTx_rejects_version_zero : (takeTx (List.replicate 19 0)).isNone = true := by decide

/-- `takeTx` rejects version byte 4, so the gate is a range test, not a zero test. -/
theorem takeTx_rejects_version_four : (takeTx (4 :: List.replicate 18 0)).isNone = true := by decide

end Specie.RefChainPayloadBinds
