import Specie.Machines.DigestList
import Specie.Machines.SelDataSat
import Specie.Machines.WitnessSel
import Specie.Machines.BitsAtWitness

/-!
The digest link, trace side: which rows of the constructed trace the op-digest fold gate fires on.
The gate is `opGate = (pp1 - pp32 - SCB2C1) * ISACT`. On the constructed trace `pp1` marks row 1
of every segment, `pp32` marks global row 1 (the first coinbase segment), `SCB2C1 = pp1 * SCB2`
marks row 1 of the second coinbase segment when there is one, and `ISACT` is the record's own
flag. So the gate fires on row 1 of exactly the segments after the coinbase ones.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.DigestRows

open Specie.Trace Specie.Lift Specie.Machines.WitnessInput Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Machines.OpDigest
open Specie.Machines.ConstructProbe
open Specie.Machines.ColBuilder (col c4824)

theorem opGate_traceOfFree (T : Nat) (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    opGate (traceOfFree T fr pp pub) r = (pp r 1 - pp r 32 - pp r 1 * fr r 4608) * fr r 2953 := rfl

theorem frOf_isact (s : SelData) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf (witOf s) wired r 2953 = if s.pISACT r then 1 else 0 := by
  show Specie.Machines.WitnessPerm.frOfPerm wired (frOfWit (witOf s)) r 2953 = _
  rw [Specie.Machines.BitsAtWitness.frOfPerm_passthrough wired (frOfWit (witOf s)) r 2953 (by unfold Specie.Machines.BitsAtWitness.permGuards; omega)]
  rfl

theorem frOf_scb2 (s : SelData) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf (witOf s) wired r 4608 = if s.pSCB2 r then 1 else 0 := by
  show Specie.Machines.WitnessPerm.frOfPerm wired (frOfWit (witOf s)) r 4608 = _
  rw [Specie.Machines.BitsAtWitness.frOfPerm_passthrough wired (frOfWit (witOf s)) r 4608 (by unfold Specie.Machines.BitsAtWitness.permGuards; omega)]
  rfl

/-- The gate value at a row, in terms of the layout and the record's own flags. -/
theorem opGate_val (T segs h n : Nat) (s : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    opGate (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r =
      ((if r < segs * h ∧ r % h = 1 then 1 else 0) - (if r = 1 ∧ r < segs * h then 1 else 0)
        - (if r < segs * h ∧ r % h = 1 then 1 else 0) * (if s.pSCB2 r then 1 else 0)) *
      (if s.pISACT r then 1 else 0) := by
  rw [opGate_traceOfFree, frOf_isact, frOf_scb2]; rfl

/-- The gate fires exactly on row 1 of each segment from `ncb` to the last real one. -/
theorem gate_rows (T segs h n : Nat) (s : SelData) (wired : Nat → Nat → Specie.Poseidon2.St) (ss : List Specie.Protocol.ExecLink.OpSpec)
    (pub : Specie.Machines.ColBuilder.Row) (hp : opPreds (otOf ss h) s) (hh : 2 ≤ h) (ncb : Nat) (h1 : 1 ≤ ncb) (h2 : ncb ≤ 2)
    (hL : ss.length ≤ segs) (hscb : s.pSCB2 = fun r => decide (r / h = 1 ∧ 2 ≤ ncb))
    (hops : ∀ j (hj : j < ss.length), ncb ≤ j → ss[j].op ≤ 5) :
    (∀ r, (¬ ∃ j, ncb ≤ j ∧ j < ss.length ∧ r = j * h + 1) →
      opGate (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r = 0) ∧
    (∀ j, ncb ≤ j → j < ss.length →
      opGate (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (j * h + 1) = 1) := by
  have hp0 := hp
  obtain ⟨-, -, -, -, -, -, hA⟩ := hp
  have hm1 : 1 % h = 1 := Nat.mod_eq_of_lt (by omega)
  have key : ∀ x : Option Specie.Protocol.ExecLink.OpSpec,
      decide (x.map (·.op) = some 0 ∨ x.map (·.op) = some 1 ∨ x.map (·.op) = some 2 ∨ x.map (·.op) = some 3
        ∨ x.map (·.op) = some 4 ∨ x.map (·.op) = some 5) = decide (∃ a, x = some a ∧ a.op ≤ 5) := by
    intro x; cases x with
    | none => simp
    | some a =>
      have e : (a.op = 0 ∨ a.op = 1 ∨ a.op = 2 ∨ a.op = 3 ∨ a.op = 4 ∨ a.op = 5) ↔ a.op ≤ 5 := by omega
      simp [e]
  have isact : ∀ r, s.pISACT r = decide (∃ a, ss[r / h]? = some a ∧ a.op ≤ 5) := by
    intro r; rw [hA]; exact key _
  have sc : ∀ r, s.pSCB2 r = decide (r / h = 1 ∧ 2 ≤ ncb) := fun r => by rw [hscb]
  refine ⟨fun r hr => ?_, fun j hj1 hj2 => ?_⟩
  · rw [opGate_val T segs h n s wired pub r]
    by_cases hc : r < segs * h ∧ r % h = 1
    · have hr' : r = r / h * h + 1 := by
        have := Nat.div_add_mod r h; rw [hc.2] at this; rw [Nat.mul_comm]; omega
      have hj : ¬ (ncb ≤ r / h ∧ r / h < ss.length) := fun hh' => hr ⟨r / h, hh'.1, hh'.2, hr'⟩
      by_cases h0 : r = 1
      · subst h0
        have e : 1 / h = 0 := Nat.div_eq_of_lt (by omega)
        simp [hc.1, hm1, sc, e]
      · by_cases hlt : r / h < ncb
        · have e1 : r / h = 1 := by
            have : r / h ≠ 0 := fun h' => h0 (by rw [hr', h']; simp)
            generalize r / h = q at *
            omega
          have e2 : ncb = 2 := by rw [e1] at hlt; omega
          simp [hc, h0, sc, e1, e2]
        · have hge : ss.length ≤ r / h := by omega
          have : ss[r / h]? = none := List.getElem?_eq_none hge
          simp [hc, h0, isact, this]
    · have e32 : ¬ (r = 1 ∧ r < segs * h) := fun ⟨a, b⟩ => hc ⟨b, by rw [a]; exact hm1⟩
      simp [hc, e32]
  · have hjl : j * h + 1 < segs * h := by
      have : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h (by omega)
      rw [Nat.add_mul] at this; omega
    have hmod : (j * h + 1) % h = 1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod]; exact hm1
    have hdiv : (j * h + 1) / h = j := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
    have hne1 : j * h + 1 ≠ 1 := by
      have : j ≠ 0 := by omega
      intro h'; apply this
      have : j * h = 0 := by omega
      rcases Nat.mul_eq_zero.mp this with h'' | h''
      · exact h''
      · omega
    rw [opGate_val T segs h n s wired pub]
    have hop := hops j hj2 hj1
    have hss : ss[j]? = some ss[j] := List.getElem?_eq_getElem hj2
    have hsc : ¬ (j = 1 ∧ 2 ≤ ncb) := by omega
    simp [hjl, hmod, hne1, isact, sc, hdiv, hss, hop, hsc] <;> (constructor <;> omega)

theorem frOf_free (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r c : Nat) (hc : Specie.Machines.BitsAtWitness.permGuards c) :
    frOf w wired r c = frOfWit w r c := by
  show Specie.Machines.WitnessPerm.frOfPerm wired (frOfWit w) r c = _
  exact Specie.Machines.BitsAtWitness.frOfPerm_passthrough wired (frOfWit w) r c hc

theorem opType_traceOfFree (T : Nat) (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    opType (traceOfFree T fr pp pub) r =
      fr r 2955 + pp r 6 + fr r 4608 + 2 * fr r 2969 + 3 * fr r 4374 + 3 * fr r 4375 + 5 * fr r 4376 := rfl

/-- The leaf's op-type lane equals the segment's op, past the coinbase segments. -/
theorem opType_val (T segs h n : Nat) (s : SelData) (wired : Nat → Nat → Specie.Poseidon2.St) (ss : List Specie.Protocol.ExecLink.OpSpec)
    (pub : Specie.Machines.ColBuilder.Row) (hp : opPreds (otOf ss h) s) (ncb j : Nat) (hj0 : 1 ≤ j) (hh : 2 ≤ h)
    (hscb : s.pSCB2 = fun r => decide (r / h = 1 ∧ 2 ≤ ncb)) (hn : ncb ≤ j) (hn2 : ncb ≤ 2)
    (a : Specie.Protocol.ExecLink.OpSpec) (ha : ss[j]? = some a) (hop : a.op ≤ 5) :
    opType (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (j * h + 1) = (a.op : Int) := by
  obtain ⟨hD, hI, hM, hL, hG, hR, -⟩ := hp
  have hdiv : (j * h + 1) / h = j := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
  have ot : otOf ss h (j * h + 1) = some a.op := by simp [otOf, hdiv, ha]
  have p6 : Specie.Machines.LayoutJoint.ppAll segs h n (j * h + 1) 6 = 0 := by
    rw [Specie.Machines.EnvOf.pp_6]
    have : h ≤ j * h + 1 := by nlinarith
    simp; omega
  have sc : s.pSCB2 (j * h + 1) = false := by
    rw [hscb]; simp [hdiv]; omega
  rw [opType_traceOfFree, p6]
  have e : ∀ c, Specie.Machines.BitsAtWitness.permGuards c → frOf (witOf s) wired (j * h + 1) c = frOfWit (witOf s) (j * h + 1) c :=
    fun c hc => frOf_free _ _ _ c hc
  rw [e 2955 (by unfold Specie.Machines.BitsAtWitness.permGuards; omega), e 4608 (by unfold Specie.Machines.BitsAtWitness.permGuards; omega),
    e 2969 (by unfold Specie.Machines.BitsAtWitness.permGuards; omega), e 4374 (by unfold Specie.Machines.BitsAtWitness.permGuards; omega),
    e 4375 (by unfold Specie.Machines.BitsAtWitness.permGuards; omega), e 4376 (by unfold Specie.Machines.BitsAtWitness.permGuards; omega)]
  have eI : frOfWit (witOf s) (j * h + 1) 2955 = if s.pINS (j * h + 1) then 1 else 0 := rfl
  have eC : frOfWit (witOf s) (j * h + 1) 4608 = if s.pSCB2 (j * h + 1) then 1 else 0 := rfl
  have eM : frOfWit (witOf s) (j * h + 1) 2969 = if s.pMAT (j * h + 1) then 1 else 0 := rfl
  have eL : frOfWit (witOf s) (j * h + 1) 4374 = if s.pSLOCKW (j * h + 1) then 1 else 0 := rfl
  have eR : frOfWit (witOf s) (j * h + 1) 4375 = if s.pSRELW (j * h + 1) then 1 else 0 := rfl
  have eG : frOfWit (witOf s) (j * h + 1) 4376 = if s.pSREGW (j * h + 1) then 1 else 0 := rfl
  rw [eI, eC, eM, eL, eR, eG, sc, hI, hM, hL, hR, hG]
  beta_reduce
  rw [ot]
  obtain ⟨k, hk⟩ : ∃ k, a.op = k := ⟨_, rfl⟩
  rw [hk] at hop ⊢
  interval_cases k <;> simp

/-- The leaf's left word is the spec's word once its four lanes match the spec. -/
theorem opWord_eq_specWord (t : Trace) (r : Nat) (a : Specie.Protocol.ExecLink.OpSpec)
    (h0 : opType t r = (a.op : Int)) (h1 : t.main r 4373 = (a.txi : Int))
    (h2 : t.main r 5389 = ((a.slot % 65536 : Nat) : Int)) (h3 : t.main r 5390 = ((a.slot / 65536 : Nat) : Int))
    (h4 : t.main r 6056 = ((a.gross % 65536 : Nat) : Int))
    (h5 : t.main r 6057 = ((a.gross / 65536 : Nat) : Int)) :
    opWord t r = Specie.Protocol.ExecLink.specWord a := by
  funext i
  simp only [opWord, Specie.Protocol.ExecLink.specWord, Specie.Protocol.w]
  rcases i with ⟨i, hi⟩
  by_cases a0 : i = 0
  · subst a0; simpa using h0
  by_cases a1 : i = 1
  · subst a1; simpa using h1
  by_cases a2 : i = 2
  · subst a2; simpa using h2
  by_cases a3 : i = 3
  · subst a3; simpa using h3
  simp [a0, a1, a2, a3, h4, h5]

/-- RIGHTB on a spend segment's op row is the perm-72 output. -/
theorem rightb_spend (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat)
    (h5 : fr r 4375 = 0) (h4 : fr r 4374 = 0) (h6 : fr r 4376 = 0) (i : Nat) (hi : i < 12) :
    Specie.Machines.ColBuilder.col (1018 + i) fr pp pub r = fr r (263 + i) := by
  interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c1018, Specie.Machines.ColBuilder.c1019, Specie.Machines.ColBuilder.c1020, Specie.Machines.ColBuilder.c1021, Specie.Machines.ColBuilder.c1022, Specie.Machines.ColBuilder.c1023, Specie.Machines.ColBuilder.c1024, Specie.Machines.ColBuilder.c1025, Specie.Machines.ColBuilder.c1026, Specie.Machines.ColBuilder.c1027, Specie.Machines.ColBuilder.c1028, Specie.Machines.ColBuilder.c1029, h5, h4, h6]

end Specie.Machines.DigestRows
