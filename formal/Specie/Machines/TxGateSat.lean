import Specie.Machines.PlaceSat
import Specie.Machines.SegGrammar
import Mathlib.Tactic

/-!
The transaction-structure gates, proved from the segment grammar.
`OpStructure.ogc370-372,400` and `Specie.Extracted.TxVersion.ogc68-75` constrain the flag columns
`OUT`, `DEL`, `STXEW`, `SLKTX`, `SRGTX` and the lock/register selectors across segment boundaries.
`Specie.Machines.WitnessSel.GR` (proved for a valid block in `SegGrammar`) says what may sit next
to what; this module reads each gate off it. A row's flags are functions of its segment
(`flags_of`), `OUT` is `[op = 1 and txi >= 1]` (`out_val`), and at a segment end the next row is
the next segment's.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

namespace Specie.Machines.TxGateSat

open Specie.Trace Specie.Lift Specie.AuthModP Specie.Machines.DefBridge Specie.Machines.WitnessInput Specie.Machines.WitnessCond
open Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.SelDataSat Specie.Machines.PlaceSat Specie.Protocol.ExecLink

section helpers
variable {t : Trace} {segs h n : Nat} {ss : List OpSpec} {s : SelData} {fr : Nat → Specie.Machines.ColBuilder.Row}

theorem succ_div (hh : 0 < h) (r : Nat) (hm : r % h = h - 1) : (r + 1) / h = r / h + 1 := by
  have a := Nat.div_add_mod' r h
  have e : r + 1 = (r / h + 1) * h := by rw [Nat.add_mul, Nat.one_mul]; omega
  rw [e]; exact Nat.mul_div_cancel _ hh

theorem ot_of (r : Nat) (a : OpSpec) (ha : ss[r / h]? = some a) : otOf ss h r = some a.op := by
  unfold otOf; rw [ha]; rfl

theorem ot_none (r : Nat) (ha : ss[r / h]? = none) : otOf ss h r = none := by
  unfold otOf; rw [ha]; rfl

/-- The op flags of a row, from its segment. -/
theorem flags_of (W : WCols t s) (hop : opPreds (otOf ss h) s) (r : Nat) (a : OpSpec) (ha : ss[r / h]? = some a) :
    t.main r 2954 = (if a.op = 0 then 1 else 0) ∧ t.main r 2955 = (if a.op = 1 ∨ a.op = 4 then 1 else 0)
    ∧ t.main r 4375 = (if a.op = 4 then 1 else 0) ∧ t.main r 4374 = (if a.op = 3 then 1 else 0)
    ∧ t.main r 4376 = (if a.op = 5 then 1 else 0) := by
  obtain ⟨hD, hI, hM, hL, hG, hR, hA⟩ := hop
  have o := ot_of r a ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [W.c2954, hD]; simp [o]
  · rw [W.c2955, hI]; simp [o]
  · rw [W.c4375, hR]; simp [o]
  · rw [W.c4374, hL]; simp [o]
  · rw [W.c4376, hG]; simp [o]

theorem flags_none (W : WCols t s) (hop : opPreds (otOf ss h) s) (r : Nat) (ha : ss[r / h]? = none) :
    t.main r 2954 = 0 ∧ t.main r 2955 = 0 ∧ t.main r 4375 = 0 ∧ t.main r 4374 = 0 ∧ t.main r 4376 = 0 := by
  obtain ⟨hD, hI, hM, hL, hG, hR, hA⟩ := hop
  have o := ot_none r ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [W.c2954, hD]; simp [o]
  · rw [W.c2955, hI]; simp [o]
  · rw [W.c4375, hR]; simp [o]
  · rw [W.c4374, hL]; simp [o]
  · rw [W.c4376, hG]; simp [o]

/-- OUT marks an ordinary output: op = 1 of a real transaction. -/
theorem out_val (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k)
    (W : WCols t s) (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) (r : Nat) (a : OpSpec)
    (ha : ss[r / h]? = some a) :
    t.main r 2959 = if (a.op = 1 ∧ 1 ≤ a.txi) then 1 else 0 := by
  obtain ⟨F0, F1, F2, F3, F4⟩ := flags_of W hop r a ha
  obtain ⟨ver, hadj, hmono, hlast, hs2, hs3, hops, hcbpos, hcb1⟩ := PR.seg
  obtain ⟨L, hL, hot⟩ := PR.scb2
  have p6 : t.pp r 6 = if r < h then 1 else 0 := by rw [hpp, Specie.Machines.EnvOf.pp_6]
  rw [e2959 B r, F1, F2, W.c4608 r, p6]
  have seg0 : r < h → a.op = 1 ∧ a.txi = 0 := by
    intro hr
    have hq : r / h = 0 := Nat.div_eq_of_lt hr
    rw [hq] at ha
    have o := PR.ot0
    unfold otOf at o
    rw [Nat.zero_div, ha] at o
    exact ⟨by simpa using o, PR.cb0txi a ha⟩
  have scb : s.pSCB2 r = true → a.op = 1 ∧ a.txi = 0 := by
    intro hs
    exact ⟨by have := (scb2_ot PR hh r hs).1; rw [ot_of r a ha] at this; simpa using this, PR.cb1txi r hs a ha⟩
  by_cases h14 : a.op = 1 ∨ a.op = 4
  · simp only [h14, if_true]
    by_cases hr6 : r < h
    · have := seg0 hr6
      have hsc : s.pSCB2 r = false := by rw [hL]; simp [Nat.div_eq_of_lt hr6]
      simp [hr6, hsc, this.1, this.2]
    · by_cases hs : s.pSCB2 r = true
      · have := scb hs
        simp [hr6, hs, this.1, this.2]
      · have hs' : s.pSCB2 r = false := by simpa using hs
        rcases h14 with h1 | h4
        · by_cases ht : 1 ≤ a.txi
          · simp [hr6, hs', h1, ht]
          ·
            exfalso
            have htx0 : a.txi = 0 := by omega
            have hk := hcbpos (r / h) a ha h1 htx0
            have hge : 1 ≤ r / h := (Nat.le_div_iff_mul_le hh).2 (by omega)
            have hk1 : r / h = 1 := by omega
            have hsc := PR.seg
            obtain ⟨ver', _, _, _, _, _, _, _, hc1⟩ := PR.seg
            have hr1 : ss[1]? = some a := by rw [← hk1]; exact ha
            have := hc1 a hr1 h1 htx0 r hk1
            exact hs (by simpa using this)
        · simp [hr6, hs', h4]
  · simp only [h14, if_false]
    have h1 : a.op ≠ 1 := fun h => h14 (Or.inl h)
    simp [h1]

end helpers

section ends
variable {t : Trace} {segs h n : Nat} {ss : List OpSpec} {s : SelData} {fr : Nat → Specie.Machines.ColBuilder.Row}

theorem isact_some (W : WCols t s) (hop : opPreds (otOf ss h) s) (r : Nat) (a : OpSpec) (ha : ss[r / h]? = some a)
    (h5 : a.op ≤ 5) : t.main r 2953 = 1 := by
  obtain ⟨hD, hI, hM, hL, hG, hR, hA⟩ := hop
  have o := ot_of r a ha
  rw [W.c2953, hA]
  have : a.op = 0 ∨ a.op = 1 ∨ a.op = 2 ∨ a.op = 3 ∨ a.op = 4 ∨ a.op = 5 := by omega
  rcases this with h0 | h0 | h0 | h0 | h0 | h0 <;> simp [o, h0]

theorem isact_none (W : WCols t s) (hop : opPreds (otOf ss h) s) (r : Nat) (ha : ss[r / h]? = none) :
    t.main r 2953 = 0 := by
  obtain ⟨hD, hI, hM, hL, hG, hR, hA⟩ := hop
  have o := ot_none r ha
  rw [W.c2953, hA]; simp [o]

theorem out_none (B : BuiltF fr t) (W : WCols t s) (hop : opPreds (otOf ss h) s) (r : Nat)
    (ha : ss[r / h]? = none) : t.main r 2959 = 0 := by
  have F := flags_none W hop r ha
  rw [e2959 B r, F.2.1]; simp

theorem pp3_cases (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (r : Nat) :
    t.pp r 3 = 0 ∨ (r < segs * h ∧ r % h = h - 1 ∧ t.pp r 3 = 1) := by
  rw [hpp, Specie.Machines.EnvOf.pp_3]
  by_cases hc : r < segs * h ∧ r % h = h - 1
  · right; exact ⟨hc.1, hc.2, by rw [if_pos hc]⟩
  · left; rw [if_neg hc]

theorem none_succ (l : List OpSpec) (k : Nat) (h0 : l[k]? = none) : l[k + 1]? = none := by
  rw [List.getElem?_eq_none_iff] at h0 ⊢; omega

theorem some_pred (l : List OpSpec) (k : Nat) (b : OpSpec) (h1 : l[k + 1]? = some b) : ∃ a, l[k]? = some a := by
  have : k < l.length := by have := (List.getElem?_eq_some_iff.1 h1).1; omega
  exact ⟨l[k], List.getElem?_eq_getElem this⟩

/-- STXEW value at a segment end whose next segment exists. -/
theorem stxew_end_some (PR : PlaceRec ss h s) (r : Nat) (hm : r % h = h - 1) (a b : OpSpec)
    (ha : ss[r / h]? = some a) (hb : ss[r / h + 1]? = some b) :
    s.dSTXEW r = if (1 ≤ a.txi ∧ (a.op = 0 ∨ a.op = 1) ∧ ¬(b.txi = a.txi ∧ (b.op = 0 ∨ b.op = 1))) then 1 else 0 := by
  have hl : lastNonTail ss (r / h) = (decide (1 ≤ a.txi ∧ (a.op = 0 ∨ a.op = 1)) &&
      !decide (b.txi = a.txi ∧ (b.op = 0 ∨ b.op = 1))) := by
    unfold lastNonTail; simp [ha, hb]
  rw [PR.stxew]; unfold stxewAt; rw [hl]
  by_cases hA : 1 ≤ a.txi ∧ (a.op = 0 ∨ a.op = 1) <;> by_cases hB : b.txi = a.txi ∧ (b.op = 0 ∨ b.op = 1) <;>
    simp [hm, hA, hB]

end ends

section gates1
variable {t : Trace} {segs h n : Nat} {ss : List OpSpec} {s : SelData} {fr : Nat → Specie.Machines.ColBuilder.Row}

theorem stxew_end_none (PR : PlaceRec ss h s) (r : Nat) (hm : r % h = h - 1) (a : OpSpec)
    (ha : ss[r / h]? = some a) (hb : ss[r / h + 1]? = none) :
    s.dSTXEW r = if (1 ≤ a.txi ∧ (a.op = 0 ∨ a.op = 1)) then 1 else 0 := by
  have hl : lastNonTail ss (r / h) = decide (1 ≤ a.txi ∧ (a.op = 0 ∨ a.op = 1)) := by
    unfold lastNonTail; simp [ha, hb]
  rw [PR.stxew]; unfold stxewAt; rw [hl]
  by_cases hA : 1 ≤ a.txi ∧ (a.op = 0 ∨ a.op = 1) <;> simp [hm, hA]

theorem stxew_none (PR : PlaceRec ss h s) (r : Nat) (ha : ss[r / h]? = none) : s.dSTXEW r = 0 := by
  rw [PR.stxew]; unfold stxewAt lastNonTail; simp [ha]

theorem g_os370 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.OpStructure.ogc370 := by
  obtain ⟨ver, hadj, hmono, hlast, hs2, hs3, hops, hcbpos, hcb1⟩ := PR.seg
  refine sat_of_trans (fun r _ _ => by simp [Specie.Extracted.OpStructure.ogc370]) (fun r _ hT => ?_)
  show (1 : Int) * ((t.pp r 3 * (1 - t.main r 2953)) * t.main (r + 1) 2953) % 2130706433 = 0
  rcases pp3_cases hpp r with h0 | ⟨hr, hm, h1⟩
  · rw [h0]; simp
  · have hs := succ_div hh r hm
    rw [h1]
    cases ha : ss[r / h]? with
    | some a => rw [isact_some W hop r a ha (hops _ a ha).1]; simp
    | none =>
      have hb : ss[(r + 1) / h]? = none := by rw [hs]; exact none_succ ss _ ha
      rw [isact_none W hop (r + 1) hb]; simp

theorem g_os371 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.OpStructure.ogc371 := by
  obtain ⟨ver, hadj, hmono, hlast, hs2, hs3, hops, hcbpos, hcb1⟩ := PR.seg
  refine sat_of_trans (fun r _ _ => by simp [Specie.Extracted.OpStructure.ogc371]) (fun r _ hT => ?_)
  show (1 : Int) * ((t.pp r 3 * (1 - t.main (r + 1) 2953)) * t.main r 2954) % 2130706433 = 0
  rcases pp3_cases hpp r with h0 | ⟨hr, hm, h1⟩
  · rw [h0]; simp
  · have hs := succ_div hh r hm
    rw [h1]
    cases hb : ss[r / h + 1]? with
    | some b =>
      have hb' : ss[(r + 1) / h]? = some b := by rw [hs]; exact hb
      rw [isact_some W hop (r + 1) b hb' (hops _ b hb).1]; simp
    | none =>
      cases ha : ss[r / h]? with
      | some a =>
        have hnd := (hlast (r / h) a ha hb).1
        rw [(flags_of W hop r a ha).1]; simp [hnd]
      | none => rw [(flags_none W hop r ha).1]; simp

theorem g_os372 (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.OpStructure.ogc372 := by
  obtain ⟨ver, hadj, hmono, hlast, hs2, hs3, hops, hcbpos, hcb1⟩ := PR.seg
  refine sat_of_trans (fun r _ _ => by simp [Specie.Extracted.OpStructure.ogc372]) (fun r _ hT => ?_)
  show (1 : Int) * ((t.pp r 3 * t.main (r + 1) 2959) * ((1 - t.main r 2954) - t.main r 2959)) % 2130706433 = 0
  rcases pp3_cases hpp r with h0 | ⟨hr, hm, h1⟩
  · rw [h0]; simp
  · have hs := succ_div hh r hm
    rw [h1]
    cases hb : ss[r / h + 1]? with
    | none =>
      have hb' : ss[(r + 1) / h]? = none := by rw [hs]; exact hb
      rw [out_none B W hop (r + 1) hb']; simp
    | some b =>
      have hb' : ss[(r + 1) / h]? = some b := by rw [hs]; exact hb
      rw [out_val B hpp W hop PR hh (r + 1) b hb']
      by_cases hbo : b.op = 1 ∧ 1 ≤ b.txi
      · obtain ⟨a, ha⟩ := some_pred ss (r / h) b hb
        have g := (hadj (r / h) a b ha hb).1 hbo.1 hbo.2
        rw [(flags_of W hop r a ha).1, out_val B hpp W hop PR hh r a ha]
        rcases g.1 with h0 | h1'
        · simp [h0, hbo]
        · simp [h1', g.2.2, hbo]
      · simp [hbo]

end gates1

section gates2
variable {t : Trace} {segs h n : Nat} {ss : List OpSpec} {s : SelData} {fr : Nat → Specie.Machines.ColBuilder.Row}

theorem e4377 (B : BuiltF fr t) (r : Nat) : t.main r 4377 = t.main r 2963 * t.main r 4378 := by
  rw [B 4377 r, B 2963 r, B 4378 r]; rfl

/-- At a segment end, STXEW = OUT * (1 - OUT') + STXLOCKW * (1 - OUT). -/
theorem g_os400 (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.OpStructure.ogc400 := by
  obtain ⟨ver, hadj, hmono, hlast, hs2, hs3, hops, hcbpos, hcb1⟩ := PR.seg
  refine sat_of_trans (fun r _ _ => by simp [Specie.Extracted.OpStructure.ogc400]) (fun r _ hT => ?_)
  show (1 : Int) * (t.pp r 3 * ((t.main r 2963 - t.main r 2959 * (1 - t.main (r + 1) 2959))
      - t.main r 4377 * (1 - t.main r 2959))) % 2130706433 = 0
  rcases pp3_cases hpp r with h0 | ⟨hr, hm, h1⟩
  · rw [h0]; simp
  · have hs := succ_div hh r hm
    rw [h1, e4377 B r, W.c2963 r]
    cases ha : ss[r / h]? with
    | none =>
      rw [stxew_none PR r ha, out_none B W hop r ha]; simp
    | some a =>
      have hOUT := out_val B hpp W hop PR hh r a ha
      by_cases hA : 1 ≤ a.txi ∧ (a.op = 0 ∨ a.op = 1)
      ·
        rcases hA.2 with hdel | hout
        ·
          have hOUT0 : t.main r 2959 = 0 := by rw [hOUT]; simp [hdel]
          cases hb : ss[r / h + 1]? with
          | none => exact absurd hdel ((hlast (r / h) a ha hb).1)
          | some b =>
            have g := hadj (r / h) a b ha hb
            have hb3 := g.2.2.1 hdel
            have hstx := stxew_end_some PR r hm a b ha hb
            rw [hOUT0]
            by_cases hb' : b.op = 3
            · have hver2 : ver b.txi = 2 := g.2.2.2.2.2.2.2.1.1 hb'
              have hsame : b.txi = a.txi := hb3.1
              have hslk : t.main r 4378 = 1 := by
                rw [W.c4378 r, hs2 r a ha]
                simp [hA.1, hdel, hsame ▸ hver2]
              have hstx1 : s.dSTXEW r = 1 := by
                rw [hstx, if_pos]
                exact ⟨hA.1, hA.2, fun hc => by omega⟩
              rw [hstx1, hslk]; simp
            · have hstx0 : s.dSTXEW r = 0 := by
                rw [hstx, if_neg]
                intro hc
                apply hc.2.2
                refine ⟨hb3.1, ?_⟩
                rcases hb3.2 with h0 | h1 | h3
                · exact Or.inl h0
                · exact Or.inr h1
                · exact absurd h3 hb'
              rw [hstx0]; simp
        ·
          have hOUT1 : t.main r 2959 = 1 := by rw [hOUT]; simp [hout, hA.1]
          cases hb : ss[r / h + 1]? with
          | none =>
            have hb' : ss[(r + 1) / h]? = none := by rw [hs]; exact hb
            rw [out_none B W hop (r + 1) hb', stxew_end_none PR r hm a ha hb, hOUT1]
            simp [hA.1, hA.2]
          | some b =>
            have hb' : ss[(r + 1) / h]? = some b := by rw [hs]; exact hb
            have g := hadj (r / h) a b ha hb
            have hstx := stxew_end_some PR r hm a b ha hb
            rw [out_val B hpp W hop PR hh (r + 1) b hb', hstx, hOUT1]
            by_cases hbo : b.op = 1 ∧ 1 ≤ b.txi
            · have hsame := (g.1 hbo.1 hbo.2).2.1
              simp [hbo, hA.1, hA.2, hsame]
            · have hnot : ¬(b.txi = a.txi ∧ (b.op = 0 ∨ b.op = 1)) := by
                rintro ⟨hsame, hb01⟩
                have := g.2.1 hout hA.1 hsame (by rcases hb01 with h0 | h1 <;> omega)
                rcases hb01 with h0 | h1
                · rcases this with h' | h' | h' <;> omega
                · exact hbo ⟨h1, by omega⟩
              simp [hbo, hA.1, hA.2, hnot]
      ·
        have hstx0 : s.dSTXEW r = 0 := by
          cases hb : ss[r / h + 1]? with
          | none => rw [stxew_end_none PR r hm a ha hb, if_neg hA]
          | some b => rw [stxew_end_some PR r hm a b ha hb, if_neg]; exact fun hc => hA ⟨hc.1, hc.2.1⟩
        have hOUT0 : t.main r 2959 = 0 := by
          rw [hOUT]
          by_cases hc : a.op = 1 ∧ 1 ≤ a.txi
          · exact absurd ⟨hc.2, Or.inr hc.1⟩ hA
          · simp [hc]
        rw [hstx0, hOUT0]; simp

end gates2

section gates3
variable {t : Trace} {segs h n : Nat} {ss : List OpSpec} {s : SelData} {fr : Nat → Specie.Machines.ColBuilder.Row}

theorem e2962 (B : BuiltF fr t) (r : Nat) : t.main r 2962 = t.main r 2954 * (1 - t.main r 2960) := by
  rw [B 2962 r, B 2954 r, B 2960 r]; rfl

theorem e2960_succ (B : BuiltF fr t) (r : Nat) :
    t.main (r + 1) 2960 = t.pp r 3 * t.main r 2954 + (1 - t.pp r 3) * t.main r 2960 := by
  rw [B 2960 (r + 1), B 2954 r, B 2960 r]; rfl

/-- The lock-transaction selector of a segment. -/
theorem slk_val (W : WCols t s) (ver : Nat → Nat)
    (hs2 : ∀ (r : Nat) (a : OpSpec), ss[r / h]? = some a → s.pSLKTX r = decide (1 ≤ a.txi ∧ a.op ≠ 4 ∧ ver a.txi = 2))
    (r : Nat) (a : OpSpec) (ha : ss[r / h]? = some a) :
    t.main r 4378 = if (1 ≤ a.txi ∧ a.op ≠ 4 ∧ ver a.txi = 2) then 1 else 0 := by
  rw [W.c4378 r, hs2 r a ha]; simp

theorem srg_val (W : WCols t s) (ver : Nat → Nat)
    (hs3 : ∀ (r : Nat) (a : OpSpec), ss[r / h]? = some a → s.pSRGTX r = decide (1 ≤ a.txi ∧ a.op ≠ 4 ∧ ver a.txi = 3))
    (r : Nat) (a : OpSpec) (ha : ss[r / h]? = some a) :
    t.main r 4380 = if (1 ≤ a.txi ∧ a.op ≠ 4 ∧ ver a.txi = 3) then 1 else 0 := by
  rw [W.c4380 r, hs3 r a ha]; simp

/-- A bridge transaction's last non-tail segment is followed by its tail. -/
theorem g_tv68 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) (g : Gate)
    (hg : g = Specie.Extracted.TxVersion.ogc68 ∨ g = Specie.Extracted.SloSeg.ogc58) : SatModP t g := by
  obtain ⟨ver, hadj, hmono, hlast, hs2, hs3, hops, hcbpos, hcb1⟩ := PR.seg
  have hgg : ∀ l n' lp np pub_ FIRST LAST TRANS, g l n' lp np pub_ FIRST LAST TRANS
      = TRANS * (((l 2963) * (l 4378)) * ((1) - (n' 4374))) := by
    intro l n' lp np pub_ FIRST LAST TRANS
    rcases hg with rfl | rfl <;> rfl
  refine sat_of_trans (fun r _ _ => by rw [hgg]; simp) (fun r _ hT => ?_)
  rw [hgg]
  show (1 : Int) * ((t.main r 2963 * t.main r 4378) * (1 - t.main (r + 1) 4374)) % 2130706433 = 0
  rw [W.c2963 r]
  by_cases hz : s.dSTXEW r = 0
  · rw [hz]; simp
  · obtain ⟨hm, a, ha, htxi, hop01⟩ := stxew_support PR r hz
    have hs := succ_div hh r hm
    rw [slk_val W ver hs2 r a ha]
    by_cases hv2 : ver a.txi = 2
    · cases hb : ss[r / h + 1]? with
      | none =>
        have hl := (hlast (r / h) a ha hb).2
        rcases hop01 with h0 | h1
        · exact absurd h0 (hlast (r / h) a ha hb).1
        · rcases hl h1 with h' | h'
          · omega
          · omega
      | some b =>
        have hb' : ss[(r + 1) / h]? = some b := by rw [hs]; exact hb
        have hstx := stxew_end_some PR r hm a b ha hb
        rw [hstx] at hz
        have hc : 1 ≤ a.txi ∧ (a.op = 0 ∨ a.op = 1) ∧ ¬(b.txi = a.txi ∧ (b.op = 0 ∨ b.op = 1)) := by
          by_contra hc; rw [if_neg hc] at hz; exact hz rfl
        have g7 := (hadj (r / h) a b ha hb).2.2.2.2.2.2.1 hc.2.1 hc.1 (by omega) hc.2.2
        rcases g7.2 with ⟨-, hb3⟩ | ⟨hv3, -⟩
        · rw [(flags_of W hop (r + 1) b hb').2.2.2.1]
          simp [hc.1, hv2, hb3]
        · omega
    · by_cases hlk : 1 ≤ a.txi ∧ a.op ≠ 4 ∧ ver a.txi = 2
      · exact absurd hlk.2.2 hv2
      · rw [if_neg hlk]; simp

end gates3

section gates4
variable {t : Trace} {segs h n : Nat} {ss : List OpSpec} {s : SelData} {fr : Nat → Specie.Machines.ColBuilder.Row}

/-- A register-tx tail follows the last non-tail segment of a register transaction. -/
theorem g_tv69 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.TxVersion.ogc69 := by
  obtain ⟨ver, hadj, hmono, hlast, hs2, hs3, hops, hcbpos, hcb1⟩ := PR.seg
  refine sat_of_trans (fun r _ _ => by simp [Specie.Extracted.TxVersion.ogc69]) (fun r _ hT => ?_)
  show (1 : Int) * ((t.main r 2963 * t.main r 4380) * (1 - t.main (r + 1) 4376)) % 2130706433 = 0
  rw [W.c2963 r]
  by_cases hz : s.dSTXEW r = 0
  · rw [hz]; simp
  · obtain ⟨hm, a, ha, htxi, hop01⟩ := stxew_support PR r hz
    have hs := succ_div hh r hm
    rw [srg_val W ver hs3 r a ha]
    by_cases hv3 : ver a.txi = 3
    · cases hb : ss[r / h + 1]? with
      | none =>
        have hl := (hlast (r / h) a ha hb).2
        rcases hop01 with h0 | h1
        · exact absurd h0 (hlast (r / h) a ha hb).1
        · rcases hl h1 with h' | h'
          · omega
          · omega
      | some b =>
        have hb' : ss[(r + 1) / h]? = some b := by rw [hs]; exact hb
        have hstx := stxew_end_some PR r hm a b ha hb
        rw [hstx] at hz
        have hc : 1 ≤ a.txi ∧ (a.op = 0 ∨ a.op = 1) ∧ ¬(b.txi = a.txi ∧ (b.op = 0 ∨ b.op = 1)) := by
          by_contra hc; rw [if_neg hc] at hz; exact hz rfl
        have g7 := (hadj (r / h) a b ha hb).2.2.2.2.2.2.1 hc.2.1 hc.1 (by omega) hc.2.2
        rcases g7.2 with ⟨hv2, -⟩ | ⟨-, hb5⟩
        · omega
        · rw [(flags_of W hop (r + 1) b hb').2.2.2.2]
          simp [hc.1, hv3, hb5]
    · by_cases hlk : 1 ≤ a.txi ∧ a.op ≠ 4 ∧ ver a.txi = 3
      · exact absurd hlk.2.2 hv3
      · rw [if_neg hlk]; simp

/-- A lock tail's predecessor is a lock transaction's end. -/
theorem g_tv70 (W : WCols t s) (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.TxVersion.ogc70 := by
  obtain ⟨ver, hadj, hmono, hlast, hs2, hs3, hops, hcbpos, hcb1⟩ := PR.seg
  refine sat_of_trans (fun r _ _ => by simp [Specie.Extracted.TxVersion.ogc70]) (fun r _ hT => ?_)
  show (1 : Int) * ((t.main r 2963 * t.main (r + 1) 4374) * (1 - t.main r 4378)) % 2130706433 = 0
  rw [W.c2963 r]
  by_cases hz : s.dSTXEW r = 0
  · rw [hz]; simp
  · obtain ⟨hm, a, ha, htxi, hop01⟩ := stxew_support PR r hz
    have hs := succ_div hh r hm
    cases hb : ss[r / h + 1]? with
    | none =>
      have hb' : ss[(r + 1) / h]? = none := by rw [hs]; exact hb
      rw [(flags_none W hop (r + 1) hb').2.2.2.1]; simp
    | some b =>
      have hb' : ss[(r + 1) / h]? = some b := by rw [hs]; exact hb
      rw [(flags_of W hop (r + 1) b hb').2.2.2.1]
      by_cases hb3 : b.op = 3
      · have g := hadj (r / h) a b ha hb
        have g6 := g.2.2.2.2.2.1 (Or.inl hb3)
        have g8 := g.2.2.2.2.2.2.2.1.1 hb3
        rw [slk_val W ver hs2 r a ha]
        have : 1 ≤ a.txi ∧ a.op ≠ 4 ∧ ver a.txi = 2 := ⟨htxi, by omega, by rw [g6.2.1]; exact g8⟩
        simp [this]
      · simp [hb3]

/-- The register analogue: a register tail's predecessor is a register transaction's end. -/
theorem g_tv71 (W : WCols t s) (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.TxVersion.ogc71 := by
  obtain ⟨ver, hadj, hmono, hlast, hs2, hs3, hops, hcbpos, hcb1⟩ := PR.seg
  refine sat_of_trans (fun r _ _ => by simp [Specie.Extracted.TxVersion.ogc71]) (fun r _ hT => ?_)
  show (1 : Int) * ((t.main r 2963 * t.main (r + 1) 4376) * (1 - t.main r 4380)) % 2130706433 = 0
  rw [W.c2963 r]
  by_cases hz : s.dSTXEW r = 0
  · rw [hz]; simp
  · obtain ⟨hm, a, ha, htxi, hop01⟩ := stxew_support PR r hz
    have hs := succ_div hh r hm
    cases hb : ss[r / h + 1]? with
    | none =>
      have hb' : ss[(r + 1) / h]? = none := by rw [hs]; exact hb
      rw [(flags_none W hop (r + 1) hb').2.2.2.2]; simp
    | some b =>
      have hb' : ss[(r + 1) / h]? = some b := by rw [hs]; exact hb
      rw [(flags_of W hop (r + 1) b hb').2.2.2.2]
      by_cases hb5 : b.op = 5
      · have g := hadj (r / h) a b ha hb
        have g6 := g.2.2.2.2.2.1 (Or.inr hb5)
        have g8 := g.2.2.2.2.2.2.2.1.2 hb5
        rw [srg_val W ver hs3 r a ha]
        have : 1 ≤ a.txi ∧ a.op ≠ 4 ∧ ver a.txi = 3 := ⟨htxi, by omega, by rw [g6.2.1]; exact g8⟩
        simp [this]
      · simp [hb5]

/-- A segment ending just before a lock or register tail is a transaction end. -/
theorem g_tv74 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.TxVersion.ogc74 := by
  obtain ⟨ver, hadj, hmono, hlast, hs2, hs3, hops, hcbpos, hcb1⟩ := PR.seg
  refine sat_of_trans (fun r _ _ => by simp [Specie.Extracted.TxVersion.ogc74]) (fun r _ hT => ?_)
  show (1 : Int) * (t.pp r 3 * t.main (r + 1) 4374 * (1 - t.main r 2963)) % 2130706433 = 0
  rcases pp3_cases hpp r with h0 | ⟨hr, hm, h1⟩
  · rw [h0]; simp
  · have hs := succ_div hh r hm
    rw [h1, W.c2963 r]
    cases hb : ss[r / h + 1]? with
    | none =>
      have hb' : ss[(r + 1) / h]? = none := by rw [hs]; exact hb
      rw [(flags_none W hop (r + 1) hb').2.2.2.1]; simp
    | some b =>
      have hb' : ss[(r + 1) / h]? = some b := by rw [hs]; exact hb
      rw [(flags_of W hop (r + 1) b hb').2.2.2.1]
      by_cases hb3 : b.op = 3
      · obtain ⟨a, ha⟩ := some_pred ss (r / h) b hb
        have g6 := (hadj (r / h) a b ha hb).2.2.2.2.2.1 (Or.inl hb3)
        have hstx := stxew_end_some PR r hm a b ha hb
        have : s.dSTXEW r = 1 := by
          rw [hstx, if_pos]
          exact ⟨g6.2.2, g6.1, fun hc => by omega⟩
        rw [this]; simp
      · simp [hb3]

end gates4

section gates5
variable {t : Trace} {segs h n : Nat} {ss : List OpSpec} {s : SelData} {fr : Nat → Specie.Machines.ColBuilder.Row}

/-- Across a segment boundary the tx-version selector is unchanged within a transaction. -/
theorem g_tv72 (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.TxVersion.ogc72 := by
  obtain ⟨ver, hadj, hmono, hlast, hs2, hs3, hops, hcbpos, hcb1⟩ := PR.seg
  refine sat_of_trans (fun r _ _ => by simp [Specie.Extracted.TxVersion.ogc72]) (fun r _ hT => ?_)
  show (1 : Int) * (t.pp r 3 * ((t.main (r + 1) 2959 + t.main (r + 1) 2954) - t.main (r + 1) 2962)
      * (t.main (r + 1) 4378 - t.main r 4378)) % 2130706433 = 0
  rcases pp3_cases hpp r with h0 | ⟨hr, hm, h1⟩
  · rw [h0]; simp
  · have hs := succ_div hh r hm
    rw [h1, e2962 B (r + 1), e2960_succ B r, h1]
    cases hb : ss[r / h + 1]? with
    | none =>
      have hb' : ss[(r + 1) / h]? = none := by rw [hs]; exact hb
      rw [out_none B W hop (r + 1) hb', (flags_none W hop (r + 1) hb').1]; simp
    | some b =>
      have hb' : ss[(r + 1) / h]? = some b := by rw [hs]; exact hb
      obtain ⟨a, ha⟩ := some_pred ss (r / h) b hb
      have g := hadj (r / h) a b ha hb
      have hF := flags_of W hop (r + 1) b hb'
      have hFa := flags_of W hop r a ha
      have hO := out_val B hpp W hop PR hh (r + 1) b hb'
      have same : (a.txi = b.txi ∧ a.op ≠ 4 ∧ b.op ≠ 4) → t.main (r + 1) 4378 = t.main r 4378 := by
        intro hsm
        rw [slk_val W ver hs2 (r + 1) b hb', slk_val W ver hs2 r a ha, hsm.1]
        simp [hsm.2.1, hsm.2.2]
      rw [hO, hF.1, hFa.1]
      by_cases hb1 : b.op = 1 ∧ 1 ≤ b.txi
      · have g1 := g.1 hb1.1 hb1.2
        rw [same ⟨g1.2.1, by omega, by omega⟩]; simp
      · by_cases hb0 : b.op = 0
        · by_cases ha0 : a.op = 0
          · have g3 := g.2.2.1 ha0
            rw [same ⟨g3.1.symm, by omega, by omega⟩]; simp
          · simp [hb0, ha0, hb1]
        · simp [hb0, hb1]

/-- The second tx-version continuity gate across a segment boundary. -/
theorem g_tv73 (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.TxVersion.ogc73 := by
  obtain ⟨ver, hadj, hmono, hlast, hs2, hs3, hops, hcbpos, hcb1⟩ := PR.seg
  refine sat_of_trans (fun r _ _ => by simp [Specie.Extracted.TxVersion.ogc73]) (fun r _ hT => ?_)
  show (1 : Int) * (t.pp r 3 * ((t.main (r + 1) 2959 + t.main (r + 1) 2954) - t.main (r + 1) 2962)
      * (t.main (r + 1) 4380 - t.main r 4380)) % 2130706433 = 0
  rcases pp3_cases hpp r with h0 | ⟨hr, hm, h1⟩
  · rw [h0]; simp
  · have hs := succ_div hh r hm
    rw [h1, e2962 B (r + 1), e2960_succ B r, h1]
    cases hb : ss[r / h + 1]? with
    | none =>
      have hb' : ss[(r + 1) / h]? = none := by rw [hs]; exact hb
      rw [out_none B W hop (r + 1) hb', (flags_none W hop (r + 1) hb').1]; simp
    | some b =>
      have hb' : ss[(r + 1) / h]? = some b := by rw [hs]; exact hb
      obtain ⟨a, ha⟩ := some_pred ss (r / h) b hb
      have g := hadj (r / h) a b ha hb
      have hF := flags_of W hop (r + 1) b hb'
      have hFa := flags_of W hop r a ha
      have hO := out_val B hpp W hop PR hh (r + 1) b hb'
      have same : (a.txi = b.txi ∧ a.op ≠ 4 ∧ b.op ≠ 4) → t.main (r + 1) 4380 = t.main r 4380 := by
        intro hsm
        rw [srg_val W ver hs3 (r + 1) b hb', srg_val W ver hs3 r a ha, hsm.1]
        simp [hsm.2.1, hsm.2.2]
      rw [hO, hF.1, hFa.1]
      by_cases hb1 : b.op = 1 ∧ 1 ≤ b.txi
      · have g1 := g.1 hb1.1 hb1.2
        rw [same ⟨g1.2.1, by omega, by omega⟩]; simp
      · by_cases hb0 : b.op = 0
        · by_cases ha0 : a.op = 0
          · have g3 := g.2.2.1 ha0
            rw [same ⟨g3.1.symm, by omega, by omega⟩]; simp
          · simp [hb0, ha0, hb1]
        · simp [hb0, hb1]

/-- Gate ogc75 is gate ogc400 written with the next row's OUT. -/
theorem g_tv75 (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.TxVersion.ogc75 := g_os400 B hpp W hop PR hh

end gates5

section providers
variable {fr : Nat → Specie.Machines.ColBuilder.Row} {t : Trace}
theorem sat_OpStructure_ogc370 (SR : SelRec fr t) :
    SatModP t Specie.Extracted.OpStructure.ogc370 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_os370 hpp W hop PR hh
theorem sat_OpStructure_ogc371 (SR : SelRec fr t) :
    SatModP t Specie.Extracted.OpStructure.ogc371 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_os371 hpp W hop PR hh
theorem sat_OpStructure_ogc372 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.OpStructure.ogc372 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_os372 B hpp W hop PR hh
theorem sat_OpStructure_ogc400 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.OpStructure.ogc400 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_os400 B hpp W hop PR hh
theorem sat_TxVersion_ogc68 (SR : SelRec fr t) :
    SatModP t Specie.Extracted.TxVersion.ogc68 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_tv68 hpp W hop PR hh _ (Or.inl rfl)
theorem sat_SloSeg_ogc58 (SR : SelRec fr t) :
    SatModP t Specie.Extracted.SloSeg.ogc58 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_tv68 hpp W hop PR hh _ (Or.inr rfl)
theorem sat_TxVersion_ogc69 (SR : SelRec fr t) :
    SatModP t Specie.Extracted.TxVersion.ogc69 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_tv69 hpp W hop PR hh
theorem sat_TxVersion_ogc70 (SR : SelRec fr t) :
    SatModP t Specie.Extracted.TxVersion.ogc70 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_tv70 W hop PR hh
theorem sat_TxVersion_ogc71 (SR : SelRec fr t) :
    SatModP t Specie.Extracted.TxVersion.ogc71 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_tv71 W hop PR hh
theorem sat_TxVersion_ogc72 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.TxVersion.ogc72 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_tv72 B hpp W hop PR hh
theorem sat_TxVersion_ogc73 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.TxVersion.ogc73 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_tv73 B hpp W hop PR hh
theorem sat_TxVersion_ogc74 (SR : SelRec fr t) :
    SatModP t Specie.Extracted.TxVersion.ogc74 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_tv74 hpp W hop PR hh
theorem sat_TxVersion_ogc75 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.TxVersion.ogc75 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_tv75 B hpp W hop PR hh

end providers

end Specie.Machines.TxGateSat
