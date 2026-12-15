import Specie.Machines.TxGateSat

/-!
Latch gates of the segment grammar: the trace columns that carry a value across segment boundaries.
Covers the previous segment's OUT latch (column 2965), the delete-seen latches, the HASNEXT and
last-output flags, and the NOUT latch (column 4828, the number of a transaction's outputs).
Each theorem derives a latch's behaviour (constant within a segment, loaded at the boundary)
from the machine-extracted gates, and uses it to discharge one structural gate of the op grammar.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.TxLatchSat

open Specie.Trace Specie.Lift Specie.AuthModP Specie.Machines.DefBridge Specie.Gen.WitnessBool Specie.Machines.SelDataSat
open Specie.Machines.PlaceSat Specie.Machines.WitnessSel Specie.Machines.TxGateSat Specie.Protocol.ExecLink

variable {t : Trace} {segs h n : Nat} {ss : List OpSpec} {s : SelData} {fr : Nat → Specie.Machines.ColBuilder.Row}

theorem e2965_succ (B : BuiltF fr t) (r : Nat) :
    t.main (r + 1) 2965 = t.pp r 3 * t.main r 2959 + (1 - t.pp r 3) * t.main r 2965 := by
  rw [B 2965 (r + 1), B 2959 r, B 2965 r]; rfl

/-- The OUT latch holds the previous segment's OUT on every row of a segment. -/
theorem latch2965 (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k)
    (hh : 0 < h) (k : Nat) (hk : k < segs) :
    ∀ j, j < h → t.main ((k + 1) * h + j) 2965 = t.main (k * h + h - 1) 2959 := by
  intro j
  induction j with
  | zero =>
    intro _
    have hr : k * h + h - 1 < segs * h ∧ (k * h + h - 1) % h = h - 1 := by
      constructor
      · have : (k + 1) * h ≤ segs * h := Nat.mul_le_mul_right _ hk
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · have : k * h + h - 1 = k * h + (h - 1) := by omega
        rw [this, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have h3 : t.pp (k * h + h - 1) 3 = 1 := by
      rw [hpp, Specie.Machines.EnvOf.pp_3, if_pos hr]
    have e : (k + 1) * h + 0 = (k * h + h - 1) + 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
    rw [e, e2965_succ B, h3]; simp
  | succ j ih =>
    intro hj
    have hr : ¬ (((k + 1) * h + j) < segs * h ∧ ((k + 1) * h + j) % h = h - 1) := by
      intro hc
      have : ((k + 1) * h + j) % h = j := by
        rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    have h3 : t.pp ((k + 1) * h + j) 3 = 0 := by
      rw [hpp, Specie.Machines.EnvOf.pp_3, if_neg hr]
    have e : (k + 1) * h + (j + 1) = ((k + 1) * h + j) + 1 := by omega
    rw [e, e2965_succ B, h3, ih (by omega)]; simp

theorem div_prev (hh : 0 < h) (k : Nat) : (k * h + h - 1) / h = k := by
  exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)

theorem g_reg470 (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k)
    (W : WCols t s) (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) (hlen : ss.length ≤ segs)
    (g : Gate) (hg : g = Specie.Extracted.OpStructure.ogc470 ∨ g = Specie.Extracted.OpSelectors.ogc13) :
    SatModP t g := by
  obtain ⟨ver, hadj, hmono, hlast, hs2, hs3, hops, hcbpos, hcb1⟩ := PR.seg
  have hgg : ∀ l n' lp np pub_ FIRST LAST TRANS, g l n' lp np pub_ FIRST LAST TRANS = (l 4376) * ((1) - (l 2965)) := by
    intro l n' lp np pub_ FIRST LAST TRANS
    rcases hg with rfl | rfl <;> rfl
  intro r _
  rw [hgg]
  show t.main r 4376 * (1 - t.main r 2965) % 2130706433 = 0
  cases ha : ss[r / h]? with
  | none => rw [(flags_none W hop r ha).2.2.2.2]; simp
  | some a =>
    rw [(flags_of W hop r a ha).2.2.2.2]
    by_cases h5 : a.op = 5
    · rcases Nat.eq_zero_or_pos (r / h) with h0 | hk
      · exfalso
        have o := PR.ot0
        have o' := ot_of r a ha
        rw [h0] at ha
        have : otOf ss h 0 = some a.op := by unfold otOf; rw [Nat.zero_div, ha]; rfl
        rw [this] at o; simp at o; omega
      · obtain ⟨k, hk'⟩ : ∃ k, r / h = k + 1 := ⟨r / h - 1, by omega⟩
        rw [hk'] at ha
        obtain ⟨p, hp⟩ := some_pred ss k a ha
        have hkl : k < segs := by
          have := (List.getElem?_eq_some_iff.1 ha).1; omega
        have hj : r % h < h := Nat.mod_lt _ hh
        have hr : r = (k + 1) * h + r % h := by
          have := Nat.div_add_mod r h; rw [hk', Nat.mul_comm h (k + 1)] at this; exact this.symm
        have hlatch := latch2965 B hpp hh k hkl (r % h) hj
        rw [← hr] at hlatch
        rw [hlatch]
        have hp' : ss[(k * h + h - 1) / h]? = some p := by rw [div_prev hh]; exact hp
        have hOUT := out_val B hpp W hop PR hh (k * h + h - 1) p hp'
        have g6 := (hadj k p a hp ha).2.2.2.2.2.1 (Or.inr h5)
        have g3 := (hadj k p a hp ha).2.2.1
        have hp1 : p.op = 1 := by
          rcases g6.1 with h0' | h1'
          · exfalso; have := g3 h0'; omega
          · exact h1'
        rw [hOUT]
        have hat : 1 ≤ a.txi := by have := g6.2.1; have := g6.2.2; omega
        simp [hp1, g6.2.2, hat, h5]
    · simp [h5]

theorem pp3_zero_in (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (hh : 0 < h) (m j : Nat)
    (hj : j + 1 < h) : t.pp (m * h + j) 3 = 0 := by
  rw [hpp, Specie.Machines.EnvOf.pp_3, if_neg]
  intro hc
  have : (m * h + j) % h = j := by
    rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  omega

theorem pp3_one_end (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (hh : 0 < h) (m : Nat)
    (hm : m < segs) : t.pp (m * h + h - 1) 3 = 1 := by
  have hr : m * h + h - 1 < segs * h ∧ (m * h + h - 1) % h = h - 1 := by
    constructor
    · have : (m + 1) * h ≤ segs * h := Nat.mul_le_mul_right _ hm
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have : m * h + h - 1 = m * h + (h - 1) := by omega
      rw [this, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hpp, Specie.Machines.EnvOf.pp_3, if_pos hr]

/-- A latch with the boundary recurrence is constant inside a segment. -/
theorem seg_hold (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (hh : 0 < h) (c : Nat)
    (f : Nat → Int)
    (hrec : ∀ r, t.main (r + 1) c = t.pp r 3 * f r + (1 - t.pp r 3) * t.main r c) (m : Nat) :
    ∀ j, j < h → t.main (m * h + j) c = t.main (m * h) c := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have e : m * h + (j + 1) = (m * h + j) + 1 := by omega
    rw [e, hrec, pp3_zero_in hpp hh m j hj, ih (by omega)]; simp

/-- Such a latch loads the previous segment's last-row value at the segment boundary. -/
theorem seg_load (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (hh : 0 < h) (c : Nat)
    (f : Nat → Int)
    (hrec : ∀ r, t.main (r + 1) c = t.pp r 3 * f r + (1 - t.pp r 3) * t.main r c) (m : Nat) (hm : m < segs) :
    t.main ((m + 1) * h) c = f (m * h + h - 1) := by
  have e : (m + 1) * h = (m * h + h - 1) + 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
  rw [e, hrec, pp3_one_end hpp hh m hm]; simp

theorem e2960_rec (B : BuiltF fr t) (r : Nat) :
    t.main (r + 1) 2960 = t.pp r 3 * t.main r 2954 + (1 - t.pp r 3) * t.main r 2960 := e2960_succ B r

theorem e2961_rec (B : BuiltF fr t) (r : Nat) :
    t.main (r + 1) 2961 = t.pp r 3 * ((t.main r 2961 + t.main r 2954) - t.main r 2961 * t.main r 2954)
      + (1 - t.pp r 3) * t.main r 2961 := by
  rw [B 2961 (r + 1), B 2954 r, B 2961 r]; rfl

/-- A segment's DEL flag is 0 or 1, and 0 for a missing segment. -/
theorem del_val (W : WCols t s) (hop : opPreds (otOf ss h) s) (r : Nat) :
    t.main r 2954 = (match ss[r / h]? with | some a => if a.op = 0 then 1 else 0 | none => 0) := by
  cases ha : ss[r / h]? with
  | none => exact (flags_none W hop r ha).1
  | some a => exact (flags_of W hop r a ha).1

theorem latch2961 (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k)
    (W : WCols t s) (hop : opPreds (otOf ss h) s) (hh : 0 < h) :
    ∀ m, m ≤ segs → ∀ j, j < h →
      t.main (m * h + j) 2961 = if (∃ i, i < m ∧ ∃ a, ss[i]? = some a ∧ a.op = 0) then 1 else 0 := by
  have hrec := e2961_rec B (fr := fr) (t := t)
  intro m
  induction m with
  | zero =>
    intro _ j hj
    have h0 := seg_hold hpp hh 2961 _ hrec 0 j hj
    have hb : t.main 0 2961 = 0 := by rw [B 2961 0]; rfl
    rw [Nat.zero_mul, Nat.zero_add] at h0 ⊢
    rw [h0, hb]; simp
  | succ m ih =>
    intro hm j hj
    have h1 := seg_hold hpp hh 2961 _ hrec (m + 1) j hj
    have h2 := seg_load hpp hh 2961 _ hrec m (by omega)
    rw [h1, h2]
    have hx := ih (by omega) (h - 1) (by omega)
    have e : m * h + (h - 1) = m * h + h - 1 := by omega
    rw [e] at hx
    rw [hx, del_val W hop (m * h + h - 1), div_prev hh m]
    cases hs : ss[m]? with
    | none =>
      by_cases hE : ∃ i, i < m ∧ ∃ a, ss[i]? = some a ∧ a.op = 0
      · have hE' : ∃ i, i < m + 1 ∧ ∃ a, ss[i]? = some a ∧ a.op = 0 := by
          obtain ⟨i, hi, a, ha, ho⟩ := hE; exact ⟨i, by omega, a, ha, ho⟩
        simp only [Nat.lt_succ_iff] at hE'
        simp [hE, hE']
      · have hE' : ¬ ∃ i, i < m + 1 ∧ ∃ a, ss[i]? = some a ∧ a.op = 0 := by
          rintro ⟨i, hi, a, ha, ho⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
          · exact hE ⟨i, h', a, ha, ho⟩
          · subst h'; rw [hs] at ha; cases ha
        simp only [Nat.lt_succ_iff] at hE'
        simp [hE, hE']
    | some a =>
      by_cases hE : ∃ i, i < m ∧ ∃ a, ss[i]? = some a ∧ a.op = 0
      · have hE' : ∃ i, i < m + 1 ∧ ∃ a, ss[i]? = some a ∧ a.op = 0 := by
          obtain ⟨i, hi, a, ha, ho⟩ := hE; exact ⟨i, by omega, a, ha, ho⟩
        simp only [Nat.lt_succ_iff] at hE'
        by_cases hd : a.op = 0 <;> simp [hE, hE', hd]
      · by_cases hd : a.op = 0
        · have hE' : ∃ i, i < m + 1 ∧ ∃ a, ss[i]? = some a ∧ a.op = 0 := ⟨m, by omega, a, hs, hd⟩
          simp only [Nat.lt_succ_iff] at hE'
          simp [hE, hE', hd]
        · have hE' : ¬ ∃ i, i < m + 1 ∧ ∃ a, ss[i]? = some a ∧ a.op = 0 := by
            rintro ⟨i, hi, b, hb, ho⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
            · exact hE ⟨i, h', b, hb, ho⟩
            · subst h'; rw [hs] at hb; cases hb; exact hd ho
          simp only [Nat.lt_succ_iff] at hE'
          simp [hE, hE', hd]

theorem latch2960 (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k)
    (W : WCols t s) (hop : opPreds (otOf ss h) s) (hh : 0 < h) (m : Nat) (hm : m < segs) (j : Nat) (hj : j < h) :
    t.main ((m + 1) * h + j) 2960 = (match ss[m]? with | some a => if a.op = 0 then 1 else 0 | none => 0) := by
  have hrec := e2960_rec B (fr := fr) (t := t)
  rw [seg_hold hpp hh 2960 _ hrec (m + 1) j hj, seg_load hpp hh 2960 _ hrec m hm,
    del_val W hop (m * h + h - 1), div_prev hh m]

theorem latch2960_zero (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k)
    (hh : 0 < h) (j : Nat) (hj : j < h) : t.main j 2960 = 0 := by
  have hrec := e2960_rec B (fr := fr) (t := t)
  have h0 := seg_hold hpp hh 2960 _ hrec 0 j hj
  have hb : t.main 0 2960 = 0 := by rw [B 2960 0]; rfl
  rw [Nat.zero_mul, Nat.zero_add] at h0
  rw [h0, hb]

private theorem prevBridge_rec (B : BuiltF fr t) (r : Nat) :
    t.main (r+1) 6053 = t.pp r 3 * (t.main r 4374 + t.main r 4376)
      + (1 - t.pp r 3) * t.main r 6053 := by
  rw [B 6053 (r+1), B 4374 r, B 4376 r, B 6053 r]; rfl

/-- A delete opening a run after a delete has been seen follows an output. -/
theorem g_del18 (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k)
    (W : WCols t s) (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) (hlen : ss.length ≤ segs) :
    SatModP t Specie.Extracted.OpStructure.ogc18 := by
  obtain ⟨ver, hadj, hmono, hlast, hs2, hs3, hops, hcbpos, hcb1⟩ := PR.seg
  intro r _
  show t.main r 2962 * t.main r 2961 * (1 - t.main r 2965 - t.main r 6053) % 2130706433 = 0
  rw [e2962 B r]
  cases ha : ss[r / h]? with
  | none => rw [(flags_none W hop r ha).1]; simp
  | some a =>
    rw [(flags_of W hop r a ha).1]
    by_cases hd : a.op = 0
    · obtain ⟨k0, hk0⟩ : ∃ k0, r / h = k0 := ⟨_, rfl⟩
      have hkl : r / h < segs := by
        have := (List.getElem?_eq_some_iff.1 ha).1; omega
      have hj : r % h < h := Nat.mod_lt _ hh
      have hr : r = (r / h) * h + r % h := by
        have := Nat.div_add_mod r h; rw [Nat.mul_comm h] at this; exact this.symm
      rcases Nat.eq_zero_or_pos (r / h) with h0 | hk
      · have hrh : r < h := by
          have := Nat.div_add_mod r h; rw [h0] at this; simp at this; omega
        have := latch2960_zero B hpp hh r hrh
        rw [this]
        have l1 := latch2961 B hpp W hop hh (r / h) (by omega) (r % h) hj
        rw [← hr, h0] at l1
        simp at l1
        rw [l1]; simp
      · obtain ⟨k, hk'⟩ : ∃ k, r / h = k + 1 := ⟨r / h - 1, by omega⟩
        rw [hk'] at ha hkl hr
        have l0 := latch2960 B hpp W hop hh k (by omega) (r % h) hj
        rw [← hr] at l0
        rw [l0]
        obtain ⟨p, hp⟩ := some_pred ss k a ha
        rw [hp]
        by_cases hpd : p.op = 0
        · simp [hpd]
        · have l1 := latch2961 B hpp W hop hh (k + 1) (by omega) (r % h) hj
          rw [← hr] at l1
          rw [l1]
          by_cases hE : ∃ i, i < k + 1 ∧ ∃ b, ss[i]? = some b ∧ b.op = 0
          · obtain ⟨i, hi, q, hq, hqd⟩ := hE
            have hik : i < k := by
              rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
              · exact h'
              · subst h'; rw [hp] at hq; cases hq; exact absurd hqd hpd
            have hqt : 1 ≤ q.txi := (hops i q hq).2 hqd
            have hle := hmono i k q p (by omega) hq hp
            have g4 := (hadj k p a hp ha).2.2.2.1 hd
            have hp1 : (p.op = 1 ∨ p.op = 3 ∨ p.op = 5) ∧ p.txi + 1 = a.txi := by
              rcases g4 with ⟨h1, -⟩ | h2 | h3
              · exact absurd h1 hpd
              · omega
              · exact h3
            have hl := latch2965 B hpp hh k (by omega) (r % h) hj
            rw [← hr] at hl
            rw [hl]
            have hp' : ss[(k * h + h - 1) / h]? = some p := by rw [div_prev hh]; exact hp
            rw [out_val B hpp W hop PR hh (k * h + h - 1) p hp']
            have : 1 ≤ p.txi := by omega
            have hb := seg_hold hpp hh 6053 _ (prevBridge_rec B) (k+1) (r%h) hj
            rw [← hr, seg_load hpp hh 6053 _ (prevBridge_rec B) k (by omega)] at hb
            obtain ⟨_, _, _, lock, reg⟩ := flags_of W hop _ p hp'
            rw [hb, lock, reg]
            rcases hp1.1 with h | h | h <;> simp [h, this]
          · simp only [Nat.lt_succ_iff] at hE; simp [hE]
    · simp [hd]

theorem pp36_eq (segs h n r : Nat) :
    Specie.Machines.LayoutJoint.ppAll segs h n r 36 = if h ≤ r ∧ r < 2 * h ∧ r < segs * h then 1 else 0 := rfl

/-- The second-coinbase selector fires only on the second segment's rows. -/
theorem g_os475 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (PR : PlaceRec ss h s) (hh : 0 < h) (hlen : ss.length ≤ segs) :
    SatModP t Specie.Extracted.OpStructure.ogc475 := by
  intro r _
  show t.main r 4608 * (1 - t.pp r 36) % 2130706433 = 0
  by_cases hs : s.pSCB2 r = true
  · obtain ⟨L, hL, hot⟩ := PR.scb2
    have hs' := hs
    rw [hL] at hs'
    simp only [decide_eq_true_eq] at hs'
    obtain ⟨hd, hl⟩ := hs'
    have ho := hot hl
    have hs1 : 1 < ss.length := by
      by_contra hc
      have : ss[h / h]? = none := List.getElem?_eq_none (by rw [Nat.div_self hh]; omega)
      unfold otOf at ho; rw [this] at ho; simp at ho
    have h1 : h ≤ r ∧ r < 2 * h ∧ r < segs * h := by
      refine ⟨?_, ?_, ?_⟩
      · by_contra hc; rw [Nat.div_eq_of_lt (by omega)] at hd; omega
      · by_contra hc
        have : 2 * h ≤ r := by omega
        have := (Nat.le_div_iff_mul_le hh).2 (by omega : 2 * h ≤ r); omega
      · have : 2 * h ≤ segs * h := Nat.mul_le_mul_right _ (by omega)
        have h2 : r < 2 * h := by
          by_contra hc
          have := (Nat.le_div_iff_mul_le hh).2 (by omega : 2 * h ≤ r); omega
        omega
    rw [hpp, pp36_eq, if_pos h1]; simp
  · have hs' : s.pSCB2 r = false := by simpa using hs
    rw [W.c4608, hs']; simp

theorem hn_val (W : WCols t s) (PR : PlaceRec ss h s) (r : Nat) :
    t.main r 2966 = if hasNextAt ss h r then 1 else 0 := by
  rw [W.c2966, PR.hasnext]

theorem div_succ_same (hh : 0 < h) (r : Nat) (hm : r % h + 1 < h) : (r + 1) / h = r / h := by
  have := Nat.div_add_mod r h
  rw [Nat.mul_comm h (r / h)] at this
  exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)

/-- HASNEXT is constant within a segment. -/
theorem g_hn40 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (PR : PlaceRec ss h s) (hh : 0 < h) (hlen : ss.length ≤ segs) :
    SatModP t Specie.Extracted.SlastOut.ogc40 := by
  refine sat_of_trans (fun r _ _ => by simp [Specie.Extracted.SlastOut.ogc40]) (fun r _ hT => ?_)
  show (1 : Int) * ((1 - t.pp r 3) * (t.main (r + 1) 2966 - t.main r 2966)) % 2130706433 = 0
  rcases pp3_cases hpp r with h0 | ⟨hr, hm, h1⟩
  · have hc : ¬ (r < segs * h ∧ r % h = h - 1) := by
      intro hc; rw [hpp, Specie.Machines.EnvOf.pp_3, if_pos hc] at h0; exact absurd h0 (by decide)
    rw [hn_val W PR r, hn_val W PR (r + 1)]
    by_cases hm : r % h = h - 1
    · have hge : segs * h ≤ r := by by_contra hlt; exact hc ⟨by omega, hm⟩
      have hk : segs ≤ r / h := (Nat.le_div_iff_mul_le hh).2 hge
      have e1 : (r + 1) / h = r / h + 1 := succ_div hh r hm
      have n1 : ss[r / h + 1]? = none := List.getElem?_eq_none (by omega)
      have n2 : ss[r / h + 1 + 1]? = none := List.getElem?_eq_none (by omega)
      simp [hasNextAt, e1, n1, n2]
    · have e := div_succ_same hh r (by have := Nat.mod_lt r hh; omega)
      simp [hasNextAt, e]
  · rw [h1]; simp

/-- HASNEXT loads the next segment's OUT at the segment end. -/
theorem g_hn44 (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k)
    (W : WCols t s) (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.SlastOut.ogc44 := by
  refine sat_of_trans (fun r _ _ => by simp [Specie.Extracted.SlastOut.ogc44]) (fun r _ hT => ?_)
  show (1 : Int) * (t.pp r 3 * (t.main r 2966 - t.main (r + 1) 2959)) % 2130706433 = 0
  rcases pp3_cases hpp r with h0 | ⟨hr, hm, h1⟩
  · rw [h0]; simp
  · have hs := succ_div hh r hm
    rw [h1, hn_val W PR r]
    cases hb : ss[r / h + 1]? with
    | none =>
      have hb' : ss[(r + 1) / h]? = none := by rw [hs]; exact hb
      rw [out_none B W hop (r + 1) hb']; simp [hasNextAt, hb]
    | some b =>
      have hb' : ss[(r + 1) / h]? = some b := by rw [hs]; exact hb
      rw [out_val B hpp W hop PR hh (r + 1) b hb']; simp [hasNextAt, hb]

/-- Every real transaction's output has a delete before it. -/
theorem seen_of_out (ver : Nat → Nat)
    (hadj : ∀ (k : Nat) (a b : OpSpec), ss[k]? = some a → ss[k + 1]? = some b → GR ver a b)
    (hcb0 : ∀ a, ss[0]? = some a → a.txi = 0) :
    ∀ (k : Nat) (a : OpSpec), ss[k]? = some a → a.op = 1 → 1 ≤ a.txi →
      ∃ i, i < k ∧ ∃ b : OpSpec, ss[i]? = some b ∧ b.op = 0 := by
  intro k
  induction k with
  | zero => intro a ha h1 h2; have := hcb0 a ha; omega
  | succ k ih =>
    intro a ha h1 h2
    obtain ⟨p, hp⟩ := some_pred ss k a ha
    have g := (hadj k p a hp ha).1 h1 h2
    rcases g.1 with h0 | h1'
    · exact ⟨k, by omega, p, hp, h0⟩
    · obtain ⟨i, hi, b, hb, hb0⟩ := ih p hp h1' (by omega)
      exact ⟨i, by omega, b, hb, hb0⟩

theorem e3445 (B : BuiltF fr t) (r : Nat) :
    t.main r 3445 = ((((t.pp r 1 * (t.main r 2954 + t.main r 2959 * t.main r 2961)) + t.main r 4379)
      - t.main r 4379) * t.main r 2959) * (1 - t.main r 2966) := by
  rw [B 3445 r, B 2954 r, B 2959 r, B 2961 r, B 4379 r, B 2966 r]; rfl

/-- At a segment's second row, SLO_SEG is a spend's last output or a lock/register tail. -/
theorem g_slo13 (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k)
    (W : WCols t s) (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) (hlen : ss.length ≤ segs) :
    SatModP t Specie.Extracted.SloSeg.ogc13 := by
  obtain ⟨ver, hadj, hmono, hlast, hs2, hs3, hops, hcbpos, hcb1⟩ := PR.seg
  intro r _
  show (1 * t.pp r 1) * (((t.main r 3458 - t.main r 3445 * ((1 - t.main r 4378) - t.main r 4380))
      - t.main r 4374) - t.main r 4376) % 2130706433 = 0
  by_cases hc : r < segs * h ∧ r % h = 1
  · have hp1 : t.pp r 1 = 1 := by rw [hpp, Specie.Machines.EnvOf.pp_1, if_pos hc]
    rw [hp1, W.c3458 r, e3445 B r, hp1, W.c4378 r, W.c4380 r]
    cases ha : ss[r / h]? with
    | none =>
      have F := flags_none W hop r ha
      have hs : s.pSLO_SEG r = false := by rw [PR.slo]; unfold sloAt sloOf; rw [ha]
      rw [F.1, out_none B W hop r ha, F.2.2.2.1, F.2.2.2.2, hs]; simp
    | some a =>
      have F := flags_of W hop r a ha
      have hOUT := out_val B hpp W hop PR hh r a ha
      have hk : r / h < segs := by
        have := (List.getElem?_eq_some_iff.1 ha).1; omega
      have hL := latch2961 B hpp W hop hh (r / h) (by omega) (r % h) (Nat.mod_lt _ hh)
      rw [Nat.div_add_mod' r h] at hL
      have hs : s.pSLO_SEG r = decide ((a.op = 1 ∧ 1 ≤ a.txi ∧ s.pSLKTX r = false ∧ s.pSRGTX r = false
          ∧ hasNextAt ss h r = false) ∨ a.op = 3 ∨ a.op = 5) := by rw [PR.slo]; unfold sloAt sloOf; rw [ha]
      have hS2 := hs2 r a ha
      have hS3 := hs3 r a ha
      have hHN := hn_val W PR r
      have hops' := (hops (r / h) a ha).1
      rw [F.1, hOUT, F.2.2.2.1, F.2.2.2.2, hL, hs, hHN]
      have hcase : a.op = 0 ∨ a.op = 1 ∨ a.op = 2 ∨ a.op = 3 ∨ a.op = 4 ∨ a.op = 5 := by omega
      rcases hcase with h0 | h1 | h2 | h3 | h4 | h5
      · simp [h0]
      · by_cases ht : 1 ≤ a.txi
        · obtain ⟨i, hi, b, hb, hb0⟩ := seen_of_out ver hadj PR.cb0txi (r / h) a ha h1 ht
          have hE : ∃ i, i < r / h ∧ ∃ b, ss[i]? = some b ∧ b.op = 0 := ⟨i, hi, b, hb, hb0⟩
          rw [if_pos hE]
          by_cases hv2 : ver a.txi = 2
          · have e2 : s.pSLKTX r = true := by rw [hS2]; simp [ht, h1, hv2]
            have e3 : s.pSRGTX r = false := by rw [hS3]; simp [ht, h1, hv2]
            by_cases hn : hasNextAt ss h r = true <;> simp [h1, ht, e2, e3, hn]
          · by_cases hv3 : ver a.txi = 3
            · have e2 : s.pSLKTX r = false := by rw [hS2]; simp [ht, h1, hv3]
              have e3 : s.pSRGTX r = true := by rw [hS3]; simp [ht, h1, hv3]
              by_cases hn : hasNextAt ss h r = true <;> simp [h1, ht, e2, e3, hn]
            · have e2 : s.pSLKTX r = false := by rw [hS2]; simp [ht, h1, hv2]
              have e3 : s.pSRGTX r = false := by rw [hS3]; simp [ht, h1, hv3]
              by_cases hn : hasNextAt ss h r = true <;> simp [h1, ht, e2, e3, hn]
        · have ht' : a.txi = 0 := by omega
          simp [h1, ht']
      · simp [h2]
      · simp [h3]
      · simp [h4]
      · simp [h5]
  · have hp1 : t.pp r 1 = 0 := by rw [hpp, Specie.Machines.EnvOf.pp_1, if_neg hc]
    rw [hp1]; simp

/-- The last-output flag is constant within a segment. -/
theorem g_slo56 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (PR : PlaceRec ss h s) (hh : 0 < h) (hlen : ss.length ≤ segs) :
    SatModP t Specie.Extracted.SloSeg.ogc56 := by
  refine sat_of_trans (fun r _ _ => by simp [Specie.Extracted.SloSeg.ogc56]) (fun r _ hT => ?_)
  show (1 : Int) * (1 * (1 - t.pp r 3) * (t.main (r + 1) 3458 - t.main r 3458)) % 2130706433 = 0
  rcases pp3_cases hpp r with h0 | ⟨hr, hm, h1⟩
  · have hc : ¬ (r < segs * h ∧ r % h = h - 1) := by
      intro hc; rw [hpp, Specie.Machines.EnvOf.pp_3, if_pos hc] at h0; exact absurd h0 (by decide)
    rw [W.c3458 (r + 1), W.c3458 r, PR.slo]
    by_cases hm : r % h = h - 1
    · have hge : segs * h ≤ r := by by_contra hlt; exact hc ⟨by omega, hm⟩
      have hk : segs ≤ r / h := (Nat.le_div_iff_mul_le hh).2 hge
      have e1 : (r + 1) / h = r / h + 1 := succ_div hh r hm
      have n1 : ss[r / h]? = none := List.getElem?_eq_none (by omega)
      have n2 : ss[r / h + 1]? = none := List.getElem?_eq_none (by omega)
      simp [sloAt, sloOf, e1, n1, n2]
    · have e := div_succ_same hh r (by have := Nat.mod_lt r hh; omega)
      have hv := PR.verConst r (r + 1) (by rw [e])
      simp only [sloAt, sloOf, e, hv.1, hv.2, hasNextAt]
      simp
  · rw [h1]; simp



theorem e4828_rec (B : BuiltF fr t) (r : Nat) :
    t.main (r + 1) 4828 = t.main r 4828 * (1 - t.pp (r + 1) 0 * t.main (r + 1) 2962)
      + t.pp (r + 1) 0 * (((t.main (r + 1) 2955 - t.pp (r + 1) 6) - t.main (r + 1) 4608) - t.main (r + 1) 4375) := by
  rw [B 4828 (r + 1), B 4828 r, B 2962 (r + 1), B 2955 (r + 1), B 4608 (r + 1), B 4375 (r + 1)]; rfl

theorem nout_const (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k)
    (hh : 0 < h) (m : Nat) : ∀ j, j < h → t.main (m * h + j) 4828 = t.main (m * h) 4828 := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have e : m * h + (j + 1) = (m * h + j) + 1 := by omega
    have p0 : t.pp (m * h + j + 1) 0 = 0 := by
      rw [hpp, Specie.Machines.EnvOf.pp_0, if_neg]
      intro hc
      have : (m * h + (j + 1)) % h = j + 1 := by
        rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
      have e' : m * h + j + 1 = m * h + (j + 1) := by omega
      rw [e'] at hc; omega
    rw [e, e4828_rec B, p0, ih (by omega)]; simp

theorem nout_first (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k)
    (hh : 0 < h) (k : Nat) (hk1 : 1 ≤ k) (hk : k < segs) :
    t.main (k * h) 4828 = t.main (k * h - 1) 4828 * (1 - t.main (k * h) 2962)
      + (((t.main (k * h) 2955 - t.pp (k * h) 6) - t.main (k * h) 4608) - t.main (k * h) 4375) := by
  have hkh : 0 < k * h := Nat.mul_pos hk1 hh
  have e : k * h - 1 + 1 = k * h := by omega
  have p0 : t.pp (k * h) 0 = 1 := by
    rw [hpp, Specie.Machines.EnvOf.pp_0, if_pos]
    exact ⟨Nat.mul_lt_mul_of_pos_right hk hh, Nat.mul_mod_left k h⟩
  have := e4828_rec B (k * h - 1)
  rw [e, p0] at this
  simpa using this

theorem pp6_ge (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (hh : 0 < h) (k : Nat) (hk1 : 1 ≤ k) :
    t.pp (k * h) 6 = 0 := by
  rw [hpp, Specie.Machines.EnvOf.pp_6, if_neg]
  intro hc
  have : h ≤ k * h := Nat.le_mul_of_pos_left h hk1
  omega

/-- Every delete segment carries NOUT = 0. -/
theorem nout_delete (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k)
    (W : WCols t s) (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) (hlen : ss.length ≤ segs) :
    ∀ k (a : OpSpec), ss[k]? = some a → a.op = 0 → ∀ j, j < h → t.main (k * h + j) 4828 = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a ha h0 j hj
    rw [nout_const B hpp hh k j hj]
    rcases Nat.eq_zero_or_pos k with hk0 | hkp
    · subst hk0
      have o := PR.ot0
      have : otOf ss h 0 = some a.op := by unfold otOf; rw [Nat.zero_div, ha]; rfl
      rw [this] at o; simp at o; omega
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hkl : k' + 1 < segs := by have := (List.getElem?_eq_some_iff.1 ha).1; omega
      obtain ⟨p, hp⟩ := some_pred ss k' a ha
      rw [nout_first B hpp hh (k' + 1) (by omega) hkl]
      have F := flags_of W hop ((k' + 1) * h) a (by rw [Nat.mul_div_cancel _ hh]; exact ha)
      have hs0 : s.pSCB2 ((k' + 1) * h) = false := by
        by_contra hc
        have hc' : s.pSCB2 ((k' + 1) * h) = true := by simpa using hc
        have o := (scb2_ot PR hh _ hc').1
        have : otOf ss h ((k' + 1) * h) = some a.op := ot_of _ a (by rw [Nat.mul_div_cancel _ hh]; exact ha)
        rw [this] at o; simp at o; omega
      have l0 := latch2960 B hpp W hop hh k' (by omega) 0 hh
      rw [Nat.add_zero, hp] at l0
      have hprev : (k' + 1) * h - 1 = k' * h + (h - 1) := by rw [Nat.succ_mul]; omega
      rw [e2962 B, F.1, W.c4608, hs0, F.2.2.1, pp6_ge hpp hh (k' + 1) (by omega), l0, hprev]
      have F2 : t.main ((k' + 1) * h) 2955 = 0 := by rw [F.2.1]; simp [h0]
      rw [F2]
      by_cases hp0 : p.op = 0
      · rw [ih k' (by omega) p hp hp0 (h - 1) (by omega)]; simp [h0, hp0]
      · simp [h0, hp0]

theorem nout_output (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k)
    (W : WCols t s) (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) (hlen : ss.length ≤ segs)
    (k : Nat) (a p : OpSpec) (ha : ss[k + 1]? = some a) (hp : ss[k]? = some p)
    (h1 : a.op = 1) (ht : 1 ≤ a.txi) (hp0 : p.op = 0) : ∀ j, j < h → t.main ((k + 1) * h + j) 4828 = 1 := by
  intro j hj
  rw [nout_const B hpp hh (k + 1) j hj]
  have hkl : k + 1 < segs := by have := (List.getElem?_eq_some_iff.1 ha).1; omega
  have hdiv : ss[(k + 1) * h / h]? = some a := by rw [Nat.mul_div_cancel _ hh]; exact ha
  have F := flags_of W hop ((k + 1) * h) a hdiv
  have hs0 : s.pSCB2 ((k + 1) * h) = false := by
    by_contra hc
    have hc' : s.pSCB2 ((k + 1) * h) = true := by simpa using hc
    have := PR.cb1txi _ hc' a hdiv
    omega
  have hprev : (k + 1) * h - 1 = k * h + (h - 1) := by rw [Nat.succ_mul]; omega
  rw [nout_first B hpp hh (k + 1) (by omega) hkl, e2962 B, F.1, W.c4608, hs0, F.2.2.1,
    pp6_ge hpp hh (k + 1) (by omega), F.2.1, hprev, nout_delete B hpp W hop PR hh hlen k p hp hp0 (h - 1) (by omega)]
  simp [h1]

theorem nout_at_end (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k)
    (W : WCols t s) (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) (hlen : ss.length ≤ segs)
    (ver : Nat → Nat)
    (hadj : ∀ (k : Nat) (a b : OpSpec), ss[k]? = some a → ss[k + 1]? = some b → GR ver a b)
    (hlast : ∀ (k : Nat) (a : OpSpec), ss[k]? = some a → ss[k + 1]? = none →
        a.op ≠ 0 ∧ (a.op = 1 → a.txi = 0 ∨ ver a.txi = 1))
    (r : Nat) (hz : s.dSTXEW r ≠ 0) (a : OpSpec) (ha : ss[r / h]? = some a) (hvne : ver a.txi ≠ 1) :
    t.main r 4828 = 1 := by
  obtain ⟨hm, a', ha', htxi, hop01⟩ := stxew_support PR r hz
  rw [ha] at ha'; cases ha'
  have hstx := stxew_end_some PR r hm a
  cases hb : ss[r / h + 1]? with
  | none =>
    have hl := hlast (r / h) a ha hb
    rcases hop01 with h0 | h1
    · exact absurd h0 hl.1
    · rcases hl.2 h1 with h' | h'
      · omega
      · exact absurd h' hvne
  | some b =>
    have hs := hstx b ha hb
    have hz' := hz
    rw [PR.stxew] at hz'
    have hzz : ¬ (s.dSTXEW r = 0) := hz
    rw [hs] at hzz
    have hc : 1 ≤ a.txi ∧ (a.op = 0 ∨ a.op = 1) ∧ ¬(b.txi = a.txi ∧ (b.op = 0 ∨ b.op = 1)) := by
      by_contra hc; rw [if_neg hc] at hzz; exact hzz rfl
    have g := hadj (r / h) a b ha hb
    have g7 := g.2.2.2.2.2.2.1 hc.2.1 hc.1 hvne hc.2.2
    have hbt : b.op = 3 ∨ b.op = 5 := by
      rcases g7.2 with ⟨-, h3⟩ | ⟨-, h5⟩
      · exact Or.inl h3
      · exact Or.inr h5
    have h1 : a.op = 1 := g.2.2.2.2.2.2.2.2.2 hbt
    rcases Nat.eq_zero_or_pos (r / h) with e0 | epos
    · exfalso
      have := PR.cb0txi a (by rw [e0] at ha; exact ha)
      omega
    · obtain ⟨k, hk⟩ : ∃ k, r / h = k + 1 := ⟨r / h - 1, by omega⟩
      rw [hk] at ha
      obtain ⟨p, hp⟩ := some_pred ss k a ha
      have g' := hadj k p a hp ha
      have hp01 := (g'.1 h1 hc.1).1
      have hp0 : p.op = 0 := by
        rcases hp01 with h0 | h1'
        · exact h0
        · exfalso
          have := g'.2.2.2.2.2.2.2.2.1 h1' h1 (g'.1 h1 hc.1).2.1 (by have := (g'.1 h1 hc.1).2.2; exact this)
          have e : p.txi = a.txi := (g'.1 h1 hc.1).2.1
          rw [e] at this
          exact hvne this
      have hj : r % h < h := Nat.mod_lt _ hh
      have hr : r = (k + 1) * h + r % h := by
        have := Nat.div_add_mod r h; rw [hk, Nat.mul_comm h (k + 1)] at this; exact this.symm
      rw [hr]
      exact nout_output B hpp W hop PR hh hlen k a p ha hp h1 hc.1 hp0 (r % h) hj

/-- At the end of a lock transaction NOUT = 1. -/
theorem g_nout_lock (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k)
    (W : WCols t s) (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) (hlen : ss.length ≤ segs) :
    SatModP t Specie.Extracted.TxSums.ogc0 := by
  obtain ⟨ver, hadj, hmono, hlast, hs2, hs3, hops, hcbpos, hcb1⟩ := PR.seg
  intro r _
  show (t.main r 2963 * t.main r 4378) * (t.main r 4828 - 1) % 2130706433 = 0
  rw [W.c2963 r]
  by_cases hz : s.dSTXEW r = 0
  · rw [hz]; simp
  · obtain ⟨hm, a, ha, htxi, hop01⟩ := stxew_support PR r hz
    by_cases hk : s.pSLKTX r = true
    · have hv := hs2 r a ha
      rw [hk] at hv
      have hv2 : ver a.txi = 2 := by simpa using (of_decide_eq_true hv.symm).2.2
      rw [nout_at_end B hpp W hop PR hh hlen ver hadj hlast r hz a ha (by omega)]; simp
    · have hk' : s.pSLKTX r = false := by simpa using hk
      rw [W.c4378 r, hk']; simp

/-- At the end of a register transaction NOUT = 1. -/
theorem g_nout_reg (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k)
    (W : WCols t s) (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) (hlen : ss.length ≤ segs) :
    SatModP t Specie.Extracted.TxSums.ogc1 := by
  obtain ⟨ver, hadj, hmono, hlast, hs2, hs3, hops, hcbpos, hcb1⟩ := PR.seg
  intro r _
  show (t.main r 2963 * t.main r 4380) * (t.main r 4828 - 1) % 2130706433 = 0
  rw [W.c2963 r]
  by_cases hz : s.dSTXEW r = 0
  · rw [hz]; simp
  · obtain ⟨hm, a, ha, htxi, hop01⟩ := stxew_support PR r hz
    by_cases hk : s.pSRGTX r = true
    · have hv := hs3 r a ha
      rw [hk] at hv
      have hv3 : ver a.txi = 3 := by simpa using (of_decide_eq_true hv.symm).2.2
      rw [nout_at_end B hpp W hop PR hh hlen ver hadj hlast r hz a ha (by omega)]; simp
    · have hk' : s.pSRGTX r = false := by simpa using hk
      rw [W.c4380 r, hk']; simp


section providers
variable {fr : Nat → Specie.Machines.ColBuilder.Row} {t : Trace}

theorem sat_OpStructure_ogc470 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.OpStructure.ogc470 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, hlen, -⟩ := SR.place
  exact g_reg470 B hpp W hop PR hh hlen _ (Or.inl rfl)

theorem sat_OpSelectors_ogc13 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.OpSelectors.ogc13 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, hlen, -⟩ := SR.place
  exact g_reg470 B hpp W hop PR hh hlen _ (Or.inr rfl)

theorem sat_OpStructure_ogc18 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.OpStructure.ogc18 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, hlen, -⟩ := SR.place
  exact g_del18 B hpp W hop PR hh hlen

theorem sat_OpStructure_ogc475 (SR : SelRec fr t) :
    SatModP t Specie.Extracted.OpStructure.ogc475 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, hlen, -⟩ := SR.place
  exact g_os475 hpp W PR hh hlen

theorem sat_SlastOut_ogc40 (SR : SelRec fr t) :
    SatModP t Specie.Extracted.SlastOut.ogc40 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, hlen, -⟩ := SR.place
  exact g_hn40 hpp W PR hh hlen

theorem sat_SlastOut_ogc44 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.SlastOut.ogc44 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place
  exact g_hn44 B hpp W hop PR hh

theorem sat_SloSeg_ogc13 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.SloSeg.ogc13 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, hlen, -⟩ := SR.place
  exact g_slo13 B hpp W hop PR hh hlen

theorem sat_SloSeg_ogc56 (SR : SelRec fr t) :
    SatModP t Specie.Extracted.SloSeg.ogc56 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, hlen, -⟩ := SR.place
  exact g_slo56 hpp W PR hh hlen

theorem sat_TxSums_ogc0 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.TxSums.ogc0 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, hlen, -⟩ := SR.place
  exact g_nout_lock B hpp W hop PR hh hlen

theorem sat_TxSums_ogc1 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.TxSums.ogc1 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, hlen, -⟩ := SR.place
  exact g_nout_reg B hpp W hop PR hh hlen

end providers

end Specie.Machines.TxLatchSat
