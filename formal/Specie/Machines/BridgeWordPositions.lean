import Specie.Machines.SlfHostRows
import Specie.Gen.AirColumnSymbols

/-!
Positional agreement between the words a bridge transaction signs and the words it executes.
A lock or registration segment is signed in one segment and executed in the next. Proves that
at every segment boundary the signed word prefix equals the executed word prefix (barring a
fold collision), and from that, that each signed word of a lock or registration lands at the
matching executed position: the first word always, and the two optional words only for a lock.
Duplicate word values and other bridge operations in the same block are permitted.
-/

namespace Specie.SlfOwn

open Specie.AirCol

open Specie.Trace Specie.Layout Specie.Machines.TxParse Specie.Machines.LockAuth

variable {t : Trace} {segs h : Nat}

/-- An active lock or register segment carries neither DEL nor INS, hence OUT = 0. -/
theorem bridge_class (S : ParseSat t) (r : Nat) (hT : r < t.T) (hb : t.main r c_SLOCKW = 1 ∨ t.main r c_SREGW = 1) :
    t.main r c_DEL = 0 ∧ t.main r c_OUT = 0 := by
  obtain ⟨ba, bd, bi, bm, bl, _, br⟩ := Specie.Machines.Grammar.class_bools S.bools r hT
  have hp := Specie.Machines.Grammar.partition S.partition r hT
  have nm : 0 ≤ t.main r c_MAT := by rcases bm with h | h <;> rw [h] <;> norm_num
  have nl : 0 ≤ t.main r c_SLOCKW := by rcases bl with h | h <;> rw [h] <;> norm_num
  have nr : 0 ≤ t.main r c_SREGW := by rcases br with h | h <;> rw [h] <;> norm_num
  have na : t.main r c_ISACT ≤ 1 := by rcases ba with h | h <;> rw [h] <;> norm_num
  have hb1 : 1 ≤ t.main r c_SLOCKW + t.main r c_SREGW := by rcases hb with h | h <;> rw [h] <;> linarith
  have hd : t.main r c_DEL = 0 := by
    rcases bd with h | h
    · exact h
    · exfalso; rcases bi with hi | hi <;> rw [h, hi] at hp <;> linarith
  have hi : t.main r c_INS = 0 := by
    rcases bi with h | h
    · exact h
    · exfalso; rw [hd, h] at hp; linarith
  exact ⟨hd, Specie.Machines.Grammar.out_zero_of_ins_zero S.out_def r hT hi⟩


/-- ANYDEL = 1 on every segment start after a delete segment. -/
theorem anydel_after (L : Layout segs h t.pp) (S : ParseSat t) (hT : segs * h ≤ t.T)
    (i : Nat) (hdel : t.main (i * h) c_DEL = 1) :
    ∀ j, i < j → (j + 1) * h ≤ segs * h → t.main (j * h) c_ANYDEL = 1 := by
  intro j
  induction j with
  | zero => intro hij; omega
  | succ k ih =>
    intro hik hk
    have hh : (k + 1 + 1) * h = (k + 1) * h + h := Nat.succ_mul (k + 1) h
    have hk2 : (k + 2) * h ≤ segs * h := by rw [show k + 2 = k + 1 + 1 by rfl]; exact hk
    rcases Nat.lt_or_ge i k with hlt | hge
    · exact Specie.Machines.Grammar.anydel_sticky L S.carries S.bools hT k hk2 (Or.inl (ih hlt (by omega)))
    · have : i = k := by omega
      subst this
      exact Specie.Machines.Grammar.anydel_sticky L S.carries S.bools hT i hk2 (Or.inr hdel)

/-- A bridge tx shape: deletes, then outputs, then one lock or register segment at `js`. -/
structure BShape (t : Trace) (h j0 jd js : Nat) : Prop where
  j0_pos : 1 ≤ j0
  j0_le : j0 ≤ jd
  jd_lt : jd < js
  del : ∀ j, j0 ≤ j → j ≤ jd → t.main (j * h) c_DEL = 1
  out : ∀ j, jd < j → j < js → t.main (j * h) c_DEL = 0 ∧ t.main (j * h) c_OUT = 1
  prev_not_del : t.main ((j0 - 1) * h) 2954 = 0
  bridge : t.main (js * h) c_SLOCKW = 1 ∨ t.main (js * h) c_SREGW = 1

def shapeToB {j0 jd js : Nat} (Sh : Shape t h j0 jd js) : BShape t h j0 jd js :=
  ⟨Sh.j0_pos, Sh.j0_le, Sh.jd_lt, Sh.del, Sh.out, Sh.prev_not_del, Or.inl Sh.lock⟩

open Specie.Extracted.TxVersion

/-- In the signing segment the two optional words are selected iff the next segment is a lock. -/
theorem optional_word_selector (H : HostSat t) (L : Layout segs h t.pp) (S : ParseSat t)
    (version : SatAll t [ogc54, ogc69, ogc71, ogc75]) (hT : segs * h ≤ t.T)
    (j k : Nat) (hj : (j + 2) * h ≤ segs * h) (hk : k < h) :
    (t.main ((j+1)*h) c_SLOCKW + t.main ((j+1)*h) c_SREGW) *
      (1 - t.main (j*h+k) c_SRGTX) = t.main ((j+1)*h) c_SLOCKW := by
  let next := (j+1)*h
  let e := next - 1
  have hn : next = j*h + h := Nat.succ_mul j h
  have he : (j+2)*h = next + h := Nat.succ_mul (j+1) h
  have h2 := L.two_le
  have succE : e+1 = next := by dsimp [e]; omega
  have room : e+1 < t.T := by omega
  have hMod : e % h = h-1 := by
    rw [show e = j*h+(h-1) by dsimp [e]; omega, Nat.mul_comm j h, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have eLast : t.pp e 3 = 1 := by rw [L.smlast, if_pos ⟨by omega, hMod⟩]
  have hold := Specie.Machines.Grammar.const_on_segment c_SRGTX ogc54
    (fun _ _ _ _ _ _ _ _ => rfl) (version _ (by simp)) L j (by omega) hT
  have regEq : t.main (j*h+k) c_SRGTX = t.main e c_SRGTX :=
    (hold _ (by omega) (by omega)).trans (hold _ (by omega) (by omega)).symm
  change (t.main next c_SLOCKW + t.main next c_SREGW) * _ = t.main next c_SLOCKW
  rw [regEq]
  obtain ⟨_, _, _, _, bl, _, br⟩ := Specie.Machines.Grammar.class_bools S.bools next (by omega)
  have excl : t.main next c_SLOCKW + t.main next c_SREGW = 0 ∨
      t.main next c_SLOCKW + t.main next c_SREGW = 1 := by
    have pin := host_seg_last H e room eLast
    rw [succE] at pin
    rw [← pin]
    exact host_bool H e (by omega)
  rcases br with rg | rg
  · rcases bl with lk | lk
    · simp [rg, lk]
    · have pred := H.lock_pred.interior e room
      have g := (version ogc69 (by simp)).interior e room
      simp [ogc74, eLast, succE, lk] at pred
      simp [ogc69, succE, rg] at g
      rw [show t.main e c_STXEW = 1 by omega] at g
      simp [rg, lk, show t.main e c_SRGTX = 0 by simpa using g]
  · have lk : t.main next c_SLOCKW = 0 := by omega
    have po := H.reg_pred.row next (by omega)
    simp [Specie.Extracted.OpStructure.ogc470, rg] at po
    have carry := (Specie.Machines.Grammar.carries_of_prev_segment L S.carries j hj hT).2.1
    change t.main next c_PREVOUT = t.main e c_OUT at carry
    have outE : t.main e c_OUT = 1 := by omega
    have outNext := (bridge_class S next (by omega) (Or.inr rg)).2
    have ending := (version ogc75 (by simp)).interior e room
    simp [ogc75, eLast, succE, outE, outNext] at ending
    have g := (version ogc71 (by simp)).interior e room
    simp [ogc71, succE, rg, show t.main e c_STXEW = 1 by omega] at g
    simp [rg, lk, show t.main e c_SRGTX = 1 by omega]

/-- At each boundary the signed and executed prefix lengths agree, offset by one segment. -/
theorem bridge_prefix_rank (H : HostSat t) (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t)
    (version : SatAll t [ogc54, ogc69, ogc71, ogc75]) (hT : segs * h ≤ t.T) (h5 : 5 ≤ h)
    (j : Nat) (hj : (j+1)*h ≤ segs*h) :
    (txList t (j*h)).length = (lockList t ((j+1)*h)).length := by
  induction j with
  | zero =>
    have real : h ≤ segs*h := by simpa using hj
    have first : 0 < t.T := lt_of_lt_of_le (by omega : 0 < h) (real.trans hT)
    have cb : t.pp 0 6 = 1 := by simp [L.scb, show 0 < h by omega]
    obtain ⟨lk, rg, _, _⟩ := pin_cb_not_bridge Pn.cb_not_bridge S.bools 0 first cb
    rw [executed_segment_words L S hT 0 hj h5]
    simp [txList, lockList, lk, rg]
  | succ j ih =>
    have hn : (j+2)*h = (j+1)*h+h := Nat.succ_mul (j+1) h
    change (j+2)*h ≤ segs*h at hj
    have earlier := ih (by omega)
    rw [signed_segment_words H L hT j hj h5, executed_segment_words L S hT (j+1) hj h5]
    simp only [List.length_append, earlier, optional_word_selector H L S version hT j 3 hj (by omega),
      optional_word_selector H L S version hT j 4 hj (by omega)]
    split_ifs <;> rfl

private theorem prefix_remainder {α : Type} (xs : Nat → List α) (step : Nat → List α)
    (appendRow : ∀ i, xs (i+1) = xs i ++ step i) {a b : Nat} (hab : a ≤ b) :
    ∃ tail, xs b = xs a ++ tail := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    exact ⟨[], by simp [this]⟩
  | succ b ih =>
    by_cases eq : a = b+1
    · exact ⟨[], by simp [eq]⟩
    obtain ⟨tail, ht⟩ := ih (by omega)
    exact ⟨tail ++ step b, by rw [appendRow, ht, List.append_assoc]⟩

/-- At each boundary the signed prefix equals the executed prefix, excluding fold collisions. -/
theorem bridge_prefix_eq (H : HostSat t) (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t)
    (version : SatAll t [ogc54, ogc69, ogc71, ogc75]) (hT : segs * h ≤ t.T) (h5 : 5 ≤ h)
    (F : PermFaithful t P) (hnc : ¬ FoldCollision t P) (hs : SatAll t bridgeGates)
    (j : Nat) (hj : (j+1)*h ≤ segs*h) :
    txList t (j*h) = lockList t ((j+1)*h) := by
  have hn : (j+1)*h = j*h+h := Nat.succ_mul j h
  let last := j*h+(h-1)
  have succLast : (j+1)*h = last+1 := by dsimp [last]; omega
  have inactive : lockGate t last = 0 := by
    have eq := executed_row_in_segment L S hT j (h-1) hj (by omega)
    simpa [last, show h-1 ≠ 0 by omega, show h-1 ≠ 1 by omega, show h-1+2 ≠ h by omega] using eq
  have atLast : lockList t ((j+1)*h) = lockList t last := by
    rw [succLast, lockList, inactive, if_pos rfl, List.append_nil]
  obtain ⟨suf, s⟩ := prefix_remainder (txList t)
    (fun r => if t.main r c_SLF = 0 then [] else [word t r 3431]) (fun _ => rfl)
    (show j*h ≤ t.T-1 by omega)
  obtain ⟨euf, e⟩ := prefix_remainder (lockList t)
    (fun r => if lockGate t r = 0 then [] else [word t r 5396]) (fun _ => rfl)
    (show last ≤ t.T-1 by omega)
  rw [← atLast] at e
  have eq := lock_words_authorized F hnc hs (by omega)
  rw [s, e] at eq
  have eqTake := congrArg (List.take (txList t (j*h)).length) eq
  have rank := bridge_prefix_rank H L S Pn version hT h5 j hj
  rw [List.take_left, rank, List.take_left] at eqTake
  exact eqTake

/-- Each signed word of one bridge operation equals the executed word at its matching position. -/
theorem bridge_words_positional (H : HostSat t) (L : Layout segs h t.pp) (S : ParseSat t)
    (Pn : PinSat t) (version : SatAll t [ogc54, ogc69, ogc71, ogc75])
    (hT : segs*h ≤ t.T) (h5 : 5 ≤ h) (F : PermFaithful t P) (hnc : ¬ FoldCollision t P)
    (hs : SatAll t bridgeGates) (j : Nat) (hj : (j+2)*h ≤ segs*h) :
    let a := j*h
    let b := (j+1)*h
    (t.main b c_SLOCKW + t.main b c_SREGW ≠ 0 → word t (a+2) 3431 = word t b 5396) ∧
    (t.main b c_SLOCKW ≠ 0 → word t (a+3) 3431 = word t (b+1) 5396 ∧
      word t (a+4) 3431 = word t (b+(h-2)) 5396) := by
  dsimp only
  have he : (j+2)*h = (j+1)*h+h := Nat.succ_mul (j+1) h
  have before := bridge_prefix_eq H L S Pn version hT h5 F hnc hs j (by omega)
  have after := bridge_prefix_eq H L S Pn version hT h5 F hnc hs (j+1) hj
  rw [signed_segment_words H L hT j hj h5, executed_segment_words L S hT (j+1) hj h5,
    before, optional_word_selector H L S version hT j 3 hj (by omega),
    optional_word_selector H L S version hT j 4 hj (by omega)] at after
  simp only [List.append_assoc, List.append_cancel_left_eq, Nat.add_zero] at after
  split_ifs at after <;> simp_all

end Specie.SlfOwn
