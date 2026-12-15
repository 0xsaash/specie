import Specie.Gen.AirColumns
import Specie.Machines.HeadFields
import Specie.Machines.RegisterAuthorization
import Specie.Machines.SlfOwnership
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
The signed message of a bridge transaction is the fold of its executed fields. Each lock
contributes three ordered words (mint commitment, chain id, lock amount) and a registration one
(chain id). The proofs identify each executed word at its position in its own signed message,
seeded by the version's seed word that carries the counts, fee and expiry limbs and the signing
domain (network and fork limbs), even when other bridge operations occur in the block.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.LockSeq

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Layout Specie.Machines.TxParse Specie.Machines.LockAuth

variable {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}

private theorem host_successor_in_window (S : ParseSat t) (Sh : SlfOwn.BShape t h j0 jd js)
    (j : Nat) (hj0 : j0 ≤ j) (hlt : j < js) (hreal : (j+1)*h < t.T)
    (bridge : t.main ((j+1)*h) c_SLOCKW = 1 ∨ t.main ((j+1)*h) c_SREGW = 1) : j+1 = js := by
  by_contra ne
  obtain ⟨hd, ho⟩ := SlfOwn.bridge_class S _ hreal bridge
  by_cases dels : j+1 ≤ jd
  · have := Sh.del (j+1) (by omega) dels; omega
  · have := (Sh.out (j+1) (by omega) (by omega)).2; omega

theorem slf_rows_exact (H : SlfOwn.HostSat t) (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t) (hT : segs * h ≤ t.T)
    {j0 jd js : Nat} (Sh : Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h)
    (f : Nat) (hf : f < t.T) (lower : j0*h ≤ f) (upper : f < js*h+2) (hslf : t.main f c_SLF ≠ 0) :
    f = (js - 1) * h + 2 ∨ f = (js - 1) * h + 3 ∨ f = (js - 1) * h + 4 := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s3 := Sh.jd_lt
  obtain ⟨hhost, hreal, hpos⟩ := SlfOwn.slf_row H L f hf hslf
  set j := f / h with hj
  have hdm : j * h + f % h = f := by rw [hj, Nat.mul_comm]; exact Nat.div_add_mod f h
  have hml : f % h < h := Nat.mod_lt f (by omega)
  have hh1 : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hjreal : (j + 1) * h ≤ segs * h := by
    have : j < segs := by
      by_contra hge; push_neg at hge; have := Nat.mul_le_mul_right h hge; omega
    exact Nat.mul_le_mul_right h this
  have hhj : t.main (j * h) c_HOSTW = 1 := by rw [← SlfOwn.host_const H L j hjreal hT f (by omega) (by omega)]; exact hhost
  obtain ⟨hnext, hb⟩ := SlfOwn.host_next_bridge H L S hT j hjreal hhj
  have low : j0 ≤ j := by
    by_contra! hlt; have := Nat.mul_le_mul_right h (show j+1 ≤ j0 by omega); omega
  have high : j < js := by
    by_contra! hge; have := Nat.mul_le_mul_right h hge
    rcases hpos with hp | hp | hp <;> omega
  have nextEnd : (j+2)*h = (j+1)*h+h := Nat.succ_mul (j+1) h
  have hq := host_successor_in_window S (SlfOwn.shapeToB Sh) j low high (by omega) hb
  have hjjs : j = js - 1 := by omega
  rw [hjjs] at hdm
  rcases hpos with hp | hp | hp <;> omega

/-- The host segment's rows 2, 3 and 4 are fold rows of the lock transaction. -/
theorem host_rows_slf (H : SlfOwn.HostSat t) (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t) (hT : segs * h ≤ t.T)
    (h5 : 5 ≤ h) (htx : SatAll t [Specie.Extracted.TxVersion.ogc104])
    {j0 jd js : Nat} (Sh : Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h)
    (hver : ∀ r, j0 * h + 1 ≤ r → r ≤ js * h - 1 → t.main r c_SLKTX = 1) :
    ∀ k, 2 ≤ k → k ≤ 4 → t.main ((js - 1) * h + k) 4379 = 1 := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhq : js * h = (js - 1) * h + h := by have := Nat.succ_mul (js - 1) h; rw [Nat.succ_eq_add_one, show js - 1 + 1 = js by omega] at this; exact this
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hj0 : j0 * h ≤ (js - 1) * h := Nat.mul_le_mul_right h (by omega)
  have e1 : (js - 1 + 1) * h = js * h := by rw [show js - 1 + 1 = js by omega]
  have hjreal : (js - 1 + 1) * h ≤ segs * h := by rw [e1]; omega
  intro k hk2 hk4
  set r := (js - 1) * h + k with hr
  have hrT : r < t.T := by omega
  have hlast : t.pp ((js - 1) * h + (h - 1)) 3 = 1 := by
    rw [L.smlast]; have hm : ((js - 1) * h + (h - 1)) % h = h - 1 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [if_pos ⟨by omega, hm⟩]
  have hseg := SlfOwn.host_seg_last H ((js - 1) * h + (h - 1)) (by omega) hlast
  rw [show (js - 1) * h + (h - 1) + 1 = js * h by omega, Sh.lock] at hseg
  have hnoreg : t.main (js * h) c_SREGW = 0 := by
    have := (lock_rows L S Sh hjs hT 0 (by omega)).2; simpa using this
  rw [hnoreg] at hseg
  have hhostl : t.main ((js - 1) * h + (h - 1)) 5422 = 1 := by linarith
  have hhost : t.main r c_HOSTW = 1 := by
    rw [SlfOwn.host_const H L (js - 1) hjreal hT r (by omega) (by omega),
      ← SlfOwn.host_const H L (js - 1) hjreal hT ((js - 1) * h + (h - 1)) (by omega) (by omega)]
    exact hhostl
  have hlk : t.main r c_SLKTX = 1 := hver r (by omega) (by omega)
  have hex := Specie.Machines.TxVersion.exclusive _ _ _ _ _ _ _ _ ((htx Specie.Extracted.TxVersion.ogc104 (by simp)).row r hrT)
  have hrg : t.main r c_SRGTX = 0 := by rw [hlk] at hex; linarith
  have hmodr : r % h = k := by rw [hr, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hrreal : r < segs * h := by omega
  have hd := SlfOwn.slf_def H r hrT
  rw [hhost, hrg, L.p2, L.p3, L.p4] at hd
  simp only [hmodr] at hd
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with hk | hk | hk
  · rw [if_pos ⟨h5, hrreal, hk⟩, if_neg (by omega), if_neg (by omega)] at hd; norm_num at hd; linarith
  · rw [if_neg (by omega), if_pos ⟨h5, hrreal, hk⟩, if_neg (by omega)] at hd; norm_num at hd; linarith
  · rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h5, hrreal, hk⟩] at hd; norm_num at hd; linarith

/-- The padding tail carries no class: the active flag is zero from the first padding row on. -/
theorem tail_inactive (H : SlfOwn.HostSat t) (L : Layout segs h t.pp) (S : ParseSat t) (hT : segs * h ≤ t.T)
    (hpos : 0 < segs * h) : ∀ r, segs * h ≤ r → r < t.T → t.main r c_ISACT = 0 := by
  intro r hr hrT
  induction r with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k (segs * h) with hlt | hge
    · have hk : k + 1 = segs * h := by omega
      have hfin : t.pp k 8 = 1 := by rw [L.sfin]; rw [if_pos hk]
      exact Specie.Machines.Grammar.after_last_real_inactive H.tail_inactive k hrT hfin
    · have hsm : t.pp k 3 = 0 := by rw [L.smlast]; rw [if_neg]; intro hc; omega
      have g := S.hold_isact.interior k hrT
      simp only [Specie.Extracted.OpStructure.ogc304, hsm] at g
      have := ih hge (by omega); linarith

theorem txList_succ (r : Nat) : txList t (r + 1) = txList t r ++ (if t.main r c_SLF = 0 then [] else [word t r 3431]) := rfl
theorem lockList_succ (r : Nat) : lockList t (r + 1) = lockList t r ++ (if lockGate t r = 0 then [] else [word t r 5396]) := rfl

theorem txList_flat : ∀ m m', m ≤ m' → (∀ r, m ≤ r → r < m' → t.main r c_SLF = 0) → txList t m' = txList t m := by
  intro m m' hmm hno
  induction m' with
  | zero => have : m = 0 := by omega
            rw [this]
  | succ k ih =>
    rcases Nat.lt_or_ge k m with hlt | hge
    · have : m = k + 1 := by omega
      rw [this]
    · rw [txList_succ, ih hge (fun r h1 h2 => hno r h1 (by omega)), if_pos (hno k hge (by omega))]; simp

theorem lockList_flat : ∀ m m', m ≤ m' → (∀ r, m ≤ r → r < m' → lockGate t r = 0) → lockList t m' = lockList t m := by
  intro m m' hmm hno
  induction m' with
  | zero => have : m = 0 := by omega
            rw [this]
  | succ k ih =>
    rcases Nat.lt_or_ge k m with hlt | hge
    · have : m = k + 1 := by omega
      rw [this]
    · rw [lockList_succ, ih hge (fun r h1 h2 => hno r h1 (by omega)), if_pos (hno k hge (by omega))]; simp

theorem lockGate_lock_seg (L : Layout segs h t.pp) (S : ParseSat t) {j0 jd js : Nat} (Sh : Shape t h j0 jd js)
    (hjs : (js + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) (k : Nat) (hk : k < h) :
    lockGate t (js * h + k) = (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0) + (if k + 2 = h then 1 else 0) := by
  have h2 := L.two_le
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  obtain ⟨hl, hr⟩ := lock_rows L S Sh hjs hT k hk
  have hmod : (js * h + k) % h = k := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  simp only [lockGate, hl, hr, L.sc0, L.sc1, L.smlast, hmod]
  have hmod1 : (js * h + k + 1) % h = (k + 1) % h := by rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod]
  rw [hmod1]
  by_cases hk1 : k + 1 < h
  · rw [Nat.mod_eq_of_lt hk1]
    have : ¬ (k + 1 = h - 1) ∨ (k + 1 = h - 1) := by tauto
    rcases this with hne | heq
    · simp [show ¬ (k + 2 = h) by omega, hne]; split_ifs <;> omega
    · simp [show k + 2 = h by omega, heq]; split_ifs <;> omega
  · have hkh : k + 1 = h := by omega
    rw [hkh, Nat.mod_self]
    simp [show ¬ (k + 2 = h) by omega, show ¬ (0 = h - 1) by omega]; split_ifs <;> omega

theorem lock_words_positional (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (hnc : ¬ Specie.Machines.LockAuth.FoldCollision t P) (S : ParseSat t) (Pn : PinSat t) (H : SlfOwn.HostSat t) (V : V1.V1Sat t)
    {j0 jd js : Nat} (Sh : Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) :
    word t ((js - 1) * h + 2) 3431 = word t (js * h) 5396
    ∧ word t ((js - 1) * h + 3) 3431 = word t (js * h + 1) 5396
    ∧ word t ((js - 1) * h + 4) 3431 = word t (js * h + h - 2) 5396 := by
  have pred : js-1+1 = js := by have := Sh.jd_lt; omega
  have room : (js-1+2)*h ≤ segs*h := by simpa [show js-1+2 = js+1 by omega] using hjs
  have eq := SlfOwn.bridge_words_positional H Pm.layout S Pn V.bridgeVersion Pm.hT
    (by have := Pm.h19; omega) Pm.perm_lock hnc Pm.sat_bridge (js-1) room
  rw [pred] at eq
  have noReg : t.main (js*h) c_SREGW = 0 := by simpa using (lock_rows Pm.layout S Sh hjs Pm.hT 0 (by have := Pm.h19; omega)).2
  obtain ⟨e3,e4⟩ := eq.2 (by rw [Sh.lock]; decide)
  exact ⟨eq.1 (by rw [Sh.lock, noReg]; decide), e3,
    by simpa [show js*h+h-2 = js*h+(h-2) by have := Pm.h19; omega] using e4⟩

/-- Lock seed word: domain, version 2, the six head limbs, then network and fork limbs. -/
def seedV2 (w0f netLimb forkLimb : Nat → Int) : Word := fun i =>
  if i.val = 0 then 1397773400
  else if i.val = 1 then 2
  else if i.val ≤ 7 then w0f (i.val - 2)
  else if i.val ≤ 9 then netLimb (i.val - 8)
  else forkLimb (i.val - 10)

theorem v2_seed_row (hs : SatAll t V1.w0Gates) (a : Nat) (hT : a < t.T) (hrst : t.main a c_SDIGRST = 1)
    (hlk : t.main a c_SLKTX = 1) (hrg : t.main a c_SRGTX = 0) :
    word t a 2977 = seedV2 (fun i => t.main a (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main a (Specie.Gen.AirColumns.FD_D + i)) := by
  funext i; simp only [word, seedV2]; fin_cases i
  · have g := (hs Specie.Extracted.W0Mux.ogc0 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc0, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc1 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc1, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc2 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc2, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc3 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc3, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc4 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc4, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc5 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc5, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc6 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc6, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc7 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc7, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc8 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc8, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc9 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc9, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc10 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc10, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc11 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc11, hrst, hlk, hrg] at g; simp at g ⊢; linarith

/-- A lock window's fold rows are its segments' commit rows plus the host's rows 2, 3, 4. -/
theorem lock_fold_row (H : SlfOwn.HostSat t) (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t) (hT : segs * h ≤ t.T)
    (hsl : ∀ r, r < t.T → t.main r c_SLF = 0 ∨ t.main r c_SLF = 1)
    {j0 jd js : Nat} (Sh : Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h)
    (j : Nat) (hj0 : j0 ≤ j) (hjlt : j < js) : t.main (j * h + 1) c_SDIGFOLD ≠ 0 := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hjreal : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ js + 1)) hjs
  have hhj : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hsc1 := V1.sc1_of L j hjreal
  have hdel := Specie.Machines.Grammar.del_const L (S.carries Specie.Extracted.OpStructure.ogc305 (by simp)) j hjreal hT (j * h + 1) (by omega) (by omega)
  have hout := out_const L S Pn j hjreal hT (j * h + 1) (by omega) (by omega)
  have hslf : 0 ≤ t.main (j * h + 1) c_SLF := by rcases hsl (j * h + 1) (by omega) with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  rw [sdigfold_def S.sdigfold _ (by omega), hsc1, hdel, hout]
  by_cases hjd : j ≤ jd
  · have hd1 := Sh.del j hj0 hjd
    obtain ⟨_, _, hdi⟩ := Specie.Machines.Grammar.one_hot S.bools S.partition (j * h) (by omega)
    have hins0 : t.main (j * h) c_INS = 0 := by
      rcases mul_eq_zero.mp hdi with h | h
      · rw [hd1] at h; norm_num at h
      · exact h
    rw [hd1, Specie.Machines.Grammar.out_zero_of_ins_zero S.out_def _ (by omega) hins0]; intro hc; linarith
  · obtain ⟨hd0, ho1⟩ := Sh.out j (by omega) hjlt
    have hany := Specie.Machines.Grammar.anydel_const L (S.carries Specie.Extracted.OpStructure.ogc308 (by simp)) j hjreal hT (j * h + 1) (by omega) (by omega)
    have hany1 : t.main (j * h) c_ANYDEL = 1 := SlfOwn.anydel_after L S hT j0 (Sh.del j0 le_rfl Sh.j0_le) j (by omega) hjreal
    rw [hd0, ho1, hany, hany1]; intro hc; linarith

theorem lock_digList_ordered (H : SlfOwn.HostSat t) (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t) (hT : segs * h ≤ t.T)
    (h5 : 5 ≤ h) (hsl : ∀ r, r < t.T → t.main r c_SLF = 0 ∨ t.main r c_SLF = 1) (htx : SatAll t [Specie.Extracted.TxVersion.ogc104])
    {j0 jd js : Nat} (Sh : Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h)
    (hver : ∀ r, j0 * h + 1 ≤ r → r ≤ js * h - 1 → t.main r c_SLKTX = 1) :
    Specie.Machines.DigFold.digList t (j0 * h + 1) (js * h + 2) =
      V1.segWords t h j0 (js - j0) ++ [word t ((js - 1) * h + 2) 3431, word t ((js - 1) * h + 3) 3431, word t ((js - 1) * h + 4) 3431] := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hhq : js * h = (js - 1) * h + h := by have := Nat.succ_mul (js - 1) h; rw [Nat.succ_eq_add_one, show js - 1 + 1 = js by omega] at this; exact this
  have hj0h : j0 * h ≤ (js - 1) * h := Nat.mul_le_mul_right h (by omega)
  set hs := (js - 1) * h with hhsdef
  have hslf0 : ∀ r, j0*h ≤ r → r < js*h+2 → ¬ (r = hs + 2 ∨ r = hs + 3 ∨ r = hs + 4) → t.main r c_SLF = 0 := by
    intro r low high hnot; by_contra hne; exact hnot (slf_rows_exact H L S Pn hT Sh hjs r (by omega) low high hne)
  have hone := host_rows_slf H L S Pn hT h5 htx Sh hjs hver
  have hnofold : ∀ r, j0 * h ≤ r → r < js * h + 2 → r % h ≠ 1 → ¬ (r = hs + 2 ∨ r = hs + 3 ∨ r = hs + 4) → t.main r c_SDIGFOLD = 0 := by
    intro r h1 h3 hm hnot
    have hsc1 : t.pp r 1 = 0 := by rw [L.sc1]; rw [if_neg]; intro hc; exact hm hc.2
    rw [sdigfold_def S.sdigfold r (by omega), hsc1, hslf0 r h1 h3 hnot]; ring
  have hlockc1 : t.main (js * h + 1) c_SDIGFOLD = 0 := by
    have hsc1 := V1.sc1_of L js hjs
    obtain ⟨hd, ho⟩ := SlfOwn.bridge_class S (js * h) (by omega) (Or.inl Sh.lock)
    rw [sdigfold_def S.sdigfold _ (by omega), hsc1,
      Specie.Machines.Grammar.del_const L (S.carries Specie.Extracted.OpStructure.ogc305 (by simp)) js hjs hT (js * h + 1) (by omega) (by omega),
      out_const L S Pn js hjs hT (js * h + 1) (by omega) (by omega), hd, ho, hslf0 (js * h + 1) (by omega) (by omega) (by omega)]; ring
  have key : ∀ k, k ≤ js - 1 - j0 → Specie.Machines.DigFold.digList t (j0 * h + 1) ((j0 + k) * h + 2) = V1.segWords t h j0 (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hf := lock_fold_row H L S Pn hT hsl Sh hjs j0 le_rfl (by omega)
      rw [show (j0 + 0) * h + 2 = j0 * h + 1 + 1 by rfl, V1.digList_succ, V1.digList_below (j0 * h + 1) _ le_rfl, if_pos ⟨le_rfl, hf⟩]
      simp [V1.segWords]
    | succ k ih =>
      intro hk
      have hh1 : (j0 + k + 1) * h = (j0 + k) * h + h := Nat.succ_mul (j0 + k) h
      have hjk_le : (j0 + k + 1) * h ≤ hs := Nat.mul_le_mul_right h (by omega)
      have hj0k : j0 * h ≤ (j0 + k) * h := Nat.mul_le_mul_right h (by omega)
      have hflat : Specie.Machines.DigFold.digList t (j0 * h + 1) ((j0 + k + 1) * h + 1) = Specie.Machines.DigFold.digList t (j0 * h + 1) ((j0 + k) * h + 2) := by
        apply V1.digList_flat (t := t) (j0 * h + 1) ((j0 + k) * h + 2) ((j0 + k + 1) * h + 1) (by omega)
        intro r hr1 hr2
        apply hnofold r (by omega) (by omega)
        · intro hm
          obtain ⟨d, hd⟩ : ∃ d, r = (j0 + k) * h + d := ⟨r - (j0 + k) * h, by omega⟩
          have hd2 : 2 ≤ d := by omega
          have hdh : d ≤ h := by omega
          rw [hd, Nat.mul_comm, Nat.mul_add_mod] at hm
          rcases Nat.lt_or_ge d h with hlt' | hge'
          · rw [Nat.mod_eq_of_lt hlt'] at hm; omega
          · have : d = h := by omega
            rw [this, Nat.mod_self] at hm; omega
        · omega
      have hf := lock_fold_row H L S Pn hT hsl Sh hjs (j0 + k + 1) (by omega) (by omega)
      have hk1 : (j0 + (k + 1)) * h + 2 = (j0 + k + 1) * h + 1 + 1 := by rw [show j0 + (k + 1) = j0 + k + 1 by omega]
      have ha_le : j0 * h + 1 ≤ (j0 + k + 1) * h + 1 := by omega
      rw [hk1, V1.digList_succ, hflat, ih (by omega), if_pos ⟨ha_le, hf⟩]
      simp [V1.segWords, show j0 + (k + 1) = j0 + k + 1 by omega]
  have hseg := key (js - 1 - j0) le_rfl
  rw [show j0 + (js - 1 - j0) = js - 1 by omega, show js - 1 - j0 + 1 = js - j0 by omega] at hseg
  have hfh : ∀ k, 2 ≤ k → k ≤ 4 → t.main (hs + k) c_SDIGFOLD ≠ 0 := by
    intro k hk2 hk4
    have hmk : (hs + k) % h = k := by rw [hhsdef, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hsc1 : t.pp (hs + k) 1 = 0 := by
      rw [L.sc1]; rw [if_neg]; intro hc; have := hc.2; rw [hmk] at this; omega
    rw [sdigfold_def S.sdigfold _ (by omega), hsc1, hone k hk2 hk4]; intro hc; linarith
  have hflat2 : Specie.Machines.DigFold.digList t (j0 * h + 1) (js * h + 2) = Specie.Machines.DigFold.digList t (j0 * h + 1) (hs + 5) := by
    apply V1.digList_flat (t := t) (j0 * h + 1) (hs + 5) (js * h + 2) (by omega)
    intro r hr1 hr2
    by_cases hr : r = js * h + 1
    · rw [hr]; exact hlockc1
    · apply hnofold r (by omega) (by omega)
      · intro hm
        rcases Nat.lt_or_ge r (js * h) with hlt | hge
        · obtain ⟨d, hd⟩ : ∃ d, r = hs + d := ⟨r - hs, by omega⟩
          have hdh : d < h := by omega
          have hmd : (hs + d) % h = d := by rw [hhsdef, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hdh]
          rw [hd, hmd] at hm; omega
        · have : r = js * h := by omega
          rw [this, Nat.mul_mod_left] at hm; omega
      · omega
  rw [hflat2, show hs + 5 = hs + 4 + 1 by rfl, V1.digList_succ, show hs + 4 = hs + 3 + 1 by rfl, V1.digList_succ,
    show hs + 3 = hs + 2 + 1 by rfl, V1.digList_succ, hseg,
    if_pos ⟨by omega, hfh 2 (by omega) (by omega)⟩, if_pos ⟨by omega, hfh 3 (by omega) (by omega)⟩, if_pos ⟨by omega, hfh 4 (by omega) (by omega)⟩]
  simp

/-- A lock's signed message folds the segment words, then mint, chain id and amount word. -/
theorem lock_sequence (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (hnc : ¬ Specie.Machines.LockAuth.FoldCollision t P) (S : ParseSat t) (Pn : PinSat t) (H : SlfOwn.HostSat t) (V : V1.V1Sat t)
    (hw0 : SatAll t V1.w0Gates) (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hpos : 1 ≤ js) (hlock : t.main (js * h) c_SLOCKW = 1) :
    ∃ j0 jd, Shape t h j0 jd js ∧
      word t (j0 * h) 1520 = Specie.Machines.MsgLane.txMessage E P
        ((V1.segWords t h j0 (js - j0) ++ [word t (js * h) 12, word t (js * h + 1) 12, word t (js * h) 0]).foldl P
          (seedV2 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i)))) := by
  have L := Pm.layout; have hT := Pm.hT; have h19 := Pm.h19
  obtain ⟨j0, jd, Sh, hi, hii, hver2, hslk, _, _, _, _, hmint, hchain, hamt, _, _⟩ :=
    SlfOwn.lock_authorized_of_lock' Pm hnc S Pn H V.bridgeVersion js hjs hpos hlock
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have htx : SatAll t [Specie.Extracted.TxVersion.ogc104] := fun g hg => Pm.sat_tx_version g (by simp at hg; simp [hg])
  have hver : ∀ r, j0 * h + 1 ≤ r → r ≤ js * h - 1 → t.main r c_SLKTX = 1 := hslk
  obtain ⟨p2, p3, p4⟩ := lock_words_positional Pm hnc S Pn H V Sh hjs
  have hord := lock_digList_ordered H L S Pn hT (by omega) Pm.slf_bool htx Sh hjs hver
  obtain ⟨hrst, _⟩ := reset_row L S Pm.slf_bool Sh hjs hT
  have hj0s : j0 * h + 1 < js * h := by have := Nat.mul_le_mul_right h (show j0 + 1 ≤ js by omega); have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h; omega
  have hlk_a : t.main (j0 * h + 1) c_SLKTX = 1 := hver _ le_rfl (by omega)
  have hrg_a : t.main (j0 * h + 1) c_SRGTX = 0 := by
    have hex := Specie.Machines.TxVersion.exclusive _ _ _ _ _ _ _ _ ((htx Specie.Extracted.TxVersion.ogc104 (by simp)).row (j0 * h + 1) (by omega))
    rw [hlk_a] at hex; linarith
  have hseed := v2_seed_row hw0 (j0 * h + 1) (by omega) hrst hlk_a hrg_a
  have wm : word t (js * h) 5396 = word t (js * h) 12 := by funext i; simp only [word]; exact hmint i.val i.isLt
  have wc : word t (js * h + 1) 5396 = word t (js * h + 1) 12 := by funext i; simp only [word]; exact hchain i.val i.isLt
  have wa : word t (js * h + h - 2) 5396 = word t (js * h) 0 := by funext i; simp only [word, Nat.zero_add]; exact hamt i.val i.isLt
  refine ⟨j0, jd, Sh, ?_⟩
  rw [hi, hii, hord, hseed, p2, p3, p4, wm, wc, wa]

theorem slf_rows_exact_reg (H : SlfOwn.HostSat t) (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t) (hT : segs * h ≤ t.T)
    {j0 jd js : Nat} (Sh : V3.ShapeV3 t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h)
    (hrg : ∀ r, j0 * h + 1 ≤ r → r ≤ js * h - 1 → t.main r c_SRGTX = 1)
    (f : Nat) (hf : f < t.T) (lower : j0*h ≤ f) (upper : f < js*h+2) (hslf : t.main f c_SLF ≠ 0) : f = (js - 1) * h + 2 := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhq : js * h = (js - 1) * h + h := by have := Nat.succ_mul (js - 1) h; rw [Nat.succ_eq_add_one, show js - 1 + 1 = js by omega] at this; exact this
  have hj0 : j0 * h ≤ (js - 1) * h := Nat.mul_le_mul_right h (by omega)
  obtain ⟨hhost, hreal, hpos⟩ := SlfOwn.slf_row H L f hf hslf
  set j := f / h with hj
  have hdm : j * h + f % h = f := by rw [hj, Nat.mul_comm]; exact Nat.div_add_mod f h
  have hml : f % h < h := Nat.mod_lt f (by omega)
  have hh1 : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hjreal : (j + 1) * h ≤ segs * h := by
    have : j < segs := by by_contra hge; push_neg at hge; have := Nat.mul_le_mul_right h hge; omega
    exact Nat.mul_le_mul_right h this
  have hhj : t.main (j * h) c_HOSTW = 1 := by rw [← SlfOwn.host_const H L j hjreal hT f (by omega) (by omega)]; exact hhost
  obtain ⟨hnext, hb⟩ := SlfOwn.host_next_bridge H L S hT j hjreal hhj
  have low : j0 ≤ j := by
    by_contra! hlt; have := Nat.mul_le_mul_right h (show j+1 ≤ j0 by omega); omega
  have high : j < js := by
    by_contra! hge; have := Nat.mul_le_mul_right h hge
    rcases hpos with hp | hp | hp <;> omega
  have nextEnd : (j+2)*h = (j+1)*h+h := Nat.succ_mul (j+1) h
  have hq := host_successor_in_window S (V3.toB Sh) j low high (by omega) hb
  have hjjs : j = js - 1 := by omega
  rw [hjjs] at hdm
  have hsrg : t.main f c_SRGTX = 1 := hrg f (by omega) (by omega)
  have hd := SlfOwn.slf_def H f hf
  rw [hhost, hsrg, L.p2] at hd
  rcases hpos with hp | hp | hp
  · omega
  · exfalso; rw [if_neg (by intro hc; omega)] at hd; simp at hd; exact hslf hd
  · exfalso; rw [if_neg (by intro hc; omega)] at hd; simp at hd; exact hslf hd

theorem host_row2_slf_reg (H : SlfOwn.HostSat t) (L : Layout segs h t.pp) (S : ParseSat t) (hT : segs * h ≤ t.T) (h5 : 5 ≤ h)
    {j0 jd js : Nat} (Sh : V3.ShapeV3 t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) :
    t.main ((js - 1) * h + 2) 4379 = 1 := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s3 := Sh.jd_lt
  have hhq : js * h = (js - 1) * h + h := by have := Nat.succ_mul (js - 1) h; rw [Nat.succ_eq_add_one, show js - 1 + 1 = js by omega] at this; exact this
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have e1 : (js - 1 + 1) * h = js * h := by rw [show js - 1 + 1 = js by omega]
  have hjreal : (js - 1 + 1) * h ≤ segs * h := by rw [e1]; omega
  set r := (js - 1) * h + 2 with hr
  have hrT : r < t.T := by omega
  have hlast : t.pp ((js - 1) * h + (h - 1)) 3 = 1 := by
    rw [L.smlast]; have hm : ((js - 1) * h + (h - 1)) % h = h - 1 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [if_pos ⟨by omega, hm⟩]
  have hseg := SlfOwn.host_seg_last H ((js - 1) * h + (h - 1)) (by omega) hlast
  rw [show (js - 1) * h + (h - 1) + 1 = js * h by omega, Sh.reg] at hseg
  have hnolock : t.main (js * h) c_SLOCKW = 0 := by
    have := (V3.register_rows L S Sh hjs hT 0 (by omega)).2; simpa using this
  rw [hnolock] at hseg
  have hhostl : t.main ((js - 1) * h + (h - 1)) 5422 = 1 := by linarith
  have hhost : t.main r c_HOSTW = 1 := by
    rw [SlfOwn.host_const H L (js - 1) hjreal hT r (by omega) (by omega),
      ← SlfOwn.host_const H L (js - 1) hjreal hT ((js - 1) * h + (h - 1)) (by omega) (by omega)]
    exact hhostl
  have hmodr : r % h = 2 := by rw [hr, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hd := SlfOwn.slf_def H r hrT
  rw [hhost, L.p2, L.p3, L.p4, if_pos ⟨h5, by omega, hmodr⟩, if_neg (by intro hc; omega), if_neg (by intro hc; omega)] at hd
  simp at hd; exact hd

theorem reg_word_positional (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (hnc : ¬ Specie.Machines.LockAuth.FoldCollision t P) (S : ParseSat t) (Pn : PinSat t) (H : SlfOwn.HostSat t) (V : V1.V1Sat t)
    {j0 jd js : Nat} (Sh : V3.ShapeV3 t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) :
    word t ((js - 1) * h + 2) 3431 = word t (js * h) 5396 := by
  have pred : js-1+1 = js := by have := Sh.jd_lt; omega
  have room : (js-1+2)*h ≤ segs*h := by simpa [show js-1+2 = js+1 by omega] using hjs
  have eq := SlfOwn.bridge_words_positional H Pm.layout S Pn V.bridgeVersion Pm.hT
    (by have := Pm.h19; omega) Pm.perm_lock hnc Pm.sat_bridge (js-1) room
  rw [pred] at eq
  have noLock : t.main (js*h) c_SLOCKW = 0 := by simpa using (V3.register_rows Pm.layout S Sh hjs Pm.hT 0 (by have := Pm.h19; omega)).2
  exact eq.1 (by rw [noLock, Sh.reg]; decide)

/-- Register seed word: domain, version 3, the six head limbs, then network and fork limbs. -/
def seedV3 (w0f netLimb forkLimb : Nat → Int) : Word := fun i =>
  if i.val = 0 then 1397773400
  else if i.val = 1 then 3
  else if i.val ≤ 7 then w0f (i.val - 2)
  else if i.val ≤ 9 then netLimb (i.val - 8)
  else forkLimb (i.val - 10)

theorem v3_seed_row (hs : SatAll t V1.w0Gates) (a : Nat) (hT : a < t.T) (hrst : t.main a c_SDIGRST = 1)
    (hlk : t.main a c_SLKTX = 0) (hrg : t.main a c_SRGTX = 1) :
    word t a 2977 = seedV3 (fun i => t.main a (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main a (Specie.Gen.AirColumns.FD_D + i)) := by
  funext i; simp only [word, seedV3]; fin_cases i
  · have g := (hs Specie.Extracted.W0Mux.ogc0 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc0, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc1 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc1, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc2 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc2, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc3 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc3, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc4 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc4, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc5 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc5, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc6 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc6, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc7 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc7, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc8 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc8, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc9 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc9, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc10 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc10, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc11 (by simp [V1.w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc11, hrst, hlk, hrg] at g; simp at g ⊢; linarith

theorem reg_fold_row (H : SlfOwn.HostSat t) (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t) (hT : segs * h ≤ t.T)
    (hsl : ∀ r, r < t.T → t.main r c_SLF = 0 ∨ t.main r c_SLF = 1)
    {j0 jd js : Nat} (Sh : V3.ShapeV3 t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h)
    (j : Nat) (hj0 : j0 ≤ j) (hjlt : j < js) : t.main (j * h + 1) c_SDIGFOLD ≠ 0 := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hjreal : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ js + 1)) hjs
  have hhj : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hsc1 := V1.sc1_of L j hjreal
  have hdel := Specie.Machines.Grammar.del_const L (S.carries Specie.Extracted.OpStructure.ogc305 (by simp)) j hjreal hT (j * h + 1) (by omega) (by omega)
  have hout := out_const L S Pn j hjreal hT (j * h + 1) (by omega) (by omega)
  have hslf : 0 ≤ t.main (j * h + 1) c_SLF := by rcases hsl (j * h + 1) (by omega) with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  rw [sdigfold_def S.sdigfold _ (by omega), hsc1, hdel, hout]
  by_cases hjd : j ≤ jd
  · have hd1 := Sh.del j hj0 hjd
    obtain ⟨_, _, hdi⟩ := Specie.Machines.Grammar.one_hot S.bools S.partition (j * h) (by omega)
    have hins0 : t.main (j * h) c_INS = 0 := by
      rcases mul_eq_zero.mp hdi with h | h
      · rw [hd1] at h; norm_num at h
      · exact h
    rw [hd1, Specie.Machines.Grammar.out_zero_of_ins_zero S.out_def _ (by omega) hins0]; intro hc; linarith
  · obtain ⟨hd0, ho1⟩ := Sh.out j (by omega) hjlt
    have hany := Specie.Machines.Grammar.anydel_const L (S.carries Specie.Extracted.OpStructure.ogc308 (by simp)) j hjreal hT (j * h + 1) (by omega) (by omega)
    have hany1 : t.main (j * h) c_ANYDEL = 1 := SlfOwn.anydel_after L S hT j0 (Sh.del j0 le_rfl Sh.j0_le) j (by omega) hjreal
    rw [hd0, ho1, hany, hany1]; intro hc; linarith

theorem reg_digList_ordered (H : SlfOwn.HostSat t) (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t) (hT : segs * h ≤ t.T)
    (h5 : 5 ≤ h) (hsl : ∀ r, r < t.T → t.main r c_SLF = 0 ∨ t.main r c_SLF = 1)
    {j0 jd js : Nat} (Sh : V3.ShapeV3 t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h)
    (hrg : ∀ r, j0 * h + 1 ≤ r → r ≤ js * h - 1 → t.main r c_SRGTX = 1) :
    Specie.Machines.DigFold.digList t (j0 * h + 1) (js * h + 2) = V1.segWords t h j0 (js - j0) ++ [word t ((js - 1) * h + 2) 3431] := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hhq : js * h = (js - 1) * h + h := by have := Nat.succ_mul (js - 1) h; rw [Nat.succ_eq_add_one, show js - 1 + 1 = js by omega] at this; exact this
  have hj0h : j0 * h ≤ (js - 1) * h := Nat.mul_le_mul_right h (by omega)
  set hs := (js - 1) * h with hhsdef
  have hslf0 : ∀ r, j0*h ≤ r → r < js*h+2 → r ≠ hs + 2 → t.main r c_SLF = 0 := by
    intro r low high hnot; by_contra hne; exact hnot (slf_rows_exact_reg H L S Pn hT Sh hjs hrg r (by omega) low high hne)
  have hnofold : ∀ r, j0 * h ≤ r → r < js * h + 2 → r % h ≠ 1 → r ≠ hs + 2 → t.main r c_SDIGFOLD = 0 := by
    intro r h1 h3 hm hnot
    have hsc1 : t.pp r 1 = 0 := by rw [L.sc1]; rw [if_neg]; intro hc; exact hm hc.2
    rw [sdigfold_def S.sdigfold r (by omega), hsc1, hslf0 r h1 h3 hnot]; ring
  have hregc1 : t.main (js * h + 1) c_SDIGFOLD = 0 := by
    have hsc1 := V1.sc1_of L js hjs
    obtain ⟨hd, ho⟩ := SlfOwn.bridge_class S (js * h) (by omega) (Or.inr Sh.reg)
    rw [sdigfold_def S.sdigfold _ (by omega), hsc1,
      Specie.Machines.Grammar.del_const L (S.carries Specie.Extracted.OpStructure.ogc305 (by simp)) js hjs hT (js * h + 1) (by omega) (by omega),
      out_const L S Pn js hjs hT (js * h + 1) (by omega) (by omega), hd, ho, hslf0 (js * h + 1) (by omega) (by omega) (by omega)]; ring
  have key : ∀ k, k ≤ js - 1 - j0 → Specie.Machines.DigFold.digList t (j0 * h + 1) ((j0 + k) * h + 2) = V1.segWords t h j0 (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hf := reg_fold_row H L S Pn hT hsl Sh hjs j0 le_rfl (by omega)
      rw [show (j0 + 0) * h + 2 = j0 * h + 1 + 1 by rfl, V1.digList_succ, V1.digList_below (j0 * h + 1) _ le_rfl, if_pos ⟨le_rfl, hf⟩]
      simp [V1.segWords]
    | succ k ih =>
      intro hk
      have hh1 : (j0 + k + 1) * h = (j0 + k) * h + h := Nat.succ_mul (j0 + k) h
      have hjk_le : (j0 + k + 1) * h ≤ hs := Nat.mul_le_mul_right h (by omega)
      have hj0k : j0 * h ≤ (j0 + k) * h := Nat.mul_le_mul_right h (by omega)
      have hflat : Specie.Machines.DigFold.digList t (j0 * h + 1) ((j0 + k + 1) * h + 1) = Specie.Machines.DigFold.digList t (j0 * h + 1) ((j0 + k) * h + 2) := by
        apply V1.digList_flat (t := t) (j0 * h + 1) ((j0 + k) * h + 2) ((j0 + k + 1) * h + 1) (by omega)
        intro r hr1 hr2
        apply hnofold r (by omega) (by omega)
        · intro hm
          obtain ⟨d, hd⟩ : ∃ d, r = (j0 + k) * h + d := ⟨r - (j0 + k) * h, by omega⟩
          have hd2 : 2 ≤ d := by omega
          have hdh : d ≤ h := by omega
          rw [hd, Nat.mul_comm, Nat.mul_add_mod] at hm
          rcases Nat.lt_or_ge d h with hlt' | hge'
          · rw [Nat.mod_eq_of_lt hlt'] at hm; omega
          · have : d = h := by omega
            rw [this, Nat.mod_self] at hm; omega
        · omega
      have hf := reg_fold_row H L S Pn hT hsl Sh hjs (j0 + k + 1) (by omega) (by omega)
      have hk1 : (j0 + (k + 1)) * h + 2 = (j0 + k + 1) * h + 1 + 1 := by rw [show j0 + (k + 1) = j0 + k + 1 by omega]
      have ha_le : j0 * h + 1 ≤ (j0 + k + 1) * h + 1 := by omega
      rw [hk1, V1.digList_succ, hflat, ih (by omega), if_pos ⟨ha_le, hf⟩]
      simp [V1.segWords, show j0 + (k + 1) = j0 + k + 1 by omega]
  have hseg := key (js - 1 - j0) le_rfl
  rw [show j0 + (js - 1 - j0) = js - 1 by omega, show js - 1 - j0 + 1 = js - j0 by omega] at hseg
  have hf2 : t.main (hs + 2) c_SDIGFOLD ≠ 0 := by
    have hmk : (hs + 2) % h = 2 := by rw [hhsdef, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hsc1 : t.pp (hs + 2) 1 = 0 := by rw [L.sc1]; rw [if_neg]; intro hc; have := hc.2; rw [hmk] at this; omega
    rw [sdigfold_def S.sdigfold _ (by omega), hsc1, host_row2_slf_reg H L S hT h5 Sh hjs]; intro hc; linarith
  have hflat2 : Specie.Machines.DigFold.digList t (j0 * h + 1) (js * h + 2) = Specie.Machines.DigFold.digList t (j0 * h + 1) (hs + 3) := by
    apply V1.digList_flat (t := t) (j0 * h + 1) (hs + 3) (js * h + 2) (by omega)
    intro r hr1 hr2
    by_cases hr : r = js * h + 1
    · rw [hr]; exact hregc1
    · apply hnofold r (by omega) (by omega)
      · intro hm
        rcases Nat.lt_or_ge r (js * h) with hlt | hge
        · obtain ⟨d, hd⟩ : ∃ d, r = hs + d := ⟨r - hs, by omega⟩
          have hdh : d < h := by omega
          have hmd : (hs + d) % h = d := by rw [hhsdef, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hdh]
          rw [hd, hmd] at hm; omega
        · have : r = js * h := by omega
          rw [this, Nat.mul_mod_left] at hm; omega
      · omega
  rw [hflat2, show hs + 3 = hs + 2 + 1 by rfl, V1.digList_succ, hseg, if_pos ⟨by omega, hf2⟩]

/-- A registration's signed message folds the segment words, then its chain id. -/
theorem register_sequence (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (hnc : ¬ Specie.Machines.LockAuth.FoldCollision t P) (S : ParseSat t) (Pn : PinSat t) (V : V1.V1Sat t)
    (H : SlfOwn.HostSat t) (hw0 : SatAll t V1.w0Gates) (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hpos : 1 ≤ js)
    (hreg : t.main (js * h) c_SREGW = 1) :
    ∃ j0 jd, V3.ShapeV3 t h j0 jd js ∧
      word t (j0 * h) 1520 = Specie.Machines.MsgLane.txMessage E P
        ((V1.segWords t h j0 (js - j0) ++ [word t (js * h) 12]).foldl P (seedV3 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i)))) := by
  have L := Pm.layout; have hT := Pm.hT; have h19 := Pm.h19
  obtain ⟨j0, jd, Sh, hi, hii, _, hver, _, _, hchain⟩ := V3.register_authorized_of_segment Pm hnc S Pn V H js hjs hpos hreg
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hrg : ∀ r, j0 * h + 1 ≤ r → r ≤ js * h - 1 → t.main r c_SRGTX = 1 := fun r h1 h3 => (hver r h1 h3).1
  have hp := reg_word_positional Pm hnc S Pn H V Sh hjs
  have hord := reg_digList_ordered H L S Pn hT (by omega) Pm.slf_bool Sh hjs hrg
  obtain ⟨hrst, _⟩ := V3.v3_reset_row L S Pm.slf_bool Sh hjs hT
  have hj0s : j0 * h + 1 < js * h := by have := Nat.mul_le_mul_right h (show j0 + 1 ≤ js by omega); have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h; omega
  obtain ⟨hrg_a, hlk_a⟩ := hver (j0 * h + 1) le_rfl (by omega)
  have hseed := v3_seed_row hw0 (j0 * h + 1) (by omega) hrst hlk_a hrg_a
  have wc : word t (js * h) 5396 = word t (js * h) 12 := by funext i; simp only [word]; exact hchain i.val i.isLt
  refine ⟨j0, jd, Sh, ?_⟩
  rw [hi, hii, hord, hseed, hp, wc]

end Specie.LockSeq
