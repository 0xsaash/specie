import Specie.Machines.BaseDigits
import Specie.Machines.AuthPathFold
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Shows the auth path's directions and parent indices come from one bounded leaf index.
`xmss_sig::verify` rejects `sig.leaf_index >= 2^H`, then walks the tree using `i & 1` as the
direction and `i >> 1` as the parent, from that single index. The AIR constrains this per row by
booleanity of the direction bit, decomposition GIDX = 2*PIDX + BIT, ascent next.GIDX = PIDX,
and termination PIDX = 0 at the last row.
The module proves these four are equivalent to the native walk: the bits are the base-2 digits of
GIDX(0), each parent index is GIDX(0) >> (k+1), and GIDX(0) lies in [0, 2^16), so the range
check is implied rather than assumed. H = 16. The abstract half mentions no `Trace`.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace Specie.Machines.IndexWalk

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Machines.BaseDigits Specie.Trace Specie.Machines.LockAuth Specie.Machines.SigState

/-- Direction bit at level k of idx, the protocol's `i & 1` after k shifts. -/
def bitOf (idx : Int) (k : Nat) : Int := idx / 2 ^ k % 2

/-- Parent index at level k, the protocol's `i >> (k+1)`. -/
def idxOf (idx : Int) (k : Nat) : Int := idx / 2 ^ (k + 1)

/-- The booleanity/decompose/ascend/terminate recurrence is the shift walk of a leaf index in [0, 2^16). -/
theorem walk_is_expansion (bits pidx g : Nat → Int)
    (hb : ∀ k, k < 16 → bits k = 0 ∨ bits k = 1)
    (hdec : ∀ k, k < 16 → g k = 2 * pidx k + bits k)
    (hasc : ∀ k, k < 15 → g (k + 1) = pidx k)
    (hterm : pidx 15 = 0) :
    (0 ≤ g 0 ∧ g 0 < 2 ^ 16)
    ∧ (∀ k, k < 16 → bits k = bitOf (g 0) k)
    ∧ (∀ k, k < 16 → pidx k = idxOf (g 0) k) := by
  have hb2 : (2 : Int) ≤ 2 := le_refl 2
  have hbd : ∀ i, i < 16 → 0 ≤ bits i ∧ bits i < 2 := by
    intro i hi; rcases hb i hi with h | h <;> rw [h] <;> norm_num
  have hg : ∀ m, 1 ≤ m → m ≤ 16 → g (16 - m) = bsum 2 (fun j => bits (16 - m + j)) m := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hm
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      ·
        have h := hdec 15 (by norm_num)
        rw [hterm] at h
        simpa [bsum] using h
      ·
        have hk : 16 - (m + 1) = 15 - m := by omega
        have hk1 : 16 - (m + 1) + 1 = 16 - m := by omega
        have hd := hdec (16 - (m + 1)) (by omega)
        have ha := hasc (16 - (m + 1)) (by omega)
        rw [hk1] at ha
        rw [hd, ← ha, ih hpos (by omega), bsum_succ_low]
        rw [show (fun j => bits (16 - (m + 1) + (j + 1))) = (fun j => bits (16 - m + j)) from by
          funext j; congr 1; omega]
        simp only [Nat.add_zero]
        ring
  have h0 : g 0 = bsum 2 bits 16 := by
    have := hg 16 (by norm_num) (by norm_num)
    simpa using this
  have hbnd := bsum_bounds 2 hb2 bits 16 hbd
  refine ⟨by rw [h0]; exact hbnd, ?_, ?_⟩
  · intro k hk
    rw [bitOf, h0, bsum_div 2 hb2 bits 16 hbd k hk]
  · intro k hk
    rcases Nat.lt_or_ge k 15 with hlt | hge
    · have ha := hasc k hlt
      have hs := bsum_shift_div 2 hb2 bits 16 hbd (k + 1) (by omega)
      have hgk := hg (16 - (k + 1)) (by omega) (by omega)
      rw [show 16 - (16 - (k + 1)) = k + 1 from by omega] at hgk
      rw [idxOf, h0, hs, ← hgk, ← ha]
    ·
      have hk15 : k = 15 := by omega
      subst hk15
      rw [idxOf, h0, hterm]
      exact (Int.ediv_eq_zero_of_lt hbnd.1 (by simpa using hbnd.2)).symm

/-- `xnode` depends only on siblings, directions and indices below n, so agreeing there suffices. -/
theorem xnode_congr (P : Word → Word → Word) (kp : Fin 4 → Int) (leaf : Word)
    (s1 s2 : Nat → Word) (b1 b2 i1 i2 : Nat → Int) :
    ∀ n, (∀ k, k < n → s1 k = s2 k) → (∀ k, k < n → b1 k = b2 k) → (∀ k, k < n → i1 k = i2 k) →
      Specie.Machines.SigState.xnode P kp leaf s1 b1 i1 n = Specie.Machines.SigState.xnode P kp leaf s2 b2 i2 n := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro hs hb hi
    simp only [Specie.Machines.SigState.xnode,
      ih (fun k hk => hs k (by omega)) (fun k hk => hb k (by omega)) (fun k hk => hi k (by omega)),
      hs n (by omega), hb n (by omega), hi n (by omega)]

/-- Each batch position is a determined group g < n at row g*256 + 148. -/
theorem group_of_position {t : Trace} {n : Nat} (hM : MsdSat t) (BL : BatchLayout t n)
    (i : Nat) (hi : i < (groupRows t t.T).length) :
    ∃ gi, gi < n ∧ (groupRows t t.T)[i] = gi * 256 + 148 := by
  have halign := (groups_msgs_aligned hM BL).1
  have hlen : (rg t n).length = (groupRows t t.T).length := by rw [halign, List.length_map]
  have hi2 : i < (rg t n).length := by omega
  refine ⟨(rg t n)[i], rg_lt n _ (List.getElem_mem hi2), ?_⟩
  rw [List.getElem_of_eq halign hi, List.getElem_map]


variable {t : Trace} {n : Nat}


/-- The direction bit is boolean on an active auth row. -/
theorem bit01 (hs : ApSat t) (r : Nat) (hT : r < t.T) (hsel : t.pp r 56 = 1) :
    t.main r c_XM_BIT = 0 ∨ t.main r c_XM_BIT = 1 := by
  have hgg := hs.bit01.row r hT
  simp only [Specie.Extracted.AuthPath.ogc0, hsel, one_mul] at hgg
  rcases mul_eq_zero.mp hgg with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- A group's path directions and parent indices derive from its leaf index, which is below 2^16. -/
theorem walk_of_air (hs : ApSat t) (AL : AuthLayout t n) (BL : BatchLayout t n) (g : Nat) (hg : g < n) :
    (0 ≤ t.main (g * 256 + 133) c_XM_GIDX ∧ t.main (g * 256 + 133) c_XM_GIDX < 2 ^ 16)
    ∧ (∀ k, k < 16 → apBits t (g * 256 + 133) k = bitOf (t.main (g * 256 + 133) c_XM_GIDX) k)
    ∧ (∀ k, k < 16 → apIdx t (g * 256 + 133) k = idxOf (t.main (g * 256 + 133) c_XM_GIDX) k) := by
  have hn := BL.rows
  have hT : ∀ k, k ≤ 15 → g * 256 + 133 + k < t.T := by
    intro k hk
    have : g * 256 + 148 < n * 256 := by
      have : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 (by omega)
      omega
    omega
  have hres := walk_is_expansion (apBits t (g * 256 + 133)) (apIdx t (g * 256 + 133))
    (fun k => t.main (g * 256 + 133 + k) c_XM_GIDX)
    (fun k hk => bit01 hs _ (hT k (by omega)) (sel_row AL g k hg (by omega)))
    (fun k hk => gidx_decomp hs _ (hT k (by omega)) (sel_row AL g k hg (by omega)))
    (fun k hk => by
      have h := gidx_ascent hs (g * 256 + 133 + k) (by have := hT (k + 1) (by omega); omega)
        (sel_link AL g k hg (by omega))
      simpa [apIdx, Nat.add_assoc] using h)
    (by
      have h := top_index hs (g * 256 + 148) (by have := hT 15 (by omega); omega) (sel_last BL g hg)
      simpa [apIdx, show g * 256 + 133 + 15 = g * 256 + 148 from by omega] using h)
  simp only [Nat.add_zero] at hres
  exact hres

end Specie.Machines.IndexWalk
