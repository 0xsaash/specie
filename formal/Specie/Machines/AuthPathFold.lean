import Specie.Gen.ExtractedAuthPath
import Specie.Machines.BatchMsgFold
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Proves what the root a batch signature is verified under actually is: the XMSS tree fold of the
WOTS public key. From the machine-extracted auth-path region of the composed AIR, the batch's
preprocessed auth-row layout and Poseidon2 faithfulness of the two tree permutations, each group's
16 auth rows walk the tree from the leaf produced by the public-key block, ordering node and
sibling by the path bit, and the leaf index equals the sum of those bits times powers of two.
Hence the root at each paired batch position is the XMSS root of the verified WOTS public key.
The WOTS chain arithmetic below the leaf stays a premise (hash one-wayness).
-/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

namespace Specie.Machines.SigState

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Machines.LockAuth

variable {t : Trace} {P : Word → Word → Word} {n : Nat}

def apLeftGates : List Gate := [Specie.Extracted.AuthPath.ogc2, Specie.Extracted.AuthPath.ogc3, Specie.Extracted.AuthPath.ogc4, Specie.Extracted.AuthPath.ogc5, Specie.Extracted.AuthPath.ogc6, Specie.Extracted.AuthPath.ogc7, Specie.Extracted.AuthPath.ogc8, Specie.Extracted.AuthPath.ogc9, Specie.Extracted.AuthPath.ogc10, Specie.Extracted.AuthPath.ogc11, Specie.Extracted.AuthPath.ogc12, Specie.Extracted.AuthPath.ogc13]
def apRightGates : List Gate := [Specie.Extracted.AuthPath.ogc14, Specie.Extracted.AuthPath.ogc15, Specie.Extracted.AuthPath.ogc16, Specie.Extracted.AuthPath.ogc17, Specie.Extracted.AuthPath.ogc18, Specie.Extracted.AuthPath.ogc19, Specie.Extracted.AuthPath.ogc20, Specie.Extracted.AuthPath.ogc21, Specie.Extracted.AuthPath.ogc22, Specie.Extracted.AuthPath.ogc23, Specie.Extracted.AuthPath.ogc24, Specie.Extracted.AuthPath.ogc25]
def apLinkGates : List Gate := [Specie.Extracted.AuthPath.ogc27, Specie.Extracted.AuthPath.ogc28, Specie.Extracted.AuthPath.ogc29, Specie.Extracted.AuthPath.ogc30, Specie.Extracted.AuthPath.ogc31, Specie.Extracted.AuthPath.ogc32, Specie.Extracted.AuthPath.ogc33, Specie.Extracted.AuthPath.ogc34, Specie.Extracted.AuthPath.ogc35, Specie.Extracted.AuthPath.ogc36, Specie.Extracted.AuthPath.ogc37, Specie.Extracted.AuthPath.ogc38]
def apKpGates : List Gate := [Specie.Extracted.AuthPath.ogc40, Specie.Extracted.AuthPath.ogc41, Specie.Extracted.AuthPath.ogc42, Specie.Extracted.AuthPath.ogc43]
def apSeamGates : List Gate := [Specie.Extracted.AuthPath.ogc44, Specie.Extracted.AuthPath.ogc45, Specie.Extracted.AuthPath.ogc46, Specie.Extracted.AuthPath.ogc47, Specie.Extracted.AuthPath.ogc48, Specie.Extracted.AuthPath.ogc49, Specie.Extracted.AuthPath.ogc50, Specie.Extracted.AuthPath.ogc51, Specie.Extracted.AuthPath.ogc52, Specie.Extracted.AuthPath.ogc53, Specie.Extracted.AuthPath.ogc54, Specie.Extracted.AuthPath.ogc55]

/-- The extracted auth-path gates, satisfied over the integers. -/
structure ApSat (t : Trace) : Prop where
  bit01 : Sat t Specie.Extracted.AuthPath.ogc0
  gidx : Sat t Specie.Extracted.AuthPath.ogc1
  left : SatAll t apLeftGates
  right : SatAll t apRightGates
  top : Sat t Specie.Extracted.AuthPath.ogc26
  link : SatAll t apLinkGates
  ascent : Sat t Specie.Extracted.AuthPath.ogc39
  kp : SatAll t apKpGates
  seam : SatAll t apSeamGates

/-- Premise: the batch's preprocessed auth-row layout, fixed by the verifying key. -/
structure AuthLayout (t : Trace) (n : Nat) : Prop where
  row : ∀ r, t.pp r 56 = if r < n * 256 ∧ 133 ≤ r % 256 ∧ r % 256 ≤ 148 then 1 else 0
  link : ∀ r, t.pp r 59 = if r < n * 256 ∧ 133 ≤ r % 256 ∧ r % 256 < 148 then 1 else 0
  ht : ∀ r, t.pp r 60 = if r < n * 256 ∧ 133 ≤ r % 256 ∧ r % 256 ≤ 148 then ((r % 256 - 133 : Nat) : Int) else 0
  seam : ∀ r, t.pp r 61 = if r < n * 256 ∧ r % 256 = 132 then 1 else 0

-- ci/lean/check_perm_wirings.py compares this tag against the wiring extracted from the
-- production AIR, so a transcription error here is caught.
/-- Domain tag of the XMSS tree tweak, the ASCII word "XMSS". -/
def DOM_TREE : Int := 1481462611
def tweakW (kp : Fin 4 → Int) (ht idx : Int) : Word := fun i =>
  if i.val = 0 then DOM_TREE else if i.val = 1 then ht else if i.val = 2 then idx
  else if h : 3 ≤ i.val ∧ i.val ≤ 6 then kp ⟨i.val - 3, by omega⟩ else 0

/-- Premise: the inner and outer tree permutations compute Poseidon2 on every row. -/
structure ApPermFaithful (t : Trace) (P : Word → Word → Word) : Prop where
  inner : ∀ r, r < t.T → word t r c_XM_IPERM_191 = P (word t r c_XM_IN) (word t r c_XM_IN_12)
  outer : ∀ r, r < t.T → word t r c_XM_OPERM_191 = P (word t r c_XM_IPERM_191) (tweakW (fun i => t.main r (c_XM_KPX + i)) (t.pp r 60) (t.main r c_XM_PIDX))

/-- The XMSS tree fold: the node after each level of the authentication path. -/
def xnode (P : Word → Word → Word) (kp : Fin 4 → Int) (leaf : Word) (sibs : Nat → Word) (bits : Nat → Int) (idx : Nat → Int) : Nat → Word
  | 0 => leaf
  | k + 1 => P (P (Specie.Machines.StateRail.orderL (bits k) (xnode P kp leaf sibs bits idx k) (sibs k))
                 (Specie.Machines.StateRail.orderR (bits k) (xnode P kp leaf sibs bits idx k) (sibs k))) (tweakW kp k (idx k))
/-- The sum of `f k * 2^k` over `k < m`. -/
def bitsum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => bitsum f k + f k * 2 ^ k

theorem bitsum_step (f : Nat → Int) (s : Nat) : ∀ m, bitsum (fun i => f (s + i)) (m + 1) = 2 * bitsum (fun i => f (s + 1 + i)) m + f s := by
  intro m
  induction m with
  | zero => simp [bitsum]
  | succ m ih =>
    rw [show bitsum (fun i => f (s + i)) (m + 1 + 1) = bitsum (fun i => f (s + i)) (m + 1) + f (s + (m + 1)) * 2 ^ (m + 1) from rfl, ih]
    rw [show bitsum (fun i => f (s + 1 + i)) (m + 1) = bitsum (fun i => f (s + 1 + i)) m + f (s + 1 + m) * 2 ^ m from rfl]
    rw [show s + (m + 1) = s + 1 + m by omega, pow_succ]; ring

/-- A group's auth-row cells, relative to its first auth row. -/
def apSibs (t : Trace) (a k : Nat) : Word := word t (a + k) c_XM_SIB
def apBits (t : Trace) (a k : Nat) : Int := t.main (a + k) c_XM_BIT
def apIdx (t : Trace) (a k : Nat) : Int := t.main (a + k) c_XM_PIDX
def apKp (t : Trace) (a : Nat) : Fin 4 → Int := fun i => t.main a (c_XM_KPX + i)

theorem auth_mod (g k : Nat) (hk : k ≤ 122) : (g * 256 + (133 + k)) % 256 = 133 + k := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem sel_row (AL : AuthLayout t n) (g k : Nat) (hg : g < n) (hk : k ≤ 15) : t.pp (g * 256 + 133 + k) 56 = 1 := by
  have hlt : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hg
  rw [AL.row, show g * 256 + 133 + k = g * 256 + (133 + k) by omega, if_pos ⟨by omega, by rw [auth_mod g k (by omega)]; omega, by rw [auth_mod g k (by omega)]; omega⟩]
theorem sel_link (AL : AuthLayout t n) (g k : Nat) (hg : g < n) (hk : k < 15) : t.pp (g * 256 + 133 + k) 59 = 1 := by
  have hlt : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hg
  rw [AL.link, show g * 256 + 133 + k = g * 256 + (133 + k) by omega, if_pos ⟨by omega, by rw [auth_mod g k (by omega)]; omega, by rw [auth_mod g k (by omega)]; omega⟩]
theorem sel_ht (AL : AuthLayout t n) (g k : Nat) (hg : g < n) (hk : k ≤ 15) : t.pp (g * 256 + 133 + k) 60 = k := by
  have hlt : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hg
  rw [AL.ht, show g * 256 + 133 + k = g * 256 + (133 + k) by omega, if_pos ⟨by omega, by rw [auth_mod g k (by omega)]; omega, by rw [auth_mod g k (by omega)]; omega⟩, auth_mod g k (by omega)]
  simp
theorem sel_seam (AL : AuthLayout t n) (g : Nat) (hg : g < n) : t.pp (g * 256 + 132) 61 = 1 := by
  have hlt : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hg
  rw [AL.seam, if_pos ⟨by omega, by rw [Nat.mul_comm, Nat.mul_add_mod]⟩]
theorem sel_last (BL : BatchLayout t n) (g : Nat) (hg : g < n) : t.pp (g * 256 + 148) 58 = 1 := by
  have hlt : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hg
  rw [BL.last, if_pos ⟨by omega, by rw [Nat.mul_comm, Nat.mul_add_mod]⟩]

theorem ain_left (hs : ApSat t) (r : Nat) (hT : r < t.T) (hsel : t.pp r 56 = 1) :
    word t r c_XM_IN = Specie.Machines.StateRail.orderL (t.main r c_XM_BIT) (word t r c_MB_WIDTH) (word t r c_XM_SIB) := by
  funext i; simp only [word, Specie.Machines.StateRail.orderL]; fin_cases i
  · have hg := (hs.left Specie.Extracted.AuthPath.ogc2 (by simp [apLeftGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc2, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.left Specie.Extracted.AuthPath.ogc3 (by simp [apLeftGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc3, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.left Specie.Extracted.AuthPath.ogc4 (by simp [apLeftGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc4, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.left Specie.Extracted.AuthPath.ogc5 (by simp [apLeftGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc5, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.left Specie.Extracted.AuthPath.ogc6 (by simp [apLeftGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc6, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.left Specie.Extracted.AuthPath.ogc7 (by simp [apLeftGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc7, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.left Specie.Extracted.AuthPath.ogc8 (by simp [apLeftGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc8, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.left Specie.Extracted.AuthPath.ogc9 (by simp [apLeftGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc9, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.left Specie.Extracted.AuthPath.ogc10 (by simp [apLeftGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc10, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.left Specie.Extracted.AuthPath.ogc11 (by simp [apLeftGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc11, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.left Specie.Extracted.AuthPath.ogc12 (by simp [apLeftGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc12, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.left Specie.Extracted.AuthPath.ogc13 (by simp [apLeftGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc13, hsel] at hg; simp at hg ⊢ <;> linarith
theorem ain_right (hs : ApSat t) (r : Nat) (hT : r < t.T) (hsel : t.pp r 56 = 1) :
    word t r c_XM_IN_12 = Specie.Machines.StateRail.orderR (t.main r c_XM_BIT) (word t r c_MB_WIDTH) (word t r c_XM_SIB) := by
  funext i; simp only [word, Specie.Machines.StateRail.orderR]; fin_cases i
  · have hg := (hs.right Specie.Extracted.AuthPath.ogc14 (by simp [apRightGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc14, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.right Specie.Extracted.AuthPath.ogc15 (by simp [apRightGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc15, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.right Specie.Extracted.AuthPath.ogc16 (by simp [apRightGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc16, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.right Specie.Extracted.AuthPath.ogc17 (by simp [apRightGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc17, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.right Specie.Extracted.AuthPath.ogc18 (by simp [apRightGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc18, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.right Specie.Extracted.AuthPath.ogc19 (by simp [apRightGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc19, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.right Specie.Extracted.AuthPath.ogc20 (by simp [apRightGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc20, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.right Specie.Extracted.AuthPath.ogc21 (by simp [apRightGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc21, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.right Specie.Extracted.AuthPath.ogc22 (by simp [apRightGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc22, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.right Specie.Extracted.AuthPath.ogc23 (by simp [apRightGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc23, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.right Specie.Extracted.AuthPath.ogc24 (by simp [apRightGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc24, hsel] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.right Specie.Extracted.AuthPath.ogc25 (by simp [apRightGates])).row r hT; simp only [Specie.Extracted.AuthPath.ogc25, hsel] at hg; simp at hg ⊢ <;> linarith
theorem node_link (hs : ApSat t) (r : Nat) (hT : r + 1 < t.T) (hl : t.pp r 59 = 1) : word t (r + 1) c_MB_WIDTH = word t r c_XM_OPERM_191 := by
  funext i; simp only [word]; fin_cases i
  · have hg := (hs.link Specie.Extracted.AuthPath.ogc27 (by simp [apLinkGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc27, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.link Specie.Extracted.AuthPath.ogc28 (by simp [apLinkGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc28, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.link Specie.Extracted.AuthPath.ogc29 (by simp [apLinkGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc29, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.link Specie.Extracted.AuthPath.ogc30 (by simp [apLinkGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc30, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.link Specie.Extracted.AuthPath.ogc31 (by simp [apLinkGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc31, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.link Specie.Extracted.AuthPath.ogc32 (by simp [apLinkGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc32, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.link Specie.Extracted.AuthPath.ogc33 (by simp [apLinkGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc33, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.link Specie.Extracted.AuthPath.ogc34 (by simp [apLinkGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc34, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.link Specie.Extracted.AuthPath.ogc35 (by simp [apLinkGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc35, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.link Specie.Extracted.AuthPath.ogc36 (by simp [apLinkGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc36, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.link Specie.Extracted.AuthPath.ogc37 (by simp [apLinkGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc37, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.link Specie.Extracted.AuthPath.ogc38 (by simp [apLinkGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc38, hl] at hg; simp at hg ⊢ <;> linarith
theorem seam_leaf (hs : ApSat t) (r : Nat) (hT : r + 1 < t.T) (hsm : t.pp r 61 = 1) : word t (r + 1) c_MB_WIDTH = word t r c_MB_CPK_191 := by
  funext i; simp only [word]; fin_cases i
  · have hg := (hs.seam Specie.Extracted.AuthPath.ogc44 (by simp [apSeamGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc44, hsm] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seam Specie.Extracted.AuthPath.ogc45 (by simp [apSeamGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc45, hsm] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seam Specie.Extracted.AuthPath.ogc46 (by simp [apSeamGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc46, hsm] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seam Specie.Extracted.AuthPath.ogc47 (by simp [apSeamGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc47, hsm] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seam Specie.Extracted.AuthPath.ogc48 (by simp [apSeamGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc48, hsm] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seam Specie.Extracted.AuthPath.ogc49 (by simp [apSeamGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc49, hsm] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seam Specie.Extracted.AuthPath.ogc50 (by simp [apSeamGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc50, hsm] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seam Specie.Extracted.AuthPath.ogc51 (by simp [apSeamGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc51, hsm] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seam Specie.Extracted.AuthPath.ogc52 (by simp [apSeamGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc52, hsm] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seam Specie.Extracted.AuthPath.ogc53 (by simp [apSeamGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc53, hsm] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seam Specie.Extracted.AuthPath.ogc54 (by simp [apSeamGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc54, hsm] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seam Specie.Extracted.AuthPath.ogc55 (by simp [apSeamGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc55, hsm] at hg; simp at hg ⊢ <;> linarith
theorem kp_link (hs : ApSat t) (r : Nat) (hT : r + 1 < t.T) (hl : t.pp r 59 = 1) : ∀ i : Fin 4, t.main (r + 1) (c_XM_KPX + i) = t.main r (c_XM_KPX + i) := by
  intro i; fin_cases i
  · have hg := (hs.kp Specie.Extracted.AuthPath.ogc40 (by simp [apKpGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc40, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.kp Specie.Extracted.AuthPath.ogc41 (by simp [apKpGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc41, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.kp Specie.Extracted.AuthPath.ogc42 (by simp [apKpGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc42, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.kp Specie.Extracted.AuthPath.ogc43 (by simp [apKpGates])).interior r hT; simp only [Specie.Extracted.AuthPath.ogc43, hl] at hg; simp at hg ⊢ <;> linarith
theorem gidx_decomp (hs : ApSat t) (r : Nat) (hT : r < t.T) (hsel : t.pp r 56 = 1) : t.main r c_XM_GIDX = 2 * t.main r c_XM_PIDX + t.main r c_XM_BIT := by
  have hg := hs.gidx.row r hT; simp only [Specie.Extracted.AuthPath.ogc1, hsel] at hg; linarith
theorem gidx_ascent (hs : ApSat t) (r : Nat) (hT : r + 1 < t.T) (hl : t.pp r 59 = 1) : t.main (r + 1) c_XM_GIDX = t.main r c_XM_PIDX := by
  have hg := hs.ascent.interior r hT; simp only [Specie.Extracted.AuthPath.ogc39, hl] at hg; linarith
theorem top_index (hs : ApSat t) (r : Nat) (hT : r < t.T) (hl : t.pp r 58 = 1) : t.main r c_XM_PIDX = 0 := by
  have hg := hs.top.row r hT; simp only [Specie.Extracted.AuthPath.ogc26, hl] at hg; linarith

/-- The tree key-pair words are constant across a group's auth rows. -/
theorem kp_const (hs : ApSat t) (AL : AuthLayout t n) (BL : BatchLayout t n) (g : Nat) (hg : g < n) :
    ∀ k, k ≤ 15 → ∀ i : Fin 4, t.main (g * 256 + 133 + k) (c_XM_KPX + i) = t.main (g * 256 + 133) (c_XM_KPX + i) := by
  intro k
  induction k with
  | zero => intro _ i; rfl
  | succ k ih =>
    intro hk i
    have hlt : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hg
    have hT : g * 256 + 133 + k + 1 < t.T := by have := BL.rows; omega
    rw [show g * 256 + 133 + (k + 1) = g * 256 + 133 + k + 1 by omega, kp_link hs _ hT (sel_link AL g k hg (by omega)) i]
    exact ih (by omega) i

/-- On auth row `k` of a group the node is level `k` of the tree fold from the first node. -/
theorem node_is_fold (hs : ApSat t) (AL : AuthLayout t n) (BL : BatchLayout t n) (F : ApPermFaithful t P) (g : Nat) (hg : g < n) :
    ∀ k, k ≤ 15 → word t (g * 256 + 133 + k) c_MB_WIDTH
      = xnode P (apKp t (g * 256 + 133)) (word t (g * 256 + 133) c_MB_WIDTH) (apSibs t (g * 256 + 133)) (apBits t (g * 256 + 133)) (apIdx t (g * 256 + 133)) k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hlt : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hg
    have hT : g * 256 + 133 + k + 1 < t.T := by have := BL.rows; omega
    have hsel := sel_row AL g k hg (by omega)
    have hl := sel_link AL g k hg (by omega)
    have hkp : (fun i : Fin 4 => t.main (g * 256 + 133 + k) (c_XM_KPX + i)) = apKp t (g * 256 + 133) :=
      funext (fun i => kp_const hs AL BL g hg k (by omega) i)
    rw [show g * 256 + 133 + (k + 1) = g * 256 + 133 + k + 1 by omega, node_link hs _ hT hl, F.outer _ (by omega), F.inner _ (by omega),
      ain_left hs _ (by omega) hsel, ain_right hs _ (by omega) hsel, ih (by omega), sel_ht AL g k hg (by omega), hkp]
    simp only [xnode, apSibs, apBits, apIdx]

/-- Each group's verified root is the 16-level XMSS fold from its WOTS public-key leaf. -/
theorem verified_root_is_xmss_root (hs : ApSat t) (AL : AuthLayout t n) (BL : BatchLayout t n) (F : ApPermFaithful t P)
    (g : Nat) (hg : g < n) :
    let a := g * 256 + 133
    rootAt t (g * 256 + 148) = xnode P (apKp t a) (word t (a - 1) c_MB_CPK_191) (apSibs t a) (apBits t a) (apIdx t a) 16
    ∧ t.main a c_XM_GIDX = bitsum (apBits t a) 16 := by
  intro a
  have hlt : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hg
  have hrows := BL.rows
  have hleaf : word t a c_MB_WIDTH = word t (a - 1) c_MB_CPK_191 := by
    have := seam_leaf hs (g * 256 + 132) (by omega) (sel_seam AL g hg)
    rw [show a - 1 = g * 256 + 132 by omega, show a = g * 256 + 132 + 1 by omega]; exact this
  constructor
  · have h15 := node_is_fold hs AL BL F g hg 15 le_rfl
    have hsel := sel_row AL g 15 hg le_rfl
    have hkp : (fun i : Fin 4 => t.main (g * 256 + 133 + 15) (c_XM_KPX + i)) = apKp t (g * 256 + 133) :=
      funext (fun i => kp_const hs AL BL g hg 15 le_rfl i)
    show word t (g * 256 + 148) c_XM_OPERM_191 = _
    rw [show g * 256 + 148 = g * 256 + 133 + 15 by omega, F.outer _ (by omega), F.inner _ (by omega),
      ain_left hs _ (by omega) hsel, ain_right hs _ (by omega) hsel, h15, sel_ht AL g 15 hg le_rfl, ← hleaf, hkp]
    simp only [xnode, apSibs, apBits, apIdx]
    try rfl
  ·
    have ha : a = g * 256 + 133 := rfl
    have hidx : ∀ m, 1 ≤ m → m ≤ 16 → t.main (a + (16 - m)) c_XM_GIDX = bitsum (fun i => apBits t a (16 - m + i)) m := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ih =>
        intro _ hm
        by_cases hm0 : m = 0
        · subst hm0
          have hsel := sel_row AL g 15 hg le_rfl
          have hd := gidx_decomp hs (g * 256 + 133 + 15) (by omega) hsel
          have htop := top_index hs (g * 256 + 148) (by omega) (sel_last BL g hg)
          rw [show g * 256 + 148 = g * 256 + 133 + 15 by omega] at htop
          have hb : bitsum (fun i => apBits t a (16 - (0 + 1) + i)) 1 = apBits t a 15 := by simp [bitsum]
          rw [show a + (16 - (0 + 1)) = g * 256 + 133 + 15 by omega, hd, htop, hb]
          simp only [apBits]; rw [show a + 15 = g * 256 + 133 + 15 by omega]; ring
        · have hm1 : 1 ≤ m := by omega
          have ihm := ih hm1 (by omega)
          have hsel := sel_row AL g (15 - m) hg (by omega)
          have hl := sel_link AL g (15 - m) hg (by omega)
          have hd := gidx_decomp hs (g * 256 + 133 + (15 - m)) (by omega) hsel
          have hasc := gidx_ascent hs (g * 256 + 133 + (15 - m)) (by omega) hl
          rw [show a + (16 - (m + 1)) = g * 256 + 133 + (15 - m) by omega, hd, ← hasc,
            show g * 256 + 133 + (15 - m) + 1 = a + (16 - m) by omega, ihm, bitsum_step (apBits t a) (16 - (m + 1)) m,
            show 16 - (m + 1) + 1 = 16 - m by omega]
          simp only [apBits]; rw [show a + (16 - (m + 1)) = g * 256 + 133 + (15 - m) by omega]
    have h16 := hidx 16 (by omega) le_rfl
    rw [show a + (16 - 16) = a by omega] at h16
    rw [h16]; congr 1; funext i; simp

theorem rg_lt : ∀ m, ∀ g ∈ rg t m, g < m := by
  intro m; induction m with
  | zero => intro g h; simp [rg] at h
  | succ m ih =>
    intro g h; simp only [rg, List.mem_append] at h
    rcases h with h | h
    · exact Nat.lt_succ_of_lt (ih g h)
    · by_cases h0 : t.main (m * 256) c_MB_IS_REAL = 0
      · simp [h0] at h
      · simp [h0] at h; omega

/-- The root verified at each batch position is the XMSS root of the WOTS key it verified. -/
theorem paired_root_is_xmss_root (hs : ApSat t) (AL : AuthLayout t n) (BL : BatchLayout t n) (hM : MsdSat t)
    (F : ApPermFaithful t P) (i : Nat) (hi : i < (groupRows t t.T).length) :
    let q := (groupRows t t.T)[i]
    let a := q - 15
    rootAt t q = xnode P (apKp t a) (word t (a - 1) c_MB_CPK_191) (apSibs t a) (apBits t a) (apIdx t a) 16
    ∧ t.main a c_XM_GIDX = bitsum (apBits t a) 16 := by
  intro q a
  have hq : q ∈ groupRows t t.T := List.getElem_mem hi
  rw [(groups_msgs_aligned hM BL).1] at hq
  obtain ⟨g, hg, hgq⟩ := List.mem_map.mp hq
  have hgn : g < n := rg_lt n g hg
  have hqa : a = g * 256 + 133 := by show q - 15 = _; rw [← hgq]; omega
  have := verified_root_is_xmss_root hs AL BL F g hgn
  rw [← hgq]; rw [hqa]; exact this

end Specie.Machines.SigState
