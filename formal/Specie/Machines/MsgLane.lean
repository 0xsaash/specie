import Specie.Gen.ExtractedMsgLane
import Specie.Machines.TraceSemantics
import Specie.Machines.CanonicalLayout
import Specie.Machines.LockAuth
import Mathlib.Tactic
import Mathlib.NumberTheory.LucasPrimality
import Specie.Gen.AirColumnSymbols

/-!
Message lane of the block AIR: on a lane segment the AIR computes tx_message(DIGACC) by expanding
DIGACC into 16 lanes, folding the low 16-bit word of the front lane into MACC at each fold row,
and welding MACC to TXMSG, the signed message latched at the tx-start row and held.
From the extracted `msg_lane` gates under `Sat` and `Layout`, with the two permutations as named
premises (`ExpandFaithful`, `MFoldFaithful`), the latched signed message equals tx_message of the
digest accumulator. Composed with the digest-fold and lock-authorization results, the signed
message is tx_message of a digest whose fold sequence contains every executed lock word.
-/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 8000000

namespace Specie.Machines.MsgLane

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Layout Specie.Extracted.MsgLane Specie.Machines.LockAuth

def boolGates : List Gate := [ogc1, ogc2, ogc3, ogc4, ogc5, ogc6, ogc7, ogc8, ogc9, ogc10, ogc11, ogc12, ogc13, ogc14, ogc15, ogc16, ogc17, ogc18, ogc19, ogc20, ogc21, ogc22, ogc23, ogc24, ogc25, ogc26, ogc27, ogc28, ogc29, ogc30, ogc31]
def prodDiffGatesA : List Gate := [ogc32, ogc33, ogc34, ogc35, ogc36, ogc37, ogc38, ogc39, ogc40, ogc41, ogc42, ogc43, ogc44, ogc45, ogc46, ogc47, ogc48, ogc49, ogc50, ogc51, ogc52, ogc53, ogc54, ogc55, ogc56, ogc57]
def prodDiffGatesB : List Gate := [ogc58, ogc59, ogc60, ogc61, ogc62, ogc63, ogc64, ogc65, ogc66, ogc67, ogc68, ogc69, ogc70, ogc71, ogc84, ogc85, ogc86, ogc87, ogc88, ogc89, ogc90, ogc91, ogc92, ogc93, ogc94, ogc95]
def prodDiffGates : List Gate := prodDiffGatesA ++ prodDiffGatesB
def prodValGates : List Gate := [ogc72, ogc73, ogc74, ogc75, ogc76, ogc77, ogc78, ogc79, ogc80, ogc81, ogc82, ogc83]
def hold1mGates : List Gate := [ogc97, ogc98, ogc99, ogc100, ogc101, ogc102, ogc103, ogc104, ogc105, ogc106, ogc107, ogc108]
def transProdDiffGates : List Gate := [ogc124, ogc109, ogc110, ogc111, ogc112, ogc113, ogc114, ogc115, ogc116, ogc117, ogc118, ogc119, ogc120, ogc121, ogc122, ogc123, ogc125, ogc126, ogc127, ogc128, ogc129, ogc130, ogc131, ogc132, ogc133, ogc134, ogc135, ogc136]
def laneGates : List Gate := boolGates ++ prodDiffGates ++ prodValGates ++ hold1mGates ++ transProdDiffGates ++ [ogc96, ogc137, ogc138]

/-- A 16-lane expansion. -/
abbrev Lanes := Fin 16 → Int
def single (x : Int) : Word := fun i => if i.val = 0 then x else 0

def lowWord (t : Trace) (r : Nat) : Int := t.main r (3690) * 1 + t.main r (3691) * 2 + t.main r (3692) * 4 + t.main r (3693) * 8 + t.main r (3694) * 16 + t.main r (3695) * 32 + t.main r (3696) * 64 + t.main r (3697) * 128 + t.main r (3698) * 256 + t.main r (3699) * 512 + t.main r (3700) * 1024 + t.main r (3701) * 2048 + t.main r (3702) * 4096 + t.main r (3703) * 8192 + t.main r (3704) * 16384 + t.main r (3705) * 32768
def hiWord (t : Trace) (r : Nat) : Int := t.main r (3706) * 1 + t.main r (3707) * 2 + t.main r (3708) * 4 + t.main r (3709) * 8 + t.main r (3710) * 16 + t.main r (3711) * 32 + t.main r (3712) * 64 + t.main r (3713) * 128 + t.main r (3714) * 256 + t.main r (3715) * 512 + t.main r (3716) * 1024 + t.main r (3717) * 2048 + t.main r (3718) * 4096 + t.main r (3719) * 8192 + t.main r (3720) * 16384
def ExpandFaithful (t : Trace) (E : Word → Lanes) : Prop :=
  ∀ r, r < t.T → ∀ i : Fin 16, t.main r (3650 + i) = E (word t r 2989) i
def MFoldFaithful (t : Trace) (P : Word → Word → Word) : Prop :=
  ∀ r, r < t.T → word t r 3924 = P (word t r 3721) (single (lowWord t r))

def msgAcc (E : Word → Lanes) (P : Word → Word → Word) (d : Word) : Nat → Word
  | 0 => ZERO
  | j + 1 => P (msgAcc E P d j) (single (if h : j < 16 then E d ⟨j, h⟩ % 65536 else 0))
def txMessage (E : Word → Lanes) (P : Word → Word → Word) (d : Word) : Word := msgAcc E P d 16

variable {t : Trace} {segs h : Nat} {E : Word → Lanes} {P : Word → Word → Word}

/-- The KoalaBear prime. -/
def KOALA_P : Int := 2130706433
/-- The gate vanishes modulo p on every row (for the non-integer-exact inverse gadget). -/
def SatMod (t : Trace) (g : Gate) : Prop :=
  ∀ r, r < t.T → g (t.main r) (t.main (nextRow t.T r)) (t.pp r) (t.pp (nextRow t.T r)) t.pub_ (first r) (last t.T r) (trans t.T r) % KOALA_P = 0

theorem inverse_forces_flag {S inv z : Int} (hmod : ((7 - S) * inv - (1 - z)) % KOALA_P = 0) (hz : z = 0 ∨ z = 1)
    (hS : S = 7) : z = 1 := by
  rw [hS] at hmod; simp only [sub_self, zero_mul, zero_sub] at hmod
  rcases hz with h | h
  · rw [h] at hmod; simp [KOALA_P] at hmod
  · exact h

/-- The front lane's LOW-16 word is unique: `lowWord = MLANES[0] % 2^16` (recon ogc96 + the 31 bit booleanities). -/
theorem low_word_unique (hs : SatAll t laneGates) (r : Nat) (hT : r < t.T) :
    lowWord t r = t.main r c_MLANES % 65536 := by
  have b0 : 0 ≤ t.main r c_MWLO * 1 ∧ t.main r c_MWLO * 1 ≤ 1 := by
    have h := (hs ogc1 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc1] at h; simp at h
    rcases h with h | h
    · rw [h]; norm_num
    · have hx : t.main r c_MWLO = 1 := by linarith
      rw [hx]; norm_num
  have b1 : 0 ≤ t.main r c_MWLO_1 * 2 ∧ t.main r c_MWLO_1 * 2 ≤ 2 := by
    have h := (hs ogc2 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc2] at h; simp at h
    rcases h with h | h
    · rw [h]; norm_num
    · have hx : t.main r c_MWLO_1 = 1 := by linarith
      rw [hx]; norm_num
  have b2 : 0 ≤ t.main r c_MWLO_2 * 4 ∧ t.main r c_MWLO_2 * 4 ≤ 4 := by
    have h := (hs ogc3 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc3] at h; simp at h
    rcases h with h | h
    · rw [h]; norm_num
    · have hx : t.main r c_MWLO_2 = 1 := by linarith
      rw [hx]; norm_num
  have b3 : 0 ≤ t.main r c_MWLO_3 * 8 ∧ t.main r c_MWLO_3 * 8 ≤ 8 := by
    have h := (hs ogc4 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc4] at h; simp at h
    rcases h with h | h
    · rw [h]; norm_num
    · have hx : t.main r c_MWLO_3 = 1 := by linarith
      rw [hx]; norm_num
  have b4 : 0 ≤ t.main r c_MWLO_4 * 16 ∧ t.main r c_MWLO_4 * 16 ≤ 16 := by
    have h := (hs ogc5 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc5] at h; simp at h
    rcases h with h | h
    · rw [h]; norm_num
    · have hx : t.main r c_MWLO_4 = 1 := by linarith
      rw [hx]; norm_num
  have b5 : 0 ≤ t.main r c_MWLO_5 * 32 ∧ t.main r c_MWLO_5 * 32 ≤ 32 := by
    have h := (hs ogc6 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc6] at h; simp at h
    rcases h with h | h
    · rw [h]; norm_num
    · have hx : t.main r c_MWLO_5 = 1 := by linarith
      rw [hx]; norm_num
  have b6 : 0 ≤ t.main r c_MWLO_6 * 64 ∧ t.main r c_MWLO_6 * 64 ≤ 64 := by
    have h := (hs ogc7 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc7] at h; simp at h
    rcases h with h | h
    · rw [h]; norm_num
    · have hx : t.main r c_MWLO_6 = 1 := by linarith
      rw [hx]; norm_num
  have b7 : 0 ≤ t.main r c_MWLO_7 * 128 ∧ t.main r c_MWLO_7 * 128 ≤ 128 := by
    have h := (hs ogc8 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc8] at h; simp at h
    rcases h with h | h
    · rw [h]; norm_num
    · have hx : t.main r c_MWLO_7 = 1 := by linarith
      rw [hx]; norm_num
  have b8 : 0 ≤ t.main r c_MWLO_8 * 256 ∧ t.main r c_MWLO_8 * 256 ≤ 256 := by
    have h := (hs ogc9 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc9] at h; simp at h
    rcases h with h | h
    · rw [h]; norm_num
    · have hx : t.main r c_MWLO_8 = 1 := by linarith
      rw [hx]; norm_num
  have b9 : 0 ≤ t.main r c_MWLO_9 * 512 ∧ t.main r c_MWLO_9 * 512 ≤ 512 := by
    have h := (hs ogc10 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc10] at h; simp at h
    rcases h with h | h
    · rw [h]; norm_num
    · have hx : t.main r c_MWLO_9 = 1 := by linarith
      rw [hx]; norm_num
  have b10 : 0 ≤ t.main r c_MWLO_10 * 1024 ∧ t.main r c_MWLO_10 * 1024 ≤ 1024 := by
    have h := (hs ogc11 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc11] at h; simp at h
    rcases h with h | h
    · rw [h]; norm_num
    · have hx : t.main r c_MWLO_10 = 1 := by linarith
      rw [hx]; norm_num
  have b11 : 0 ≤ t.main r c_MWLO_11 * 2048 ∧ t.main r c_MWLO_11 * 2048 ≤ 2048 := by
    have h := (hs ogc12 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc12] at h; simp at h
    rcases h with h | h
    · rw [h]; norm_num
    · have hx : t.main r c_MWLO_11 = 1 := by linarith
      rw [hx]; norm_num
  have b12 : 0 ≤ t.main r c_MWLO_12 * 4096 ∧ t.main r c_MWLO_12 * 4096 ≤ 4096 := by
    have h := (hs ogc13 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc13] at h; simp at h
    rcases h with h | h
    · rw [h]; norm_num
    · have hx : t.main r c_MWLO_12 = 1 := by linarith
      rw [hx]; norm_num
  have b13 : 0 ≤ t.main r c_MWLO_13 * 8192 ∧ t.main r c_MWLO_13 * 8192 ≤ 8192 := by
    have h := (hs ogc14 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc14] at h; simp at h
    rcases h with h | h
    · rw [h]; norm_num
    · have hx : t.main r c_MWLO_13 = 1 := by linarith
      rw [hx]; norm_num
  have b14 : 0 ≤ t.main r c_MWLO_14 * 16384 ∧ t.main r c_MWLO_14 * 16384 ≤ 16384 := by
    have h := (hs ogc15 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc15] at h; simp at h
    rcases h with h | h
    · rw [h]; norm_num
    · have hx : t.main r c_MWLO_14 = 1 := by linarith
      rw [hx]; norm_num
  have b15 : 0 ≤ t.main r c_MWLO_15 * 32768 ∧ t.main r c_MWLO_15 * 32768 ≤ 32768 := by
    have h := (hs ogc16 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc16] at h; simp at h
    rcases h with h | h
    · rw [h]; norm_num
    · have hx : t.main r c_MWLO_15 = 1 := by linarith
      rw [hx]; norm_num
  have c0 : 0 ≤ t.main r c_MWHI := by
    have h := (hs ogc17 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc17] at h; simp at h
    rcases h with h | h <;> linarith
  have c1 : 0 ≤ t.main r c_MWHI_1 := by
    have h := (hs ogc18 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc18] at h; simp at h
    rcases h with h | h <;> linarith
  have c2 : 0 ≤ t.main r c_MWHI_2 := by
    have h := (hs ogc19 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc19] at h; simp at h
    rcases h with h | h <;> linarith
  have c3 : 0 ≤ t.main r c_MWHI_3 := by
    have h := (hs ogc20 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc20] at h; simp at h
    rcases h with h | h <;> linarith
  have c4 : 0 ≤ t.main r c_MWHI_4 := by
    have h := (hs ogc21 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc21] at h; simp at h
    rcases h with h | h <;> linarith
  have c5 : 0 ≤ t.main r c_MWHI_5 := by
    have h := (hs ogc22 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc22] at h; simp at h
    rcases h with h | h <;> linarith
  have c6 : 0 ≤ t.main r c_MWHI_6 := by
    have h := (hs ogc23 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc23] at h; simp at h
    rcases h with h | h <;> linarith
  have c7 : 0 ≤ t.main r c_MWHI_7 := by
    have h := (hs ogc24 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc24] at h; simp at h
    rcases h with h | h <;> linarith
  have c8 : 0 ≤ t.main r c_MWHI_8 := by
    have h := (hs ogc25 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc25] at h; simp at h
    rcases h with h | h <;> linarith
  have c9 : 0 ≤ t.main r c_MWHI_9 := by
    have h := (hs ogc26 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc26] at h; simp at h
    rcases h with h | h <;> linarith
  have c10 : 0 ≤ t.main r c_MWHI_10 := by
    have h := (hs ogc27 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc27] at h; simp at h
    rcases h with h | h <;> linarith
  have c11 : 0 ≤ t.main r c_MWHI_11 := by
    have h := (hs ogc28 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc28] at h; simp at h
    rcases h with h | h <;> linarith
  have c12 : 0 ≤ t.main r c_MWHI_12 := by
    have h := (hs ogc29 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc29] at h; simp at h
    rcases h with h | h <;> linarith
  have c13 : 0 ≤ t.main r c_MWHI_13 := by
    have h := (hs ogc30 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc30] at h; simp at h
    rcases h with h | h <;> linarith
  have c14 : 0 ≤ t.main r c_MWHI_14 := by
    have h := (hs ogc31 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc31] at h; simp at h
    rcases h with h | h <;> linarith
  have hlo0 : 0 ≤ lowWord t r := by simp only [lowWord]; linarith [b0.1, b1.1, b2.1, b3.1, b4.1, b5.1, b6.1, b7.1, b8.1, b9.1, b10.1, b11.1, b12.1, b13.1, b14.1, b15.1]
  have hlo1 : lowWord t r < 65536 := by simp only [lowWord]; linarith [b0.2, b1.2, b2.2, b3.2, b4.2, b5.2, b6.2, b7.2, b8.2, b9.2, b10.2, b11.2, b12.2, b13.2, b14.2, b15.2]
  have hhi0 : 0 ≤ hiWord t r := by simp only [hiWord]; linarith
  have hr := (hs ogc96 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc96] at hr
  have hdec : t.main r c_MLANES = lowWord t r + hiWord t r * 65536 := by simp only [lowWord, hiWord]; linarith
  rw [hdec, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hlo0 hlo1]

theorem no_wrap (hs : SatAll t laneGates) (hinv : SatMod t ogc0) (r : Nat) (hT : r < t.T) :
    lowWord t r + hiWord t r * 65536 < KOALA_P := by
  have b3690 : t.main r c_MWLO = 0 ∨ t.main r c_MWLO = 1 := by
    have h := (hs ogc1 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc1] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3691 : t.main r c_MWLO_1 = 0 ∨ t.main r c_MWLO_1 = 1 := by
    have h := (hs ogc2 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc2] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3692 : t.main r c_MWLO_2 = 0 ∨ t.main r c_MWLO_2 = 1 := by
    have h := (hs ogc3 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc3] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3693 : t.main r c_MWLO_3 = 0 ∨ t.main r c_MWLO_3 = 1 := by
    have h := (hs ogc4 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc4] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3694 : t.main r c_MWLO_4 = 0 ∨ t.main r c_MWLO_4 = 1 := by
    have h := (hs ogc5 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc5] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3695 : t.main r c_MWLO_5 = 0 ∨ t.main r c_MWLO_5 = 1 := by
    have h := (hs ogc6 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc6] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3696 : t.main r c_MWLO_6 = 0 ∨ t.main r c_MWLO_6 = 1 := by
    have h := (hs ogc7 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc7] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3697 : t.main r c_MWLO_7 = 0 ∨ t.main r c_MWLO_7 = 1 := by
    have h := (hs ogc8 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc8] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3698 : t.main r c_MWLO_8 = 0 ∨ t.main r c_MWLO_8 = 1 := by
    have h := (hs ogc9 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc9] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3699 : t.main r c_MWLO_9 = 0 ∨ t.main r c_MWLO_9 = 1 := by
    have h := (hs ogc10 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc10] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3700 : t.main r c_MWLO_10 = 0 ∨ t.main r c_MWLO_10 = 1 := by
    have h := (hs ogc11 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc11] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3701 : t.main r c_MWLO_11 = 0 ∨ t.main r c_MWLO_11 = 1 := by
    have h := (hs ogc12 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc12] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3702 : t.main r c_MWLO_12 = 0 ∨ t.main r c_MWLO_12 = 1 := by
    have h := (hs ogc13 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc13] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3703 : t.main r c_MWLO_13 = 0 ∨ t.main r c_MWLO_13 = 1 := by
    have h := (hs ogc14 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc14] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3704 : t.main r c_MWLO_14 = 0 ∨ t.main r c_MWLO_14 = 1 := by
    have h := (hs ogc15 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc15] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3705 : t.main r c_MWLO_15 = 0 ∨ t.main r c_MWLO_15 = 1 := by
    have h := (hs ogc16 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc16] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3706 : t.main r c_MWHI = 0 ∨ t.main r c_MWHI = 1 := by
    have h := (hs ogc17 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc17] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3707 : t.main r c_MWHI_1 = 0 ∨ t.main r c_MWHI_1 = 1 := by
    have h := (hs ogc18 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc18] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3708 : t.main r c_MWHI_2 = 0 ∨ t.main r c_MWHI_2 = 1 := by
    have h := (hs ogc19 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc19] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3709 : t.main r c_MWHI_3 = 0 ∨ t.main r c_MWHI_3 = 1 := by
    have h := (hs ogc20 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc20] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3710 : t.main r c_MWHI_4 = 0 ∨ t.main r c_MWHI_4 = 1 := by
    have h := (hs ogc21 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc21] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3711 : t.main r c_MWHI_5 = 0 ∨ t.main r c_MWHI_5 = 1 := by
    have h := (hs ogc22 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc22] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3712 : t.main r c_MWHI_6 = 0 ∨ t.main r c_MWHI_6 = 1 := by
    have h := (hs ogc23 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc23] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3713 : t.main r c_MWHI_7 = 0 ∨ t.main r c_MWHI_7 = 1 := by
    have h := (hs ogc24 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc24] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3714 : t.main r c_MWHI_8 = 0 ∨ t.main r c_MWHI_8 = 1 := by
    have h := (hs ogc25 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc25] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3715 : t.main r c_MWHI_9 = 0 ∨ t.main r c_MWHI_9 = 1 := by
    have h := (hs ogc26 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc26] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3716 : t.main r c_MWHI_10 = 0 ∨ t.main r c_MWHI_10 = 1 := by
    have h := (hs ogc27 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc27] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3717 : t.main r c_MWHI_11 = 0 ∨ t.main r c_MWHI_11 = 1 := by
    have h := (hs ogc28 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc28] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3718 : t.main r c_MWHI_12 = 0 ∨ t.main r c_MWHI_12 = 1 := by
    have h := (hs ogc29 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc29] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3719 : t.main r c_MWHI_13 = 0 ∨ t.main r c_MWHI_13 = 1 := by
    have h := (hs ogc30 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc30] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have b3720 : t.main r c_MWHI_14 = 0 ∨ t.main r c_MWHI_14 = 1 := by
    have h := (hs ogc31 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc31] at h; simp at h
    rcases h with h | h
    · left; exact h
    · right; linarith
  have n3690 : 0 ≤ t.main r c_MWLO ∧ t.main r c_MWLO ≤ 1 := by rcases b3690 with h | h <;> rw [h] <;> norm_num
  have n3691 : 0 ≤ t.main r c_MWLO_1 ∧ t.main r c_MWLO_1 ≤ 1 := by rcases b3691 with h | h <;> rw [h] <;> norm_num
  have n3692 : 0 ≤ t.main r c_MWLO_2 ∧ t.main r c_MWLO_2 ≤ 1 := by rcases b3692 with h | h <;> rw [h] <;> norm_num
  have n3693 : 0 ≤ t.main r c_MWLO_3 ∧ t.main r c_MWLO_3 ≤ 1 := by rcases b3693 with h | h <;> rw [h] <;> norm_num
  have n3694 : 0 ≤ t.main r c_MWLO_4 ∧ t.main r c_MWLO_4 ≤ 1 := by rcases b3694 with h | h <;> rw [h] <;> norm_num
  have n3695 : 0 ≤ t.main r c_MWLO_5 ∧ t.main r c_MWLO_5 ≤ 1 := by rcases b3695 with h | h <;> rw [h] <;> norm_num
  have n3696 : 0 ≤ t.main r c_MWLO_6 ∧ t.main r c_MWLO_6 ≤ 1 := by rcases b3696 with h | h <;> rw [h] <;> norm_num
  have n3697 : 0 ≤ t.main r c_MWLO_7 ∧ t.main r c_MWLO_7 ≤ 1 := by rcases b3697 with h | h <;> rw [h] <;> norm_num
  have n3698 : 0 ≤ t.main r c_MWLO_8 ∧ t.main r c_MWLO_8 ≤ 1 := by rcases b3698 with h | h <;> rw [h] <;> norm_num
  have n3699 : 0 ≤ t.main r c_MWLO_9 ∧ t.main r c_MWLO_9 ≤ 1 := by rcases b3699 with h | h <;> rw [h] <;> norm_num
  have n3700 : 0 ≤ t.main r c_MWLO_10 ∧ t.main r c_MWLO_10 ≤ 1 := by rcases b3700 with h | h <;> rw [h] <;> norm_num
  have n3701 : 0 ≤ t.main r c_MWLO_11 ∧ t.main r c_MWLO_11 ≤ 1 := by rcases b3701 with h | h <;> rw [h] <;> norm_num
  have n3702 : 0 ≤ t.main r c_MWLO_12 ∧ t.main r c_MWLO_12 ≤ 1 := by rcases b3702 with h | h <;> rw [h] <;> norm_num
  have n3703 : 0 ≤ t.main r c_MWLO_13 ∧ t.main r c_MWLO_13 ≤ 1 := by rcases b3703 with h | h <;> rw [h] <;> norm_num
  have n3704 : 0 ≤ t.main r c_MWLO_14 ∧ t.main r c_MWLO_14 ≤ 1 := by rcases b3704 with h | h <;> rw [h] <;> norm_num
  have n3705 : 0 ≤ t.main r c_MWLO_15 ∧ t.main r c_MWLO_15 ≤ 1 := by rcases b3705 with h | h <;> rw [h] <;> norm_num
  have n3706 : 0 ≤ t.main r c_MWHI ∧ t.main r c_MWHI ≤ 1 := by rcases b3706 with h | h <;> rw [h] <;> norm_num
  have n3707 : 0 ≤ t.main r c_MWHI_1 ∧ t.main r c_MWHI_1 ≤ 1 := by rcases b3707 with h | h <;> rw [h] <;> norm_num
  have n3708 : 0 ≤ t.main r c_MWHI_2 ∧ t.main r c_MWHI_2 ≤ 1 := by rcases b3708 with h | h <;> rw [h] <;> norm_num
  have n3709 : 0 ≤ t.main r c_MWHI_3 ∧ t.main r c_MWHI_3 ≤ 1 := by rcases b3709 with h | h <;> rw [h] <;> norm_num
  have n3710 : 0 ≤ t.main r c_MWHI_4 ∧ t.main r c_MWHI_4 ≤ 1 := by rcases b3710 with h | h <;> rw [h] <;> norm_num
  have n3711 : 0 ≤ t.main r c_MWHI_5 ∧ t.main r c_MWHI_5 ≤ 1 := by rcases b3711 with h | h <;> rw [h] <;> norm_num
  have n3712 : 0 ≤ t.main r c_MWHI_6 ∧ t.main r c_MWHI_6 ≤ 1 := by rcases b3712 with h | h <;> rw [h] <;> norm_num
  have n3713 : 0 ≤ t.main r c_MWHI_7 ∧ t.main r c_MWHI_7 ≤ 1 := by rcases b3713 with h | h <;> rw [h] <;> norm_num
  have n3714 : 0 ≤ t.main r c_MWHI_8 ∧ t.main r c_MWHI_8 ≤ 1 := by rcases b3714 with h | h <;> rw [h] <;> norm_num
  have n3715 : 0 ≤ t.main r c_MWHI_9 ∧ t.main r c_MWHI_9 ≤ 1 := by rcases b3715 with h | h <;> rw [h] <;> norm_num
  have n3716 : 0 ≤ t.main r c_MWHI_10 ∧ t.main r c_MWHI_10 ≤ 1 := by rcases b3716 with h | h <;> rw [h] <;> norm_num
  have n3717 : 0 ≤ t.main r c_MWHI_11 ∧ t.main r c_MWHI_11 ≤ 1 := by rcases b3717 with h | h <;> rw [h] <;> norm_num
  have n3718 : 0 ≤ t.main r c_MWHI_12 ∧ t.main r c_MWHI_12 ≤ 1 := by rcases b3718 with h | h <;> rw [h] <;> norm_num
  have n3719 : 0 ≤ t.main r c_MWHI_13 ∧ t.main r c_MWHI_13 ≤ 1 := by rcases b3719 with h | h <;> rw [h] <;> norm_num
  have n3720 : 0 ≤ t.main r c_MWHI_14 ∧ t.main r c_MWHI_14 ≤ 1 := by rcases b3720 with h | h <;> rw [h] <;> norm_num
  by_cases hall : t.main r c_MWHI_8 = 1 ∧ t.main r c_MWHI_9 = 1 ∧ t.main r c_MWHI_10 = 1 ∧ t.main r c_MWHI_11 = 1 ∧ t.main r c_MWHI_12 = 1 ∧ t.main r c_MWHI_13 = 1 ∧ t.main r c_MWHI_14 = 1
  ·
    obtain ⟨h14, h15, h16, h17, h18, h19, h20⟩ := hall
    have g0 := hinv r hT; simp only [ogc0] at g0
    have hb138 : t.main r c_MWZ = 0 ∨ t.main r c_MWZ = 1 := by
      have h := (hs ogc138 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc138] at h
      rcases mul_eq_zero.mp h with h | h
      · left; exact h
      · right; linarith
    have hz : t.main r c_MWZ = 1 := inverse_forces_flag g0 hb138 (by rw [h14, h15, h16, h17, h18, h19, h20]; norm_num)
    have g137 := (hs ogc137 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc137, hz] at g137
    simp only [lowWord, hiWord, KOALA_P]; rw [h14, h15, h16, h17, h18, h19, h20]; linarith
  ·
    simp only [not_and_or] at hall
    rcases hall with hj | hj | hj | hj | hj | hj | hj
    · have hz : t.main r c_MWHI_8 = 0 := by rcases b3714 with h | h; exact h; exact absurd h hj
      simp only [lowWord, hiWord, KOALA_P]; rw [hz]; linarith [n3690.1, n3690.2, n3691.1, n3691.2, n3692.1, n3692.2, n3693.1, n3693.2, n3694.1, n3694.2, n3695.1, n3695.2, n3696.1, n3696.2, n3697.1, n3697.2, n3698.1, n3698.2, n3699.1, n3699.2, n3700.1, n3700.2, n3701.1, n3701.2, n3702.1, n3702.2, n3703.1, n3703.2, n3704.1, n3704.2, n3705.1, n3705.2, n3706.1, n3706.2, n3707.1, n3707.2, n3708.1, n3708.2, n3709.1, n3709.2, n3710.1, n3710.2, n3711.1, n3711.2, n3712.1, n3712.2, n3713.1, n3713.2, n3714.1, n3714.2, n3715.1, n3715.2, n3716.1, n3716.2, n3717.1, n3717.2, n3718.1, n3718.2, n3719.1, n3719.2, n3720.1, n3720.2]
    · have hz : t.main r c_MWHI_9 = 0 := by rcases b3715 with h | h; exact h; exact absurd h hj
      simp only [lowWord, hiWord, KOALA_P]; rw [hz]; linarith [n3690.1, n3690.2, n3691.1, n3691.2, n3692.1, n3692.2, n3693.1, n3693.2, n3694.1, n3694.2, n3695.1, n3695.2, n3696.1, n3696.2, n3697.1, n3697.2, n3698.1, n3698.2, n3699.1, n3699.2, n3700.1, n3700.2, n3701.1, n3701.2, n3702.1, n3702.2, n3703.1, n3703.2, n3704.1, n3704.2, n3705.1, n3705.2, n3706.1, n3706.2, n3707.1, n3707.2, n3708.1, n3708.2, n3709.1, n3709.2, n3710.1, n3710.2, n3711.1, n3711.2, n3712.1, n3712.2, n3713.1, n3713.2, n3714.1, n3714.2, n3715.1, n3715.2, n3716.1, n3716.2, n3717.1, n3717.2, n3718.1, n3718.2, n3719.1, n3719.2, n3720.1, n3720.2]
    · have hz : t.main r c_MWHI_10 = 0 := by rcases b3716 with h | h; exact h; exact absurd h hj
      simp only [lowWord, hiWord, KOALA_P]; rw [hz]; linarith [n3690.1, n3690.2, n3691.1, n3691.2, n3692.1, n3692.2, n3693.1, n3693.2, n3694.1, n3694.2, n3695.1, n3695.2, n3696.1, n3696.2, n3697.1, n3697.2, n3698.1, n3698.2, n3699.1, n3699.2, n3700.1, n3700.2, n3701.1, n3701.2, n3702.1, n3702.2, n3703.1, n3703.2, n3704.1, n3704.2, n3705.1, n3705.2, n3706.1, n3706.2, n3707.1, n3707.2, n3708.1, n3708.2, n3709.1, n3709.2, n3710.1, n3710.2, n3711.1, n3711.2, n3712.1, n3712.2, n3713.1, n3713.2, n3714.1, n3714.2, n3715.1, n3715.2, n3716.1, n3716.2, n3717.1, n3717.2, n3718.1, n3718.2, n3719.1, n3719.2, n3720.1, n3720.2]
    · have hz : t.main r c_MWHI_11 = 0 := by rcases b3717 with h | h; exact h; exact absurd h hj
      simp only [lowWord, hiWord, KOALA_P]; rw [hz]; linarith [n3690.1, n3690.2, n3691.1, n3691.2, n3692.1, n3692.2, n3693.1, n3693.2, n3694.1, n3694.2, n3695.1, n3695.2, n3696.1, n3696.2, n3697.1, n3697.2, n3698.1, n3698.2, n3699.1, n3699.2, n3700.1, n3700.2, n3701.1, n3701.2, n3702.1, n3702.2, n3703.1, n3703.2, n3704.1, n3704.2, n3705.1, n3705.2, n3706.1, n3706.2, n3707.1, n3707.2, n3708.1, n3708.2, n3709.1, n3709.2, n3710.1, n3710.2, n3711.1, n3711.2, n3712.1, n3712.2, n3713.1, n3713.2, n3714.1, n3714.2, n3715.1, n3715.2, n3716.1, n3716.2, n3717.1, n3717.2, n3718.1, n3718.2, n3719.1, n3719.2, n3720.1, n3720.2]
    · have hz : t.main r c_MWHI_12 = 0 := by rcases b3718 with h | h; exact h; exact absurd h hj
      simp only [lowWord, hiWord, KOALA_P]; rw [hz]; linarith [n3690.1, n3690.2, n3691.1, n3691.2, n3692.1, n3692.2, n3693.1, n3693.2, n3694.1, n3694.2, n3695.1, n3695.2, n3696.1, n3696.2, n3697.1, n3697.2, n3698.1, n3698.2, n3699.1, n3699.2, n3700.1, n3700.2, n3701.1, n3701.2, n3702.1, n3702.2, n3703.1, n3703.2, n3704.1, n3704.2, n3705.1, n3705.2, n3706.1, n3706.2, n3707.1, n3707.2, n3708.1, n3708.2, n3709.1, n3709.2, n3710.1, n3710.2, n3711.1, n3711.2, n3712.1, n3712.2, n3713.1, n3713.2, n3714.1, n3714.2, n3715.1, n3715.2, n3716.1, n3716.2, n3717.1, n3717.2, n3718.1, n3718.2, n3719.1, n3719.2, n3720.1, n3720.2]
    · have hz : t.main r c_MWHI_13 = 0 := by rcases b3719 with h | h; exact h; exact absurd h hj
      simp only [lowWord, hiWord, KOALA_P]; rw [hz]; linarith [n3690.1, n3690.2, n3691.1, n3691.2, n3692.1, n3692.2, n3693.1, n3693.2, n3694.1, n3694.2, n3695.1, n3695.2, n3696.1, n3696.2, n3697.1, n3697.2, n3698.1, n3698.2, n3699.1, n3699.2, n3700.1, n3700.2, n3701.1, n3701.2, n3702.1, n3702.2, n3703.1, n3703.2, n3704.1, n3704.2, n3705.1, n3705.2, n3706.1, n3706.2, n3707.1, n3707.2, n3708.1, n3708.2, n3709.1, n3709.2, n3710.1, n3710.2, n3711.1, n3711.2, n3712.1, n3712.2, n3713.1, n3713.2, n3714.1, n3714.2, n3715.1, n3715.2, n3716.1, n3716.2, n3717.1, n3717.2, n3718.1, n3718.2, n3719.1, n3719.2, n3720.1, n3720.2]
    · have hz : t.main r c_MWHI_14 = 0 := by rcases b3720 with h | h; exact h; exact absurd h hj
      simp only [lowWord, hiWord, KOALA_P]; rw [hz]; linarith [n3690.1, n3690.2, n3691.1, n3691.2, n3692.1, n3692.2, n3693.1, n3693.2, n3694.1, n3694.2, n3695.1, n3695.2, n3696.1, n3696.2, n3697.1, n3697.2, n3698.1, n3698.2, n3699.1, n3699.2, n3700.1, n3700.2, n3701.1, n3701.2, n3702.1, n3702.2, n3703.1, n3703.2, n3704.1, n3704.2, n3705.1, n3705.2, n3706.1, n3706.2, n3707.1, n3707.2, n3708.1, n3708.2, n3709.1, n3709.2, n3710.1, n3710.2, n3711.1, n3711.2, n3712.1, n3712.2, n3713.1, n3713.2, n3714.1, n3714.2, n3715.1, n3715.2, n3716.1, n3716.2, n3717.1, n3717.2, n3718.1, n3718.2, n3719.1, n3719.2, n3720.1, n3720.2]

theorem lexp_row (Ex : ExpandFaithful t E) (hs : SatAll t laneGates) (r : Nat) (hT : r < t.T)
    (hslo : t.main r c_SLO_SEG = 1) (hl : t.pp r 33 = 1) :
    (∀ i : Fin 16, t.main r (3674 + i) = E (word t r 2989) i) ∧ word t r 3721 = ZERO := by
  constructor
  · intro i; rw [← Ex r hT i]; fin_cases i
    · have hg := (hs ogc56 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc56, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc57 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc57, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc58 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc58, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc59 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc59, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc60 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc60, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc61 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc61, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc62 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc62, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc63 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc63, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc64 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc64, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc65 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc65, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc66 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc66, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc67 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc67, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc68 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc68, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc69 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc69, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc70 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc70, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc71 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc71, hslo, hl] at hg; simp at hg ⊢ <;> linarith
  · funext i; simp only [word, ZERO]; fin_cases i
    · have hg := (hs ogc72 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc72, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc73 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc73, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc74 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc74, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc75 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc75, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc76 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc76, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc77 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc77, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc78 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc78, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc79 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc79, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc80 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc80, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc81 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc81, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc82 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc82, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc83 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc83, hslo, hl] at hg; simp at hg ⊢ <;> linarith

theorem lfold_step (hs : SatAll t laneGates) (r : Nat) (hT : r + 1 < t.T)
    (hslo : t.main r c_SLO_SEG = 1) (hl : t.pp r 34 = 1) :
    word t (r + 1) 3721 = word t r 3924 ∧
    (∀ i : Fin 16, t.main (r + 1) (3674 + i) = if (i : Nat) < 15 then t.main r (3675 + i) else 0) := by
  constructor
  · funext i; simp only [word]; fin_cases i
    · have hg := (hs ogc125 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc125, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc126 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc126, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc127 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc127, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc128 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc128, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc129 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc129, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc130 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc130, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc131 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc131, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc132 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc132, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc133 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc133, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc134 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc134, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc135 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc135, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc136 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc136, hslo, hl] at hg; simp at hg ⊢ <;> linarith
  · intro i; fin_cases i
    · have hg := (hs ogc109 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc109, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc110 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc110, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc111 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc111, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc112 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc112, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc113 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc113, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc114 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc114, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc115 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc115, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc116 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc116, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc117 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc117, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc118 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc118, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc119 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc119, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc120 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc120, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc121 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc121, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc122 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc122, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc123 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc123, hslo, hl] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc124 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc124, hslo, hl] at hg; simp at hg ⊢ <;> linarith

/-- LCMP row: the weld MACC = TXMSG (ogc84..94). -/
theorem lcmp_weld (hs : SatAll t laneGates) (r : Nat) (hT : r < t.T) (hslo : t.main r c_SLO_SEG = 1) (hl : t.pp r 35 = 1) :
    word t r 3721 = word t r 3948 := by
  funext i; simp only [word]; fin_cases i
  · have hg := (hs ogc84 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc84, hslo, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc85 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc85, hslo, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc86 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc86, hslo, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc87 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc87, hslo, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc88 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc88, hslo, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc89 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc89, hslo, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc90 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc90, hslo, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc91 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc91, hslo, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc92 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc92, hslo, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc93 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc93, hslo, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc94 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc94, hslo, hl] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc95 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc95, hslo, hl] at hg; simp at hg ⊢ <;> linarith

theorem txmsg_reset (hs : SatAll t laneGates) (r : Nat) (hT : r < t.T) (hstx : t.main r c_STXSW = 1) (hsc0 : t.pp r 0 = 1) :
    word t r 3948 = word t r 1520 := by
  funext i; simp only [word]; fin_cases i
  · have hg := (hs ogc44 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc44, hstx, hsc0] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc45 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc45, hstx, hsc0] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc46 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc46, hstx, hsc0] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc47 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc47, hstx, hsc0] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc48 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc48, hstx, hsc0] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc49 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc49, hstx, hsc0] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc50 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc50, hstx, hsc0] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc51 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc51, hstx, hsc0] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc52 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc52, hstx, hsc0] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc53 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc53, hstx, hsc0] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc54 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc54, hstx, hsc0] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc55 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).row r hT; simp only [ogc55, hstx, hsc0] at hg; simp at hg ⊢ <;> linarith

theorem txmsg_hold (hs : SatAll t laneGates) (r : Nat) (hT : r + 1 < t.T) (hnot : t.main (r + 1) c_STXSW * t.pp (r + 1) 0 = 0) :
    word t (r + 1) 3948 = word t r 3948 := by
  funext i; simp only [word]; fin_cases i
  · have hg := (hs ogc97 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc97] at hg; rw [hnot] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc98 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc98] at hg; rw [hnot] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc99 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc99] at hg; rw [hnot] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc100 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc100] at hg; rw [hnot] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc101 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc101] at hg; rw [hnot] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc102 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc102] at hg; rw [hnot] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc103 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc103] at hg; rw [hnot] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc104 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc104] at hg; rw [hnot] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc105 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc105] at hg; rw [hnot] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc106 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc106] at hg; rw [hnot] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc107 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc107] at hg; rw [hnot] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc108 (by simp [laneGates, boolGates, prodDiffGates, prodDiffGatesA, prodDiffGatesB, prodValGates, hold1mGates, transProdDiffGates])).interior r hT; simp only [ogc108] at hg; rw [hnot] at hg; simp at hg ⊢ <;> linarith

theorem txmsg_const (hs : SatAll t laneGates) (r0 : Nat) (hT0 : r0 < t.T)
    (hstx : t.main r0 c_STXSW = 1) (hsc0 : t.pp r0 0 = 1) :
    ∀ r, r0 ≤ r → r < t.T → (∀ q, r0 < q → q ≤ r → t.main q c_STXSW * t.pp q 0 = 0) →
      word t r 3948 = word t r0 1520 := by
  intro r hr0 hT hno
  induction r with
  | zero => have : r0 = 0 := by omega
            subst this; exact txmsg_reset hs 0 hT0 hstx hsc0
  | succ k ih =>
    by_cases hk : r0 ≤ k
    · rw [txmsg_hold hs k hT (hno (k + 1) (by omega) le_rfl)]
      exact ih hk (by omega) (fun q h1 h2 => hno q h1 (by omega))
    · have : r0 = k + 1 := by omega
      subst this; exact txmsg_reset hs (k + 1) hT0 hstx hsc0

theorem lane_steps (Ex : ExpandFaithful t E) (Mf : MFoldFaithful t P) (hs : SatAll t laneGates)
    (x : Nat) (hT : x + 16 < t.T) (hslo : ∀ j, j ≤ 16 → t.main (x + j) c_SLO_SEG = 1)
    (hlexp : t.pp x 33 = 1) (hlfold : ∀ j, j < 16 → t.pp (x + j) 34 = 1) :
    ∀ j, j ≤ 16 → word t (x + j) 3721 = msgAcc E P (word t x 2989) j ∧
      (∀ i : Fin 16, t.main (x + j) (3674 + i) = if h : (i : Nat) + j < 16 then E (word t x 2989) ⟨i + j, h⟩ else 0) := by
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨hl, hm⟩ := lexp_row Ex hs x (by omega) (hslo 0 (by omega)) hlexp
    refine ⟨by simpa [msgAcc] using hm, ?_⟩
    intro i; have := hl i; simp only [Nat.add_zero] at *; rw [this]; simp
  | succ j ih =>
    intro hj
    obtain ⟨hm, hl⟩ := ih (by omega)
    obtain ⟨hstep, hshift⟩ := lfold_step hs (x + j) (by omega) (hslo j (by omega)) (hlfold j (by omega))
    have hlow : lowWord t (x + j) = (if h : j < 16 then E (word t x 2989) ⟨j, h⟩ else 0) % 65536 := by
      rw [low_word_unique hs (x + j) (by omega)]
      have := hl ⟨0, by omega⟩; simp only [Fin.val_mk, Nat.zero_add, Nat.add_zero] at this
      rw [this]
    constructor
    · show word t (x + j + 1) 3721 = _
      rw [hstep, Mf (x + j) (by omega), hm, hlow]; simp only [msgAcc]; congr 2; split <;> simp
    · intro i
      show t.main (x + j + 1) (3674 + i) = _
      rw [hshift i]
      by_cases hi : (i : Nat) < 15
      · simp only [hi, if_true]
        have := hl ⟨i + 1, by omega⟩; simp only [Fin.val_mk] at this
        rw [show 3675 + (i : Nat) = 3674 + (i + 1) by omega, this]
        by_cases hij : (i : Nat) + 1 + j < 16
        · rw [dif_pos hij, dif_pos (by omega : (i : Nat) + (j + 1) < 16)]
          congr 1; ext; simp; omega
        · rw [dif_neg hij, dif_neg (by omega)]
      · simp only [hi, if_false]; rw [dif_neg (by omega)]

/-- **THE IN-AIR LINK, composed:** on a lane segment at LEXP row `x` (a real segment's row 2 under `Layout`,
    `19 ≤ h`), the tx's latched signed message `TXMSG(x+16)` equals `tx_message(DIGACC(x))` — and, by
    `txmsg_const`, it is the MSG latched at the tx's start row `r0` when no other tx starts in `(r0, x+16]`. -/
theorem signed_message_is_tx_message (L : Layout segs h t.pp) (Ex : ExpandFaithful t E) (Mf : MFoldFaithful t P)
    (hs : SatAll t laneGates) (h19 : 19 ≤ h) (s : Nat) (hsh : s % h = 0) (hreal : s + h ≤ segs * h) (hT : segs * h ≤ t.T)
    (hslo : ∀ j, j ≤ 16 → t.main (s + 2 + j) c_SLO_SEG = 1) :
    word t (s + 18) 3948 = txMessage E P (word t (s + 2) 2989) := by
  have hmod : ∀ j, j < h → (s + j) % h = j := by
    intro j hj; rw [Nat.add_mod, hsh, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
  have hlexp : t.pp (s + 2) 33 = 1 := by rw [L.lexp]; simp [hmod 2 (by omega)]; omega
  have hlfold : ∀ j, j < 16 → t.pp (s + 2 + j) 34 = 1 := by
    intro j hj; rw [L.lfold]; rw [show s + 2 + j = s + (2 + j) by omega]; simp [hmod (2 + j) (by omega)]; omega
  have hlcmp : t.pp (s + 18) 35 = 1 := by rw [L.lcmp]; simp [hmod 18 (by omega)]; omega
  obtain ⟨hm, _⟩ := lane_steps Ex Mf hs (s + 2) (by omega) hslo hlexp hlfold 16 le_rfl
  rw [show s + 18 = s + 2 + 16 by omega, ← lcmp_weld hs (s + 2 + 16) (by omega) (hslo 16 le_rfl) (by rw [show s + 2 + 16 = s + 18 by omega]; exact hlcmp), hm]
  rfl




theorem koala_prime : Nat.Prime 2130706433 := by
  have h127 : Nat.Prime 127 := by norm_num
  have e1 : (3 : ZMod 2130706433) ^ 2130706432 = 1 := by reduce_mod_char
  have e2 : (3 : ZMod 2130706433) ^ 1065353216 ≠ 1 := by reduce_mod_char; decide
  have e3 : (3 : ZMod 2130706433) ^ 16777216 ≠ 1 := by reduce_mod_char; decide
  apply lucas_primality 2130706433 (3 : ZMod 2130706433)
  · exact e1
  · intro q hq hdvd
    have hp1 : (2130706433 - 1 : ℕ) = 2 ^ 24 * 127 := by norm_num
    rw [hp1] at hdvd ⊢
    rcases (Nat.Prime.dvd_mul hq).1 hdvd with h2 | h127'
    · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h2)
      subst this
      exact e2
    · have : q = 127 := (Nat.prime_dvd_prime_iff_eq hq h127).1 h127'
      subst this
      exact e3
end Specie.Machines.MsgLane
