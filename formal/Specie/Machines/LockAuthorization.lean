import Specie.Machines.TxVersion
import Specie.Machines.W0Mux
import Specie.Machines.LockContent
import Specie.Machines.LockAuth
import Specie.Machines.DigFold
import Specie.Machines.MsgLane
import Specie.Machines.MsgLaneLift
import Specie.Gen.ExtractedSloSeg
import Specie.Machines.SlastOut
import Specie.Gen.AirColumnSymbols

/-!
Lock authorization, assembled: one theorem over a block's trace composing every link from the
signed message to the executed lock segment, with each unproved assumption a field of Premises.
The chain: the signed message is the message hash of the digest accumulator; that digest is the
reset-seeded fold of the tx's fold-row words; the seed names tx version 2; each executed lock
word is in that fold list; the tx-side lock amount limbs equal the segment's amount limbs; the
lock marker sits on this tx's end.
So a signature over the message commits to a version-2 digest whose fold sequence contains
exactly the mint, chain_id and amount the block executes, or the trace exhibits a concrete
fold collision (LockAuth.FoldCollision).
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.LockAuthorization

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Layout Specie.Machines.LockAuth

/-- Every assumption of the lock-authorization theorem, each named as a field. -/
structure Premises (t : Trace) (segs h : Nat) (E : Word → Specie.Machines.MsgLane.Lanes) (P : Word → Word → Word) : Prop where
  layout : Layout segs h t.pp
  h19 : 19 ≤ h
  hT : segs * h ≤ t.T
  sat_tx_version : SatAll t [Specie.Extracted.TxVersion.ogc53, Specie.Extracted.TxVersion.ogc70,
    Specie.Extracted.TxVersion.ogc72, Specie.Extracted.TxVersion.ogc74, Specie.Extracted.TxVersion.ogc102,
    Specie.Extracted.TxVersion.ogc104]
  sat_w0_mux : Sat t Specie.Extracted.W0Mux.ogc1
  sat_lock_content : SatAll t [Specie.Extracted.LockContent.ogc0, Specie.Extracted.LockContent.ogc1, Specie.Extracted.LockContent.ogc2, Specie.Extracted.LockContent.ogc3, Specie.Extracted.LockContent.ogc4, Specie.Extracted.LockContent.ogc5, Specie.Extracted.LockContent.ogc6, Specie.Extracted.LockContent.ogc7, Specie.Extracted.LockContent.ogc8, Specie.Extracted.LockContent.ogc9, Specie.Extracted.LockContent.ogc10, Specie.Extracted.LockContent.ogc11, Specie.Extracted.LockContent.ogc12, Specie.Extracted.LockContent.ogc13, Specie.Extracted.LockContent.ogc14, Specie.Extracted.LockContent.ogc15, Specie.Extracted.LockContent.ogc16, Specie.Extracted.LockContent.ogc17, Specie.Extracted.LockContent.ogc18, Specie.Extracted.LockContent.ogc19, Specie.Extracted.LockContent.ogc20, Specie.Extracted.LockContent.ogc21, Specie.Extracted.LockContent.ogc22, Specie.Extracted.LockContent.ogc23, Specie.Extracted.LockContent.ogc24, Specie.Extracted.LockContent.ogc25, Specie.Extracted.LockContent.ogc26, Specie.Extracted.LockContent.ogc27, Specie.Extracted.LockContent.ogc28, Specie.Extracted.LockContent.ogc29, Specie.Extracted.LockContent.ogc30, Specie.Extracted.LockContent.ogc31, Specie.Extracted.LockContent.ogc32, Specie.Extracted.LockContent.ogc33, Specie.Extracted.LockContent.ogc34, Specie.Extracted.LockContent.ogc35, Specie.Extracted.LockContent.ogc36, Specie.Extracted.LockContent.ogc37, Specie.Extracted.LockContent.ogc38, Specie.Extracted.LockContent.ogc39, Specie.Extracted.LockContent.ogc40, Specie.Extracted.LockContent.ogc41, Specie.Extracted.LockContent.ogc42, Specie.Extracted.LockContent.ogc43, Specie.Extracted.LockContent.ogc44, Specie.Extracted.LockContent.ogc45, Specie.Extracted.LockContent.ogc46, Specie.Extracted.LockContent.ogc47, Specie.Extracted.LockContent.ogc48, Specie.Extracted.LockContent.ogc49, Specie.Extracted.LockContent.ogc50, Specie.Extracted.LockContent.ogc51, Specie.Extracted.LockContent.ogc52, Specie.Extracted.LockContent.ogc53, Specie.Extracted.LockContent.ogc54, Specie.Extracted.LockContent.ogc55, Specie.Extracted.LockContent.ogc56, Specie.Extracted.LockContent.ogc57, Specie.Extracted.LockContent.ogc58, Specie.Extracted.LockContent.ogc59, Specie.Extracted.LockContent.ogc60, Specie.Extracted.LockContent.ogc61, Specie.Extracted.LockContent.ogc62, Specie.Extracted.LockContent.ogc63, Specie.Extracted.LockContent.ogc64, Specie.Extracted.LockContent.ogc65, Specie.Extracted.LockContent.ogc66, Specie.Extracted.LockContent.ogc67, Specie.Extracted.LockContent.ogc68, Specie.Extracted.LockContent.ogc69, Specie.Extracted.LockContent.ogc70, Specie.Extracted.LockContent.ogc71, Specie.Extracted.LockContent.ogc72, Specie.Extracted.LockContent.ogc73]
  sat_slo_seg : SatAll t [Specie.Extracted.SloSeg.ogc13, Specie.Extracted.SloSeg.ogc56]
  sat_slastout : SatAll t [Specie.Extracted.SlastOut.ogc0, Specie.Extracted.SlastOut.ogc46,
    Specie.Extracted.SlastOut.ogc48, Specie.Extracted.SlastOut.ogc52]
  sat_op_bools : SatAll t [Specie.Extracted.OpSelectors.ogc2, Specie.Extracted.OpSelectors.ogc8,
    Specie.Extracted.OpSelectors.ogc14]
  sat_isact_bool : Sat t Specie.Extracted.PaddingTail.ogc128
  sat_bridge : SatAll t bridgeGates
  sat_dig : SatAll t Specie.Machines.DigFold.digGates
  sat_anydel : Sat t Specie.Extracted.AnyDel.ogc1
  lane_mod : Specie.Machines.MsgLaneLift.LaneMod t
  lane_canon : Specie.Machines.MsgLaneLift.LaneCanon t
  prime : Nat.Prime 2130706433
  perm_lock : PermFaithful t P
  perm_dig : Specie.Machines.DigFold.DigPermFaithful t P
  perm_expand : Specie.Machines.MsgLane.ExpandFaithful t E
  perm_mfold : Specie.Machines.MsgLane.MFoldFaithful t P
  slf_bool : ∀ f, f < t.T → t.main f c_SLF = 0 ∨ t.main f c_SLF = 1
  fold_term_nonneg : ∀ f, f < t.T → 0 ≤ t.pp f 1 * (t.main f c_DEL + t.main f c_OUT * t.main f c_ANYDEL)

variable {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}

def LockDigestWords (t : Trace) (a s h : Nat) : Prop :=
  word t s 5396 ∈ Specie.Machines.DigFold.digList t a (s+2) ∧
  word t (s+1) 5396 ∈ Specie.Machines.DigFold.digList t a (s+2) ∧
  word t (s+h-2) 5396 ∈ Specie.Machines.DigFold.digList t a (s+2)

/-- For a one-lock-tx block, the signed message commits to exactly the executed lock fields. -/
theorem lock_authorized (Pm : Premises t segs h E P) (hnc : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (r0 a s : Nat) (hr0a : r0 ≤ a) (has : a < s) (hsh : s % h = 0) (hreal : s + h ≤ segs * h)
    (hstart : t.main r0 c_STXSW = 1) (hsc0r0 : t.pp r0 0 = 1)
    (hnostart : ∀ q, r0 < q → q ≤ s + 18 → t.main q c_STXSW * t.pp q 0 = 0)
    (hfa : t.main a c_SDIGFOLD ≠ 0) (hrst : t.main a c_SDIGRST = 1) (hnorst : ∀ q, a < q → q < s + 2 → t.main q c_SDIGRST = 0)
    (hcont : ∀ r, a ≤ r → r < s - 1 → t.pp r 3 = 1 → Specie.Machines.TxVersion.Continues t (r + 1))
    (hlock : ∀ j, j < h → t.main (s + j) c_SLOCKW = 1) (hnoreg : ∀ j, j < h → t.main (s + j) c_SREGW = 0)
    (words : LockDigestWords t a s h) :
    word t r0 1520 = Specie.Machines.MsgLane.txMessage E P (word t (s + 2) 2989)
    ∧ word t (s + 2) 2989 = (Specie.Machines.DigFold.digList t a (s + 2)).foldl P (word t a 2977)
    ∧ t.main a c_DIGIN_1 = 2 ∧ (∀ r, a ≤ r → r ≤ s - 1 → t.main r c_SLKTX = 1) ∧ t.main (s - 1) c_STXLOCKW = 1
    ∧ word t s 5396 ∈ Specie.Machines.DigFold.digList t a (s + 2) ∧ word t (s + 1) 5396 ∈ Specie.Machines.DigFold.digList t a (s + 2)
      ∧ word t (s + h - 2) 5396 ∈ Specie.Machines.DigFold.digList t a (s + 2)
    ∧ (∀ i, i < 12 → t.main s (5396 + i) = t.main s (12 + i))
    ∧ (∀ i, i < 12 → t.main (s + 1) (5396 + i) = t.main (s + 1) (12 + i))
    ∧ (∀ i, i < 12 → t.main (s + h - 2) (5396 + i) = t.main s i)
    ∧ t.main (s - 1) c_LKA = t.main s c_INO ∧ t.main (s - 1) c_LKA_1 = t.main s c_INO_1 := by
  have L := Pm.layout
  have sat_lane : SatAll t Specie.Machines.MsgLane.laneGates := (Specie.Machines.MsgLaneLift.lane_lift Pm.prime Pm.lane_canon Pm.lane_mod).1
  have h19 := Pm.h19
  have hT := Pm.hT
  have hT0 : 0 < t.T := by omega
  have hs2T : s + 18 < t.T := by omega
  have hmod : ∀ j, j < h → (s + j) % h = j := by
    intro j hj; rw [Nat.add_mod, hsh, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
  have hnolast : t.main (s + 1) c_SLASTOUT = 0 :=
    Specie.Machines.SlastOut.slastout_zero_of_lock t (s + 1) (by omega)
      (Pm.sat_slastout _ (by simp)) (Pm.sat_slastout _ (by simp)) (Pm.sat_slastout _ (by simp)) (Pm.sat_slastout _ (by simp))
      (Pm.sat_op_bools _ (by simp)) (Pm.sat_op_bools _ (by simp)) (Pm.sat_op_bools _ (by simp)) Pm.sat_isact_bool
      (hlock 1 (by omega))
  have hslo1 : t.main (s + 1) c_SLO_SEG = 1 := by
    have hsc1 : t.pp (s + 1) 1 = 1 := by rw [L.sc1]; simp [hmod 1 (by omega)]; omega
    have hg := (Pm.sat_slo_seg Specie.Extracted.SloSeg.ogc13 (by simp)).row (s + 1) (by omega)
    simp only [Specie.Extracted.SloSeg.ogc13, hsc1, hnolast, hlock 1 (by omega), hnoreg 1 (by omega)] at hg; linarith
  have hslo_all : ∀ j, 1 ≤ j → j ≤ 18 → t.main (s + j) c_SLO_SEG = 1 := by
    intro j hj1 hj18
    induction j with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; exact hslo1
      · have hkl : t.pp (s + k) 3 = 0 := by rw [L.smlast]; simp [hmod k (by omega)]; omega
        have hg := (Pm.sat_slo_seg Specie.Extracted.SloSeg.ogc56 (by simp)).interior (s + k) (by omega)
        simp only [Specie.Extracted.SloSeg.ogc56, hkl] at hg
        have := ih (by omega) (by omega); rw [show s + (k + 1) = s + k + 1 by omega]; linarith
  have hslo : ∀ j, j ≤ 16 → t.main (s + 2 + j) c_SLO_SEG = 1 := by
    intro j hj; rw [show s + 2 + j = s + (2 + j) by omega]; exact hslo_all (2 + j) (by omega) (by omega)
  have hi : word t r0 1520 = Specie.Machines.MsgLane.txMessage E P (word t (s + 2) 2989) := by
    have hlane := Specie.Machines.MsgLane.signed_message_is_tx_message L Pm.perm_expand Pm.perm_mfold sat_lane h19 s hsh hreal hT hslo
    have hc := Specie.Machines.MsgLane.txmsg_const sat_lane r0 (by omega) hstart hsc0r0 (s + 18) (by omega) hs2T hnostart
    rw [← hc, hlane]
  have hii := Specie.Machines.DigFold.digacc_model Pm.perm_dig Pm.sat_dig a hfa (s + 2) (by omega) (by omega) hnorst
  have hhs : h ≤ s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · omega
    · exact Nat.le_of_dvd h0 (Nat.dvd_of_mod_eq_zero hsh)
  have hs1 : t.pp (s - 1) 3 = 1 := by
    rw [L.smlast]; have : (s - 1) % h = h - 1 := by
      have h2 := L.two_le
      have : s - 1 = (s - h) + (h - 1) := by omega
      have hsh' : (s - h) % h = 0 := by
        have : s = (s - h) + h := by omega
        rw [this, Nat.add_mod_right] at hsh; exact hsh
      rw [this, Nat.add_mod, hsh', Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    simp [this]; omega
  have hs_lock : t.main (s - 1 + 1) c_SLOCKW = 1 := by rw [show s - 1 + 1 = s + 0 by omega]; exact hlock 0 (by omega)
  have hver := Specie.Machines.TxVersion.lock_tx_version_bound L (fun g hg => Pm.sat_tx_version g (by simp at hg; rcases hg with h|h|h|h|h <;> simp [h]))
    a (s - 1) (by omega) (by omega) hT (by omega) hcont hs1 hs_lock
  have hexcl := Specie.Machines.TxVersion.exclusive _ _ _ _ _ _ _ _ ((Pm.sat_tx_version Specie.Extracted.TxVersion.ogc104 (by simp)).row a (by omega))
  have hslktx_a : t.main a c_SLKTX = 1 := hver.1 a le_rfl (by omega)
  have hsrgtx_a : t.main a c_SRGTX = 0 := by rw [hslktx_a] at hexcl; linarith
  have hseed := Specie.Machines.W0Mux.seed_version_limb _ _ _ _ _ _ _ _ hrst (Pm.sat_w0_mux.row a (by omega))
  have hiii : t.main a c_DIGIN_1 = 2 := by rw [hseed, hslktx_a, hsrgtx_a]; ring
  have hlock2 : t.main (s + h - 2) c_SLOCKW = 1 := by rw [show s + h - 2 = s + (h - 2) by omega]; exact hlock (h - 2) (by omega)
  have hcontent := Specie.Machines.LockContent.lock_segment_words L (fun g hg => Pm.sat_lock_content g (by
      simp at hg; rcases hg with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h])) s hsh hreal hT (hlock 0 (by omega)) (hlock 1 (by omega)) hlock2
  have htie := Specie.Machines.LockContent.lka_tied (fun g hg => Pm.sat_lock_content g (by simp at hg; rcases hg with h|h <;> simp [h])) (s - 1) (by omega) hs1 hs_lock
  refine ⟨hi, hii, hiii, hver.1, hver.2, words.1, words.2.1, words.2.2,
    hcontent.1, hcontent.2.1, hcontent.2.2, ?_, ?_⟩
  · have := htie.1; rwa [show s - 1 + 1 = s by omega] at this
  · have := htie.2; rwa [show s - 1 + 1 = s by omega] at this

end Specie.Machines.LockAuthorization
