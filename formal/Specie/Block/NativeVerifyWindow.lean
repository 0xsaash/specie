import Specie.Protocol.SigVerifyInst
import Specie.Machines.V1Authorization
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Assembles signature authentication for one selected transaction window of the trace.
Given the window shape, it derives the reset and lane conditions, identifies the lane digest
accumulator with the executed variant's digest, and concludes NativeVerify for that seed.
The seed is the executed variant's: its fee_max and expiry may differ from the literal wire
transaction's. The result authenticates the executed variant against its own seed and says
nothing about the wire transaction, whose signature validity comes from the native checks.
The inner word collision stays a separate branch; the outer SigFoldCollision is a premise.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.NativeVerifyWindow

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.SigState Specie.Layout Specie.Machines.TxParse

variable {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}

/-- The block-side message at a selected delete row equals the window's transaction message. -/
theorem block_side_of_window
    (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (Sp : ParseSat t) (Pn : PinSat t) (Vs : V1.V1Sat t)
    (Hh : SlfOwn.HostSat t) (hB : BlkSat t)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je)
    (hje : (je + 1) * h ≤ segs * h) (hjeT : (je + 1) * h < t.T)
    (jsel : Nat) (hj0 : j0 ≤ jsel) (hjd : jsel ≤ jd)
    (hdg : dgate t (jsel * h) ≠ 0) :
    msgAt t (jsel * h) = Specie.Machines.MsgLane.txMessage E P (word t (je * h + 2) 2989) := by
  have L := Pm.layout
  have hT := Pm.hT
  have h2 := L.two_le
  have hjdlt := Sh.jd_lt
  have hjsT : jsel * h < t.T := by
    have : (jsel + 1) * h ≤ (je + 1) * h := Nat.mul_le_mul_right h (by omega)
    have hm : (jsel + 1) * h = jsel * h + h := Nat.succ_mul jsel h
    omega
  obtain ⟨hstx, hsc0⟩ := V1.v1_tx_start L Sp Sh hje hT
  have hno : ∀ q, j0 * h < q → q ≤ jsel * h → t.main q c_STXSW * t.pp q 0 = 0 := by
    intro q hq1 hq2
    rcases Nat.lt_or_ge (j0 * h + 1) q with hgt | hle
    · have hqlt : q < (je + 1) * h := by
        have : (jsel + 1) * h ≤ (je + 1) * h := Nat.mul_le_mul_right h (by omega)
        have hm : (jsel + 1) * h = jsel * h + h := Nat.succ_mul jsel h
        omega
      exact (V1.v1_no_start_in_window L Sp Sh hje hT q hgt hqlt).1
    ·
      have hq : q = j0 * h + 1 := by omega
      have hmod : (j0 * h + 1) % h = 1 := by
        rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      have : t.pp (j0 * h + 1) 0 = 0 := by rw [L.sc0, if_neg (by simp [hmod])]
      rw [hq, this]; ring
  have hseam := delete_msg_is_txmsg hB (jsel * h) hjsT hdg
  have sat_lane : SatAll t Specie.Machines.MsgLane.laneGates :=
    (Specie.Machines.MsgLaneLift.lane_lift Pm.prime Pm.lane_canon Pm.lane_mod).1
  have hmono : j0 * h ≤ jsel * h := Nat.mul_le_mul_right h hj0
  have hcr := Specie.Machines.MsgLane.txmsg_const sat_lane (j0 * h) (by omega) hstx hsc0 (jsel * h) hmono hjsT hno
  have hauth := (V1.v1_authorized Pm Sp Pn Vs Hh Sh hje hjeT).1
  simp only [msgAt]
  rw [hseam, hcr, hauth]

/-- Paired delete i yields NativeVerify for the executed seed, or a fold collision. -/
theorem native_verify_of_window (hp : Nat.Prime 2130706433)
    (hs : ApSat t) (AL : AuthLayout t n) (BL : BatchLayout t n) (hM : MsdSat t)
    (FA : ApPermFaithful t P) (hPZ : P = PZ)
    (Cc : Specie.Machines.LiftCore.CanonCells t) (C : Specie.Machines.MsgLaneLift.LaneCanon t)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (MC : Specie.Machines.WotsChecksum.ChecksumMod t)
    (MP : Specie.Machines.WotsPacking.PackingMod t) (MS : Specie.Machines.WotsSponge.SpongeMod t) (MF : Specie.Machines.WotsEndsFold.EndsFoldMod t)
    (MK : Specie.Machines.WotsChainEndpoint.KpwMod t) (Bk : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t)
    (G : ∀ g, g < n → Specie.Machines.WotsChecksum.GroupLayout t (g * 256))
    (SLg : ∀ g, g < n → Specie.Machines.WotsSponge.SpongeLayout t (g * 256))
    (WL : ∀ g, g < n → ∀ j, j < 16 → Specie.Machines.WotsPacking.WordLayout t (g * 256 + 8 * j))
    (hchidx : ∀ g, g < n → ∀ k, k ≤ 132 → t.pp (g * 256 + k) 43 = (k : Int))
    (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (Sp : ParseSat t) (Pn : PinSat t) (Vs : V1.V1Sat t)
    (Hh : SlfOwn.HostSat t) {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je)
    (hje : (je + 1) * h ≤ segs * h) (hjeT : (je + 1) * h < t.T)
    {bb : Nat} (hB : BlkSat t) (FB : BlkPermFaithful t P) (hS : SigSat t) (SLy : SigLayout t bb)
    (FR : RsdPermFaithful t P) (BM : BatchMsgs t P (msgOfGroup t))
    (hnc : ¬ SigFoldCollision t P (msgOfGroup t)) (hTpos : 0 < t.T)
    (i : Nat) (hi : i < (groupRows t t.T).length) (hdi : i < (delRows t (t.T - 1)).length)
    (jsel : Nat) (hsel : (delRows t (t.T - 1))[i] = jsel * h)
    (hj0 : j0 ≤ jsel) (hjd : jsel ≤ jd) (hdg : dgate t (jsel * h) ≠ 0) :
    (∃ base, (groupRows t t.T)[i] = base + 148
        ∧ Specie.Protocol.SigVerifyInst.NativeVerify P E (rootAt t ((groupRows t t.T)[i]))
            (word t (je * h + 2) 2989) (Specie.Protocol.SigVerifyInst.witnessAt t base)
        ∧ word t (je * h + 2) 2989
            = (Specie.Machines.DigFold.digList t (j0 * h + 1) (je * h + 2)).foldl P (word t (j0 * h + 1) 2977))
      ∨ (∃ base, (groupRows t t.T)[i] = base + 148
          ∧ Specie.Machines.FoldPair.FoldsCollide P ZERO
              ((Specie.Machines.MsgConnection.batchWords t base).map Specie.Machines.MsgLane.single)
              ((Specie.Machines.MsgConnection.txWords E (word t (je * h + 2) 2989)).map Specie.Machines.MsgLane.single)) := by
  have hblock : msgAt t ((delRows t (t.T - 1))[i]) = Specie.Machines.MsgLane.txMessage E P (word t (je * h + 2) 2989) := by
    rw [hsel]; exact block_side_of_window Pm Sp Pn Vs Hh hB Sh hje hjeT jsel hj0 hjd hdg
  have hdig := Specie.Protocol.SigVerifyInst.digest_equality_of_pairing hB FB hS SLy FR BM hnc hTpos i hi hdi hblock
  have hexec := (V1.v1_authorized Pm Sp Pn Vs Hh Sh hje hjeT).2.1
  rcases Specie.Protocol.SigVerifyInst.native_of_digest_equality hp hs AL BL hM FA hPZ Cc C ME MC MP MS MF MK Bk
      G SLg WL hchidx i hi hdig with ⟨base, hb, hv⟩ | ⟨base, hb, hc⟩
  · exact Or.inl ⟨base, hb, hv, hexec⟩
  · exact Or.inr ⟨base, hb, hc⟩

end Specie.Block.NativeVerifyWindow
