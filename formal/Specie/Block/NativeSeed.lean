import Specie.Gen.AirColumns
import Specie.Block.NativeVerifyWindow
import Specie.Machines.DigestStructural
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Protocol-level seed identification at the executed variant.

The signature seed is identified through the executed variant of a transaction: the same content
with the head (fee, expiry) replaced by the trace's values and, for a lock, the signed-only clear
chain-id word. Each theorem concludes that the executed digest equals `Protocol.dig` of that
variant, with no wire-message premise and no body-membership premise, since `dig` is a function of
a transaction value. The only premise taken is the positional word identity. The wire head is kept
apart by construction: nothing here relates the variant's head to the wire transaction's head.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.NativeSeed

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Machines.LockAuth Specie.Protocol Specie.Poseidon2 Specie.Layout
open Specie.Machines.DigestStructural

variable {t : Trace} {P : Word → Word → Word} {E : Word → Specie.Machines.MsgLane.Lanes} {Sig : Type} {h : Nat}

/-- The v1 digest at the executed variant; the digest-level core of `spend_message`. -/
theorem spend_dig (Q : Params) (H : Prim) (hP : H.P = P) (hdom : Q.DOM_DIGEST = 1397773400)
    (tx : Tx Sig) (hk : tx.kind = .spend) {j0 je : Nat}
    (hwords : V1.segWords t h j0 (je - j0 + 1) = signedWords Q H tx)
    (h0 : t.main (j0 * h + 1) c_W0F = tx.inputs.length)
    (h1 : t.main (j0 * h + 1) c_W0F_1 = tx.outputs.length)
    (c2 : 0 ≤ t.main (j0 * h + 1) c_W0F_2 ∧ t.main (j0 * h + 1) c_W0F_2 ≤ 65535)
    (c4 : 0 ≤ t.main (j0 * h + 1) c_W0F_4 ∧ t.main (j0 * h + 1) c_W0F_4 ≤ 65535)
    (hda : Specie.Protocol.DomainAgrees t Q hgt)
    :
    dig Q hgt H (withHead tx (traceFee t h j0) (traceExp t h j0))
      = (V1.segWords t h j0 (je - j0 + 1)).foldl P
          (V1.seedV1 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))) := by
  have hseed := spend_seed Q hdom tx hk (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i)) h0 h1 c2 c4 ⟨hda.netLo, hda.netHi⟩ ⟨(hda.fork _).1, (hda.fork _).2⟩
  simp only [traceFee, traceExp, dig, hP, signedWords_withHead, ← hwords, hseed]

/-- The v1 executed digest cell equals the variant's protocol digest. -/
theorem v1_executed_digest_is_variant_dig
    {segs : Nat} (Q : Params) (H : Prim) (hP : H.P = P) (hdom : Q.DOM_DIGEST = 1397773400)
    (tx : Tx Sig) (hk : tx.kind = .spend)
    (L : Layout segs h t.pp) (S : Specie.Machines.TxParse.ParseSat t) (Pn : Specie.Machines.TxParse.PinSat t)
    (Hh : SlfOwn.HostSat t) (hw0 : SatAll t V1.w0Gates)
    (hsl : ∀ r, r < t.T → t.main r c_SLF = 0 ∨ t.main r c_SLF = 1)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je)
    (hje : (je + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) (haT : j0 * h + 1 < t.T)
    (hlk : t.main (j0 * h + 1) c_SLKTX = 0) (hrg : t.main (j0 * h + 1) c_SRGTX = 0)
    (hfold : word t (je * h + 2) 2989
      = (Specie.Machines.DigFold.digList t (j0 * h + 1) (je * h + 2)).foldl P (word t (j0 * h + 1) 2977))
    (hwords : V1.segWords t h j0 (je - j0 + 1) = signedWords Q H tx)
    (h0 : t.main (j0 * h + 1) c_W0F = tx.inputs.length)
    (h1 : t.main (j0 * h + 1) c_W0F_1 = tx.outputs.length)
    (c2 : 0 ≤ t.main (j0 * h + 1) c_W0F_2 ∧ t.main (j0 * h + 1) c_W0F_2 ≤ 65535)
    (c4 : 0 ≤ t.main (j0 * h + 1) c_W0F_4 ∧ t.main (j0 * h + 1) c_W0F_4 ≤ 65535)
    (hda : Specie.Protocol.DomainAgrees t Q hgt)
    :
    word t (je * h + 2) 2989 = dig Q hgt H (withHead tx (traceFee t h j0) (traceExp t h j0)) := by
  have hlist := V1.v1_digList_ordered Hh L S Pn Sh hje hT
  have hrst := (V1.v1_reset_row L S hsl Sh hje hT).1
  have hseed := V1.v1_seed_row hw0 (j0 * h + 1) haT hrst hlk hrg
  rw [spend_dig Q H hP hdom tx hk hwords h0 h1 c2 c4 hda, hfold, hlist, hseed]

/-- The v2 lock digest at the executed variant, with head and clear chain id replaced. -/
theorem lock_dig (Q : Params) (H : Prim) (hP : H.P = P) (hdom : Q.DOM_DIGEST = 1397773400)
    (tx : Tx Sig) (a : Int) (cid : MintOpening) (mc : Word) (hk : tx.kind = .lock a cid mc)
    {j0 js : Nat} (hwords : V1.segWords t h j0 (js - j0) = bodyWords Q H tx)
    (hmc : word t (js * h) 12 = mc) (ha : word t (js * h) 0 = amountWord a)
    (h0 : t.main (j0 * h + 1) c_W0F = tx.inputs.length)
    (h1 : t.main (j0 * h + 1) c_W0F_1 = tx.outputs.length)
    (c2 : 0 ≤ t.main (j0 * h + 1) c_W0F_2 ∧ t.main (j0 * h + 1) c_W0F_2 ≤ 65535)
    (c4 : 0 ≤ t.main (j0 * h + 1) c_W0F_4 ∧ t.main (j0 * h + 1) c_W0F_4 ≤ 65535)
    (hda : Specie.Protocol.DomainAgrees t Q hgt)
    :
    dig Q hgt H (withHead (withCid tx (word t (js * h + 1) 12)) (traceFee t h j0) (traceExp t h j0))
      = (V1.segWords t h j0 (js - j0) ++
          [word t (js * h) 12, word t (js * h + 1) 12, word t (js * h) 0]).foldl P
          (LockSeq.seedV2 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))) := by
  have hseed := (bridge_seed Q hdom tx (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i)) h0 h1 c2 c4 ⟨hda.netLo, hda.netHi⟩ ⟨(hda.fork _).1, (hda.fork _).2⟩).1 a cid mc hk
  have hseed' := seed_withCid Q tx (word t (js * h + 1) 12) (traceFee t h j0) (traceExp t h j0) a cid mc hk
  simp only [traceFee, traceExp] at hseed'
  simp only [traceFee, traceExp, dig, hP, signedWords_lock_withCid H tx a cid mc hk, hwords, hseed',
    hseed, hmc, ha]

/-- The v3 register digest at the executed variant; only the head is replaced. -/
theorem register_dig (Q : Params) (H : Prim) (hP : H.P = P) (hdom : Q.DOM_DIGEST = 1397773400)
    (tx : Tx Sig) (cid : Word) (p : RegParams) (hk : tx.kind = .register cid p)
    {j0 js : Nat} (hwords : V1.segWords t h j0 (js - j0) = bodyWords Q H tx)
    (hcid : word t (js * h) 12 = cid)
    (h0 : t.main (j0 * h + 1) c_W0F = tx.inputs.length)
    (h1 : t.main (j0 * h + 1) c_W0F_1 = tx.outputs.length)
    (c2 : 0 ≤ t.main (j0 * h + 1) c_W0F_2 ∧ t.main (j0 * h + 1) c_W0F_2 ≤ 65535)
    (c4 : 0 ≤ t.main (j0 * h + 1) c_W0F_4 ∧ t.main (j0 * h + 1) c_W0F_4 ≤ 65535)
    (hda : Specie.Protocol.DomainAgrees t Q hgt)
    :
    dig Q hgt H (withHead tx (traceFee t h j0) (traceExp t h j0))
      = (V1.segWords t h j0 (js - j0) ++ [word t (js * h) 12]).foldl P
          (LockSeq.seedV3 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))) := by
  have hseed := (bridge_seed Q hdom tx (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i)) h0 h1 c2 c4 ⟨hda.netLo, hda.netHi⟩ ⟨(hda.fork _).1, (hda.fork _).2⟩).2 cid p hk
  simp only [traceFee, traceExp, dig, hP, signedWords_withHead,
    signedWords_register H tx cid p hk, hwords, hseed, hcid]


/-- The paired signature verifies natively at the variant's digest, or a collision exists. -/
theorem v1_native_verify_at_variant_dig {segs n : Nat}
    (hp : Nat.Prime 2130706433)
    (hs : Specie.Machines.SigState.ApSat t) (AL : Specie.Machines.SigState.AuthLayout t n) (BL : Specie.Machines.SigState.BatchLayout t n)
    (hM : Specie.Machines.SigState.MsdSat t) (FA : Specie.Machines.SigState.ApPermFaithful t P) (hPZ : P = PZ)
    (Cc : Specie.Machines.LiftCore.CanonCells t) (C : Specie.Machines.MsgLaneLift.LaneCanon t)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (MC : Specie.Machines.WotsChecksum.ChecksumMod t)
    (MP : Specie.Machines.WotsPacking.PackingMod t) (MS : Specie.Machines.WotsSponge.SpongeMod t) (MF : Specie.Machines.WotsEndsFold.EndsFoldMod t)
    (MK : Specie.Machines.WotsChainEndpoint.KpwMod t) (Bk : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t)
    (G : ∀ g, g < n → Specie.Machines.WotsChecksum.GroupLayout t (g * 256))
    (SLg : ∀ g, g < n → Specie.Machines.WotsSponge.SpongeLayout t (g * 256))
    (WL : ∀ g, g < n → ∀ j, j < 16 → Specie.Machines.WotsPacking.WordLayout t (g * 256 + 8 * j))
    (hchidx : ∀ g, g < n → ∀ k, k ≤ 132 → t.pp (g * 256 + k) 43 = (k : Int))
    (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (Sp : Specie.Machines.TxParse.ParseSat t) (Pn : Specie.Machines.TxParse.PinSat t)
    (Vs : V1.V1Sat t) (Hh : SlfOwn.HostSat t) {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je)
    (hje : (je + 1) * h ≤ segs * h) (hjeT : (je + 1) * h < t.T)
    {bb : Nat} (hB : Specie.Machines.SigState.BlkSat t) (FB : Specie.Machines.SigState.BlkPermFaithful t P) (hS : Specie.Machines.SigState.SigSat t)
    (SLy : Specie.Machines.SigState.SigLayout t bb) (FR : Specie.Machines.SigState.RsdPermFaithful t P)
    (BM : Specie.Machines.SigState.BatchMsgs t P (Specie.Machines.SigState.msgOfGroup t))
    (hnc : ¬ Specie.Machines.SigState.SigFoldCollision t P (Specie.Machines.SigState.msgOfGroup t)) (hTpos : 0 < t.T)
    (i : Nat) (hi : i < (Specie.Machines.SigState.groupRows t t.T).length)
    (hdi : i < (Specie.Machines.SigState.delRows t (t.T - 1)).length)
    (jsel : Nat) (hsel : (Specie.Machines.SigState.delRows t (t.T - 1))[i] = jsel * h)
    (hj0 : j0 ≤ jsel) (hjd : jsel ≤ jd) (hdg : Specie.Machines.SigState.dgate t (jsel * h) ≠ 0)
    (Q : Params) (H : Prim) (hPH : H.P = P) (hdom : Q.DOM_DIGEST = 1397773400)
    (tx : Tx Sig) (hk : tx.kind = .spend)
    (hw0 : SatAll t V1.w0Gates)
    (hwords : V1.segWords t h j0 (je - j0 + 1) = signedWords Q H tx)
    (h0 : t.main (j0 * h + 1) c_W0F = tx.inputs.length)
    (h1 : t.main (j0 * h + 1) c_W0F_1 = tx.outputs.length)
    (c2 : 0 ≤ t.main (j0 * h + 1) c_W0F_2 ∧ t.main (j0 * h + 1) c_W0F_2 ≤ 65535)
    (c4 : 0 ≤ t.main (j0 * h + 1) c_W0F_4 ∧ t.main (j0 * h + 1) c_W0F_4 ≤ 65535)
    (hda : Specie.Protocol.DomainAgrees t Q hgt)
    :
    (∃ base, (Specie.Machines.SigState.groupRows t t.T)[i] = base + 148
        ∧ Specie.Protocol.SigVerifyInst.NativeVerify P E (Specie.Machines.SigState.rootAt t ((Specie.Machines.SigState.groupRows t t.T)[i]))
            (dig Q hgt H (withHead tx (traceFee t h j0) (traceExp t h j0)))
            (Specie.Protocol.SigVerifyInst.witnessAt t base))
      ∨ (∃ base, (Specie.Machines.SigState.groupRows t t.T)[i] = base + 148
          ∧ Specie.Machines.FoldPair.FoldsCollide P ZERO
              ((Specie.Machines.MsgConnection.batchWords t base).map Specie.Machines.MsgLane.single)
              ((Specie.Machines.MsgConnection.txWords E (word t (je * h + 2) 2989)).map Specie.Machines.MsgLane.single)) := by
  have h2 := Pm.layout.two_le
  have hmono : j0 * h ≤ je * h :=
    Nat.mul_le_mul_right h (by have := Sh.j0_le; have := Sh.jd_lt; omega)
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  have haT : j0 * h + 1 < t.T := by omega
  have hbound : j0 * h + 1 ≤ (je + 1) * h - 1 := by omega
  obtain ⟨hlk, hrg⟩ :=
    (V1.v1_authorized Pm Sp Pn Vs Hh Sh hje hjeT).2.2.1 (j0 * h + 1) (le_refl _) hbound
  rcases Specie.Block.NativeVerifyWindow.native_verify_of_window hp hs AL BL hM FA hPZ Cc C ME MC MP MS MF MK Bk
      G SLg WL hchidx Pm Sp Pn Vs Hh Sh hje hjeT hB FB hS SLy FR BM hnc hTpos i hi hdi jsel hsel
      hj0 hjd hdg with ⟨base, hb, hv, hexec⟩ | ⟨base, hb, hc⟩
  · refine Or.inl ⟨base, hb, ?_⟩
    have hd := v1_executed_digest_is_variant_dig Q H hPH hdom tx hk Pm.layout Sp Pn Hh hw0
      Pm.slf_bool Sh hje Pm.hT haT hlk hrg hexec hwords h0 h1 c2 c4 hda
    rw [← hd]; exact hv
  · exact Or.inr ⟨base, hb, hc⟩

end Specie.Block.NativeSeed
