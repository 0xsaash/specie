import Specie.Block.CollisionIntegration
import Specie.Block.DecodeIntegration
import Specie.Block.NativeBlock
import Specie.Block.LaneSelection
import Specie.Block.TxIndexLink
import Specie.Block.RingCoinsCanon
import Specie.Block.MatEvents
import Specie.Block.RingPathEvents
import Mathlib.Tactic
import Specie.Machines.GetDLemmas

/-!
Block validity from field-level collision events and a stated supplier boundary.

This is the native caller of the collision audit: it replaces the decode integration's nine
collision hypotheses with NoCollisionEvents plus suppliers, each either derived here or named.
The wire-gated decode refines the body-gated decode, so native checks taken at the wire gate
give the body-gate form. The coinbase amounts and owners come from the decode itself; only the
coinbase salt and the registration chain have no wire source and must be supplied by construction.
Lock amount and lock chain rules are native inputs; the entering state map is a chain obligation.
The selected-window digest identity is proved at the constructed lane for all three versions;
its pairing with the signed transaction position remains an explicit premise.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.BlockFromFieldEvents

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.FieldCollision Specie.Protocol
open Specie.Block.CollisionIntegration
open Specie.Machines.SigState

variable {Sig : Type}

/-- A successful wire-gated decode is a successful body-gated decode. -/
theorem parses_body_of_wire
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {rv : Nat} {words : List Word} {X : List (Int × Word) × List Nat × List (Tx Sig) × List Release}
    (h : decodeCheckedWire base rv words = some X) :
    Specie.Machines.DecodeRefinement.decodeCheckedBody base rv words = some X := by
  rcases hb : base rv words with _ | ⟨cb, mat, txs, rel⟩
  · simp only [decodeCheckedWire, hb] at h; simp at h
  · simp only [decodeCheckedWire, hb] at h
    simp only [Specie.Machines.DecodeRefinement.decodeCheckedBody, hb]
    split at h
    · rename_i hg
      rw [if_pos hg.1]
      exact h
    · simp at h

/-- The decoded coinbase amount and owner fields follow from the native parse premise. -/
theorem cbDecoded_of_parses {b : Body Sig}
    (hsalt : ∀ (k : Nat) (c : Coin), b.coinbase[k]? = some c → ∀ i, Canon (c.salt i)) :
    CbDecoded (b.coinbase.map (fun c => (c.amount, c.owner))) b := by
  refine ⟨?_, ?_, hsalt⟩
  · intro k c hc
    exact ⟨c.owner, by rw [List.getElem?_map, hc]; rfl⟩
  · intro k c hc
    exact ⟨c.amount, by rw [List.getElem?_map, hc]; rfl⟩

/-- The version tail's canonicity follows from the existing suppliers. -/
theorem tailCanon_of_suppliers {Q : Params} {H : Prim} {b : Body Sig} (hP : H.P = PZ)
    (hamax : Q.A_MAX = 4294967295) (hfloor : Q.FLOOR = 21000)
    (MR : Specie.Block.PCollisionConversion.MintRanges b) (RC : Specie.Block.RegRelConversion.RegChainDerived Q H b)
    (hamt : ∀ (k : Nat) (tx : Tx Sig) (a : Int) (o : MintOpening) (mc : Word),
      b.txs[k]? = some tx → tx.kind = .lock a o mc → Q.FLOOR ≤ a ∧ a ≤ Q.A_MAX)
    (hmc : ∀ (k : Nat) (tx : Tx Sig) (a : Int) (o : MintOpening) (mc : Word),
      b.txs[k]? = some tx → tx.kind = .lock a o mc → mc = mintCommit Q H o) :
    ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → Specie.Block.DigestFoldConversion.TailCanon Q H tx := by
  intro k tx htx wd hw
  rcases hk : tx.kind with _ | ⟨a, o, mc⟩ | ⟨cid, p⟩
  · rw [hk] at hw; simp at hw
  · rw [hk] at hw
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
    have hA := hamt k tx a o mc htx hk
    rcases hw with hw | hw | hw
    · rw [hw, hmc k tx a o mc htx hk]
      intro i; simp only [mintCommit, hP]; exact pz_canon _ _ i
    · rw [hw]; exact MR.chain k tx htx a o mc hk
    · rw [hw]
      exact Specie.Machines.CommitConversion.amountWord_canon (by rw [hfloor] at hA; omega)
        (by rw [hamax] at hA; exact hA.2)
  · rw [hk] at hw
    simp only [List.mem_singleton] at hw
    rw [hw, RC k tx htx cid p hk]
    exact Specie.Block.RegRelConversion.chainIdFold_canon hP p


open Specie.Block.BlockComposition in

open Specie.Block.BlockComposition in
theorem hw26_of_components {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}
    {bhdr : Premises.Header} {hdr : Protocol.Header} {parentRoot : Word}
    (C : ComponentProofs t segs h n E PZ bhdr hdr parentRoot) (hsegs : 0 < segs) :
    (fun i : Fin 12 => t.pub_ (26 + i)) = PZ (PZ (word t 0 0) (word t 0 12)) (word t 1 12) := by
  have M := C.block
  have lc0 := Specie.Machines.StateRail.leaf_commitments M.layout (AuthModP.perm_rail M) (AuthModP.railSat M) C.h3 0
    (by simpa using Nat.le_mul_of_pos_left h hsegs) (AuthModP.hT M)
  simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at lc0
  rw [← lc0.2.2.1]
  funext i
  simp only [word]
  exact (Specie.Machines.CoinbaseLink.cb_leaf0 M i i.isLt).symm


open Specie.Block.BlockComposition in
/-- From batch position to the protocol digest of the executed transaction, at the constructed lane. -/
theorem digest_chain_derived_v1 {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}
    {bhdr : Premises.Header} {hdr : Protocol.Header} {parentRoot : Word} {Sig : Type}
    (Q : Params) (H : Prim)
    (C : ComponentProofs t segs h n E PZ bhdr hdr parentRoot)
    (same_hash : H.P = PZ) (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (b : Body Sig) (W : Specie.Machines.CommitConversion.WireRanges b)
    (no_out_commit_field : Specie.Machines.CommitConversion.NoOutCommitFieldCollision t H h segs b)
    (hlink : Specie.Machines.OpDigest.opList t PZ (t.T - 1) = opTable H b)
    (no_leaf_collision : ¬ Specie.Protocol.ExecLink.LeafCollision t PZ H b)
    (sig_perm_blocks : Specie.Machines.SigPermLiftRaw.SigPermBlocks t)
    (no_sig_fold_collision : ¬ SigFoldCollision t PZ (msgOfGroup t))
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) (hk : tx.kind = .spend)
    (hin : tx.inputs ≠ []) (hout : tx.outputs ≠ [])
    (i : Nat) (hdi : i < (delRows t (t.T - 1)).length)
    {j0 jd : Nat}
    (hbr : V1.ShapeV1 t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h))
    (hx0 : t.main (j0 * h) 4373 = k + 1) :
    word t (Specie.Block.LaneSelection.laneFn C.block i + 2) 2989
      = dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
          (Specie.Machines.DigestStructural.traceExp t h j0)) := by
  have M := C.block
  obtain ⟨j0', jsel, hsh, hq, hmod, hbnd⟩ := Specie.Block.LaneSelection.shapeAtLane_of_chosen M i hdi
  have h2 := M.layout.two_le
  have hdc : Specie.Block.LaneSelection.laneFn M i / h * h = Specie.Block.LaneSelection.laneFn M i :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
  have hje : (Specie.Block.LaneSelection.laneFn M i / h + 1) * h ≤ segs * h := by
    have : (Specie.Block.LaneSelection.laneFn M i / h + 1) * h = Specie.Block.LaneSelection.laneFn M i / h * h + h := by ring
    omega
  obtain ⟨hcin, hcout, hpin, hpout⟩ :=
    Specie.Machines.DigestStructural.spend_positions M (Specie.Machines.RailsLift.txidx_of_M M) H same_hash b hlink no_leaf_collision
      k tx htx hk hin hout hbr hje hx0
  have hs1 := hbr.j0_pos; have hs2 := hbr.j0_le; have hs3 := hbr.jd_lt
  have Frsd : RsdPermFaithful t PZ := Specie.Machines.SigPermLiftRaw.rsd_perm_of_blocks M.canon sig_perm_blocks
  have Fmsd : MsdPermFaithful t PZ := Specie.Machines.SigPermLiftRaw.msd_perm_of_blocks M.canon sig_perm_blocks
  have Fap : ApPermFaithful t PZ := Specie.Machines.SigPermLiftRaw.ap_perm_of_blocks M.canon sig_perm_blocks
  have hrb : ∀ j, j0 ≤ j → j ≤ Specie.Block.LaneSelection.laneFn M i / h →
      word t (j * h + 1) 1018
        = PZ (PZ (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) := by
    intro j hb1 hb2
    have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hje
    rcases Nat.lt_or_ge jd j with hlt | hge
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, hr, _⟩ :=
        Specie.Machines.TxToState.out_to_state_core M C.h3 (Specie.Machines.RailsLift.rp_of_M M) (AuthModP.perm_rprev M)
          (Specie.Machines.OpDigestLift.odsat_of_M M) (AuthModP.perm_op M) (Specie.Machines.PlacementLift.placement_of_M M)
          (Specie.Machines.RailsLift.txidx_of_M M) j0 j hj (by omega) (hbr.out j hlt hb2).2
          (Specie.Machines.TxToState.txidx_const M (Specie.Machines.RailsLift.txidx_of_M M) hbr hje j hb1 hb2)
      exact hr
    · obtain ⟨_, _, _, _, _, _, _, _, hr, _⟩ :=
        Specie.Machines.TxToState.v1_delete_to_state M C.h3 (Specie.Machines.RailsLift.rp_of_M M) (AuthModP.perm_rprev M)
          (Specie.Machines.OpDigestLift.odsat_of_M M) (AuthModP.perm_op M) (Specie.Machines.PlacementLift.placement_of_M M)
          (Specie.Machines.RailsLift.txidx_of_M M) (perm_blk C)
          (Specie.Machines.SigLift.sig_of_M M (Specie.Machines.SigLift.sigfacts_of_M M C.batchLayout C.authLayout))
          (Specie.Machines.SigLift.msd_of_M M (Specie.Machines.SigLift.sigfacts_of_M M C.batchLayout C.authLayout))
          (Specie.Machines.SigLift.ap_of_M M (Specie.Machines.SigLift.sigfacts_of_M M C.batchLayout C.authLayout))
          C.batchLayout C.authLayout Frsd Fmsd Fap no_sig_fold_collision hbr hje j hb1 hge
      exact hr
  have hhf := AuthModP.v1_head_fields_modp M hbr hje (lt_of_le_of_lt hje M.hpad)
  obtain ⟨n1, n2⟩ := Specie.Machines.TxEconomics.v1_counts_segments M (Specie.Machines.EconLift.econ_of_M M) hbr hje
  have h0 : t.main (j0 * h + 1) 2971 = tx.inputs.length := by rw [← hhf.1.1, n1, hcin]
  have h1 : t.main (j0 * h + 1) 2972 = tx.outputs.length := by rw [← hhf.1.2, n2, hcout]
  exact Specie.Block.LaneSelection.digest_chain_at_chosen_v1 (hgt := hdr.height) (hlast := hlast) (hda := hda) M Q H same_hash rfl hdom b W no_out_commit_field
    k tx htx hk i hdi hbr hcin hcout h0 h1 (fun p hp => (hpin p hp).2)
    (fun q hq => (hpout q hq).2) hrb


/-- Every batch position's lane lies in a body transaction's window, for all three versions. -/
def LanePairing {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {Sig : Type}
    (Q : Params) (H : Prim) (M : AuthModP.ModPremises t segs h E PZ) (b : Body Sig) : Prop :=
  ∀ i, i < (delRows t (t.T - 1)).length →
    ∃ (k : Nat) (tx : Tx Sig) (j0 jd jsel : Nat),
      b.txs[k]? = some tx
      ∧ (delRows t (t.T - 1))[i]? = some (jsel * h) ∧ j0 ≤ jsel ∧ jsel ≤ jd
      ∧ ((tx.kind = .spend ∧ V1.ShapeV1 t h j0 jd (Specie.Block.LaneSelection.laneFn M i / h)
            ∧ t.main (j0 * h) 4373 = k + 1)
        ∨ (∃ a o mc, tx.kind = .lock a o mc
            ∧ Specie.Machines.TxParse.Shape t h j0 jd (Specie.Block.LaneSelection.laneFn M i / h)
            ∧ t.main (j0 * h) 4373 = k + 1
            ∧ V1.segWords t h j0 (Specie.Block.LaneSelection.laneFn M i / h - j0) = Specie.Machines.DigestStructural.bodyWords Q H tx
            ∧ word t (Specie.Block.LaneSelection.laneFn M i) 12 = mc
            ∧ word t (Specie.Block.LaneSelection.laneFn M i) 0 = amountWord a
            ∧ jd + 1 - j0 = tx.inputs.length
            ∧ Specie.Block.LaneSelection.laneFn M i / h - 1 - jd = tx.outputs.length)
        ∨ (∃ cid pr, tx.kind = .register cid pr
            ∧ V3.ShapeV3 t h j0 jd (Specie.Block.LaneSelection.laneFn M i / h)
            ∧ t.main (j0 * h) 4373 = k + 1
            ∧ V1.segWords t h j0 (Specie.Block.LaneSelection.laneFn M i / h - j0) = Specie.Machines.DigestStructural.bodyWords Q H tx
            ∧ word t (Specie.Block.LaneSelection.laneFn M i) 12 = cid
            ∧ jd + 1 - j0 = tx.inputs.length
            ∧ Specie.Block.LaneSelection.laneFn M i / h - 1 - jd = tx.outputs.length))


open Specie.Block.BlockComposition in
theorem lanePairing_derived {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}
    {bhdr : Premises.Header} {hdr : Protocol.Header} {parentRoot : Word}
    {H : Prim} {body : Body Specie.Protocol.SigVerifyInst.SigWitness}
    (C : ComponentProofs t segs h n E PZ bhdr hdr parentRoot) (same_hash : H.P = PZ)
    (hlink : Specie.Machines.OpDigest.opList t PZ (t.T - 1) = opTable H body)
    (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t PZ H body)
    (hncout : ¬ Specie.Protocol.ExecLink.OutCommitCollision t PZ H h segs body)
    (hncr_lock : ¬ Specie.Machines.DigestStructural.LockRightCollision t PZ H h segs body)
    (hncr_reg : ¬ Specie.Machines.DigestStructural.RegRightCollision t PZ H h segs body)
    (sig_perm_blocks : Specie.Machines.SigPermLiftRaw.SigPermBlocks t)
    (no_sig_fold_collision : ¬ SigFoldCollision t PZ (msgOfGroup t))
    (no_lock_fold_collision : ¬ Specie.Machines.LockAuth.FoldCollision t PZ)
    (tx_nonempty : ∀ (k : Nat) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness), body.txs[k]? = some tx →
      tx.inputs ≠ [] ∧ (tx.kind = Protocol.Kind.spend → tx.outputs ≠ []))
    (Q : Params) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) :
    LanePairing Q H C.block body := by
  intro i hdi
  have M := C.block
  have h2 := M.layout.two_le
  have Frsd : RsdPermFaithful t PZ := Specie.Machines.SigPermLiftRaw.rsd_perm_of_blocks M.canon sig_perm_blocks
  have Fmsd : MsdPermFaithful t PZ := Specie.Machines.SigPermLiftRaw.msd_perm_of_blocks M.canon sig_perm_blocks
  have Fap : ApPermFaithful t PZ := Specie.Machines.SigPermLiftRaw.ap_perm_of_blocks M.canon sig_perm_blocks
  have sigf := Specie.Machines.SigLift.sigfacts_of_M M C.batchLayout C.authLayout
  obtain ⟨j0, jsel, hsh, hq, hmod, hbnd⟩ := Specie.Block.LaneSelection.shapeAtLane_of_chosen M i hdi
  have hqi : (delRows t (t.T - 1))[i]? = some (jsel * h) := by
    rw [List.getElem?_eq_getElem hdi, hq]
  have hdc : Specie.Block.LaneSelection.laneFn M i / h * h = Specie.Block.LaneSelection.laneFn M i :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
  have hje : (Specie.Block.LaneSelection.laneFn M i / h + 1) * h ≤ segs * h := by
    have : (Specie.Block.LaneSelection.laneFn M i / h + 1) * h = Specie.Block.LaneSelection.laneFn M i / h * h + h := by ring
    omega
  rcases hsh with ⟨jd, hbr, hj0s, hjsd⟩ | ⟨jd, hbr, hj0s, hjsd⟩ | ⟨jd, hbr, hj0s, hjsd⟩
  · obtain ⟨k, tx, htx, hx0⟩ :=
      Specie.Block.TxIndexLink.txidx_names_a_tx M C.h3 (Specie.Machines.RailsLift.rp_of_M M) (AuthModP.perm_rprev M)
        (Specie.Machines.OpDigestLift.odsat_of_M M) (AuthModP.perm_op M) (Specie.Machines.PlacementLift.placement_of_M M)
        (Specie.Machines.RailsLift.txidx_of_M M) (perm_blk C) (Specie.Machines.SigLift.sig_of_M M sigf) (Specie.Machines.SigLift.msd_of_M M sigf)
        (Specie.Machines.SigLift.ap_of_M M sigf) C.batchLayout C.authLayout Frsd Fmsd Fap no_sig_fold_collision H
        same_hash body hlink hncl hbr hje
    have hk := Specie.Block.TxIndexLink.kind_spend_of_v1 M no_lock_fold_collision H same_hash body hlink hncl k
      tx htx hbr hje hx0
    exact ⟨k, tx, j0, jd, jsel, htx, hqi, hj0s, hjsd, Or.inl ⟨hk, hbr, hx0⟩⟩
  · obtain ⟨k, tx, htx, hx0⟩ :=
      Specie.Block.TxIndexLink.txidx_names_a_tx_lock M C.h3 (Specie.Machines.RailsLift.rp_of_M M) (AuthModP.perm_rprev M)
        (Specie.Machines.OpDigestLift.odsat_of_M M) (AuthModP.perm_op M) (Specie.Machines.PlacementLift.placement_of_M M)
        (Specie.Machines.RailsLift.txidx_of_M M) (perm_blk C) (Specie.Machines.SigLift.sig_of_M M sigf) (Specie.Machines.SigLift.msd_of_M M sigf)
        (Specie.Machines.SigLift.ap_of_M M sigf) C.batchLayout C.authLayout Frsd Fmsd Fap no_sig_fold_collision
        no_lock_fold_collision H same_hash body hlink hncl hbr hje
    obtain ⟨a, o, mc, hk⟩ := Specie.Block.TxIndexLink.kind_lock_of_v2 M no_lock_fold_collision H same_hash body
      hlink hncl k tx htx (tx_nonempty k tx htx).1 (tx_nonempty k tx htx).2 hbr hje hx0
    obtain ⟨hw, ha, hmc, hn1, hn2⟩ :=
      Specie.Block.TxIndexLink.lock_words (hlast := hlast) M C.h3 (Specie.Machines.RailsLift.rp_of_M M) (AuthModP.perm_rprev M)
        (Specie.Machines.OpDigestLift.odsat_of_M M) (AuthModP.perm_op M) (Specie.Machines.PlacementLift.placement_of_M M)
        (Specie.Machines.RailsLift.txidx_of_M M) (perm_blk C) (Specie.Machines.SigLift.sig_of_M M sigf) (Specie.Machines.SigLift.msd_of_M M sigf)
        (Specie.Machines.SigLift.ap_of_M M sigf) C.batchLayout C.authLayout Frsd Fmsd Fap no_sig_fold_collision
        no_lock_fold_collision H same_hash body hlink hncl hncr_lock hncout k tx htx a o mc hk
        (tx_nonempty k tx htx).1 hbr hje hx0
    rw [hdc] at ha hmc
    exact ⟨k, tx, j0, jd, jsel, htx, hqi, hj0s, hjsd,
      Or.inr (Or.inl ⟨a, o, mc, hk, hbr, hx0, hw, hmc, ha, hn1, hn2⟩)⟩
  · obtain ⟨k, tx, htx, hx0⟩ :=
      Specie.Block.TxIndexLink.txidx_names_a_tx_reg M C.h3 (Specie.Machines.RailsLift.rp_of_M M) (AuthModP.perm_rprev M)
        (Specie.Machines.OpDigestLift.odsat_of_M M) (AuthModP.perm_op M) (Specie.Machines.PlacementLift.placement_of_M M)
        (Specie.Machines.RailsLift.txidx_of_M M) (perm_blk C) (Specie.Machines.SigLift.sig_of_M M sigf) (Specie.Machines.SigLift.msd_of_M M sigf)
        (Specie.Machines.SigLift.ap_of_M M sigf) C.batchLayout C.authLayout Frsd Fmsd Fap no_sig_fold_collision
        no_lock_fold_collision H same_hash body hlink hncl hbr hje
    obtain ⟨cid, pr, hk⟩ := Specie.Block.TxIndexLink.kind_register_of_v3 M no_lock_fold_collision H same_hash
      body hlink hncl k tx htx (tx_nonempty k tx htx).1 (tx_nonempty k tx htx).2 hbr hje hx0
    obtain ⟨hw, hcid, hn1, hn2⟩ :=
      Specie.Block.TxIndexLink.register_words (hlast := hlast) M C.h3 (Specie.Machines.RailsLift.rp_of_M M) (AuthModP.perm_rprev M)
        (Specie.Machines.OpDigestLift.odsat_of_M M) (AuthModP.perm_op M) (Specie.Machines.PlacementLift.placement_of_M M)
        (Specie.Machines.RailsLift.txidx_of_M M) (perm_blk C) (Specie.Machines.SigLift.sig_of_M M sigf) (Specie.Machines.SigLift.msd_of_M M sigf)
        (Specie.Machines.SigLift.ap_of_M M sigf) C.batchLayout C.authLayout Frsd Fmsd Fap no_sig_fold_collision
        no_lock_fold_collision H same_hash body hlink hncl hncr_reg hncout k tx htx cid pr hk
        (tx_nonempty k tx htx).1 hbr hje hx0
    rw [hdc] at hcid
    exact ⟨k, tx, j0, jd, jsel, htx, hqi, hj0s, hjsd,
      Or.inr (Or.inr ⟨cid, pr, hk, hbr, hx0, hw, hcid, hn1, hn2⟩)⟩


/-- A compression collision at a step of the 16-word message fold at an actual batch position. -/
def InnerFoldEvent {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}
    (M : AuthModP.ModPremises t segs h E PZ) : Prop :=
  ∃ (i : Nat) (h2 : i < (groupRows t t.T).length) (k : Nat) (x y : Word), k < 16
    ∧ ((Specie.Machines.MsgConnection.batchWords t (Specie.Protocol.SigVerifyInst.baseAt t i)).map Specie.Machines.MsgLane.single)[k]? = some x
    ∧ ((Specie.Machines.MsgConnection.txWords E
        (word t ((Specie.Block.LaneSelection.laneSelOfAir M).lane i + 2) 2989)).map Specie.Machines.MsgLane.single)[k]? = some y
    ∧ CompressionCollisionAt
        ((((Specie.Machines.MsgConnection.batchWords t (Specie.Protocol.SigVerifyInst.baseAt t i)).map Specie.Machines.MsgLane.single).take k).foldl PZ ZERO) x
        ((((Specie.Machines.MsgConnection.txWords E
            (word t ((Specie.Block.LaneSelection.laneSelOfAir M).lane i + 2) 2989)).map Specie.Machines.MsgLane.single).take k).foldl
              PZ ZERO) y

/-- Excluding the field event gives the fold-level no-inner-collision fact. -/
theorem no_inner_of_no_event {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}
    (M : AuthModP.ModPremises t segs h E PZ)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (MP : Specie.Machines.WotsPacking.PackingMod t)
    (WL : ∀ g, g < n → ∀ j, j < 16 → Specie.Machines.WotsPacking.WordLayout t (g * 256 + 8 * j))
    (hM : MsdSat t) (BL : BatchLayout t n)
    (N : ¬ InnerFoldEvent M) :
    ∀ i (h2 : i < (groupRows t t.T).length), ¬ Specie.Machines.FoldPair.FoldsCollide PZ ZERO
      ((Specie.Machines.MsgConnection.batchWords t (Specie.Protocol.SigVerifyInst.baseAt t i)).map Specie.Machines.MsgLane.single)
      ((Specie.Machines.MsgConnection.txWords E
        (word t ((Specie.Block.LaneSelection.laneSelOfAir M).lane i + 2) 2989)).map Specie.Machines.MsgLane.single) := by
  intro i h2 hc
  obtain ⟨gi, hgi, hq⟩ := Specie.Machines.IndexWalk.group_of_position hM BL i h2
  have hbase : Specie.Protocol.SigVerifyInst.baseAt t i = gi * 256 := by
    have hg : (groupRows t t.T).getD i 0 = (groupRows t t.T)[i] := Specie.GetD.eq_getElem _ _ h2
    simp only [Specie.Protocol.SigVerifyInst.baseAt, hg, hq, Nat.add_sub_cancel]
  obtain ⟨k, x, y, hk, hx, hy, hcc⟩ :=
    Specie.Machines.MsgConnection.compression_collision_of_words rfl M.canon.prime (AuthModP.laneCanon M) ME MP
      (by rw [hbase]; exact WL gi hgi) hc
  exact N ⟨i, h2, k, x, y, hk, hx, hy, hcc⟩


open Specie.Block.BlockComposition in
/-- Block validity under the native verifier, from field events. -/
theorem validBlock_native_from_field_events {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}
    {bhdr : Premises.Header}
    (Q : Params) (H : Prim) (headerId : Protocol.Header → Word)
    (base : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release))
    (PoWValid : Protocol.Header → Prop)
    (BridgeStep : Bridge → List (Tx Specie.Protocol.SigVerifyInst.SigWitness) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM Bridge) (st : State) (hdr : Protocol.Header)
    (body : Body Specie.Protocol.SigVerifyInst.SigWitness) (bridge' : Bridge)
    (C : ComponentProofs t segs h n E PZ bhdr hdr ctx.parent.stateRoot)
    (N : NativeChecks Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerId (decodeCheckedWire base)
      PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 PZ) BridgeStep bridgeRoot
      ReleaseAccepted ctx hdr body)
    (NB : NativeBridge BridgeStep bridgeRoot ReleaseAccepted ctx hdr body bridge')
    (V : ValidParent Q H headerId (Specie.Machines.DecodeRefinement.decodeCheckedBody base) (RingModel.ringRootM 7 PZ)
      bridgeRoot ctx st hdr)
    (F : ProtocolFormulas H)
    (RW : RingWelds t PZ hdr ctx.parent.ringRoot ctx.ring
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))))
    (hsegs : 0 < segs) (hsegs2 : 2 ≤ segs) (hcap : Q.CAPACITY = 1073741824)
    (hamax : Q.A_MAX = 4294967295) (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32)
    (hfloor : Q.FLOOR = 21000) (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (hregfee : Q.REGISTRATION_FEE = 210000) (hmaxcb : Q.MAXCB = 2)
    (coins : RingCoins) (Rm : MatAssumptions t PZ H h segs (coins (RingModel.slotOf 7 hdr.height)))
    (inv : RingInv H coins ctx.ring)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (MC : Specie.Machines.WotsChecksum.ChecksumMod t)
    (MP : Specie.Machines.WotsPacking.PackingMod t) (MS : Specie.Machines.WotsSponge.SpongeMod t) (MF : Specie.Machines.WotsEndsFold.EndsFoldMod t)
    (MK : Specie.Machines.WotsChainEndpoint.KpwMod t) (Bk : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t)
    (G : ∀ g, g < n → Specie.Machines.WotsChecksum.GroupLayout t (g * 256))
    (SL : ∀ g, g < n → Specie.Machines.WotsSponge.SpongeLayout t (g * 256))
    (WL : ∀ g, g < n → ∀ j, j < 16 → Specie.Machines.WotsPacking.WordLayout t (g * 256 + 8 * j))
    (hchidx : ∀ g, g < n → ∀ k, k ≤ 132 → t.pp (g * 256 + k) 43 = (k : Int))
    (signed : Word → Word → Prop) (same_hash : H.P = PZ)
    (same_txMessage : H.txMessage = Specie.Machines.MsgLane.txMessage E PZ)
    (tree_is_merkle : ∀ s : State, H.treeRoot s = Specie.Machines.Merkle.merkle PZ 30 s)
    (no_leaf_field : Specie.Machines.LeafConversion.NoLeafFieldCollision t H body)
    (no_commit_field : Specie.Machines.CommitConversion.NoCommitFieldCollision t H h segs body)
    (no_out_commit_field : Specie.Machines.CommitConversion.NoOutCommitFieldCollision t H h segs body)
    (Mat : Specie.Block.RingMaterialization.MaturedMaterialized body ctx.ring hdr.height)
    (no_zero_commit : ∀ (k : Nat) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness), body.txs[k]? = some tx →
      ∀ inp ∈ tx.inputs, commit H inp.coin ≠ ZERO)
    (no_zero_release : ∀ r ∈ body.releases, commit H (releaseCoin H r) ≠ ZERO)
    (no_zero_output : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ o ∈ tx.outputs, commit H o.coin ≠ ZERO)
    (no_zero_coinbase : ∀ c ∈ body.coinbase, commit H c ≠ ZERO)
    (no_zero_mint : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ a cid mc, tx.kind = .lock a cid mc → mc ≠ ZERO)
    (sig_perm_blocks : Specie.Machines.SigPermLiftRaw.SigPermBlocks t)
    (no_forgery : ¬ SigForgery t (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) (Specie.Protocol.SigVerifyInst.sigAt t) signed body)
    {bb : Nat} (hS : SigSat t) (SLy : SigLayout t bb)
    (FR : RsdPermFaithful t PZ) (BM : BatchMsgs t PZ (msgOfGroup t))
    (NI : ¬ InnerFoldEvent C.block)
    (hlen : (groupRows t t.T).length ≤ (delRows t (t.T - 1)).length)
    (hsalt : ∀ (k : Nat) (c : Coin), body.coinbase[k]? = some c → ∀ i, Canon (c.salt i))
    (RC : Specie.Block.RegRelConversion.RegChainDerived Q H body)
    (hst : Specie.Block.PathConversion.StateCanon st)
    (RA : NoCbFieldEvents t H h segs body)
    (NE : NoCollisionEvents (hgt := hdr.height) t E Q H h segs st body)
    (hffee : Q.F_FEE = 2)
    :
    ValidBlock Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerId
      (Specie.Machines.DecodeRefinement.decodeCheckedBody base) PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7)
      (RingModel.ringRootM 7 PZ) BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body
      (Specie.Protocol.ExecLink.nextState H st body)
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
    ∧ RingInv H (coinsNext 7 coins hdr.height body.coinbase)
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) := by
  have hh2 : 2 ≤ h := by have := C.h3; omega
  have hTh : segs * h ≤ t.T := le_of_lt C.block.hpad
  have N' : NativeChecks Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerId
      (Specie.Machines.DecodeRefinement.decodeCheckedBody base) PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7)
      (RingModel.ringRootM 7 PZ) BridgeStep bridgeRoot ReleaseAccepted ctx hdr body :=
    { N with parses := parses_body_of_wire N.parses }
  have SR := seedRanges_of_decode (b := body) N.parses hda.toDomainCanon
  have MR := mintRanges_of_decode (b := body) N.parses
  have RL := relRanges_of_decode (b := body) N.parses
  have CBR := cbRanges_of_decode (b := body) N.parses (cbDecoded_of_parses hsalt)
  have T := tailCanon_of_suppliers same_hash hamax hfloor MR RC
    (fun k tx a o mc htx hk => N.lock_amount k tx htx a o mc hk)
    (fun k tx a o mc htx hk => (N.lock_chain k tx htx a o mc hk).2)
  have R := ringAssumptions_of_field_exclusions (H := H) C.block.canon same_hash CBR hh2 hTh
    (hw26_of_components C hsegs) RA
  have CF := collisionFields_of_no_events (hgt := hdr.height) (H := H) C.block C.block.canon same_hash C.h3 hdom hamax
    hfloor hst SR T RC RL
    (fun k tx a o mc htx hk => N.lock_amount k tx htx a o mc hk)
    (fun k tx a o mc htx hk => (N.lock_chain k tx htx a o mc hk).2) NE
  have Rn : RunAssumptions t PZ H h segs body st :=
    { no_relpair_collision := CF.no_relpair_collision
      no_run_path_collision := CF.no_run_path_collision }
  have no_inner := no_inner_of_no_event C.block ME MP WL
    (Specie.Machines.SigLift.msd_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout))
    C.batchLayout NI
  exact Specie.Block.NativeBlock.validBlock_native_derived (hlast := hlast) (hda := hda) Q H headerId base PoWValid BridgeStep bridgeRoot
    ReleaseAccepted ctx st hdr body bridge' C N' NB V F RW R Rn hsegs hsegs2 hcap hamax hmaxio
    hfloor hdom hregfee hmaxcb coins Rm inv rfl ME MC MP MS MF MK Bk G SL WL hchidx signed same_hash
    same_txMessage CF.no_txmessage_collision CF.no_digest_fold_collision tree_is_merkle
    CF.no_path_collision CF.no_op_fold_collision no_leaf_field no_commit_field no_out_commit_field
    Mat CF.no_lock_right_collision CF.no_reg_right_collision no_zero_commit no_zero_release
    no_zero_output no_zero_coinbase no_zero_mint sig_perm_blocks CF.no_sig_fold_collision
    CF.no_lock_fold_collision no_forgery hS SLy FR BM (Specie.Block.LaneSelection.laneSelOfAir C.block) no_inner hlen hffee



open Specie.Block.BlockComposition in
/-- The batch's witness verifies natively at the lane cell under the position's root. -/
theorem native_verify_at_lane {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}
    {bhdr : Premises.Header} {hdr : Protocol.Header} {parentRoot : Word} {bb : Nat}
    (C : ComponentProofs t segs h n E PZ bhdr hdr parentRoot)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (MC : Specie.Machines.WotsChecksum.ChecksumMod t)
    (MP : Specie.Machines.WotsPacking.PackingMod t) (MS : Specie.Machines.WotsSponge.SpongeMod t) (MF : Specie.Machines.WotsEndsFold.EndsFoldMod t)
    (MK : Specie.Machines.WotsChainEndpoint.KpwMod t) (Bk : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t)
    (G : ∀ g, g < n → Specie.Machines.WotsChecksum.GroupLayout t (g * 256))
    (SL : ∀ g, g < n → Specie.Machines.WotsSponge.SpongeLayout t (g * 256))
    (WL : ∀ g, g < n → ∀ j, j < 16 → Specie.Machines.WotsPacking.WordLayout t (g * 256 + 8 * j))
    (hchidx : ∀ g, g < n → ∀ k, k ≤ 132 → t.pp (g * 256 + k) 43 = (k : Int))
    (hS : SigSat t) (SLy : SigLayout t bb) (FR : RsdPermFaithful t PZ)
    (BM : BatchMsgs t PZ (msgOfGroup t))
    (sig_perm_blocks : Specie.Machines.SigPermLiftRaw.SigPermBlocks t)
    (no_sig_fold_collision : ¬ SigFoldCollision t PZ (msgOfGroup t))
    (no_inner : ∀ i (h2 : i < (groupRows t t.T).length), ¬ Specie.Machines.FoldPair.FoldsCollide PZ ZERO
      ((Specie.Machines.MsgConnection.batchWords t (Specie.Protocol.SigVerifyInst.baseAt t i)).map Specie.Machines.MsgLane.single)
      ((Specie.Machines.MsgConnection.txWords E
        (word t ((Specie.Block.LaneSelection.laneSelOfAir C.block).lane i + 2) 2989)).map Specie.Machines.MsgLane.single))
    (hlen : (groupRows t t.T).length ≤ (delRows t (t.T - 1)).length)
    (hTpos : 0 < t.T) :
    ∀ i (h2 : i < (groupRows t t.T).length),
      Specie.Protocol.SigVerifyInst.NativeVerify PZ E (rootAt t ((groupRows t t.T)[i]))
        (word t (Specie.Block.LaneSelection.laneFn C.block i + 2) 2989) (Specie.Protocol.SigVerifyInst.sigAt t i) := by
  intro i h2
  have M := C.block
  have hdi : i < (delRows t (t.T - 1)).length := lt_of_lt_of_le h2 hlen
  have hB : BlkSat t := Specie.Machines.SigState.blkSat M
  have Sg := Specie.Machines.SigLift.sigfacts_of_M M C.batchLayout C.authLayout
  have hblock := Specie.Block.WindowSides.sides_of_selection (AuthModP.premises M) hB
    (Specie.Block.LaneSelection.laneSelOfAir M) i h2 hdi
  have hdig := Specie.Protocol.SigVerifyInst.digest_equality_of_pairing hB (perm_blk C) hS SLy FR BM
    no_sig_fold_collision hTpos i h2 hdi hblock
  rcases Specie.Protocol.SigVerifyInst.native_of_digest_equality M.canon.prime (Specie.Machines.SigLift.ap_of_M M Sg) C.authLayout
      C.batchLayout (Specie.Machines.SigLift.msd_of_M M Sg)
      (Specie.Machines.SigPermLiftRaw.ap_perm_of_blocks M.canon sig_perm_blocks) rfl M.canon
      (AuthModP.laneCanon M) ME MC MP MS MF MK Bk G SL WL hchidx i h2 hdig with
    ⟨base, hb, hv⟩ | ⟨base, hb, hc⟩
  · have hbase : Specie.Protocol.SigVerifyInst.baseAt t i = base := by
      have hg : (groupRows t t.T).getD i 0 = (groupRows t t.T)[i] := Specie.GetD.eq_getElem _ _ h2
      simp only [Specie.Protocol.SigVerifyInst.baseAt, hg, hb, Nat.add_sub_cancel]
    simp only [Specie.Protocol.SigVerifyInst.sigAt, hbase]
    exact hv
  · refine absurd hc ?_
    have hbase : Specie.Protocol.SigVerifyInst.baseAt t i = base := by
      have hg : (groupRows t t.T).getD i 0 = (groupRows t t.T)[i] := Specie.GetD.eq_getElem _ _ h2
      simp only [Specie.Protocol.SigVerifyInst.baseAt, hg, hb, Nat.add_sub_cancel]
    rw [← hbase]
    exact no_inner i h2


open Specie.Block.BlockComposition in
/-- Block validity plus the digest identity at every batch position. -/
theorem validBlock_and_digests_from_field_events {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}
    {bhdr : Premises.Header}
    (Q : Params) (H : Prim) (headerId : Protocol.Header → Word)
    (base : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release))
    (PoWValid : Protocol.Header → Prop)
    (BridgeStep : Bridge → List (Tx Specie.Protocol.SigVerifyInst.SigWitness) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM Bridge) (st : State) (hdr : Protocol.Header)
    (body : Body Specie.Protocol.SigVerifyInst.SigWitness) (bridge' : Bridge)
    (C : ComponentProofs t segs h n E PZ bhdr hdr ctx.parent.stateRoot)
    (N : NativeChecks Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerId (decodeCheckedWire base)
      PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 PZ) BridgeStep bridgeRoot
      ReleaseAccepted ctx hdr body)
    (NB : NativeBridge BridgeStep bridgeRoot ReleaseAccepted ctx hdr body bridge')
    (V : ValidParent Q H headerId (Specie.Machines.DecodeRefinement.decodeCheckedBody base) (RingModel.ringRootM 7 PZ)
      bridgeRoot ctx st hdr)
    (F : ProtocolFormulas H)
    (RW : RingWelds t PZ hdr ctx.parent.ringRoot ctx.ring
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))))
    (hsegs : 0 < segs) (hsegs2 : 2 ≤ segs) (hcap : Q.CAPACITY = 1073741824)
    (hamax : Q.A_MAX = 4294967295) (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32)
    (hfloor : Q.FLOOR = 21000) (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (hregfee : Q.REGISTRATION_FEE = 210000) (hmaxcb : Q.MAXCB = 2)
    (coins : RingCoins) (Rm : MatAssumptions t PZ H h segs (coins (RingModel.slotOf 7 hdr.height)))
    (inv : RingInv H coins ctx.ring)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (MC : Specie.Machines.WotsChecksum.ChecksumMod t)
    (MP : Specie.Machines.WotsPacking.PackingMod t) (MS : Specie.Machines.WotsSponge.SpongeMod t) (MF : Specie.Machines.WotsEndsFold.EndsFoldMod t)
    (MK : Specie.Machines.WotsChainEndpoint.KpwMod t) (Bk : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t)
    (G : ∀ g, g < n → Specie.Machines.WotsChecksum.GroupLayout t (g * 256))
    (SL : ∀ g, g < n → Specie.Machines.WotsSponge.SpongeLayout t (g * 256))
    (WL : ∀ g, g < n → ∀ j, j < 16 → Specie.Machines.WotsPacking.WordLayout t (g * 256 + 8 * j))
    (hchidx : ∀ g, g < n → ∀ k, k ≤ 132 → t.pp (g * 256 + k) 43 = (k : Int))
    (signed : Word → Word → Prop) (same_hash : H.P = PZ)
    (same_txMessage : H.txMessage = Specie.Machines.MsgLane.txMessage E PZ)
    (tree_is_merkle : ∀ s : State, H.treeRoot s = Specie.Machines.Merkle.merkle PZ 30 s)
    (no_leaf_field : Specie.Machines.LeafConversion.NoLeafFieldCollision t H body)
    (no_commit_field : Specie.Machines.CommitConversion.NoCommitFieldCollision t H h segs body)
    (no_out_commit_field : Specie.Machines.CommitConversion.NoOutCommitFieldCollision t H h segs body)
    (Mat : Specie.Block.RingMaterialization.MaturedMaterialized body ctx.ring hdr.height)
    (no_zero_commit : ∀ (k : Nat) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness), body.txs[k]? = some tx →
      ∀ inp ∈ tx.inputs, commit H inp.coin ≠ ZERO)
    (no_zero_release : ∀ r ∈ body.releases, commit H (releaseCoin H r) ≠ ZERO)
    (no_zero_output : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ o ∈ tx.outputs, commit H o.coin ≠ ZERO)
    (no_zero_coinbase : ∀ c ∈ body.coinbase, commit H c ≠ ZERO)
    (no_zero_mint : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ a cid mc, tx.kind = .lock a cid mc → mc ≠ ZERO)
    (sig_perm_blocks : Specie.Machines.SigPermLiftRaw.SigPermBlocks t)
    (no_forgery : ¬ SigForgery t (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) (Specie.Protocol.SigVerifyInst.sigAt t) signed body)
    {bb : Nat} (hS : SigSat t) (SLy : SigLayout t bb)
    (FR : RsdPermFaithful t PZ) (BM : BatchMsgs t PZ (msgOfGroup t))
    (NI : ¬ InnerFoldEvent C.block)
    (hlen : (groupRows t t.T).length ≤ (delRows t (t.T - 1)).length)
    (hsalt : ∀ (k : Nat) (c : Coin), body.coinbase[k]? = some c → ∀ i, Canon (c.salt i))
    (RC : Specie.Block.RegRelConversion.RegChainDerived Q H body)
    (hst : Specie.Block.PathConversion.StateCanon st)
    (RA : NoCbFieldEvents t H h segs body)
    (NE : NoCollisionEvents (hgt := hdr.height) t E Q H h segs st body)

    (hffee : Q.F_FEE = 2)
    :
    ValidBlock Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerId
      (Specie.Machines.DecodeRefinement.decodeCheckedBody base) PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7)
      (RingModel.ringRootM 7 PZ) BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body
      (Specie.Protocol.ExecLink.nextState H st body)
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
    ∧ RingInv H (coinsNext 7 coins hdr.height body.coinbase)
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))
    ∧ (∀ i, i < (delRows t (t.T - 1)).length →
        ∃ (k : Nat) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) (j0 jd jsel : Nat),
          body.txs[k]? = some tx
          ∧ (delRows t (t.T - 1))[i]? = some (jsel * h) ∧ j0 ≤ jsel ∧ jsel ≤ jd
          ∧ ((tx.kind = .spend ∧ V1.ShapeV1 t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ word t ((Specie.Block.LaneSelection.laneSelOfAir C.block).lane i + 2) 2989
                  = dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
                      (Specie.Machines.DigestStructural.traceExp t h j0)))
            ∨ (∃ a o mc, tx.kind = .lock a o mc
                ∧ Specie.Machines.TxParse.Shape t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ word t ((Specie.Block.LaneSelection.laneSelOfAir C.block).lane i + 2) 2989
                  = dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead
                      (Specie.Machines.DigestStructural.withCid tx (word t (Specie.Block.LaneSelection.laneFn C.block i + 1) 12))
                      (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0)))
            ∨ (∃ cid pr, tx.kind = .register cid pr
                ∧ V3.ShapeV3 t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ word t ((Specie.Block.LaneSelection.laneSelOfAir C.block).lane i + 2) 2989
                  = dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
                      (Specie.Machines.DigestStructural.traceExp t h j0)))))
    ∧ ∀ i (h2 : i < (groupRows t t.T).length),
        ∃ (k p : Nat) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) (inp : Input Specie.Protocol.SigVerifyInst.SigWitness)
          (j0 jd jsel : Nat),
          body.txs[k]? = some tx
          ∧ tx.inputs[p]? = some inp ∧ p = jsel - j0 ∧ p < tx.inputs.length
          ∧ (delRows t (t.T - 1))[i]? = some (jsel * h) ∧ j0 ≤ jsel ∧ jsel ≤ jd
          ∧ rootAt t ((groupRows t t.T)[i]) = inp.coin.owner
          ∧ ((tx.kind = Protocol.Kind.spend ∧ V1.ShapeV1 t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ Specie.Protocol.SigVerifyInst.NativeVerify PZ E inp.coin.owner
                    (dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
                      (Specie.Machines.DigestStructural.traceExp t h j0))) (Specie.Protocol.SigVerifyInst.sigAt t i))
            ∨ (∃ a o mc, tx.kind = .lock a o mc
                ∧ Specie.Machines.TxParse.Shape t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ Specie.Protocol.SigVerifyInst.NativeVerify PZ E inp.coin.owner
                    (dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead
                      (Specie.Machines.DigestStructural.withCid tx (word t (Specie.Block.LaneSelection.laneFn C.block i + 1) 12))
                      (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0)))
                    (Specie.Protocol.SigVerifyInst.sigAt t i))
            ∨ (∃ cid pr, tx.kind = .register cid pr
                ∧ V3.ShapeV3 t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ Specie.Protocol.SigVerifyInst.NativeVerify PZ E inp.coin.owner
                    (dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
                      (Specie.Machines.DigestStructural.traceExp t h j0))) (Specie.Protocol.SigVerifyInst.sigAt t i))) := by
  have no_inner := no_inner_of_no_event C.block ME MP WL
    (Specie.Machines.SigLift.msd_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout))
    C.batchLayout NI
  have hvb := validBlock_native_from_field_events (hlast := hlast) (hda := hda)
    Q H headerId base PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C N NB V F
    RW hsegs hsegs2 hcap hamax hmaxio hfloor hdom hregfee hmaxcb coins Rm inv ME MC MP MS MF MK Bk G
    SL WL hchidx signed same_hash same_txMessage tree_is_merkle no_leaf_field no_commit_field
    no_out_commit_field Mat no_zero_commit no_zero_release no_zero_output no_zero_coinbase no_zero_mint
    sig_perm_blocks no_forgery hS SLy FR BM NI hlen hsalt RC hst RA NE hffee
  have N' : NativeChecks Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerId
      (Specie.Machines.DecodeRefinement.decodeCheckedBody base) PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7)
      (RingModel.ringRootM 7 PZ) BridgeStep bridgeRoot ReleaseAccepted ctx hdr body :=
    { N with parses := parses_body_of_wire N.parses }
  have SR := seedRanges_of_decode (b := body) N.parses hda.toDomainCanon
  have MR := mintRanges_of_decode (b := body) N.parses
  have RL := relRanges_of_decode (b := body) N.parses
  have T := tailCanon_of_suppliers same_hash hamax hfloor MR RC
    (fun k tx a o mc htx hk => N.lock_amount k tx htx a o mc hk)
    (fun k tx a o mc htx hk => (N.lock_chain k tx htx a o mc hk).2)
  have CF := collisionFields_of_no_events (hgt := hdr.height) (H := H) C.block C.block.canon same_hash C.h3 hdom hamax
    hfloor hst SR T RC RL
    (fun k tx a o mc htx hk => N.lock_amount k tx htx a o mc hk)
    (fun k tx a o mc htx hk => (N.lock_chain k tx htx a o mc hk).2) NE
  have hh2 : 2 ≤ h := by have := C.h3; omega
  have hT1 : 1 ≤ t.T := by
    have := C.block.hpad
    have : 0 < segs * h := Nat.mul_pos hsegs (by omega)
    omega
  have W : Specie.Machines.CommitConversion.WireRanges body :=
    Specie.Machines.DecodeRefinement.wireRanges_of_decodeCheckedBody N'.parses
  have WB : Specie.Machines.DecodeRefinement.BodyRanges body := Specie.Machines.DecodeRefinement.bodyRanges_of_decode N'.parses
  have hmat : ∀ m ∈ body.matured, ∀ i, Specie.Machines.FieldCollision.Canon (m.1 i) :=
    Specie.Block.RingMaterialization.matured_canon same_hash inv Mat
  have B : Specie.Machines.LiftCore.Bools t :=
    Specie.Machines.LiftCore.bools_of_modp
      (Specie.Machines.LiftCore.canon_of_layout C.block.canon C.block.layout) C.block.bools
  have hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t PZ H body :=
    Specie.Machines.LeafConversion.no_leaf_collision_of_no_field_event C.block.canon B C.block.layout rfl
      same_hash hT1 WB.tx_count (Specie.Machines.DecodeRefinement.opSpecs_slots_lt WB) (fun r hr => (WB.release_gross r hr).2) hmat no_leaf_field
  have hlink : Specie.Machines.OpDigest.opList t PZ (t.T - 1) = opTable H body := by
    rcases Specie.Protocol.ExecLink.exec_link_of_native C.block C.h3 (Specie.Machines.OpDigestLift.odsat_of_M C.block)
        (AuthModP.perm_op C.block) H same_hash hdr ctx.parent.stateRoot C.stateWelds hsegs body
        N.execution_root with hl | hl
    · exact hl
    · exact absurd hl CF.no_op_fold_collision
  have hTh : segs * h ≤ t.T := le_of_lt C.block.hpad
  have hncout' : ¬ Specie.Protocol.ExecLink.OutCommitCollision t PZ H h segs body :=
    Specie.Machines.CommitConversion.no_out_commit_collision_of_wire_ranges C.block.canon rfl same_hash W hh2 hTh
      no_out_commit_field
  have LP := lanePairing_derived (Q := Q) (hlast := hlast) C same_hash hlink hncl hncout' CF.no_lock_right_collision
    CF.no_reg_right_collision sig_perm_blocks CF.no_sig_fold_collision CF.no_lock_fold_collision
    (fun k tx htx => N.tx_nonempty k tx htx)
  have hncc : ¬ Specie.Protocol.ExecLink.CommitCollision t PZ H h segs body :=
    Specie.Machines.CommitConversion.no_commit_collision_of_wire_ranges C.block.canon rfl same_hash W hh2 hTh
      no_commit_field
  have hnv := native_verify_at_lane C ME MC MP MS MF MK Bk G SL WL hchidx hS SLy FR BM
    sig_perm_blocks CF.no_sig_fold_collision no_inner hlen hT1
  refine ⟨hvb.1, hvb.2, ?_, ?_⟩
  ·
    intro i hdi
    obtain ⟨k, tx, j0, jd, jsel, htx, hqi, hj0s, hjsd, hbranch⟩ := LP i hdi
    have hq : (delRows t (t.T - 1))[i] = jsel * h := by
      rw [List.getElem?_eq_getElem hdi] at hqi; exact Option.some.inj hqi
    rcases hbranch with ⟨hk, hbr, hx0⟩ | ⟨a, o, mc, hk, hbr, hx0, hw, hmc, ha, hn1, hn2⟩
      | ⟨cid, pr, hk, hbr, hx0, hw, hcid, hn1, hn2⟩
    · obtain ⟨hin, hout⟩ := N.tx_nonempty k tx htx
      exact ⟨k, tx, j0, jd, jsel, htx, hqi, hj0s, hjsd, Or.inl ⟨hk, hbr,
        digest_chain_derived_v1 (hlast := hlast) (hda := hda) Q H C same_hash hdom body W no_out_commit_field hlink hncl
          sig_perm_blocks CF.no_sig_fold_collision k tx htx hk hin (hout hk) i hdi hbr hx0⟩⟩
    · exact ⟨k, tx, j0, jd, jsel, htx, hqi, hj0s, hjsd, Or.inr (Or.inl ⟨a, o, mc, hk, hbr,
        Specie.Block.LaneSelection.digest_at_chosen_v2 (hgt := hdr.height) (hda := hda) C.block CF.no_lock_fold_collision Q H same_hash hdom tx a o
          mc hk i hdi hbr hq hj0s hjsd hw hmc ha hn1 hn2⟩)⟩
    · exact ⟨k, tx, j0, jd, jsel, htx, hqi, hj0s, hjsd, Or.inr (Or.inr ⟨cid, pr, hk, hbr,
        Specie.Block.LaneSelection.digest_at_chosen_v3 (hgt := hdr.height) (hda := hda) C.block CF.no_lock_fold_collision Q H same_hash hdom tx cid
          pr hk i hdi hbr hq hj0s hjsd hw hcid hn1 hn2⟩)⟩

  ·
    intro i h2
    have hdi : i < (delRows t (t.T - 1)).length := lt_of_lt_of_le h2 hlen
    obtain ⟨k, tx, j0, jd, jsel, htx, hqi, hj0s, hjsd, hbranch⟩ := LP i hdi
    have hq : (delRows t (t.T - 1))[i] = jsel * h := by
      rw [List.getElem?_eq_getElem hdi] at hqi; exact Option.some.inj hqi
    have M := C.block
    have h2le := M.layout.two_le
    have hmod : Specie.Block.LaneSelection.laneFn M i % h = 0 :=
      (Specie.Block.LaneSelection.shapeAtLane_of_chosen M i hdi).choose_spec.choose_spec.2.2.1
    have hbnd : Specie.Block.LaneSelection.laneFn M i + h ≤ segs * h :=
      (Specie.Block.LaneSelection.shapeAtLane_of_chosen M i hdi).choose_spec.choose_spec.2.2.2
    have hdc : Specie.Block.LaneSelection.laneFn M i / h * h = Specie.Block.LaneSelection.laneFn M i :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
    have hje : (Specie.Block.LaneSelection.laneFn M i / h + 1) * h ≤ segs * h := by
      have : (Specie.Block.LaneSelection.laneFn M i / h + 1) * h = Specie.Block.LaneSelection.laneFn M i / h * h + h := by ring
      omega
    obtain ⟨hin, hout⟩ := N.tx_nonempty k tx htx
    have hnvi := hnv i h2
    rcases hbranch with ⟨hk, hbr, hx0⟩ | ⟨a, o, mc, hk, hbr, hx0, hw, hmc, ha, hn1, hn2⟩
      | ⟨cid, pr, hk, hbr, hx0, hw, hcid, hn1, hn2⟩
    ·
      have hsb1 := hbr.j0_pos; have hsb2 := hbr.j0_le; have hsb3 := hbr.jd_lt
      obtain ⟨hcin, hcout, hpin, hpout⟩ :=
        Specie.Machines.DigestStructural.spend_positions M (Specie.Machines.RailsLift.txidx_of_M M) H same_hash body hlink hncl k tx
          htx hk hin (hout hk) hbr hje hx0
      have hjsh : (jsel + 1) * h ≤ segs * h :=
        le_trans (Nat.mul_le_mul_right h (by omega : jsel + 1 ≤ Specie.Block.LaneSelection.laneFn M i / h + 1)) hje
      have sigf := Specie.Machines.SigLift.sigfacts_of_M M C.batchLayout C.authLayout
      obtain ⟨-, -, -, -, -, -, -, -, hleaf, -, -⟩ :=
        Specie.Machines.TxToState.v1_delete_to_state M C.h3 (Specie.Machines.RailsLift.rp_of_M M) (AuthModP.perm_rprev M)
          (Specie.Machines.OpDigestLift.odsat_of_M M) (AuthModP.perm_op M) (Specie.Machines.PlacementLift.placement_of_M M)
          (Specie.Machines.RailsLift.txidx_of_M M) (perm_blk C) (Specie.Machines.SigLift.sig_of_M M sigf) (Specie.Machines.SigLift.msd_of_M M sigf)
          (Specie.Machines.SigLift.ap_of_M M sigf) C.batchLayout C.authLayout
          (Specie.Machines.SigPermLiftRaw.rsd_perm_of_blocks M.canon sig_perm_blocks)
          (Specie.Machines.SigPermLiftRaw.msd_perm_of_blocks M.canon sig_perm_blocks)
          (Specie.Machines.SigPermLiftRaw.ap_perm_of_blocks M.canon sig_perm_blocks) CF.no_sig_fold_collision hbr
          hje jsel hj0s hjsd
      obtain ⟨inp, hinp, hpb, hown⟩ :=
        Specie.Block.TxIndexLink.owner_at_selected M H same_hash body hncc k tx htx hj0s hjsd hcin
          (fun q hq => (hpin q hq).2) hleaf hjsh
      have hroot : rootAt t ((groupRows t t.T)[i]) = inp.coin.owner := by
        have hpp := (Specie.Machines.SigState.position_paired (Specie.Machines.SigState.blkSat M) (perm_blk C) hS SLy FR BM
          CF.no_sig_fold_collision hT1).2 i hdi h2
        rw [hpp.1, hq]; exact hown
      have hdigeq := digest_chain_derived_v1 (hlast := hlast) (hda := hda) Q H C same_hash hdom body W no_out_commit_field hlink
        hncl sig_perm_blocks CF.no_sig_fold_collision k tx htx hk hin (hout hk) i hdi hbr hx0
      refine ⟨k, jsel - j0, tx, inp, j0, jd, jsel, htx, hinp, rfl, hpb, hqi, hj0s, hjsd, hroot,
        Or.inl ⟨hk, hbr, ?_⟩⟩
      rw [← hdigeq, ← hroot]; exact hnvi
    ·
      have hsb1 := hbr.j0_pos; have hsb2 := hbr.j0_le; have hsb3 := hbr.jd_lt
      obtain ⟨hcin, -, hrin, -, -, -, -⟩ :=
        Specie.Machines.DigestStructural.lock_positions M (Specie.Machines.RailsLift.txidx_of_M M) C.h3 (Specie.Machines.OpDigestLift.odsat_of_M M) H
          same_hash body hlink hncl CF.no_lock_right_collision k tx htx a o mc hk hin hbr hje hx0
      have hjsh : (jsel + 1) * h ≤ segs * h :=
        le_trans (Nat.mul_le_mul_right h (by omega : jsel + 1 ≤ Specie.Block.LaneSelection.laneFn M i / h + 1)) hje
      have sigf := Specie.Machines.SigLift.sigfacts_of_M M C.batchLayout C.authLayout
      have hleaf := Specie.Block.TxIndexLink.lock_rb M C.h3 (Specie.Machines.RailsLift.rp_of_M M) (AuthModP.perm_rprev M)
        (Specie.Machines.OpDigestLift.odsat_of_M M) (AuthModP.perm_op M) (Specie.Machines.PlacementLift.placement_of_M M)
        (Specie.Machines.RailsLift.txidx_of_M M) (perm_blk C) (Specie.Machines.SigLift.sig_of_M M sigf) (Specie.Machines.SigLift.msd_of_M M sigf)
        (Specie.Machines.SigLift.ap_of_M M sigf) C.batchLayout C.authLayout
        (Specie.Machines.SigPermLiftRaw.rsd_perm_of_blocks M.canon sig_perm_blocks)
        (Specie.Machines.SigPermLiftRaw.msd_perm_of_blocks M.canon sig_perm_blocks)
        (Specie.Machines.SigPermLiftRaw.ap_perm_of_blocks M.canon sig_perm_blocks) CF.no_sig_fold_collision
        CF.no_lock_fold_collision hbr hje jsel hj0s (by omega)
      obtain ⟨inp, hinp, hpb, hown⟩ :=
        Specie.Block.TxIndexLink.owner_at_selected M H same_hash body hncc k tx htx hj0s hjsd hcin hrin hleaf hjsh
      have hroot : rootAt t ((groupRows t t.T)[i]) = inp.coin.owner := by
        have hpp := (Specie.Machines.SigState.position_paired (Specie.Machines.SigState.blkSat M) (perm_blk C) hS SLy FR BM
          CF.no_sig_fold_collision hT1).2 i hdi h2
        rw [hpp.1, hq]; exact hown
      have hdigeq := Specie.Block.LaneSelection.digest_at_chosen_v2 (hgt := hdr.height) (hda := hda) M CF.no_lock_fold_collision Q H same_hash hdom
        tx a o mc hk i hdi hbr hq hj0s hjsd hw hmc ha hn1 hn2
      refine ⟨k, jsel - j0, tx, inp, j0, jd, jsel, htx, hinp, rfl, hpb, hqi, hj0s, hjsd, hroot,
        Or.inr (Or.inl ⟨a, o, mc, hk, hbr, ?_⟩)⟩
      rw [← hdigeq, ← hroot]; exact hnvi
    ·
      have hsb1 := hbr.j0_pos; have hsb2 := hbr.j0_le; have hsb3 := hbr.jd_lt
      obtain ⟨hcin, -, hrin, -, -⟩ :=
        Specie.Machines.DigestStructural.register_positions M (Specie.Machines.RailsLift.txidx_of_M M) C.h3
          (Specie.Machines.OpDigestLift.odsat_of_M M) H same_hash body hlink hncl CF.no_reg_right_collision k tx htx
          cid pr hk hin hbr hje hx0
      have hjsh : (jsel + 1) * h ≤ segs * h :=
        le_trans (Nat.mul_le_mul_right h (by omega : jsel + 1 ≤ Specie.Block.LaneSelection.laneFn M i / h + 1)) hje
      have sigf := Specie.Machines.SigLift.sigfacts_of_M M C.batchLayout C.authLayout
      have hleaf := Specie.Block.TxIndexLink.reg_rb M C.h3 (Specie.Machines.RailsLift.rp_of_M M) (AuthModP.perm_rprev M)
        (Specie.Machines.OpDigestLift.odsat_of_M M) (AuthModP.perm_op M) (Specie.Machines.PlacementLift.placement_of_M M)
        (Specie.Machines.RailsLift.txidx_of_M M) (perm_blk C) (Specie.Machines.SigLift.sig_of_M M sigf) (Specie.Machines.SigLift.msd_of_M M sigf)
        (Specie.Machines.SigLift.ap_of_M M sigf) C.batchLayout C.authLayout
        (Specie.Machines.SigPermLiftRaw.rsd_perm_of_blocks M.canon sig_perm_blocks)
        (Specie.Machines.SigPermLiftRaw.msd_perm_of_blocks M.canon sig_perm_blocks)
        (Specie.Machines.SigPermLiftRaw.ap_perm_of_blocks M.canon sig_perm_blocks) CF.no_sig_fold_collision
        CF.no_lock_fold_collision hbr hje jsel hj0s (by omega)
      obtain ⟨inp, hinp, hpb, hown⟩ :=
        Specie.Block.TxIndexLink.owner_at_selected M H same_hash body hncc k tx htx hj0s hjsd hcin hrin hleaf hjsh
      have hroot : rootAt t ((groupRows t t.T)[i]) = inp.coin.owner := by
        have hpp := (Specie.Machines.SigState.position_paired (Specie.Machines.SigState.blkSat M) (perm_blk C) hS SLy FR BM
          CF.no_sig_fold_collision hT1).2 i hdi h2
        rw [hpp.1, hq]; exact hown
      have hdigeq := Specie.Block.LaneSelection.digest_at_chosen_v3 (hgt := hdr.height) (hda := hda) M CF.no_lock_fold_collision Q H same_hash hdom
        tx cid pr hk i hdi hbr hq hj0s hjsd hw hcid hn1 hn2
      refine ⟨k, jsel - j0, tx, inp, j0, jd, jsel, htx, hinp, rfl, hpb, hqi, hj0s, hjsd, hroot,
        Or.inr (Or.inr ⟨cid, pr, hk, hbr, ?_⟩)⟩
      rw [← hdigeq, ← hroot]; exact hnvi



open Specie.Block.BlockComposition in
/-- Block validity from ring-path, maturation events and the retained ring invariant. -/
theorem validBlock_from_ring_and_mat_events {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}
    {bhdr : Premises.Header}
    (Q : Params) (H : Prim) (headerId : Protocol.Header → Word)
    (base : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release))
    (PoWValid : Protocol.Header → Prop)
    (BridgeStep : Bridge → List (Tx Specie.Protocol.SigVerifyInst.SigWitness) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM Bridge) (st : State) (hdr : Protocol.Header)
    (body : Body Specie.Protocol.SigVerifyInst.SigWitness) (bridge' : Bridge)
    (C : ComponentProofs t segs h n E PZ bhdr hdr ctx.parent.stateRoot)
    (N : NativeChecks Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerId (decodeCheckedWire base)
      PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 PZ) BridgeStep bridgeRoot
      ReleaseAccepted ctx hdr body)
    (NB : NativeBridge BridgeStep bridgeRoot ReleaseAccepted ctx hdr body bridge')
    (V : ValidParent Q H headerId (Specie.Machines.DecodeRefinement.decodeCheckedBody base) (RingModel.ringRootM 7 PZ)
      bridgeRoot ctx st hdr)
    (F : ProtocolFormulas H)
    (hsegs2 : 2 ≤ segs) (hcap : Q.CAPACITY = 1073741824)
    (hamax : Q.A_MAX = 4294967295) (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32)
    (hfloor : Q.FLOOR = 21000) (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (hregfee : Q.REGISTRATION_FEE = 210000) (hmaxcb : Q.MAXCB = 2)
    (coins : RingCoins)
    (inv : RingInv H coins ctx.ring)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (MC : Specie.Machines.WotsChecksum.ChecksumMod t)
    (MP : Specie.Machines.WotsPacking.PackingMod t) (MS : Specie.Machines.WotsSponge.SpongeMod t) (MF : Specie.Machines.WotsEndsFold.EndsFoldMod t)
    (MK : Specie.Machines.WotsChainEndpoint.KpwMod t) (Bk : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t)
    (G : ∀ g, g < n → Specie.Machines.WotsChecksum.GroupLayout t (g * 256))
    (SL : ∀ g, g < n → Specie.Machines.WotsSponge.SpongeLayout t (g * 256))
    (WL : ∀ g, g < n → ∀ j, j < 16 → Specie.Machines.WotsPacking.WordLayout t (g * 256 + 8 * j))
    (hchidx : ∀ g, g < n → ∀ k, k ≤ 132 → t.pp (g * 256 + k) 43 = (k : Int))
    (signed : Word → Word → Prop) (same_hash : H.P = PZ)
    (same_txMessage : H.txMessage = Specie.Machines.MsgLane.txMessage E PZ)
    (tree_is_merkle : ∀ s : State, H.treeRoot s = Specie.Machines.Merkle.merkle PZ 30 s)
    (no_leaf_field : Specie.Machines.LeafConversion.NoLeafFieldCollision t H body)
    (no_commit_field : Specie.Machines.CommitConversion.NoCommitFieldCollision t H h segs body)
    (no_out_commit_field : Specie.Machines.CommitConversion.NoOutCommitFieldCollision t H h segs body)
    (Mat : Specie.Block.RingMaterialization.MaturedMaterialized body ctx.ring hdr.height)
    (no_zero_commit : ∀ (k : Nat) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness), body.txs[k]? = some tx →
      ∀ inp ∈ tx.inputs, commit H inp.coin ≠ ZERO)
    (no_zero_release : ∀ r ∈ body.releases, commit H (releaseCoin H r) ≠ ZERO)
    (no_zero_output : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ o ∈ tx.outputs, commit H o.coin ≠ ZERO)
    (no_zero_coinbase : ∀ c ∈ body.coinbase, commit H c ≠ ZERO)
    (no_zero_mint : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ a cid mc, tx.kind = .lock a cid mc → mc ≠ ZERO)
    (sig_perm_blocks : Specie.Machines.SigPermLiftRaw.SigPermBlocks t)
    (no_forgery : ¬ SigForgery t (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) (Specie.Protocol.SigVerifyInst.sigAt t) signed body)
    (NI : ¬ InnerFoldEvent C.block)
    (hsalt : ∀ (k : Nat) (c : Coin), body.coinbase[k]? = some c → ∀ i, Canon (c.salt i))
    (hst : Specie.Block.PathConversion.StateCanon st)
    (RA : NoCbFieldEvents t H h segs body)
    (NE : NoCollisionEvents (hgt := hdr.height) t E Q H h segs st body)
    (RE : Specie.Block.RingPathEvents.RingPathEvidence t hdr ctx.parent.ringRoot ctx.ring
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))))
    (NM : ¬ Specie.Block.MatEvents.MatEvent t H h segs (coins (RingModel.slotOf 7 hdr.height)))
    (HC : Specie.Block.RingCoinsCanon.CoinsCanon coins)

    (hffee : Q.F_FEE = 2)
    :
    ValidBlock Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerId
      (Specie.Machines.DecodeRefinement.decodeCheckedBody base) PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7)
      (RingModel.ringRootM 7 PZ) BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body
      (Specie.Protocol.ExecLink.nextState H st body)
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
    ∧ RingInv H (coinsNext 7 coins hdr.height body.coinbase)
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))
    ∧ Specie.Block.RingCoinsCanon.CoinsCanon (coinsNext 7 coins hdr.height body.coinbase)
    ∧ (∀ i, i < (delRows t (t.T - 1)).length →
        ∃ (k : Nat) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) (j0 jd jsel : Nat),
          body.txs[k]? = some tx
          ∧ (delRows t (t.T - 1))[i]? = some (jsel * h) ∧ j0 ≤ jsel ∧ jsel ≤ jd
          ∧ ((tx.kind = .spend ∧ V1.ShapeV1 t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ word t ((Specie.Block.LaneSelection.laneSelOfAir C.block).lane i + 2) 2989
                  = dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
                      (Specie.Machines.DigestStructural.traceExp t h j0)))
            ∨ (∃ a o mc, tx.kind = .lock a o mc
                ∧ Specie.Machines.TxParse.Shape t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ word t ((Specie.Block.LaneSelection.laneSelOfAir C.block).lane i + 2) 2989
                  = dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead
                      (Specie.Machines.DigestStructural.withCid tx (word t (Specie.Block.LaneSelection.laneFn C.block i + 1) 12))
                      (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0)))
            ∨ (∃ cid pr, tx.kind = .register cid pr
                ∧ V3.ShapeV3 t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ word t ((Specie.Block.LaneSelection.laneSelOfAir C.block).lane i + 2) 2989
                  = dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
                      (Specie.Machines.DigestStructural.traceExp t h j0)))))
    ∧ ∀ i (h2 : i < (groupRows t t.T).length),
        ∃ (k p : Nat) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) (inp : Input Specie.Protocol.SigVerifyInst.SigWitness)
          (j0 jd jsel : Nat),
          body.txs[k]? = some tx
          ∧ tx.inputs[p]? = some inp ∧ p = jsel - j0 ∧ p < tx.inputs.length
          ∧ (delRows t (t.T - 1))[i]? = some (jsel * h) ∧ j0 ≤ jsel ∧ jsel ≤ jd
          ∧ rootAt t ((groupRows t t.T)[i]) = inp.coin.owner
          ∧ ((tx.kind = Protocol.Kind.spend ∧ V1.ShapeV1 t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ Specie.Protocol.SigVerifyInst.NativeVerify PZ E inp.coin.owner
                    (dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
                      (Specie.Machines.DigestStructural.traceExp t h j0))) (Specie.Protocol.SigVerifyInst.sigAt t i))
            ∨ (∃ a o mc, tx.kind = .lock a o mc
                ∧ Specie.Machines.TxParse.Shape t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ Specie.Protocol.SigVerifyInst.NativeVerify PZ E inp.coin.owner
                    (dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead
                      (Specie.Machines.DigestStructural.withCid tx (word t (Specie.Block.LaneSelection.laneFn C.block i + 1) 12))
                      (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0)))
                    (Specie.Protocol.SigVerifyInst.sigAt t i))
            ∨ (∃ cid pr, tx.kind = .register cid pr
                ∧ V3.ShapeV3 t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ Specie.Protocol.SigVerifyInst.NativeVerify PZ E inp.coin.owner
                    (dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
                      (Specie.Machines.DigestStructural.traceExp t h j0))) (Specie.Protocol.SigVerifyInst.sigAt t i))) := by
  have hsegs : 0 < segs := by omega
  have S : Specie.Machines.SigLiftCore.SigFacts t := Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout
  have hS : SigSat t := Specie.Machines.SigLift.sig_of_M C.block S
  have hMsd : MsdSat t := Specie.Machines.SigLift.msd_of_M C.block S
  have FR : RsdPermFaithful t PZ := Specie.Machines.SigPermLiftRaw.rsd_perm_of_blocks C.block.canon sig_perm_blocks
  have FM : MsdPermFaithful t PZ := Specie.Machines.SigPermLiftRaw.msd_perm_of_blocks C.block.canon sig_perm_blocks
  have BM : BatchMsgs t PZ (msgOfGroup t) := batchMsgs_derived FM hMsd C.batchLayout
  have SLy : SigLayout t ((n - 1) * 256 + 148) := sigLayout_derived hMsd C.batchLayout
  have hnc : ¬ SigFoldCollision t PZ (msgOfGroup t) :=
    no_sig_fold_of_no_events C.block.canon NE.owner_fold NE.msg_fold
  have hT : 0 < t.T := Nat.lt_of_le_of_lt (Nat.zero_le _) C.block.hpad
  have hlen : (groupRows t t.T).length ≤ (delRows t (t.T - 1)).length := by
    have hp := Specie.Machines.SigState.position_paired (Specie.Machines.SigState.blkSat C.block) (Specie.Block.BlockComposition.perm_blk C)
      hS SLy FR BM hnc hT
    omega
  have RC : Specie.Block.RegRelConversion.RegChainDerived Q H body := fun k tx hk => N.register_chain k tx hk
  have N' : NativeChecks Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerId
      (Specie.Machines.DecodeRefinement.decodeCheckedBody base) PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7)
      (RingModel.ringRootM 7 PZ) BridgeStep bridgeRoot ReleaseAccepted ctx hdr body :=
    { N with parses := parses_body_of_wire N.parses }
  have CBR := cbRanges_of_decode (b := body) N.parses (cbDecoded_of_parses hsalt)
  have RW' : RingWelds t PZ hdr ctx.parent.ringRoot ctx.ring
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) :=
    Specie.Block.RingPathEvents.ringWelds_of_evidence C.block.canon
      (Specie.Block.RingPathEvents.ringMap_canon same_hash inv)
      (Specie.Block.RingPathEvents.ringNextMap_canon same_hash inv 7 hdr.height body.coinbase) RE
  have Rm' : MatAssumptions t PZ H h segs (coins (RingModel.slotOf 7 hdr.height)) :=
    Specie.Block.MatEvents.matAssumptions_of_no_event C.block.canon same_hash
      (Specie.Block.RingCoinsCanon.popped_bounds HC 7 hdr.height) NM
  have hvb := validBlock_and_digests_from_field_events (hlast := hlast) (hda := hda)
    Q H headerId base PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C N NB V F
    RW' hsegs hsegs2 hcap hamax hmaxio hfloor hdom hregfee hmaxcb coins Rm' inv ME MC MP MS MF MK Bk G
    SL WL hchidx signed same_hash same_txMessage tree_is_merkle no_leaf_field no_commit_field
    no_out_commit_field Mat no_zero_commit no_zero_release no_zero_output no_zero_coinbase no_zero_mint
    sig_perm_blocks no_forgery hS SLy FR BM NI hlen hsalt RC hst RA NE hffee
  exact ⟨hvb.1, hvb.2.1,
    Specie.Block.RingCoinsCanon.coinsCanon_coinsNext HC 7 (Specie.Block.RingCoinsCanon.cbBounds_of_cbRanges CBR),
    hvb.2.2.1, hvb.2.2.2⟩


end Specie.Block.BlockFromFieldEvents
