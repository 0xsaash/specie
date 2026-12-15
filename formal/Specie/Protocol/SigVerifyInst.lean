import Specie.Machines.WotsChainEndpoint
import Specie.Machines.WotsToRoot
import Specie.Machines.WotsSponge
import Specie.Machines.MsgConnection
import Specie.Machines.IndexWalk
import Specie.Machines.DigitExtraction
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
A concrete signature predicate for the protocol's WOTS/XMSS signatures, read off the trace.

`SigVerify` and `Sig` are free parameters of `ValidBlock`. This file gives a concrete witness
(`SigWitness`) and predicate (`VerifyReconstructed`) and proves that the trace's own witness
satisfies it. The witness carries its own sixteen packed words, and the chain endpoints are
computed from the signature elements rather than supplied, so the predicate is not vacuous.
A second predicate, `NativeVerify`, models the native verifier over the transaction digest seed;
`native_of_digest_equality` connects the two. Nothing here claims one-wayness, collision
resistance or Winternitz hardness.
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Protocol.SigVerifyInst

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.SigState

/-- A signature: chain elements, key-pair seed, authentication path, leaf index, words, digits. -/
structure SigWitness where
  words : List Int
  digits : Nat → Int
  sigma : Nat → Word
  kp : Fin 5 → Int
  sibs : Fin 16 → Word
  kpx : Fin 4 → Int
  leafIndex : Int

/-- The computed endpoint of chain `i`, run from its digit up to `L = 3` under one key-pair seed. -/
def endsOf (P : Word → Word → Word) (s : SigWitness) (i : Nat) : Word :=
  Specie.Machines.WotsChainEndpoint.chainFrom P (Specie.Machines.WotsChainEndpoint.chainTweakOf s.kp (i : Int)) (s.digits i) (s.sigma i)

/-- The ordered fold of the computed endpoints, in chain-index order. -/
def efoldOf (P : Word → Word → Word) (s : SigWitness) : Nat → Word
  | 0 => endsOf P s 0
  | k + 1 => P (efoldOf P s k) (endsOf P s (k + 1))

/-- Intermediate verifier over the in-circuit message digest of the witness's own words. -/
def VerifyReconstructed (P : Word → Word → Word) (root msgDigest : Word) (s : SigWitness) : Prop :=
  (s.words.map Specie.Machines.MsgLane.single).foldl P ZERO = msgDigest
  ∧ s.words = (List.range 16).map (fun j => Specie.Machines.WotsPacking.pk s.digits (8 * j) 8)
  ∧ (∀ i, i < 133 → 0 ≤ s.digits i ∧ s.digits i ≤ 3)
  ∧ Specie.Machines.WotsChecksum.psum s.digits 133 = 384
  ∧ (0 ≤ s.leafIndex ∧ s.leafIndex < 2 ^ 16)
  ∧ root = xnode P s.kpx (P (efoldOf P s 132) (Specie.Machines.WotsChainEndpoint.pkTweakOf s.kp))
              (fun k => if h : k < 16 then s.sibs ⟨k, h⟩ else ZERO)
              (Specie.Machines.IndexWalk.bitOf s.leafIndex) (Specie.Machines.IndexWalk.idxOf s.leafIndex) 16

variable {t : Trace} {P : Word → Word → Word} {n : Nat}

/-- The signature witness the trace carries for the group at `base`. -/
def witnessAt (t : Trace) (base : Nat) : SigWitness where
  words := Specie.Machines.MsgConnection.batchWords t base
  digits := fun i => Specie.Machines.WotsPacking.dgt t (base + i)
  sigma := fun i => word t (base + i) c_MB_A0
  kp := Specie.Machines.WotsChainEndpoint.kpOf t base
  sibs := fun k => apSibs t (base + 133) k.val
  kpx := apKp t (base + 133)
  leafIndex := t.main (base + 133) c_XM_GIDX

/-- The computed endpoint equals the trace's endpoint column on every chain row. -/
theorem endsOf_eq (hp : Nat.Prime 2130706433) (Cc : Specie.Machines.LiftCore.CanonCells t)
    (C : Specie.Machines.MsgLaneLift.LaneCanon t) (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (MK : Specie.Machines.WotsChainEndpoint.KpwMod t)
    (B : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t) {base : Nat} (G : Specie.Machines.WotsChecksum.GroupLayout t base)
    (hchidx : ∀ i, i ≤ 132 → t.pp (base + i) 43 = (i : Int)) :
    ∀ i, i ≤ 132 → endsOf PZ (witnessAt t base) i = word t (base + i) c_MB_E := by
  have hrows := G.rows; simp only [Specie.Machines.WotsChecksum.LAST_CHAIN] at hrows
  intro i hi
  have htw : Specie.Machines.WotsPermLiftRaw.chainTweak t (base + i)
      = Specie.Machines.WotsChainEndpoint.chainTweakOf (Specie.Machines.WotsChainEndpoint.kpOf t base) (i : Int) := by
    funext step; exact Specie.Machines.WotsChainEndpoint.chainTweak_eq C MK G hchidx i hi step
  simp only [endsOf, witnessAt, ← htw]
  have hd : Specie.Machines.WotsPacking.dgt t (base + i) = Specie.Machines.WotsPermLiftRaw.digit t (base + i) := by
    simp only [Specie.Machines.WotsPacking.dgt, Specie.Machines.WotsEndpoint.digit, Specie.Machines.WotsPermLiftRaw.digit]
  rw [hd]
  exact (Specie.Machines.WotsChainEndpoint.endpoint_is_chain hp Cc C ME B (base + i) (by omega)).symm

/-- The witness's endpoint fold equals `WotsEndsFold.efold`. -/
theorem efoldOf_eq (hp : Nat.Prime 2130706433) (Cc : Specie.Machines.LiftCore.CanonCells t)
    (C : Specie.Machines.MsgLaneLift.LaneCanon t) (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (MK : Specie.Machines.WotsChainEndpoint.KpwMod t)
    (B : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t) {base : Nat} (G : Specie.Machines.WotsChecksum.GroupLayout t base)
    (hchidx : ∀ i, i ≤ 132 → t.pp (base + i) 43 = (i : Int)) :
    ∀ k, k ≤ 132 → efoldOf PZ (witnessAt t base) k = Specie.Machines.WotsEndsFold.efold t base k := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa [efoldOf, Specie.Machines.WotsEndsFold.efold] using endsOf_eq hp Cc C ME MK B G hchidx 0 (by omega)
  | succ k ih =>
    intro hk
    have he := endsOf_eq hp Cc C ME MK B G hchidx (k + 1) hk
    rw [show base + (k + 1) = base + k + 1 from by omega] at he
    simp only [efoldOf, Specie.Machines.WotsEndsFold.efold, ih (by omega), he]

/-- The predicate holds of the trace's own witness at each group. -/
theorem verify_of_trace (hp : Nat.Prime 2130706433)
    (hs : ApSat t) (AL : AuthLayout t n) (BL : BatchLayout t n) (hM : MsdSat t)
    (FA : ApPermFaithful t P) (hPZ : P = PZ)
    (Cc : Specie.Machines.LiftCore.CanonCells t) (C : Specie.Machines.MsgLaneLift.LaneCanon t)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (MC : Specie.Machines.WotsChecksum.ChecksumMod t)
    (MP : Specie.Machines.WotsPacking.PackingMod t) (MS : Specie.Machines.WotsSponge.SpongeMod t) (MF : Specie.Machines.WotsEndsFold.EndsFoldMod t)
    (MK : Specie.Machines.WotsChainEndpoint.KpwMod t) (B : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t)
    (G : ∀ g, g < n → Specie.Machines.WotsChecksum.GroupLayout t (g * 256))
    (SL : ∀ g, g < n → Specie.Machines.WotsSponge.SpongeLayout t (g * 256))
    (WL : ∀ g, g < n → ∀ j, j < 16 → Specie.Machines.WotsPacking.WordLayout t (g * 256 + 8 * j))
    (hchidx : ∀ g, g < n → ∀ k, k ≤ 132 → t.pp (g * 256 + k) 43 = (k : Int))
    (i : Nat) (hi : i < (groupRows t t.T).length) :
    ∃ base, (groupRows t t.T)[i] = base + 148
      ∧ VerifyReconstructed P (rootAt t ((groupRows t t.T)[i])) (msgOfGroup t ((groupRows t t.T)[i]))
          (witnessAt t base) := by
  obtain ⟨gi, hgi, hq⟩ := Specie.Machines.IndexWalk.group_of_position hM BL i hi
  refine ⟨gi * 256, by rw [hq], ?_⟩
  set base := gi * 256 with hbase256
  have hbase : (groupRows t t.T)[i] = base + 148 := by rw [hq]
  have G := G gi hgi
  have SL := SL gi hgi
  have WL := WL gi hgi
  have hchidx := hchidx gi hgi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have hb := Specie.Machines.MsgConnection.batch_fold t base
    have hm := Specie.Machines.WotsSponge.msp_out_is_sponge Cc C MS B SL
    show (((witnessAt t base).words).map Specie.Machines.MsgLane.single).foldl P ZERO = _
    simp only [witnessAt, msgOfGroup, hbase, hPZ]
    rw [show base + 148 - 21 = base + 127 from by omega, hm, hb]
  ·
    show Specie.Machines.MsgConnection.batchWords t base = _
    simp only [Specie.Machines.MsgConnection.batchWords, witnessAt]
    refine List.map_congr_left (fun j hj => ?_)
    have hj16 : j < 16 := by simpa using List.mem_range.mp hj
    rw [Specie.Machines.WotsPacking.word_packed hp C ME MP (WL j hj16)]
    exact Specie.Machines.WotsPacking.pk_shift _ base (8 * j) 8
  ·
    intro k hk
    have hrows := G.rows; simp only [Specie.Machines.WotsChecksum.LAST_CHAIN] at hrows
    exact Specie.Machines.WotsPacking.dgt_bounds hp C ME (show base + k < t.T by omega)
  ·
    have := Specie.Machines.WotsChecksum.checksum_total hp C ME MC G
    first | exact this | simpa [witnessAt, Specie.Machines.WotsChecksum.dg, Specie.Machines.WotsPacking.dgt, Specie.Machines.WotsEndpoint.digit] using this
  ·
    have hw := Specie.Machines.IndexWalk.walk_of_air hs AL BL gi hgi
    simp only [witnessAt]
    exact hw.1
  ·
    have hr := Specie.Machines.WotsToRoot.root_is_xmss_of_ordered_pk hs AL BL hM FA Cc C MF B i hi hbase G
    have hpk := Specie.Machines.WotsChainEndpoint.pkTweak_eq C MK G
    have hef := efoldOf_eq hp Cc C ME MK B G hchidx 132 (by norm_num)
    have hw := Specie.Machines.IndexWalk.walk_of_air hs AL BL gi hgi
    rw [hr, hPZ, hef]
    simp only [witnessAt]
    rw [← hpk]
    exact Specie.Machines.IndexWalk.xnode_congr _ _ _ _ _ _ _ _ _ 16
      (fun k hk => by simp only [dif_pos hk])
      (fun k hk => hw.2.1 k hk) (fun k hk => hw.2.2 k hk)

/-- The carried digits equal the protocol's extraction from the witness's words. -/
theorem verify_digits_extracted {root msgDigest : Word} {s : SigWitness} (h : VerifyReconstructed P root msgDigest s) :
    ∀ i, i < 133 → s.digits i = Specie.Machines.DigitExtraction.digitsOf s.words i :=
  Specie.Machines.DigitExtraction.digits_are_extracted h.2.1 h.2.2.1 h.2.2.2.1

/-- The signature's field data is canonical: bounded leaf index and `u32` limbs. -/
structure WellFormed (s : SigWitness) : Prop where
  sigma : ∀ i, i < 133 → ∀ j, Specie.Machines.FieldCollision.Canon (s.sigma i j)
  sibs : ∀ k : Fin 16, ∀ j, Specie.Machines.FieldCollision.Canon (s.sibs k j)
  kp : ∀ j, Specie.Machines.FieldCollision.Canon (s.kp j)
  kpx : ∀ j, Specie.Machines.FieldCollision.Canon (s.kpx j)
  words : ∀ w ∈ s.words, Specie.Machines.FieldCollision.Canon w

/-- The protocol verifier over the transaction digest seed, as `xmss_sig::verify` runs it. -/
def NativeVerify (P : Word → Word → Word) (E : Word → Specie.Machines.MsgLane.Lanes) (root seed : Word)
    (s : SigWitness) : Prop :=
  WellFormed s
  ∧ s.words = Specie.Machines.MsgConnection.txWords E seed
  ∧ (∀ i, i < 133 → s.digits i = Specie.Machines.DigitExtraction.digitsOf s.words i)
  ∧ (0 ≤ s.leafIndex ∧ s.leafIndex < 2 ^ 16)
  ∧ root = xnode P s.kpx (P (efoldOf P s 132) (Specie.Machines.WotsChainEndpoint.pkTweakOf s.kp))
              (fun k => if h : k < 16 then s.sibs ⟨k, h⟩ else ZERO)
              (Specie.Machines.IndexWalk.bitOf s.leafIndex) (Specie.Machines.IndexWalk.idxOf s.leafIndex) 16

/-- Reconstructed verification gives native verification when words match the seed expansion. -/
theorem native_of_reconstructed {E : Word → Specie.Machines.MsgLane.Lanes} {root msgDigest seed : Word} {s : SigWitness}
    (hwf : WellFormed s) (hv : VerifyReconstructed P root msgDigest s)
    (hwords : s.words = Specie.Machines.MsgConnection.txWords E seed) :
    NativeVerify P E root seed s :=
  ⟨hwf, hwords, verify_digits_extracted hv, hv.2.2.2.2.1, hv.2.2.2.2.2⟩

/-- The trace's own witness is well formed, from cell canonicity. -/
theorem wellFormed_witnessAt (hp : Nat.Prime 2130706433) (C : Specie.Machines.MsgLaneLift.LaneCanon t)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (MP : Specie.Machines.WotsPacking.PackingMod t) {base : Nat}
    (WL : ∀ j, j < 16 → Specie.Machines.WotsPacking.WordLayout t (base + 8 * j)) :
    WellFormed (witnessAt t base) where
  sigma := fun i _ j => C.main (base + i) (c_MB_A0 + j.val)
  sibs := fun k j => C.main (base + 133 + k.val) (c_XM_SIB + j.val)
  kp := fun j => C.main base _
  kpx := fun j => C.main (base + 133) (c_XM_KPX + j.val)
  words := Specie.Machines.MsgConnection.batchWords_canon hp C ME MP WL


/-- A delete row's message is `txMessage` of its lane's digest accumulator. -/
theorem msgAt_is_txMessage {E : Word → Specie.Machines.MsgLane.Lanes} {segs h : Nat}
    (hb : BlkSat t) (hlane : SatAll t Specie.Machines.MsgLane.laneGates) (L : Specie.Layout.Layout segs h t.pp)
    (Ex : Specie.Machines.MsgLane.ExpandFaithful t E) (Mf : Specie.Machines.MsgLane.MFoldFaithful t P) (h19 : 19 ≤ h)
    (s : Nat) (hsh : s % h = 0) (hreal : s + h ≤ segs * h) (hT : segs * h ≤ t.T)
    (hslo : ∀ j, j ≤ 16 → t.main (s + 2 + j) c_SLO_SEG = 1)
    (r0 r : Nat) (hT0 : r0 < t.T) (hrT : r < t.T)
    (hstx : t.main r0 c_STXSW = 1) (hsc0 : t.pp r0 0 = 1)
    (hr0r : r0 ≤ r) (hr0s : r0 ≤ s + 18)
    (hno_r : ∀ q, r0 < q → q ≤ r → t.main q c_STXSW * t.pp q 0 = 0)
    (hno_s : ∀ q, r0 < q → q ≤ s + 18 → t.main q c_STXSW * t.pp q 0 = 0)
    (hdel : Specie.Machines.SigState.dgate t r ≠ 0) :
    msgAt t r = Specie.Machines.MsgLane.txMessage E P (word t (s + 2) 2989) := by
  have hseam := Specie.Machines.SigState.delete_msg_is_txmsg hb r hrT hdel
  have hcr := Specie.Machines.MsgLane.txmsg_const hlane r0 hT0 hstx hsc0 r hr0r hrT hno_r
  have hcs := Specie.Machines.MsgLane.txmsg_const hlane r0 hT0 hstx hsc0 (s + 18) hr0s (by omega) hno_s
  have hlan := Specie.Machines.MsgLane.signed_message_is_tx_message L Ex Mf hlane h19 s hsh hreal hT hslo
  simp only [msgAt]
  rw [hseam, hcr, ← hcs, hlan]

/-- The group digest equals the paired transaction's message, or the outer fold collides. -/
theorem digest_equality_of_pairing {E : Word → Specie.Machines.MsgLane.Lanes} {seed : Word} {b : Nat}
    (hB : BlkSat t) (FB : BlkPermFaithful t P) (hS : SigSat t) (SLy : SigLayout t b)
    (FR : RsdPermFaithful t P) (BM : BatchMsgs t P (msgOfGroup t))
    (hnc : ¬ SigFoldCollision t P (msgOfGroup t)) (hTpos : 0 < t.T)
    (i : Nat) (hi : i < (groupRows t t.T).length)
    (hdi : i < (delRows t (t.T - 1)).length)
    (hblock : msgAt t ((delRows t (t.T - 1))[i]) = Specie.Machines.MsgLane.txMessage E P seed) :
    msgOfGroup t ((groupRows t t.T)[i]) = Specie.Machines.MsgLane.txMessage E P seed := by
  have hpair := (lists_paired hB FB hS SLy FR BM hnc hTpos).2
  have h := List.getElem_of_eq hpair (by simpa using hdi)
  rw [List.getElem_map, List.getElem_map] at h
  rw [← h]
  exact hblock

/-- `NativeVerify` against the transaction seed, or an inner message collision. -/
theorem native_of_digest_equality (hp : Nat.Prime 2130706433)
    (hs : ApSat t) (AL : AuthLayout t n) (BL : BatchLayout t n) (hM : MsdSat t)
    (FA : ApPermFaithful t P) (hPZ : P = PZ)
    (Cc : Specie.Machines.LiftCore.CanonCells t) (C : Specie.Machines.MsgLaneLift.LaneCanon t)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (MC : Specie.Machines.WotsChecksum.ChecksumMod t)
    (MP : Specie.Machines.WotsPacking.PackingMod t) (MS : Specie.Machines.WotsSponge.SpongeMod t) (MF : Specie.Machines.WotsEndsFold.EndsFoldMod t)
    (MK : Specie.Machines.WotsChainEndpoint.KpwMod t) (B : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t)
    (G : ∀ g, g < n → Specie.Machines.WotsChecksum.GroupLayout t (g * 256))
    (SL : ∀ g, g < n → Specie.Machines.WotsSponge.SpongeLayout t (g * 256))
    (WL : ∀ g, g < n → ∀ j, j < 16 → Specie.Machines.WotsPacking.WordLayout t (g * 256 + 8 * j))
    (hchidx : ∀ g, g < n → ∀ k, k ≤ 132 → t.pp (g * 256 + k) 43 = (k : Int))
    {E : Word → Specie.Machines.MsgLane.Lanes} {seed : Word}
    (i : Nat) (hi : i < (groupRows t t.T).length)
    (hdig : msgOfGroup t ((groupRows t t.T)[i]) = Specie.Machines.MsgLane.txMessage E P seed) :
    (∃ base, (groupRows t t.T)[i] = base + 148
        ∧ NativeVerify P E (rootAt t ((groupRows t t.T)[i])) seed (witnessAt t base))
      ∨ (∃ base, (groupRows t t.T)[i] = base + 148
          ∧ Specie.Machines.FoldPair.FoldsCollide P ZERO
              ((Specie.Machines.MsgConnection.batchWords t base).map Specie.Machines.MsgLane.single)
              ((Specie.Machines.MsgConnection.txWords E seed).map Specie.Machines.MsgLane.single)) := by
  obtain ⟨gi, hgi, hq⟩ := Specie.Machines.IndexWalk.group_of_position hM BL i hi
  obtain ⟨base, hb, hv⟩ :=
    verify_of_trace hp hs AL BL hM FA hPZ Cc C ME MC MP MS MF MK B G SL WL hchidx i hi
  have hbase : base = gi * 256 := by omega
  subst hbase
  have hsp : Specie.Machines.WotsSponge.sfold t (gi * 256) 16 = Specie.Machines.MsgLane.txMessage E P seed := by
    rw [← hdig, hq]
    simp only [msgOfGroup, show gi * 256 + 148 - 21 = gi * 256 + 127 from by omega]
    exact (Specie.Machines.WotsSponge.msp_out_is_sponge Cc C MS B (SL gi hgi)).symm
  rcases Specie.Machines.MsgConnection.words_eq_or_collision hPZ hsp with hw | hc
  · refine Or.inl ⟨gi * 256, hb, ?_⟩
    exact native_of_reconstructed (wellFormed_witnessAt hp C ME MP (WL gi hgi)) hv
      (by simpa [witnessAt] using hw)
  · exact Or.inr ⟨gi * 256, hb, hc⟩


/-- The base row of the group at batch position `i`. -/
def baseAt (t : Trace) (i : Nat) : Nat := ((groupRows t t.T).getD i 0) - 148

/-- The signature witness at batch position `i`, read off the trace. -/
def sigAt (t : Trace) (i : Nat) : SigWitness := witnessAt t (baseAt t i)

/-- The signature premise `CryptoAssumptions.wots` is derivable at the reconstructed predicate. -/
theorem wots_derived (hp : Nat.Prime 2130706433)
    (hs : ApSat t) (AL : AuthLayout t n) (BL : BatchLayout t n) (hM : MsdSat t)
    (FA : ApPermFaithful t P) (hPZ : P = PZ)
    (Cc : Specie.Machines.LiftCore.CanonCells t) (C : Specie.Machines.MsgLaneLift.LaneCanon t)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (MC : Specie.Machines.WotsChecksum.ChecksumMod t)
    (MP : Specie.Machines.WotsPacking.PackingMod t) (MS : Specie.Machines.WotsSponge.SpongeMod t) (MF : Specie.Machines.WotsEndsFold.EndsFoldMod t)
    (MK : Specie.Machines.WotsChainEndpoint.KpwMod t) (B : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t)
    (G : ∀ g, g < n → Specie.Machines.WotsChecksum.GroupLayout t (g * 256))
    (SL : ∀ g, g < n → Specie.Machines.WotsSponge.SpongeLayout t (g * 256))
    (WL : ∀ g, g < n → ∀ j, j < 16 → Specie.Machines.WotsPacking.WordLayout t (g * 256 + 8 * j))
    (hchidx : ∀ g, g < n → ∀ k, k ≤ 132 → t.pp (g * 256 + k) 43 = (k : Int)) :
    ∀ i (hi : i < (groupRows t t.T).length),
      VerifyReconstructed P (rootAt t ((groupRows t t.T)[i])) (msgOfGroup t ((groupRows t t.T)[i]))
        (sigAt t i) := by
  intro i hi
  obtain ⟨base, hb, hv⟩ :=
    verify_of_trace hp hs AL BL hM FA hPZ Cc C ME MC MP MS MF MK B G SL WL hchidx i hi
  have hbase : baseAt t i = base := by
    simp only [baseAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hb]
    simp
  simp only [sigAt, hbase]
  exact hv

end Specie.Protocol.SigVerifyInst
