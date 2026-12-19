/-!
A concrete model `H : Prim` for the fixture chain, and the lemma making its state root computable.
`Prim` has sixteen function fields. `H` uses the real Poseidon2 compression (`PZ`), the real
depth-30 Merkle root over it, and economics equal to the right-hand sides that
`Specie.Block.BlockComposition.ProtocolFormulas` demands, so `ProtocolFormulas H` is proved.
The fixture's state is empty at every height, so its slot map is constant and the Merkle tree
collapses to a ladder: `merkle_const` shows the root takes `D` compressions instead of `2^D`
nodes. `levelUp` is a bottom-up accumulator that applies the compression exactly `D` times, which
matches production's zero ladder.
Every field is real except `releaseSalt`, a placeholder: no release is emitted on this chain,
so the field is never read. The file also mirrors production's block loads and segment divisor,
adapts `baseFeeNext` from `Int` to `Nat`, and defines the production parameter set `Qprod`.
-/

namespace Specie.RefChainPrim

open Specie.Protocol Specie.Machines.LockAuth
open Specie.CV2 (BodyBytes Decoded)
open Specie.Block.BodyWireDecode (take? leNat decodeBodyExact payloadVbytesOf)

abbrev Sg := Specie.Protocol.SigVerifyInst.SigWitness


/-- `P` applied `D` times to a doubled argument, bottom-up. -/
def levelUp (P : Word → Word → Word) : Nat → Word → Word
  | 0, v => v
  | D + 1, v => levelUp P D (P v v)

/-- The accumulator shape and the tree shape of `levelUp` agree. -/
theorem levelUp_double (P : Word → Word → Word) :
    ∀ (D : Nat) (v : Word), P (levelUp P D v) (levelUp P D v) = levelUp P D (P v v) := by
  intro D
  induction D with
  | zero => intro v; rfl
  | succ D ih => intro v; simpa [levelUp] using ih (P v v)

/-- A constant slot map collapses every subtree to the ladder, independent of `base`. -/
theorem sub_const {P : Word → Word → Word} {st : Nat → Word} {v : Word} (hc : ∀ i, st i = v) :
    ∀ (D base : Nat), Specie.Machines.Merkle.sub P st D base = levelUp P D v := by
  intro D
  induction D with
  | zero => intro base; simpa [Specie.Machines.Merkle.sub, levelUp] using hc base
  | succ D ih =>
    intro base
    rw [Specie.Machines.Merkle.sub, ih base, ih (base + 2 ^ D)]
    exact levelUp_double P D v

/-- The depth-`D` root of a constant state is a `D`-step ladder, not a `2^D`-node fold. -/
theorem merkle_const {P : Word → Word → Word} {st : Nat → Word} {v : Word} (hc : ∀ i, st i = v)
    (D : Nat) : Specie.Machines.Merkle.merkle P D st = levelUp P D v :=
  sub_const hc D 0


/-- A 48-byte owner as a `Word`: twelve limbs of four little-endian bytes. -/
def wordOf48 (bs : BodyBytes) : Word :=
  fun i => (leNat ((bs.drop (4 * i.val)).take 4) : Int)

/-- The matured-slot section: a 4-byte count, then that many 4-byte slot indices. -/
def takeSlots : Nat → BodyBytes → Option (List Nat × BodyBytes)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    match take? 4 bs with
    | none => none
    | some (sb, r) =>
      match takeSlots n r with
      | none => none
      | some (ss, r') => some (leNat sb :: ss, r')

/-- The matured/transaction section for transaction-free bodies; a nonzero tx count is rejected. -/
def midDecNoTx (bs : BodyBytes) : Option ((List Nat × List (Tx Sg)) × BodyBytes) :=
  match take? 4 bs with
  | none => none
  | some (mb, r1) =>
    match takeSlots (leNat mb) r1 with
    | none => none
    | some (ms, r2) =>
      match take? 4 r2 with
      | none => none
      | some (tb, r3) => if leNat tb = 0 then some ((ms, []), r3) else none

/-- The body decode at a supplied amount cap. -/
def decodeFixture (aMax : Nat) (bs : BodyBytes) : Option (Decoded Sg) :=
  decodeBodyExact wordOf48 aMax midDecNoTx (fun _ => none) (fun _ => none) bs

/-- The checked word-to-byte step, computable: limb 0 is a byte and every other limb is zero. -/
def byteOfWordB (w : Word) : Option UInt8 :=
  if (List.range 11).all (fun i => w ⟨(i + 1) % 12, by omega⟩ == 0)
      && decide (0 ≤ w ⟨0, by omega⟩) && decide (w ⟨0, by omega⟩ < 256)
  then some (UInt8.ofNat (w ⟨0, by omega⟩).toNat) else none

def bytesOfWords? : List Word → Option Specie.CV2.BodyBytes
  | [] => some []
  | w :: ws =>
    match byteOfWordB w, bytesOfWords? ws with
    | some b, some bs => some (b :: bs)
    | _, _ => none


def embW (a : Array UInt8) : Word :=
  Specie.Block.PowHeaderRel.digestWord (a.toList.map UInt8.toNat)

def leafEncC : Specie.CV2.LeafEnc Sg := Specie.CV2.Inst.leafEncOf (fun _ => [])

def payloadRootC (d : Decoded Sg) : Word :=
  Specie.CV2.payloadRootOf leafEncC (Specie.CV2.Inst.mthOf embW) d

/-- The body decode from words, the shape `H`'s payload fields read. -/
def decodeOfWords (ws : List Word) : Option (Decoded Sg) :=
  (bytesOfWords? ws).bind (decodeFixture 4294967295)

/-- `decode` at the type `NativeChecks.parses` expects; the rules version is ignored. -/
def decodeC (_rulesVersion : Nat) (ws : List Word) :
    Option (List (Int × Word) × List Nat × List (Tx Sg) × List Release) :=
  (decodeOfWords ws).map Specie.CV2.Decoded.projected


/-- The empty state's slot map: every slot holds the default leaf `ZERO`. -/
def emptyState : Nat → Word := fun _ => ZERO

theorem emptyState_const : ∀ i, emptyState i = ZERO := fun _ => rfl


/-- Mirror of `state_machine::SEG_PER_SIG_EQUIV`, compared against production by the constants gate. -/
def SEG_PER_SIG_EQUIV : Nat := 8

/-- Mirror of `state_machine::block_segment_count`, the producer-controllable segment count. -/
def blockSegs (nCb totalIn totalOut nV2 nV3 : Nat) : Nat := nCb + totalIn + totalOut + nV2 + nV3

/-- Mirror of `state_machine::block_load`, the fee load in signature-equivalent units. -/
def blockLoadN (nCb totalIn totalOut nV2 nV3 nReleases : Nat) : Nat :=
  max totalIn ((blockSegs nCb totalIn totalOut nV2 nV3 + nReleases + SEG_PER_SIG_EQUIV - 1) / SEG_PER_SIG_EQUIV)

/-- Mirror of `block_capacity_load`, which also counts matured inserts and releases. -/
def blockCapacityLoadN (nCb totalIn totalOut nV2 nV3 nMatured nReleases : Nat) : Nat :=
  max totalIn ((blockSegs nCb totalIn totalOut nV2 nV3 + nMatured + nReleases) / SEG_PER_SIG_EQUIV + 1)

def H : Prim where
  P := Specie.Poseidon2.PZ
  treeRoot := Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30
  coinbaseSalt := fun x k =>
    Specie.Poseidon2.PZ (fun i : Fin 12 => if i.val = 0 then x else 0) (Specie.Machines.CoinbaseLink.indexWord k)
  emission := fun ht => 50000000 / 2 ^ (ht / 210000).toNat
  realizedFee := fun b v => b * v / 7527
  secFee := fun ht s => Specie.Machines.SecFee.secFeeOf ht s
  vsize := fun ver nin nout =>
    (if ver = 2 then 156 else if ver = 3 then 200 else 0) + 19 + (nin : Int) * 7300 + (nout : Int) * 104
  baseFeeNext := fun b payloadLen load =>
    (Specie.BaseFeeNext.baseFeeNext Specie.Extracted.BaseFeeNext.P b.toNat payloadLen.toNat load.toNat : Int)
  blockLoad := fun nCb i o v2 v3 r => (blockLoadN nCb i o v2 v3 r : Int)
  blockCapacityLoad := fun nCb i o v2 v3 m r => (blockCapacityLoadN nCb i o v2 v3 m r : Int)
  payloadBytes := fun ws => (ws.length : Int)
  payloadLen := fun ws =>
    match decodeOfWords ws with
    | none => 0
    | some d => Specie.Block.BodyWireDecode.payloadVbytesOf d
  payloadRoot := fun ws =>
    match decodeOfWords ws with
    | none => ZERO
    | some d => payloadRootC d
  asertNbits := fun tAnchor tParent hParent =>
    (Specie.Block.AsertSpec.asertNBits Specie.Block.AsertSpec.katHalflife Specie.Block.AsertSpec.katInterval
      tAnchor Specie.Block.AsertSpec.katAnchorHeight Specie.Block.AsertSpec.katAnchorTarget
      Specie.Block.AsertSpec.katAnchorTarget (hParent + 1) tParent : Int)
  txMessage := Specie.Machines.MsgLane.txMessage Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ
  releaseSalt := fun _ => ZERO


/-- The `Int` adaptation of `baseFeeNext` is the existing model at its pinned parameters. -/
theorem baseFeeNext_is_the_model (b pl ld : Int) :
    H.baseFeeNext b pl ld
      = (Specie.BaseFeeNext.baseFeeNext Specie.Extracted.BaseFeeNext.P b.toNat pl.toNat ld.toNat : Int) :=
  rfl

/-- The payload occupancy of any decoded body is non-negative. -/
theorem payloadVbytesOf_nonneg {Sig : Type} (d : Specie.CV2.Decoded Sig) : 0 ≤ Specie.Block.BodyWireDecode.payloadVbytesOf d := by
  unfold Specie.Block.BodyWireDecode.payloadVbytesOf
  have hs : 0 ≤ (d.txs.map (fun t => Specie.Block.BodyWireDecode.vsizeOf t.kind.version t.inputs.length t.outputs.length)).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
    unfold Specie.Block.BodyWireDecode.vsizeOf
    have a := Int.natCast_nonneg t.inputs.length
    have b := Int.natCast_nonneg t.outputs.length
    split_ifs <;> omega
  have a := Int.natCast_nonneg d.coinbase.length
  have b := Int.natCast_nonneg d.releases.length
  omega

theorem formulas : Specie.Block.BlockComposition.ProtocolFormulas H where
  realizedFee_def := fun _ _ => rfl
  baseFeeNext_def := fun b pl ld _ _ _ => (baseFeeNext_is_the_model b pl ld).trans rfl
  payloadLen_nonneg := fun w => by
    show (0 : Int) ≤ (match decodeOfWords w with | none => (0 : Int) | some d => Specie.Block.BodyWireDecode.payloadVbytesOf d)
    cases decodeOfWords w with
    | none => exact le_refl _
    | some d => exact payloadVbytesOf_nonneg d
  blockLoad_nonneg := fun _ _ _ _ _ _ => Int.natCast_nonneg _
  vsize_v1 := by intro nin nout; show (0 : Int) + 19 + _ + _ = _; ring
  vsize_v2 := by intro nin nout; show (156 : Int) + 19 + _ + _ = _; ring
  vsize_v3 := by intro nin nout; show (200 : Int) + 19 + _ + _ = _; ring
  emission_def := fun _ _ => rfl
  coinbaseSalt_def := fun _ _ => rfl
  secFee_def := fun _ _ _ _ => rfl



/-- The `Int` to `Nat` step loses nothing on non-negative inputs. -/
theorem baseFeeNext_domain {b pl ld : Int} (hb : 0 ≤ b) (hp : 0 ≤ pl) (hl : 0 ≤ ld) :
    ((b.toNat : Int) = b) ∧ ((pl.toNat : Int) = pl) ∧ ((ld.toNat : Int) = ld) :=
  ⟨Int.toNat_of_nonneg hb, Int.toNat_of_nonneg hp, Int.toNat_of_nonneg hl⟩


theorem fixture_loads :
    blockLoadN 1 0 0 0 0 0 = 1 ∧ blockCapacityLoadN 1 0 0 0 0 0 0 = 1 := by decide

/-- Nine segments give load 2, which distinguishes divisor 8 from divisor 9. -/
theorem load_is_divisor_sensitive : blockLoadN 1 0 8 0 0 0 = 2 := by decide

/-- A witness where the capacity load and the fee load differ. -/
theorem capacity_counts_what_the_fee_load_does_not :
    blockLoadN 1 0 0 0 0 0 = 1 ∧ blockCapacityLoadN 1 0 0 0 0 7 0 = 2 := by decide

/-- An empty body has fee load 0 and capacity load 1. -/
theorem loads_differ_on_an_empty_body :
    blockLoadN 0 0 0 0 0 0 = 0 ∧ blockCapacityLoadN 0 0 0 0 0 0 0 = 1 := by decide

/-- A parent carrying 8 releases crosses the multiple-of-8 segment boundary (1 + 8 = 9 segs -> L = 2),
    moving the child's prescribed base fee from 3586 (L = 1) to 3588 (L = 2), matching native
    `state_machine::base_fee_next(4096, 1285, block_load(1, 0, 0, 0, 0, 8))`. -/
theorem release_boundary_base_fee_matches_native :
    blockLoadN 1 0 0 0 0 8 = 2
    ∧ blockLoadN 1 0 0 0 0 0 = 1
    ∧ H.baseFeeNext 4096 1285 (H.blockLoad 1 0 0 0 0 8) = 3588
    ∧ H.baseFeeNext 4096 1285 (H.blockLoad 1 0 0 0 0 0) = 3586 := by decide

/-- Concrete parent body with 1 coinbase and 8 releases, crossing the 8-segment load boundary. -/
def releaseBoundaryParentBody : Body Sg where
  coinbase := [{ amount := 50000000, owner := ZERO, salt := ZERO }]
  txs := []
  releases := List.replicate 8 { chain := ZERO, nf := ZERO, net := 21000, dest := ZERO, slot := 0, gross := 21002 }
  matured := []
  words := []

/-- Over `releaseBoundaryParentBody`, the model's `ValidBlock.base_fee` expression agrees with
    native `state_machine::base_fee_next(4096, 1285, 2) = 3588`. -/
theorem release_boundary_parent_body_base_fee :
    H.blockLoad releaseBoundaryParentBody.coinbase.length
        (totalInputs releaseBoundaryParentBody) (totalOutputs releaseBoundaryParentBody)
        (countKind releaseBoundaryParentBody 2) (countKind releaseBoundaryParentBody 3)
        releaseBoundaryParentBody.releases.length = 2
    ∧ H.baseFeeNext 4096 1285
        (H.blockLoad releaseBoundaryParentBody.coinbase.length
          (totalInputs releaseBoundaryParentBody) (totalOutputs releaseBoundaryParentBody)
          (countKind releaseBoundaryParentBody 2) (countKind releaseBoundaryParentBody 3)
          releaseBoundaryParentBody.releases.length) = 3588 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- The base fee stays at its floor for payload occupancy below the target ratio. -/
theorem base_fee_stays_at_floor (pl : Nat) (hpl : pl * 256 < 16744448) :
    Specie.BaseFeeNext.baseFeeNext Specie.Extracted.BaseFeeNext.P 2 pl 1 = 2 := by
  have hpl2 : ¬ (pl * 256 ≥ 1 * 16744448) := by omega
  simp only [Specie.BaseFeeNext.baseFeeNext, Specie.Extracted.BaseFeeNext.P, hpl2, ↓reduceIte]
  split_ifs <;> omega


theorem same_hash : H.P = Specie.Poseidon2.PZ := rfl

theorem tree_is_merkle : H.treeRoot = Specie.Machines.Merkle.merkle H.P 30 := by
  show Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 = _
  rfl

/-- The empty state's root is the 30-step `PZ` ladder. -/
theorem empty_state_root : H.treeRoot emptyState = levelUp Specie.Poseidon2.PZ 30 ZERO :=
  merkle_const (P := Specie.Poseidon2.PZ) (st := emptyState) (v := ZERO) emptyState_const 30


/-- Domain tag for nullifiers, in the form the constants gate scans. -/
def DOM_NULLIFIER : Int := 1314212940
/-- Domain tag for chain identifiers, in the form the constants gate scans. -/
def DOM_CHAIN_ID : Int := 1128810820
/-- Domain tag for bridge salts, in the form the constants gate scans. -/
def DOM_BRIDGE_SALT : Int := 1112755284

/-- The minimum bridge lock is one protocol-wide value (`MIN_LOCK_AMOUNT`, 21,084 units), not a
`Params` field: the protocol source defines it once (`ValidBlock.MIN_LOCK_AMOUNT` here;
`MIN_LOCK_AMOUNT` in the circuit and `MIN_LOCK_AMOUNT_UNITS` in the node agree), and it does not
differ per network. Only the fee schedule that calibrates it (so the net of a minimum lock clears
`FLOOR` at the terminal release fee) varies by height. Recorded before any `Params` change. -/
def Qprod : Params :=
  { netId := 1, forkSchedule := [(0, 0)], FLOOR := 21000, A_MAX := 4294967295,
    MAX_INPUTS := 32, MAX_OUTPUTS := 32, MAXCB := 2,
    CAPACITY := 1073741824, AGG_LAG := 6,
    MAX_RELEASE_AMOUNT := Specie.Protocol.ValidBlock.MAX_RELEASE_AMOUNT, REGISTRATION_FEE := 210000,
    DOM_DIGEST := 1397773400, DOM_LAST_OUTPUT := 1279349588, DOM_BRIDGE_MINT := 1112362580,
    DOM_REGISTRY := 1380271945, DOM_NULLIFIER := Specie.RefChainPrim.DOM_NULLIFIER,
    DOM_BRIDGE_ROOT := 1112690516,
    F_FEE := 2,
    DOM_CHAIN_ID := Specie.RefChainPrim.DOM_CHAIN_ID,
    DOM_BRIDGE_SALT := Specie.RefChainPrim.DOM_BRIDGE_SALT,
    MAX_BLOCK_LOAD := 512, MAX_PAYLOAD := 33488896,
    FORMAT_VERSION := 1, ACCEPTED_RULES := [1],
    MAX_TARGET_NBITS := 0x1e010000, FUTURE_BOUND := 7200 }

end Specie.RefChainPrim
