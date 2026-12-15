import Specie.Block.PayloadRootBindsOfCR
import Specie.Block.ReleaseWireParse
import Specie.Machines.BridgeShape

/-!
Models the release section of a block body as batched witnesses and proves that the payload root
binds it. A parsed tail lists placed release records plus batch witnesses, each covering a run of
consecutive records; the parser enforces per-record ranges and that the batches cover every record
exactly once. The main result: at one inclusion height, two bodies with equal batch payload roots
have equal coinbase, maturation, transaction and release sections, or SHA-256 has a collision.
-/

set_option autoImplicit false

namespace Specie.Block.BatchPayload

variable {Sig : Type}

open Specie.Protocol Specie.CV2 Specie.CV2.Inst Specie.Machines.LockAuth
open Specie.Block.ReleaseWireParse (Bytes PlacedRecord take? leNat)

structure BatchWitness where
  count : Nat
  witness : WireWitness

/-- Pairs each placed release with the witness covering its position, in wire order. -/
def expand (batches : List BatchWitness) : List BatchWitness :=
  batches.flatMap fun b => List.replicate b.count b

theorem expand_length (batches : List BatchWitness) :
    (expand batches).length = (batches.map (·.count)).sum := by
  induction batches with
  | nil => rfl
  | cons b bs ih => simpa [expand,List.flatMap_cons] using congrArg (b.count + ·) ih

def enc {Sig : Type} (txLeaf : Tx Sig → List Byte) : LeafEnc Sig BatchWitness :=
  ⟨coinbaseLeafC,maturedLeafC,txLeaf,fun r b => batchReleaseLeafC r b.count b.witness⟩

private abbrev Reader (α : Type) := Bytes → Option (α × Bytes)

private def readNat (n : Nat) : Reader Nat := fun bs => do
  let (bytes,rest) ← take? n bs
  return (leNat bytes,rest)

private theorem leNat_lt : ∀ bs : Bytes, leNat bs < 256 ^ bs.length
  | [] => by decide
  | b :: bs => by
    have ih := leNat_lt bs
    have hb := b.toNat_lt
    simp only [leNat,List.length_cons,pow_succ]
    omega

private def boundedNat (n : Nat) : Reader { x : Nat // x < 256^n } := fun bs =>
  if h : n ≤ bs.length then
    let bytes := bs.take n
    some (⟨leNat bytes, by simpa [bytes,List.length_take,Nat.min_eq_left h] using leNat_lt bytes⟩, bs.drop n)
  else none

private def readWord : Reader { x : Word // LimbsU32 x } := fun bs => do
  let (bytes,rest) ← take? 48 bs
  let limbs := fun i => leNat ((bytes.drop (4*i)).take 4)
  if h : ∀ i : Fin 12, limbs i.val < 2130706433 then
    return (⟨w (fun i => (limbs i : Int)), by
      intro i
      change 0 ≤ (limbs i.val : Int) ∧ (limbs i.val : Int) < 4294967296
      have := h i
      omega⟩,rest)
  else none

private def readBlob (cap : Nat) : Reader Bytes := fun bs => do
  let (n,bs) ← readNat 4 bs
  guard (n ≤ cap)
  take? n bs

private def many {α : Type} (read : Reader α) : Nat → Reader (List α)
  | 0 => fun bs => some ([],bs)
  | n+1 => fun bs => do
    let (a,bs) ← read bs
    let (as,bs) ← many read n bs
    return (a::as,bs)

structure RecordRanges (w : PlacedRecord) : Prop where
  chain : LimbsU32 w.chain
  dest : LimbsU32 w.dest
  nf : LimbsU32 w.nf
  gross : 0 ≤ w.amount ∧ w.amount < 18446744073709551616
  slot : w.slot < 4294967296

private def readRecord (maxGross : Int) (capacity : Nat) : Reader {w : PlacedRecord // RecordRanges w} := fun bs => do
  let (chain,bs) ← readWord bs
  let (gross,bs) ← boundedNat 8 bs
  guard ((gross.val : Int) ≤ maxGross)
  let (dest,bs) ← readWord bs
  let (nf,bs) ← readWord bs
  let (slot,bs) ← boundedNat 4 bs
  guard (slot.val < capacity)
  let hg : gross.val < 18446744073709551616 := gross.property
  return (⟨⟨chain.val,gross.val,dest.val,nf.val,slot.val⟩,
    ⟨chain.property,dest.property,nf.property,by exact ⟨Int.natCast_nonneg _,by change (gross.val : Int) < 18446744073709551616; omega⟩,slot.property⟩⟩,bs)

private def readWitness : Reader BatchWitness := fun bs => do
  let (count,bs) ← readNat 4 bs
  guard (0 < count ∧ count ≤ bridgeOpLimit)
  let (proof,bs) ← readBlob (2^21) bs
  let (vk,bs) ← readBlob (2^18) bs
  let (contract,bs) ← readWord bs
  let (anchor,bs) ← readWord bs
  let (recovery,bs) ← readWord bs
  let (releaseVk,bs) ← readWord bs
  let (config,bs) ← readWord bs
  return (⟨count,⟨proof,vk,⟨contract.val,anchor.val,recovery.val,releaseVk.val,config.val⟩⟩⟩,bs)

/-- A successful tail parse: records and batches, with batch counts covering every record once. -/
structure Tail where
  records : List PlacedRecord
  batches : List BatchWitness
  ranges : ∀ w ∈ records, RecordRanges w
  cover : records.length = (batches.map (·.count)).sum

def parseTailWithLimits (maxGross : Int) (capacity : Nat) (bs : Bytes) : Option Tail :=
  if bs.isEmpty then some ⟨[],[],by simp,rfl⟩ else do
    let (n,bs) ← readNat 4 bs
    guard (0 < n ∧ n ≤ bridgeOpLimit)
    let (records,bs) ← many (readRecord maxGross capacity) n bs
    let (m,bs) ← readNat 4 bs
    guard (0 < m ∧ m ≤ Specie.Machines.BridgeShape.MAX_RELEASE_BATCHES)
    let (batches,rest) ← many readWitness m bs
    guard rest.isEmpty
    if cover : records.length = (batches.map (·.count)).sum then
      return ⟨records.map Subtype.val,batches,by
        intro w hw
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
        exact x.property,by simpa using cover⟩
    else none

def parseTail (Q : Params) := parseTailWithLimits Q.MAX_RELEASE_AMOUNT Q.CAPACITY

def decoded (t : Tail) (Q : Params) (H : Prim) (height : Int) (emission : Nat)
    (cb : List (Int × Word)) (mat : List Nat) (txs : List (Tx Sig)) : Decoded Sig BatchWitness :=
  ⟨emission,cb,mat,txs,t.records.map (fun r => r.atHeight Q H height),expand t.batches⟩

theorem decoded_pairing (t : Tail) (Q : Params) (H : Prim) (height : Int) (emission : Nat)
    (cb : List (Int × Word)) (mat : List Nat) (txs : List (Tx Sig)) :
    let d := decoded t Q H height emission cb mat txs
    d.releases.length = d.witnesses.length := by simpa [decoded,expand_length] using t.cover

theorem decoded_net (t : Tail) (Q : Params) (H : Prim) (height : Int) (emission : Nat)
    (cb : List (Int × Word)) (mat : List Nat) (txs : List (Tx Sig)) :
    ∀ r ∈ (decoded t Q H height emission cb mat txs).releases,
      r.net = r.gross - releaseFee Q H height r.gross := by
  intro r hr
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
  rfl

open Specie.HP3 Specie.CV2.Enc Specie.CV2.Sha256

private theorem batchLeafLength (r : Release) (n : Nat) (w : WireWitness) :
    (batchReleaseLeafC r n w).length = 188 := by
  unfold batchReleaseLeafC releaseLeaf
  simp only [Array.toList_append,List.length_append,Array.length_toList,word48_size,u64le_size,u32le_size,sha256_size]

attribute [local irreducible] batchReleaseLeafC Specie.CV2.Sha256.sha256
  coinbaseLeafC maturedLeafC Specie.Block.PowHeaderRel.digestWord

private theorem classes (leaf : Tx Sig → List Byte) (d : Decoded Sig BatchWitness)
    (ht : ∀ t ∈ d.txs, leafClass (leaf t) = 3) : LeafClasses (enc leaf) d := by
  constructor
  · intro _
    change (coinbaseLeafC _).length % 4 = 1
    rw [coinbaseLeafC_length]
    omega
  · change (maturedLeafC _).length % 4 = 0
    rw [maturedLeafC_length]
    omega
  · exact ht
  · intro p _
    simp only [enc,leafClass,batchLeafLength]

/-- Range facts supplied by the coinbase, maturation and transaction sections of the decoder. -/
structure PrefixRanges (leaf : Tx Sig → List Byte) (cb : List (Int × Word))
    (mat : List Nat) (txs : List (Tx Sig)) : Prop where
  cbCount : cb.length < 256
  coin : ∀ p ∈ cb, (0 ≤ p.1 ∧ p.1 < 18446744073709551616) ∧ LimbsU32 p.2
  matCount : mat.length < 4294967296
  slot : ∀ s ∈ mat, s < 4294967296
  txClass : ∀ t ∈ txs, leafClass (leaf t) = 3

/-- At one inclusion height, equal batch payload roots force equal decoded records, or a collision. -/
theorem decoded_binds_or_coll (Q : Params) (H : Prim) (height : Int) (leaf : Tx Sig → List Byte)
    (a b : Tail) (e f : Nat) (cb cb' : List (Int × Word)) (mat mat' : List Nat)
    (txs txs' : List (Tx Sig)) (pa : PrefixRanges leaf cb mat txs)
    (pb : PrefixRanges leaf cb' mat' txs')
    (txInj : ∀ t ∈ txs, ∀ u ∈ txs', leaf t = leaf u → t = u)
    (root : payloadRootOf (enc leaf) (mthOf (fun x => Specie.Block.PowHeaderRel.digestWord (x.toList.map UInt8.toNat)))
        (decoded a Q H height e cb mat txs) =
      payloadRootOf (enc leaf) (mthOf (fun x => Specie.Block.PowHeaderRel.digestWord (x.toList.map UInt8.toNat)))
        (decoded b Q H height f cb' mat' txs')) :
    (cb = cb' ∧ mat = mat' ∧ txs = txs' ∧
     (decoded a Q H height e cb mat txs).releases = (decoded b Q H height f cb' mat' txs').releases)
      ∨ Sha256Collision := by
  refine payloadRoot_binds_or_coll (enc leaf) _ digestWord_array_inj
    (decoded a Q H height e cb mat txs) (decoded b Q H height f cb' mat' txs')
    (decoded_pairing a Q H height e cb mat txs) (decoded_pairing b Q H height f cb' mat' txs') (classes _ _ pa.txClass) (classes _ _ pb.txClass)
    (fun _ _ h => coinbaseLeafC_inj _ _ pa.cbCount pb.cbCount (fun p hp => (pa.coin p hp).1)
      (fun p hp => (pb.coin p hp).1) (fun p hp => (pa.coin p hp).2) (fun p hp => (pb.coin p hp).2) h)
    (maturedLeafC_inj _ _ pa.matCount pb.matCount pa.slot pb.slot) txInj ?_ root
  intro p hp q hq h
  have hp' := List.of_mem_zip hp
  have hq' := List.of_mem_zip hq
  obtain ⟨x,hx,ex⟩ := List.mem_map.mp hp'.1
  obtain ⟨y,hy,ey⟩ := List.mem_map.mp hq'.1
  have rx := a.ranges x hx
  have ry := b.ranges y hy
  rw [← ex,← ey] at h ⊢
  exact batchReleaseLeafC_record_inj Q H height _ _ _ _ _ _
    rx.chain ry.chain rx.dest ry.dest rx.nf ry.nf rx.gross ry.gross rx.slot ry.slot rfl rfl h

end Specie.Block.BatchPayload
