import Specie.Machines.PowSpec

import Mathlib.Tactic
import Specie.Machines.GetDLemmas

/-!
Instantiates the abstract PoW predicate and header id of the block theorem on the model header.
`powValidOfModel` and `headerIdOf` are functions of the model header: the concrete rule
`powValid realBlake3` applied to the raw header `rawOf` denotes.
The 32-byte digests (previous id, payload root) are stored as 12-limb words by `digestWord`,
eleven 24-bit limbs of three bytes; `digestBytes32_digestWord` proves it lossless on 32 bytes.
`height` exists only in the model: production's header has no height field, so `rawOf` drops it.
`rawOf` is total and normalises out-of-range values, so results are stated on the image of
accepted headers, `modelOfRaw`, where the round trip is the identity.
That the header seen by `ValidBlock` lies on that image is stated as `HeaderIsMapped`, not proved.
-/

set_option linter.unusedVariables false
set_option autoImplicit false

namespace Specie.Block.PowHeaderRel

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec

/-- A 48-byte Poseidon2 root as a Word of 12 little-endian 4-byte limbs. -/
def wordOfRoot (b : List Nat) : Word := wordAt (rootLimbs b) 0

def digestLimb (b : List Nat) (i : Nat) : Nat :=
  b.getD (3 * i) 0 + 256 * b.getD (3 * i + 1) 0 + 65536 * b.getD (3 * i + 2) 0

/-- Encodes a 32-byte digest as a Word: eleven 24-bit limbs, the twelfth limb zero. -/
def digestWord (b : List Nat) : Word :=
  fun i => if i.val < 11 then (digestLimb b i.val : Int) else 0

def rootBytes48 (w : Word) : List Nat :=
  (List.range 48).map (fun k => ((w ⟨k / 4 % 12, by omega⟩).toNat / 256 ^ (k % 4)) % 256)

def digestBytes32 (w : Word) : List Nat :=
  (List.range 32).map (fun k => ((w ⟨k / 3 % 12, by omega⟩).toNat / 256 ^ (k % 3)) % 256)

private theorem split3 (x y z : Nat) (hx : x < 256) (hy : y < 256) (hz : z < 256) :
    (x + 256 * y + 65536 * z) / 256 ^ 0 % 256 = x
  ∧ (x + 256 * y + 65536 * z) / 256 ^ 1 % 256 = y
  ∧ (x + 256 * y + 65536 * z) / 256 ^ 2 % 256 = z := by
  norm_num
  omega

private theorem digest_limb_byte (b : List Nat) (hb : Bytes b) (k : Nat) (hk : k < 32) :
    ((digestWord b ⟨k / 3 % 12, by omega⟩).toNat / 256 ^ (k % 3)) % 256
      = b.getD (3 * (k / 3) + k % 3) 0 := by
  have h3 : k / 3 < 11 := by omega
  have hmod : k / 3 % 12 = k / 3 := Nat.mod_eq_of_lt (by omega)
  have hget : ∀ j, b.getD j 0 < 256 := by
    intro j
    by_cases hj : j < b.length
    · rw [Specie.GetD.eq_getElem b 0 hj]; exact hb _ (List.getElem_mem hj)
    · rw [Specie.GetD.eq_default b 0 (by omega)]; omega
  have b0 := hget (3 * (k / 3))
  have b1 := hget (3 * (k / 3) + 1)
  have b2 := hget (3 * (k / 3) + 2)
  simp only [digestWord, hmod, if_pos h3, Int.toNat_natCast, digestLimb]
  obtain ⟨e0, e1, e2⟩ := split3 (b.getD (3 * (k / 3)) 0) (b.getD (3 * (k / 3) + 1) 0)
    (b.getD (3 * (k / 3) + 2) 0) b0 b1 b2
  have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk3 with hm | hm | hm <;> rw [hm]
  · exact e0
  · exact e1
  · exact e2

/-- Decoding `digestWord` of a 32-byte string returns the same bytes. -/
theorem digestBytes32_digestWord (b : List Nat) (hlen : b.length = 32) (hb : Bytes b) :
    digestBytes32 (digestWord b) = b := by
  refine List.ext_getElem (by simp [digestBytes32, hlen]) (fun k h1 h2 => ?_)
  have hk : k < 32 := by omega
  rw [← Specie.GetD.eq_getElem b 0 h2]
  simp only [digestBytes32, List.getElem_map, List.getElem_range]
  rw [digest_limb_byte b hb k hk]
  congr 1
  omega

private theorem split4 (a b c d : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    (a + 256 * b + 65536 * c + 16777216 * d) / 256 ^ 0 % 256 = a
  ∧ (a + 256 * b + 65536 * c + 16777216 * d) / 256 ^ 1 % 256 = b
  ∧ (a + 256 * b + 65536 * c + 16777216 * d) / 256 ^ 2 % 256 = c
  ∧ (a + 256 * b + 65536 * c + 16777216 * d) / 256 ^ 3 % 256 = d := by
  norm_num
  omega

private theorem getD_cons4 (l : List Nat) (a b c d n : Nat) :
    (a :: b :: c :: d :: l).getD (n + 4) 0 = l.getD n 0 := by
  have : n + 4 = n.succ.succ.succ.succ := by omega
  rw [this]
  simp [List.getD_cons_succ]

private theorem rootLimbs_get : ∀ (b : List Nat), b.length % 4 = 0 → ∀ i,
    (rootLimbs b).getD i 0
      = b.getD (4 * i) 0 + 256 * b.getD (4 * i + 1) 0 + 65536 * b.getD (4 * i + 2) 0
        + 16777216 * b.getD (4 * i + 3) 0
  | [], _, i => by cases i <;> simp [rootLimbs]
  | [_], h, _ => by simp at h
  | [_, _], h, _ => by simp at h
  | [_, _, _], h, _ => by simp at h
  | _ :: _ :: _ :: _ :: rest, _, 0 => by simp [rootLimbs]
  | x :: y :: z :: w :: rest, h, (i + 1) => by
      have hr : rest.length % 4 = 0 := by simp only [List.length_cons] at h; omega
      have ih := rootLimbs_get rest hr i
      have e0 : 4 * (i + 1) = 4 * i + 4 := by ring
      have e1 : 4 * (i + 1) + 1 = (4 * i + 1) + 4 := by ring
      have e2 : 4 * (i + 1) + 2 = (4 * i + 2) + 4 := by ring
      have e3 : 4 * (i + 1) + 3 = (4 * i + 3) + 4 := by ring
      simp only [rootLimbs, List.getD_cons_succ, e0, e1, e2, e3,
        getD_cons4 rest x y z w]
      exact ih

/-- Every limb of the root Word is a nonnegative 32-bit value. -/
def RootCanonical (w : Word) : Prop := ∀ i : Fin 12, 0 ≤ w i ∧ w i < 4294967296

theorem rootCanonical_of_lt_order {w : Word}
    (h : ∀ i : Fin 12, 0 ≤ w i ∧ w i < (ORDER : Int)) : RootCanonical w := by
  intro i
  have := h i
  unfold ORDER at this
  exact ⟨this.1, by omega⟩

/-- A root of maximal 32-bit limbs meets the encoding range but is not field-canonical. -/
theorem encodingRange_not_field_canonical :
    RootCanonical (fun _ => (4294967295 : Int))
      ∧ ¬ (∀ i : Fin 12, (fun _ => (4294967295 : Int)) i < (ORDER : Int)) := by
  refine ⟨fun _ => ⟨by norm_num, by norm_num⟩, ?_⟩
  intro hall
  have h0 := hall ⟨0, by omega⟩
  norm_num [ORDER] at h0

theorem rootLimbs_rootBytes48 {w : Word} (C : RootCanonical w) (k : Fin 12) :
    ((rootLimbs (rootBytes48 w)).getD k.val 0 : Int) = w k := by
  have hlen : (rootBytes48 w).length = 48 := by simp [rootBytes48]
  have hbyte : ∀ m : Nat, m < 4 →
      (rootBytes48 w).getD (4 * k.val + m) 0 = (w k).toNat / 256 ^ m % 256 := by
    intro m hm
    have hk : 4 * k.val + m < 48 := by have := k.isLt; omega
    rw [Specie.GetD.eq_getElem _ 0 (by rw [hlen]; exact hk)]
    simp only [rootBytes48, List.getElem_map, List.getElem_range]
    have h1 : (4 * k.val + m) / 4 % 12 = k.val := by have := k.isLt; omega
    have h2 : (4 * k.val + m) % 4 = m := by omega
    simp only [h1, h2, Fin.eta]
  have e0 := hbyte 0 (by omega)
  have e1 := hbyte 1 (by omega)
  have e2 := hbyte 2 (by omega)
  have e3 := hbyte 3 (by omega)
  rw [show 4 * k.val + 0 = 4 * k.val from by omega] at e0
  rw [rootLimbs_get _ (by rw [hlen]) k.val, e0, e1, e2, e3]
  have hx : (w k).toNat < 4294967296 := by have := (C k).1; have := (C k).2; omega
  have hsum : (w k).toNat / 256 ^ 0 % 256 + 256 * ((w k).toNat / 256 ^ 1 % 256)
      + 65536 * ((w k).toNat / 256 ^ 2 % 256)
      + 16777216 * ((w k).toNat / 256 ^ 3 % 256) = (w k).toNat := by
    norm_num
    omega
  rw [hsum]
  exact Int.toNat_of_nonneg (C k).1

/-- The root encoding round-trips: decoding a 48-byte root's Word gives the bytes back. -/
theorem rootBytes48_rootLimbs (b : List Nat) (hlen : b.length = 48) (hb : Bytes b) :
    rootBytes48 (wordOfRoot b) = b := by
  have hget : ∀ j, b.getD j 0 < 256 := by
    intro j
    by_cases hj : j < b.length
    · rw [Specie.GetD.eq_getElem b 0 hj]; exact hb _ (List.getElem_mem hj)
    · rw [Specie.GetD.eq_default b 0 (by omega)]; omega
  refine List.ext_getElem (by simp [rootBytes48, hlen]) (fun k h1 h2 => ?_)
  have hk : k < 48 := by omega
  rw [← Specie.GetD.eq_getElem b 0 h2]
  simp only [rootBytes48, List.getElem_map, List.getElem_range]
  have h4 : k / 4 < 12 := by omega
  have hmod : k / 4 % 12 = k / 4 := Nat.mod_eq_of_lt (by omega)
  simp only [wordOfRoot, wordAt, hmod, Nat.zero_add, Int.toNat_natCast,
    rootLimbs_get b (by omega) (k / 4)]
  obtain ⟨e0, e1, e2, e3⟩ := split4 (b.getD (4 * (k / 4)) 0) (b.getD (4 * (k / 4) + 1) 0)
    (b.getD (4 * (k / 4) + 2) 0) (b.getD (4 * (k / 4) + 3) 0)
    (hget _) (hget _) (hget _) (hget _)
  have hidx : b.getD k 0 = b.getD (4 * (k / 4) + k % 4) 0 := by congr 1; omega
  rw [hidx]
  have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk4 with hm | hm | hm | hm <;> rw [hm]
  · simpa using e0
  · exact e1
  · exact e2
  · exact e3


/-- The raw header a model header denotes; total, and drops the model-only height. -/
def rawOf (h : Header) : RawHeader :=
  { nVersion := h.formatVersion,
    hashPrev := digestBytes32 h.prevId,
    payloadRoot := digestBytes32 h.payloadRoot,
    nTime := h.nTime.toNat, nBits := h.nBits.toNat, nNonce := h.nNonce.toNat,
    stateRoot := rootBytes48 h.stateRoot,
    rulesVersion := h.rulesVersion,
    extraNonce := h.extraNonce.toNat,
    ringRoot := rootBytes48 h.ringRoot,
    executionRoot := rootBytes48 h.executionRoot,
    bridgeRoot := rootBytes48 h.bridgeRoot,
    baseFee := h.baseFee.toNat }

/-- Proof-of-work validity of a model header: the concrete rule on its raw header. -/
def powValidOfModel (h : Header) : Prop := powValid realBlake3 (rawOf h)

/-- The block id of a model header: the PoW hash of its raw header, encoded as a Word. -/
def headerIdOf (h : Header) : Word :=
  match powPreimage (rawOf h) with
  | some pre => digestWord (Specie.Machines.Blake3.blake3Chunk pre)
  | none => ZERO

/-- `powValidOfModel` holds exactly when the concrete rule holds of the denoted raw header. -/
theorem powValidOfModel_iff (h : Header) : powValidOfModel h ↔ powValid realBlake3 (rawOf h) := Iff.rfl


/-- The canonical model header of an accepted raw header, for a given height. -/
def modelOfRaw (r : RawHeader) (height : Int) : Header :=
  { formatVersion := r.nVersion,
    height := height,
    prevId := digestWord r.hashPrev,
    payloadRoot := digestWord r.payloadRoot,
    nTime := (r.nTime : Int), nBits := (r.nBits : Int), nNonce := (r.nNonce : Int),
    stateRoot := wordOfRoot r.stateRoot,
    rulesVersion := r.rulesVersion,
    extraNonce := (r.extraNonce : Int),
    ringRoot := wordOfRoot r.ringRoot,
    executionRoot := wordOfRoot r.executionRoot,
    bridgeRoot := wordOfRoot r.bridgeRoot,
    baseFee := (r.baseFee : Int) }

/-- On accepted headers, converting to the model and back returns the same raw header. -/
theorem rawOf_modelOfRaw (r : RawHeader) (W : HeaderWF r) (height : Int) :
    rawOf (modelOfRaw r height) = r := by
  have hp := digestBytes32_digestWord r.hashPrev W.hashPrev_len W.hashPrev_bytes
  have hy := digestBytes32_digestWord r.payloadRoot W.payloadRoot_len W.payloadRoot_bytes
  have hs := rootBytes48_rootLimbs r.stateRoot W.stateRoot_len W.stateRoot_bytes
  have hr := rootBytes48_rootLimbs r.ringRoot W.ringRoot_len W.ringRoot_bytes
  have he := rootBytes48_rootLimbs r.executionRoot W.executionRoot_len W.executionRoot_bytes
  have hb := rootBytes48_rootLimbs r.bridgeRoot W.bridgeRoot_len W.bridgeRoot_bytes
  simp only [rawOf, modelOfRaw, hp, hy, hs, hr, he, hb, Int.toNat_natCast]

/-- For an accepted raw header the model rule coincides with the production rule. -/
theorem powValidOfModel_modelOfRaw (r : RawHeader) (W : HeaderWF r) (height : Int) :
    powValidOfModel (modelOfRaw r height) ↔ powValid realBlake3 r := by
  rw [powValidOfModel_iff, rawOf_modelOfRaw r W height]

/-- The id of the mapped header is the PoW hash of the accepted bytes. -/
theorem headerIdOf_modelOfRaw (r : RawHeader) (W : HeaderWF r) (height : Int) :
    headerIdOf (modelOfRaw r height)
      = match powPreimage r with
        | some pre => digestWord (Specie.Machines.Blake3.blake3Chunk pre)
        | none => ZERO := by
  unfold headerIdOf
  rw [rawOf_modelOfRaw r W height]

/-- The header is the canonical model of the given raw header at some height. -/
def HeaderIsMapped (hdr : Header) (r : RawHeader) : Prop := ∃ height, hdr = modelOfRaw r height


theorem rootCanonical_wordOfRoot {b : List Nat} (hlen : b.length = 48) (hb : Bytes b) :
    RootCanonical (wordOfRoot b) := by
  have hget : ∀ j, b.getD j 0 < 256 := by
    intro j
    by_cases hj : j < b.length
    · rw [Specie.GetD.eq_getElem b 0 hj]; exact hb _ (List.getElem_mem hj)
    · rw [Specie.GetD.eq_default b 0 (by omega)]; omega
  intro k
  have hnat : (rootLimbs b).getD (0 + k.val) 0 < 4294967296 := by
    rw [rootLimbs_get b (by rw [hlen]) (0 + k.val)]
    have h0 := hget (4 * (0 + k.val))
    have h1 := hget (4 * (0 + k.val) + 1)
    have h2 := hget (4 * (0 + k.val) + 2)
    have h3 := hget (4 * (0 + k.val) + 3)
    omega
  refine ⟨?_, ?_⟩
  · show (0 : Int) ≤ ((rootLimbs b).getD (0 + k.val) 0 : Int)
    exact Int.ofNat_nonneg _
  · show ((rootLimbs b).getD (0 + k.val) 0 : Int) < 4294967296
    exact_mod_cast hnat

theorem rootCanonical_of_mapped {hdr : Header} {r : RawHeader}
    (hm : HeaderIsMapped hdr r)
    (hs_len : r.stateRoot.length = 48) (hs_b : Bytes r.stateRoot)
    (hq_len : r.ringRoot.length = 48) (hq_b : Bytes r.ringRoot) :
    RootCanonical hdr.stateRoot ∧ RootCanonical hdr.ringRoot := by
  obtain ⟨height, rfl⟩ := hm
  exact ⟨rootCanonical_wordOfRoot hs_len hs_b, rootCanonical_wordOfRoot hq_len hq_b⟩

theorem rootCanonical_of_mapped_wf {hdr : Header} {r : RawHeader} (W : HeaderWF r)
    (hm : HeaderIsMapped hdr r) :
    RootCanonical hdr.stateRoot ∧ RootCanonical hdr.ringRoot :=
  rootCanonical_of_mapped hm W.stateRoot_len W.stateRoot_bytes W.ringRoot_len W.ringRoot_bytes

theorem powValidOfModel_of_mapped (hdr : Header) (r : RawHeader) (W : HeaderWF r)
    (h : HeaderIsMapped hdr r) : powValidOfModel hdr ↔ powValid realBlake3 r := by
  obtain ⟨height, rfl⟩ := h
  exact powValidOfModel_modelOfRaw r W height

end Specie.Block.PowHeaderRel
