import Specie.Protocol.ValidBlock
import Specie.Machines.Poseidon2Spec
import Specie.Machines.Blake3
import Mathlib.Tactic
import Specie.Machines.GetDLemmas

/-!
The proof-of-work rule (def:pow), specified over a single block header.

Concrete here: the nBits decode, the target comparison, the header limb packing and its decoder,
the Poseidon2 precommit, and the construction of the 348-byte outer Blake3 preimage, with their
rejects proved. Also proved: the decoder round trips, and preimage separation (distinct accepted
limb vectors hash distinct preimages), which reduces a PoW digest clash to a Blake3 collision.

Not specified here: Blake3 itself. `Blake3Prim` is an abstract parameter, so `powValid B` only
fixes the arithmetic and encoding half of the rule; `realBlake3` instantiates it with the concrete
single-chunk Blake3 from `Specie.Machines.Blake3`. Difficulty selection (which nBits a header must
carry) needs the anchor header and is a separate rule; `powValid` depends on one header only.
-/

set_option linter.unusedVariables false
set_option autoImplicit false

namespace Specie.Machines.PowSpec

open Specie.Protocol Specie.Machines.LockAuth

/-- The KoalaBear field order; a Word-root limb is canonical iff it is below this. -/
def ORDER : Nat := 2130706433

/-- Length in bytes of the raw header prefix fed to the outer Blake3. -/
def PREFIX_LEN : Nat := 292
/-- Length in bytes of the precommit digest: 12 limbs of 4 bytes. -/
def POW_DIGEST_LEN : Nat := 48
/-- Domain tag of the outer Blake3 preimage, the ASCII bytes SPPO. -/
def DOM_POW_OUTER : Nat := 0x5350504F
/-- Domain tag of the inner limb stream, the ASCII bytes SPPW, distinct from the outer tag. -/
def DOM_POW : Nat := 0x53505057
/-- Number of 12-limb Words the precommit absorbs. -/
def POW_WORDS : Nat := 9
/-- Size of the limb buffer: 99 meaningful limbs followed by 9 zero padding limbs. -/
def POW_LIMB_SLOTS : Nat := 108


/-- Decodes compact nBits to a 256-bit target, or none on the sign bit or exponent > 32. -/
def targetOfNBits (nBits : Nat) : Option Nat :=
  if nBits % 16777216 ≥ 8388608 then none
  else if nBits / 16777216 ≤ 3 then
    some (nBits % 8388608 / 256 ^ (3 - nBits / 16777216))
  else if nBits / 16777216 ≤ 32 then
    some (nBits % 8388608 * 256 ^ (nBits / 16777216 - 3))
  else none

/-- The work comparison: the little-endian hash value is at most the target. -/
def meetsTarget (hashPow target : Nat) : Prop := hashPow ≤ target

instance (h t : Nat) : Decidable (meetsTarget h t) := by unfold meetsTarget; infer_instance

/-- Executable mirror of `meetsTarget`. -/
def meetsTargetB (hashPow target : Nat) : Bool := decide (hashPow ≤ target)

theorem meetsTargetB_iff {h t : Nat} : meetsTargetB h t = true ↔ meetsTarget h t := by
  simp [meetsTargetB, meetsTarget]


/-- A set sign bit makes the nBits decode fail, for every mantissa and exponent. -/
theorem targetOfNBits_sign_rejected (nBits : Nat) (h : nBits % 16777216 ≥ 8388608) :
    targetOfNBits nBits = none := by
  simp [targetOfNBits, h]

/-- An exponent beyond the 256-bit window makes the nBits decode fail. -/
theorem targetOfNBits_overflow_rejected (nBits : Nat)
    (hs : nBits % 16777216 < 8388608) (he : nBits / 16777216 > 32) :
    targetOfNBits nBits = none := by
  unfold targetOfNBits
  split_ifs with h1 h2 h3 <;> first | rfl | omega

/-- A decoded target is below 2^255. -/
theorem targetOfNBits_lt (nBits t : Nat) (h : targetOfNBits nBits = some t) : t < 2 ^ 255 := by
  have hm : nBits % 8388608 < 8388608 := Nat.mod_lt _ (by omega)
  unfold targetOfNBits at h
  by_cases h1 : nBits % 16777216 ≥ 8388608
  · rw [if_pos h1] at h; simp at h
  · rw [if_neg h1] at h
    by_cases h2 : nBits / 16777216 ≤ 3
    ·
      rw [if_pos h2] at h
      simp only [Option.some.injEq] at h
      subst h
      calc nBits % 8388608 / 256 ^ (3 - nBits / 16777216) ≤ nBits % 8388608 := Nat.div_le_self _ _
        _ < 8388608 := hm
        _ < 2 ^ 255 := by norm_num
    · rw [if_neg h2] at h
      by_cases h3 : nBits / 16777216 ≤ 32
      ·
        rw [if_pos h3] at h
        simp only [Option.some.injEq] at h
        subst h
        have hp : (256 : Nat) ^ (nBits / 16777216 - 3) ≤ 256 ^ 29 :=
          Nat.pow_le_pow_right (by omega) (by omega)
        calc nBits % 8388608 * 256 ^ (nBits / 16777216 - 3) ≤ 8388607 * 256 ^ 29 :=
              Nat.mul_le_mul (by omega) hp
          _ < 2 ^ 255 := by norm_num
      · rw [if_neg h3] at h; simp at h

theorem meetsTarget_zero (h : Nat) : meetsTarget h 0 ↔ h = 0 := by
  unfold meetsTarget; omega


def RootCanonical (limbs : List Nat) : Prop := ∀ x ∈ limbs, x < ORDER

def rootCanonicalB (limbs : List Nat) : Bool := limbs.all (fun x => decide (x < ORDER))

theorem rootCanonicalB_iff {l : List Nat} : rootCanonicalB l = true ↔ RootCanonical l := by
  simp [rootCanonicalB, RootCanonical]

/-- A 16-bit limb is always below the field order, so byte-digest fields need no check. -/
theorem bytes16_limb_canonical (x : Nat) (h : x < 65536) : x < ORDER := by unfold ORDER; omega



/-- Every element of the list is a byte. -/
def Bytes (l : List Nat) : Prop := ∀ x ∈ l, x < 256

def bytesB (l : List Nat) : Bool := l.all (fun x => decide (x < 256))

theorem bytesB_iff {l : List Nat} : bytesB l = true ↔ Bytes l := by simp [bytesB, Bytes]

/-- Little-endian integer reading of a byte list. -/
def leToNat : List Nat → Nat
  | [] => 0
  | b :: r => b + 256 * leToNat r

/-- Four bytes, little-endian. -/
def leBytes4 (x : Nat) : List Nat := [x % 256, x / 256 % 256, x / 65536 % 256, x / 16777216 % 256]
/-- Four bytes, big-endian (used for the domain tag). -/
def beBytes4 (x : Nat) : List Nat := [x / 16777216 % 256, x / 65536 % 256, x / 256 % 256, x % 256]
/-- Eight bytes, little-endian. -/
def leBytes8 (x : Nat) : List Nat := (List.range 8).map (fun k => x / 256 ^ k % 256)

theorem leBytes4_bytes (x : Nat) : Bytes (leBytes4 x) := by
  intro y hy; simp only [leBytes4, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl <;> omega
theorem beBytes4_bytes (x : Nat) : Bytes (beBytes4 x) := by
  intro y hy; simp only [beBytes4, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl <;> omega

theorem leToNat_leBytes4 (x : Nat) (h : x < 4294967296) : leToNat (leBytes4 x) = x := by
  simp only [leBytes4, leToNat]; omega


/-- The first n 16-bit limbs of a scalar, least significant first. -/
def u16s (x n : Nat) : List Nat := (List.range n).map (fun k => x / 65536 ^ k % 65536)

/-- Reads a little-endian 16-bit limb stream back into a number. -/
def fromU16s : List Nat → Nat
  | [] => 0
  | a :: r => a + 65536 * fromU16s r

theorem u16s_succ (x n : Nat) : u16s x (n + 1) = (x % 65536) :: u16s (x / 65536) n := by
  simp only [u16s, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · norm_num
  · apply List.map_congr_left
    intro k _
    simp [Function.comp, pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]

/-- Decoding a scalar's limbs recovers the scalar when it fits its wire width. -/
theorem fromU16s_u16s : ∀ (n x : Nat), x < 65536 ^ n → fromU16s (u16s x n) = x := by
  intro n
  induction n with
  | zero => intro x hx; simp at hx; simp [u16s, fromU16s, hx]
  | succ m ih =>
      intro x hx
      rw [u16s_succ, fromU16s, ih (x / 65536) (by
        have : (65536 : Nat) ^ (m + 1) = 65536 ^ m * 65536 := by ring
        rw [this] at hx
        omega)]
      omega

/-- Re-encoding a decoded 16-bit limb list gives the same limbs back. -/
theorem u16s_fromU16s : ∀ (n : Nat) (l : List Nat), l.length = n → (∀ x ∈ l, x < 65536) →
    u16s (fromU16s l) n = l := by
  intro n
  induction n with
  | zero =>
      intro l hl _
      match l with
      | [] => simp [u16s]
      | a :: t => simp at hl
  | succ m ih =>
      intro l hl hb
      match l with
      | [] => simp at hl
      | a :: r =>
          have ha : a < 65536 := hb a (by simp)
          have hr : r.length = m := by simp at hl; omega
          rw [fromU16s, u16s_succ]
          rw [show (a + 65536 * fromU16s r) % 65536 = a from by omega,
            show (a + 65536 * fromU16s r) / 65536 = fromU16s r from by omega]
          rw [ih r hr (fun y hy => hb y (by simp [hy]))]

/-- A decoded scalar fits its wire width. -/
theorem fromU16s_lt : ∀ (n : Nat) (l : List Nat), l.length = n → (∀ x ∈ l, x < 65536) →
    fromU16s l < 65536 ^ n := by
  intro n
  induction n with
  | zero =>
      intro l hl _
      match l with
      | [] => simp [fromU16s]
      | a :: t => simp at hl
  | succ m ih =>
      intro l hl hb
      match l with
      | [] => simp at hl
      | a :: r =>
          have ha : a < 65536 := hb a (by simp)
          have hr : r.length = m := by simp at hl; omega
          have hrec := ih r hr (fun y hy => hb y (by simp [hy]))
          rw [fromU16s]
          have : (65536 : Nat) ^ (m + 1) = 65536 ^ m * 65536 := by ring
          rw [this]
          omega

/-- Packs 32 bytes into 16 limbs of two bytes each, low byte first. -/
def bytes16 : List Nat → List Nat
  | a :: b :: r => (a + 256 * b) :: bytes16 r
  | _ => []

/-- Reads 48 bytes as 12 little-endian u32 limbs; these must be canonical. -/
def rootLimbs : List Nat → List Nat
  | a :: b :: c :: d :: r => (a + 256 * b + 65536 * c + 16777216 * d) :: rootLimbs r
  | _ => []

/-- The header as the PoW path reads it: byte fields as byte lists, scalars as numbers. -/
structure RawHeader where
  nVersion : Nat
  hashPrev : List Nat
  payloadRoot : List Nat
  nTime : Nat
  nBits : Nat
  nNonce : Nat
  stateRoot : List Nat
  rulesVersion : Nat
  extraNonce : Nat
  ringRoot : List Nat
  executionRoot : List Nat
  bridgeRoot : List Nat
  baseFee : Nat

/-- Well-formedness: every byte field has its deployed length and every scalar fits its width. -/
structure HeaderWF (h : RawHeader) : Prop where
  hashPrev_len : h.hashPrev.length = 32
  payloadRoot_len : h.payloadRoot.length = 32
  stateRoot_len : h.stateRoot.length = 48
  ringRoot_len : h.ringRoot.length = 48
  executionRoot_len : h.executionRoot.length = 48
  bridgeRoot_len : h.bridgeRoot.length = 48
  hashPrev_bytes : Bytes h.hashPrev
  payloadRoot_bytes : Bytes h.payloadRoot
  stateRoot_bytes : Bytes h.stateRoot
  ringRoot_bytes : Bytes h.ringRoot
  executionRoot_bytes : Bytes h.executionRoot
  bridgeRoot_bytes : Bytes h.bridgeRoot
  nVersion_u32 : h.nVersion < 4294967296
  nTime_u32 : h.nTime < 4294967296
  nBits_u32 : h.nBits < 4294967296
  nNonce_u32 : h.nNonce < 4294967296
  rulesVersion_u32 : h.rulesVersion < 4294967296
  extraNonce_u64 : h.extraNonce < 18446744073709551616
  baseFee_u64 : h.baseFee < 18446744073709551616

/-- Decidable mirror of `HeaderWF`. -/
def headerWFB (h : RawHeader) : Bool :=
  decide (h.hashPrev.length = 32) && decide (h.payloadRoot.length = 32)
 && decide (h.stateRoot.length = 48)
  && decide (h.ringRoot.length = 48) && decide (h.executionRoot.length = 48)
  && decide (h.bridgeRoot.length = 48)
  && bytesB h.hashPrev && bytesB h.payloadRoot && bytesB h.stateRoot
  && bytesB h.ringRoot && bytesB h.executionRoot && bytesB h.bridgeRoot
  && decide (h.nVersion < 4294967296) && decide (h.nTime < 4294967296)
  && decide (h.nBits < 4294967296) && decide (h.nNonce < 4294967296)
  && decide (h.rulesVersion < 4294967296) && decide (h.extraNonce < 18446744073709551616)
  && decide (h.baseFee < 18446744073709551616)

theorem headerWFB_iff {h : RawHeader} : headerWFB h = true ↔ HeaderWF h := by
  simp only [headerWFB, Bool.and_eq_true, decide_eq_true_eq, bytesB_iff]
  constructor
  · intro H
    exact ⟨H.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, H.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, H.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, H.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, H.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, H.1.1.1.1.1.1.1.1.1.1.1.1.1.2, H.1.1.1.1.1.1.1.1.1.1.1.1.2, H.1.1.1.1.1.1.1.1.1.1.1.2, H.1.1.1.1.1.1.1.1.1.1.2, H.1.1.1.1.1.1.1.1.1.2, H.1.1.1.1.1.1.1.1.2, H.1.1.1.1.1.1.1.2, H.1.1.1.1.1.1.2, H.1.1.1.1.1.2, H.1.1.1.1.2, H.1.1.1.2, H.1.1.2, H.1.2, H.2⟩
  · intro H
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨H.hashPrev_len, H.payloadRoot_len⟩, H.stateRoot_len⟩, H.ringRoot_len⟩, H.executionRoot_len⟩, H.bridgeRoot_len⟩, H.hashPrev_bytes⟩, H.payloadRoot_bytes⟩, H.stateRoot_bytes⟩, H.ringRoot_bytes⟩, H.executionRoot_bytes⟩, H.bridgeRoot_bytes⟩, H.nVersion_u32⟩, H.nTime_u32⟩, H.nBits_u32⟩, H.nNonce_u32⟩, H.rulesVersion_u32⟩, H.extraNonce_u64⟩, H.baseFee_u64⟩

/-- The raw header prefix: the header fields concatenated in wire order. -/
def serializePrefix (h : RawHeader) : List Nat :=
  leBytes4 h.nVersion ++ h.hashPrev ++ h.payloadRoot ++ leBytes4 h.nTime ++ leBytes4 h.nBits
  ++ leBytes4 h.nNonce ++ h.stateRoot ++ leBytes4 h.rulesVersion ++ leBytes8 h.extraNonce
  ++ h.ringRoot ++ h.executionRoot ++ h.bridgeRoot ++ leBytes8 h.baseFee

/-- A well-formed header serialises to exactly `PREFIX_LEN` bytes. -/
theorem serializePrefix_len {h : RawHeader} (W : HeaderWF h) :
    (serializePrefix h).length = PREFIX_LEN := by
  simp [serializePrefix, PREFIX_LEN, leBytes4, leBytes8, W.hashPrev_len, W.payloadRoot_len,
    W.stateRoot_len, W.ringRoot_len, W.executionRoot_len, W.bridgeRoot_len]

def powLimbs (h : RawHeader) : List Nat :=
  let core :=
    [DOM_POW] ++ u16s h.nVersion 2 ++ bytes16 h.hashPrev ++ bytes16 h.payloadRoot
    ++ u16s h.nTime 2 ++ u16s h.nBits 2 ++ u16s h.nNonce 2
    ++ rootLimbs h.stateRoot ++ u16s h.rulesVersion 2 ++ u16s h.extraNonce 4
    ++ rootLimbs h.ringRoot ++ rootLimbs h.executionRoot ++ rootLimbs h.bridgeRoot
    ++ u16s h.baseFee 4
  core ++ List.replicate (POW_LIMB_SLOTS - core.length) 0


def PW_OFF_NVERSION : Nat := 1
def PW_OFF_HASHPREV : Nat := 3
def PW_OFF_NBITS : Nat := 37
def PW_OFF_STATEROOT : Nat := 41
def PW_OFF_RULESVERSION : Nat := 53
def PW_OFF_RINGROOT : Nat := 59
def PW_OFF_EXECROOT : Nat := 71
def PW_OFF_BRIDGEROOT : Nat := 83
def PW_OFF_BASEFEE : Nat := 95


theorem u16s_length (x n : Nat) : (u16s x n).length = n := by simp [u16s]

theorem u16s_lt (x n k : Nat) : (u16s x n).getD k 0 < 65536 := by
  rcases Nat.lt_or_ge k n with h | h
  · rw [Specie.GetD.eq_getElem _ _ (by simpa [u16s_length] using h)]
    simp only [u16s, List.getElem_map, List.getElem_range]
    omega
  · rw [Specie.GetD.eq_default]
    · norm_num
    · simpa [u16s_length] using h

theorem u16s_mem_lt {x n z : Nat} (hz : z ∈ u16s x n) : z < 65536 := by
  simp only [u16s, List.mem_map, List.mem_range] at hz
  obtain ⟨k, -, rfl⟩ := hz
  omega

theorem bytes16_length : ∀ (n : Nat) (l : List Nat), l.length = 2 * n → (bytes16 l).length = n := by
  intro n
  induction n with
  | zero =>
      intro l hl
      match l with
      | [] => simp [bytes16]
      | a :: t => simp at hl
  | succ m ih =>
      intro l hl
      match l with
      | [] => simp at hl
      | [a] => simp at hl; omega
      | a :: b :: r =>
          have hr : r.length = 2 * m := by simp at hl; omega
          simp [bytes16, ih r hr]

theorem bytes16_mem_lt : ∀ (n : Nat) (l : List Nat), l.length = 2 * n → Bytes l →
    ∀ z ∈ bytes16 l, z < 65536 := by
  intro n
  induction n with
  | zero =>
      intro l hl _ z hz
      match l with
      | [] => simp [bytes16] at hz
      | a :: t => simp at hl
  | succ m ih =>
      intro l hl hb z hz
      match l with
      | [] => simp at hl
      | [a] => simp at hl; omega
      | a :: b :: r =>
          have hr : r.length = 2 * m := by simp at hl; omega
          simp only [bytes16, List.mem_cons] at hz
          rcases hz with rfl | hz
          · have ha : a < 256 := hb a (by simp)
            have hbb : b < 256 := hb b (by simp)
            omega
          · exact ih r hr (fun y hy => hb y (by simp [hy])) z hz

theorem rootLimbs_length : ∀ (n : Nat) (l : List Nat), l.length = 4 * n →
    (rootLimbs l).length = n := by
  intro n
  induction n with
  | zero =>
      intro l hl
      match l with
      | [] => simp [rootLimbs]
      | a :: t => simp at hl
  | succ m ih =>
      intro l hl
      match l with
      | [] => simp at hl
      | [a] => simp at hl; omega
      | [a, b] => simp at hl; omega
      | [a, b, c] => simp at hl; omega
      | a :: b :: c :: d :: r =>
          have hr : r.length = 4 * m := by simp at hl; omega
          simp [rootLimbs, ih r hr]

def powLimbsCore (h : RawHeader) : List Nat :=
  [DOM_POW] ++ u16s h.nVersion 2 ++ bytes16 h.hashPrev ++ bytes16 h.payloadRoot
  ++ u16s h.nTime 2 ++ u16s h.nBits 2 ++ u16s h.nNonce 2
  ++ rootLimbs h.stateRoot ++ u16s h.rulesVersion 2 ++ u16s h.extraNonce 4
  ++ rootLimbs h.ringRoot ++ rootLimbs h.executionRoot ++ rootLimbs h.bridgeRoot
  ++ u16s h.baseFee 4

theorem powLimbs_eq_core (h : RawHeader) :
    powLimbs h = powLimbsCore h ++ List.replicate (POW_LIMB_SLOTS - (powLimbsCore h).length) 0 :=
  rfl

/-- The meaningful limb prefix of a well-formed header has 99 limbs. -/
theorem powLimbsCore_length {h : RawHeader} (W : HeaderWF h) : (powLimbsCore h).length = 99 := by
  simp [powLimbsCore, u16s_length,
    bytes16_length 16 _ (by rw [W.hashPrev_len]),
    bytes16_length 16 _ (by rw [W.payloadRoot_len]),
    rootLimbs_length 12 _ (by rw [W.stateRoot_len]),
    rootLimbs_length 12 _ (by rw [W.ringRoot_len]),
    rootLimbs_length 12 _ (by rw [W.executionRoot_len]),
    rootLimbs_length 12 _ (by rw [W.bridgeRoot_len])]

/-- The padded limb stream of a well-formed header has `POW_LIMB_SLOTS` limbs. -/
theorem powLimbs_length {h : RawHeader} (W : HeaderWF h) :
    (powLimbs h).length = POW_LIMB_SLOTS := by
  rw [powLimbs_eq_core]
  simp only [List.length_append, List.length_replicate, powLimbsCore_length W]
  norm_num [POW_LIMB_SLOTS]

/-- The domain tag sits at index 0 of the limb stream. -/
theorem powLimbs_dom (h : RawHeader) : (powLimbs h).getD 0 0 = DOM_POW := by
  rw [powLimbs_eq_core]
  simp [powLimbsCore]

theorem getD_replicate_zero (n k : Nat) : (List.replicate n 0).getD k 0 = 0 := by
  rcases Nat.lt_or_ge k n with h | h
  · rw [Specie.GetD.eq_getElem _ _ (by simpa using h)]
    simp
  · rw [Specie.GetD.eq_default]
    simpa using h

theorem powLimbs_padding {h : RawHeader} (W : HeaderWF h) :
    ∀ j, 99 ≤ j → j < POW_LIMB_SLOTS → (powLimbs h).getD j 0 = 0 := by
  intro j h1 _
  rw [powLimbs_eq_core, Specie.GetD.append_right _ _ _ _
    (show (powLimbsCore h).length ≤ j by rw [powLimbsCore_length W]; exact h1)]
  exact getD_replicate_zero _ _


def cat : List (List Nat) → List Nat
  | [] => []
  | p :: r => p ++ cat r

def powPieces (h : RawHeader) : List (List Nat) :=
  [[DOM_POW], u16s h.nVersion 2, bytes16 h.hashPrev, bytes16 h.payloadRoot,
   u16s h.nTime 2, u16s h.nBits 2, u16s h.nNonce 2,
   rootLimbs h.stateRoot, u16s h.rulesVersion 2, u16s h.extraNonce 4,
   rootLimbs h.ringRoot, rootLimbs h.executionRoot, rootLimbs h.bridgeRoot,
   u16s h.baseFee 4]

theorem powLimbsCore_eq_cat (h : RawHeader) : powLimbsCore h = cat (powPieces h) := by
  simp [powLimbsCore, powPieces, cat]

def pieceOff (ps : List (List Nat)) (i : Nat) : Nat := ((ps.take i).map List.length).sum

theorem pieceOff_zero (ps : List (List Nat)) : pieceOff ps 0 = 0 := by simp [pieceOff]

theorem pieceOff_cons (p : List Nat) (ps : List (List Nat)) (i : Nat) :
    pieceOff (p :: ps) (i + 1) = p.length + pieceOff ps i := by
  simp [pieceOff]

/-- Reading a concatenation at a piece's offset yields that piece's own element. -/
theorem getD_cat_slice : ∀ (ps : List (List Nat)) (i k : Nat),
    k < (ps.getD i []).length → (cat ps).getD (pieceOff ps i + k) 0 = (ps.getD i []).getD k 0 := by
  intro ps
  induction ps with
  | nil => intro i k hk; simp at hk
  | cons p r ih =>
      intro i k hk
      cases i with
      | zero =>
          rw [pieceOff_zero, Nat.zero_add]
          simp only [cat]
          rw [Specie.GetD.append _ _ _ _ (by simpa using hk)]
          simp
      | succ j =>
          rw [pieceOff_cons]
          simp only [cat]
          rw [show p.length + pieceOff r j + k = p.length + (pieceOff r j + k) from by omega]
          rw [Specie.GetD.append_right _ _ _ _ (by omega)]
          rw [show p.length + (pieceOff r j + k) - p.length = pieceOff r j + k from by omega]
          exact ih j k (by simpa using hk)

theorem getD_powLimbs_slice {h : RawHeader} (W : HeaderWF h) (i k : Nat)
    (hk : k < ((powPieces h).getD i []).length)
    (hin : pieceOff (powPieces h) i + k < 99) :
    (powLimbs h).getD (pieceOff (powPieces h) i + k) 0 = ((powPieces h).getD i []).getD k 0 := by
  rw [powLimbs_eq_core, Specie.GetD.append _ _ _ _ (by rw [powLimbsCore_length W]; exact hin),
    powLimbsCore_eq_cat]
  exact getD_cat_slice _ i k hk


theorem pieceOff_nversion {h : RawHeader} (W : HeaderWF h) :
    pieceOff (powPieces h) 1 = PW_OFF_NVERSION := by
  simp [pieceOff, powPieces, PW_OFF_NVERSION]

theorem pieceOff_hashprev {h : RawHeader} (W : HeaderWF h) :
    pieceOff (powPieces h) 2 = PW_OFF_HASHPREV := by
  simp [pieceOff, powPieces, u16s_length, PW_OFF_HASHPREV]

theorem pieceOff_nbits {h : RawHeader} (W : HeaderWF h) :
    pieceOff (powPieces h) 5 = PW_OFF_NBITS := by
  simp [pieceOff, powPieces, u16s_length, PW_OFF_NBITS,
    bytes16_length 16 _ (by rw [W.hashPrev_len]), bytes16_length 16 _ (by rw [W.payloadRoot_len])]

theorem pieceOff_stateroot {h : RawHeader} (W : HeaderWF h) :
    pieceOff (powPieces h) 7 = PW_OFF_STATEROOT := by
  simp [pieceOff, powPieces, u16s_length, PW_OFF_STATEROOT,
    bytes16_length 16 _ (by rw [W.hashPrev_len]), bytes16_length 16 _ (by rw [W.payloadRoot_len])]

theorem pieceOff_rulesversion {h : RawHeader} (W : HeaderWF h) :
    pieceOff (powPieces h) 8 = PW_OFF_RULESVERSION := by
  simp [pieceOff, powPieces, u16s_length, PW_OFF_RULESVERSION,
    bytes16_length 16 _ (by rw [W.hashPrev_len]), bytes16_length 16 _ (by rw [W.payloadRoot_len]),
    rootLimbs_length 12 _ (by rw [W.stateRoot_len])]

theorem pieceOff_ringroot {h : RawHeader} (W : HeaderWF h) :
    pieceOff (powPieces h) 10 = PW_OFF_RINGROOT := by
  simp [pieceOff, powPieces, u16s_length, PW_OFF_RINGROOT,
    bytes16_length 16 _ (by rw [W.hashPrev_len]), bytes16_length 16 _ (by rw [W.payloadRoot_len]),
    rootLimbs_length 12 _ (by rw [W.stateRoot_len])]

theorem pieceOff_execroot {h : RawHeader} (W : HeaderWF h) :
    pieceOff (powPieces h) 11 = PW_OFF_EXECROOT := by
  simp [pieceOff, powPieces, u16s_length, PW_OFF_EXECROOT,
    bytes16_length 16 _ (by rw [W.hashPrev_len]), bytes16_length 16 _ (by rw [W.payloadRoot_len]),
    rootLimbs_length 12 _ (by rw [W.stateRoot_len]), rootLimbs_length 12 _ (by rw [W.ringRoot_len])]

theorem pieceOff_bridgeroot {h : RawHeader} (W : HeaderWF h) :
    pieceOff (powPieces h) 12 = PW_OFF_BRIDGEROOT := by
  simp [pieceOff, powPieces, u16s_length, PW_OFF_BRIDGEROOT,
    bytes16_length 16 _ (by rw [W.hashPrev_len]), bytes16_length 16 _ (by rw [W.payloadRoot_len]),
    rootLimbs_length 12 _ (by rw [W.stateRoot_len]), rootLimbs_length 12 _ (by rw [W.ringRoot_len]),
    rootLimbs_length 12 _ (by rw [W.executionRoot_len])]

theorem pieceOff_basefee {h : RawHeader} (W : HeaderWF h) :
    pieceOff (powPieces h) 13 = PW_OFF_BASEFEE := by
  simp [pieceOff, powPieces, u16s_length, PW_OFF_BASEFEE,
    bytes16_length 16 _ (by rw [W.hashPrev_len]), bytes16_length 16 _ (by rw [W.payloadRoot_len]),
    rootLimbs_length 12 _ (by rw [W.stateRoot_len]), rootLimbs_length 12 _ (by rw [W.ringRoot_len]),
    rootLimbs_length 12 _ (by rw [W.executionRoot_len]), rootLimbs_length 12 _ (by rw [W.bridgeRoot_len])]


theorem powLimbs_nbits_slice {h : RawHeader} (W : HeaderWF h) (k : Nat) (hk : k < 2) :
    (powLimbs h).getD (PW_OFF_NBITS + k) 0 = (u16s h.nBits 2).getD k 0 := by
  rw [← pieceOff_nbits W]
  rw [getD_powLimbs_slice W 5 k (by simp [powPieces, u16s_length]; omega)
    (by rw [pieceOff_nbits W]; unfold PW_OFF_NBITS; omega)]
  simp [powPieces]

theorem powLimbs_nbits_lt {h : RawHeader} (W : HeaderWF h) (k : Nat) (hk : k < 2) :
    (powLimbs h).getD (PW_OFF_NBITS + k) 0 < 65536 := by
  rw [powLimbs_nbits_slice W k hk]
  exact u16s_lt _ _ _

theorem powLimbs_hashprev_slice {h : RawHeader} (W : HeaderWF h) (k : Nat) (hk : k < 16) :
    (powLimbs h).getD (PW_OFF_HASHPREV + k) 0 = (bytes16 h.hashPrev).getD k 0 := by
  rw [← pieceOff_hashprev W]
  rw [getD_powLimbs_slice W 2 k
    (by simp [powPieces, bytes16_length 16 _ (by rw [W.hashPrev_len])]; omega)
    (by rw [pieceOff_hashprev W]; unfold PW_OFF_HASHPREV; omega)]
  simp [powPieces]

theorem powLimbs_hashprev_lt {h : RawHeader} (W : HeaderWF h) (k : Nat) (hk : k < 16) :
    (powLimbs h).getD (PW_OFF_HASHPREV + k) 0 < 65536 := by
  rw [powLimbs_hashprev_slice W k hk]
  have hlen : (bytes16 h.hashPrev).length = 16 := bytes16_length 16 _ (by rw [W.hashPrev_len])
  rw [Specie.GetD.eq_getElem _ _ (by rw [hlen]; exact hk)]
  exact bytes16_mem_lt 16 _ (by rw [W.hashPrev_len]) W.hashPrev_bytes _
    (List.getElem_mem (by rw [hlen]; exact hk))

theorem powLimbs_stateroot_slice {h : RawHeader} (W : HeaderWF h) (k : Nat) (hk : k < 12) :
    (powLimbs h).getD (PW_OFF_STATEROOT + k) 0 = (rootLimbs h.stateRoot).getD k 0 := by
  rw [← pieceOff_stateroot W]
  rw [getD_powLimbs_slice W 7 k
    (by simp [powPieces, rootLimbs_length 12 _ (by rw [W.stateRoot_len])]; omega)
    (by rw [pieceOff_stateroot W]; unfold PW_OFF_STATEROOT; omega)]
  simp [powPieces]

theorem powLimbs_ringroot_slice {h : RawHeader} (W : HeaderWF h) (k : Nat) (hk : k < 12) :
    (powLimbs h).getD (PW_OFF_RINGROOT + k) 0 = (rootLimbs h.ringRoot).getD k 0 := by
  rw [← pieceOff_ringroot W]
  rw [getD_powLimbs_slice W 10 k
    (by simp [powPieces, rootLimbs_length 12 _ (by rw [W.ringRoot_len])]; omega)
    (by rw [pieceOff_ringroot W]; unfold PW_OFF_RINGROOT; omega)]
  simp [powPieces]


/-- Splits 16-bit limbs into bytes, low byte first. -/
def unbytes16 : List Nat → List Nat
  | [] => []
  | a :: r => (a % 256) :: (a / 256 % 256) :: unbytes16 r

/-- Splits 32-bit limbs into four little-endian bytes each. -/
def unrootLimbs : List Nat → List Nat
  | [] => []
  | a :: r =>
      (a % 256) :: (a / 256 % 256) :: (a / 65536 % 256) :: (a / 16777216 % 256) :: unrootLimbs r

theorem unbytes16_length : ∀ (l : List Nat), (unbytes16 l).length = 2 * l.length := by
  intro l
  induction l with
  | nil => simp [unbytes16]
  | cons a r ih => simp [unbytes16, ih]; omega

theorem unbytes16_bytes : ∀ (l : List Nat), Bytes (unbytes16 l) := by
  intro l
  induction l with
  | nil => intro x hx; simp [unbytes16] at hx
  | cons a r ih =>
      intro x hx
      simp only [unbytes16, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · omega
      · omega
      · exact ih x hx

theorem unrootLimbs_length : ∀ (l : List Nat), (unrootLimbs l).length = 4 * l.length := by
  intro l
  induction l with
  | nil => simp [unrootLimbs]
  | cons a r ih => simp [unrootLimbs, ih]; omega

theorem unrootLimbs_bytes : ∀ (l : List Nat), Bytes (unrootLimbs l) := by
  intro l
  induction l with
  | nil => intro x hx; simp [unrootLimbs] at hx
  | cons a r ih =>
      intro x hx
      simp only [unrootLimbs, List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | rfl | hx
      · omega
      · omega
      · omega
      · omega
      · exact ih x hx

/-- Packing the byte split of 16-bit limbs returns the limbs. -/
theorem bytes16_unbytes16 : ∀ (l : List Nat), (∀ x ∈ l, x < 65536) → bytes16 (unbytes16 l) = l := by
  intro l
  induction l with
  | nil => intro _; simp [unbytes16, bytes16]
  | cons a r ih =>
      intro hb
      have ha : a < 65536 := hb a (by simp)
      simp only [unbytes16, bytes16]
      rw [ih (fun y hy => hb y (by simp [hy]))]
      congr 1
      omega

theorem unbytes16_bytes16 : ∀ (n : Nat) (l : List Nat), l.length = 2 * n → Bytes l →
    unbytes16 (bytes16 l) = l := by
  intro n
  induction n with
  | zero =>
      intro l hl _
      match l with
      | [] => simp [bytes16, unbytes16]
      | a :: t => simp at hl
  | succ m ih =>
      intro l hl hb
      match l with
      | [] => simp at hl
      | [a] => simp at hl; omega
      | a :: c :: r =>
          have hr : r.length = 2 * m := by simp at hl; omega
          have ha : a < 256 := hb a (by simp)
          have hc : c < 256 := hb c (by simp)
          simp only [bytes16, unbytes16]
          rw [ih r hr (fun y hy => hb y (by simp [hy]))]
          have e1 : (a + 256 * c) % 256 = a := by omega
          have e2 : (a + 256 * c) / 256 % 256 = c := by omega
          rw [e1, e2]

theorem unbytes16_getD : ∀ (l : List Nat) (k : Nat), k < 2 * l.length →
    (unbytes16 l).getD k 0 = (l.getD (k / 2) 0 / 256 ^ (k % 2)) % 256 := by
  intro l
  induction l with
  | nil => intro k hk; simp at hk
  | cons a r ih =>
      intro k hk
      match k with
      | 0 => simp [unbytes16]
      | 1 => simp [unbytes16]
      | (j + 2) =>
          have hj : j < 2 * r.length := by simp at hk; omega
          have e : (j + 2) / 2 = j / 2 + 1 := by omega
          have e' : (j + 2) % 2 = j % 2 := by omega
          rw [show unbytes16 (a :: r) = (a % 256) :: (a / 256 % 256) :: unbytes16 r from rfl,
            List.getD_cons_succ, List.getD_cons_succ, e, e', List.getD_cons_succ]
          exact ih j hj

/-- Packing the byte split of 32-bit limbs returns the limbs. -/
theorem rootLimbs_unrootLimbs : ∀ (l : List Nat), (∀ x ∈ l, x < 4294967296) →
    rootLimbs (unrootLimbs l) = l := by
  intro l
  induction l with
  | nil => intro _; simp [unrootLimbs, rootLimbs]
  | cons a r ih =>
      intro hb
      have ha : a < 4294967296 := hb a (by simp)
      simp only [unrootLimbs, rootLimbs]
      rw [ih (fun y hy => hb y (by simp [hy]))]
      congr 1
      omega


def powWidths : List Nat := [1, 2, 16, 16, 2, 2, 2, 12, 2, 4, 12, 12, 12, 4]

def wOff (i : Nat) : Nat := (powWidths.take i).sum

theorem powWidths_sum : powWidths.sum = 99 := by decide

theorem wOff_nversion : wOff 1 = PW_OFF_NVERSION := by decide
theorem wOff_hashprev : wOff 2 = PW_OFF_HASHPREV := by decide
theorem wOff_nbits : wOff 5 = PW_OFF_NBITS := by decide
theorem wOff_stateroot : wOff 7 = PW_OFF_STATEROOT := by decide
theorem wOff_rulesversion : wOff 8 = PW_OFF_RULESVERSION := by decide
theorem wOff_ringroot : wOff 10 = PW_OFF_RINGROOT := by decide
theorem wOff_execroot : wOff 11 = PW_OFF_EXECROOT := by decide
theorem wOff_bridgeroot : wOff 12 = PW_OFF_BRIDGEROOT := by decide
theorem wOff_basefee : wOff 13 = PW_OFF_BASEFEE := by decide

def sliceAt (v : List Nat) (off w : Nat) : List Nat := (v.drop off).take w

theorem sliceAt_length (v : List Nat) (off w : Nat) (h : off + w ≤ v.length) :
    (sliceAt v off w).length = w := by
  simp only [sliceAt, List.length_take, List.length_drop]
  omega

def catSlices (v : List Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | w :: r, off => sliceAt v off w ++ catSlices v r (off + w)

/-- Contiguous slices of the declared widths concatenate to the prefix they cover. -/
theorem catSlices_eq_take (v : List Nat) : ∀ (ws : List Nat) (off : Nat),
    catSlices v ws off = (v.drop off).take ws.sum := by
  intro ws
  induction ws with
  | nil => intro off; simp [catSlices]
  | cons w r ih =>
      intro off
      simp only [catSlices, ih, List.sum_cons, sliceAt]
      rw [List.take_add]
      congr 1
      rw [List.drop_drop]

theorem catSlices_powWidths (v : List Nat) : catSlices v powWidths 0 = v.take 99 := by
  rw [catSlices_eq_take, powWidths_sum]
  simp


/-- Per-position limb bound: the field order on Word-root positions, 2^16 elsewhere. -/
def limbBoundAt (j : Nat) : Nat :=
  if (PW_OFF_STATEROOT ≤ j ∧ j < PW_OFF_STATEROOT + 12)
      ∨ (PW_OFF_RINGROOT ≤ j ∧ j < PW_OFF_BRIDGEROOT + 12) then ORDER else 65536

theorem limbBoundAt_scalar (j : Nat)
    (h : j < PW_OFF_STATEROOT ∨ (PW_OFF_STATEROOT + 12 ≤ j ∧ j < PW_OFF_RINGROOT)
      ∨ PW_OFF_BRIDGEROOT + 12 ≤ j) : limbBoundAt j = 65536 := by
  unfold limbBoundAt
  unfold PW_OFF_STATEROOT PW_OFF_RINGROOT PW_OFF_BRIDGEROOT at h
  unfold PW_OFF_STATEROOT PW_OFF_RINGROOT PW_OFF_BRIDGEROOT
  split_ifs with hc
  · exfalso; omega
  · rfl

theorem limbBoundAt_root (j : Nat)
    (h : (PW_OFF_STATEROOT ≤ j ∧ j < PW_OFF_STATEROOT + 12)
      ∨ (PW_OFF_RINGROOT ≤ j ∧ j < PW_OFF_BRIDGEROOT + 12)) : limbBoundAt j = ORDER := by
  unfold limbBoundAt
  rw [if_pos h]

/-- A limb vector is in the pinned domain: right length, domain tag, zero padding, bounded limbs. -/
structure DomainOk (v : List Nat) : Prop where
  len : v.length = POW_LIMB_SLOTS
  dom : v.getD 0 0 = DOM_POW
  padding : ∀ j, 99 ≤ j → j < POW_LIMB_SLOTS → v.getD j 0 = 0
  bounded : ∀ j, 1 ≤ j → j < 99 → v.getD j 0 < limbBoundAt j

/-- Decidable mirror of `DomainOk`. -/
def domainOkB (v : List Nat) : Bool :=
  decide (v.length = POW_LIMB_SLOTS) && decide (v.getD 0 0 = DOM_POW)
  && ((List.range (POW_LIMB_SLOTS - 99)).all (fun i => decide (v.getD (99 + i) 0 = 0)))
  && ((List.range 98).all (fun i => decide (v.getD (1 + i) 0 < limbBoundAt (1 + i))))

theorem domainOkB_iff {v : List Nat} : domainOkB v = true ↔ DomainOk v := by
  unfold domainOkB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨⟨hl, hd⟩, hp⟩, hb⟩
    refine ⟨hl, hd, ?_, ?_⟩
    · intro j h1 h2
      have hx := hp (j - 99) (by unfold POW_LIMB_SLOTS at h2 ⊢; omega)
      rwa [show 99 + (j - 99) = j from by omega] at hx
    · intro j h1 h2
      have hx := hb (j - 1) (by omega)
      rwa [show 1 + (j - 1) = j from by omega] at hx
  · intro D
    exact ⟨⟨⟨D.len, D.dom⟩,
      fun i hi => D.padding (99 + i) (by omega) (by unfold POW_LIMB_SLOTS at hi ⊢; omega)⟩,
      fun i hi => D.bounded (1 + i) (by omega) (by omega)⟩

def decodedHeader (v : List Nat) : RawHeader :=
  { nVersion := fromU16s (sliceAt v (wOff 1) 2),
    hashPrev := unbytes16 (sliceAt v (wOff 2) 16),
    payloadRoot := unbytes16 (sliceAt v (wOff 3) 16),
    nTime := fromU16s (sliceAt v (wOff 4) 2),
    nBits := fromU16s (sliceAt v (wOff 5) 2),
    nNonce := fromU16s (sliceAt v (wOff 6) 2),
    stateRoot := unrootLimbs (sliceAt v (wOff 7) 12),
    rulesVersion := fromU16s (sliceAt v (wOff 8) 2),
    extraNonce := fromU16s (sliceAt v (wOff 9) 4),
    ringRoot := unrootLimbs (sliceAt v (wOff 10) 12),
    executionRoot := unrootLimbs (sliceAt v (wOff 11) 12),
    bridgeRoot := unrootLimbs (sliceAt v (wOff 12) 12),
    baseFee := fromU16s (sliceAt v (wOff 13) 4) }

/-- Decodes a limb vector to a header, rejecting anything outside the pinned domain. -/
def decodeHeader (v : List Nat) : Option RawHeader :=
  if domainOkB v then some (decodedHeader v) else none


theorem decodeHeader_none_of_not_domain {v : List Nat} (h : ¬ DomainOk v) : decodeHeader v = none := by
  unfold decodeHeader
  rw [if_neg (fun hb => h (domainOkB_iff.mp hb))]

theorem decodeHeader_none_of_length {v : List Nat} (h : v.length ≠ POW_LIMB_SLOTS) :
    decodeHeader v = none := decodeHeader_none_of_not_domain (fun D => h D.len)

theorem decodeHeader_none_of_dom {v : List Nat} (h : v.getD 0 0 ≠ DOM_POW) :
    decodeHeader v = none := decodeHeader_none_of_not_domain (fun D => h D.dom)

theorem decodeHeader_none_of_padding {v : List Nat} {j : Nat} (h1 : 99 ≤ j)
    (h2 : j < POW_LIMB_SLOTS) (h : v.getD j 0 ≠ 0) : decodeHeader v = none :=
  decodeHeader_none_of_not_domain (fun D => h (D.padding j h1 h2))

theorem decodeHeader_none_of_range {v : List Nat} {j : Nat} (h1 : 1 ≤ j) (h2 : j < 99)
    (h : limbBoundAt j ≤ v.getD j 0) : decodeHeader v = none :=
  decodeHeader_none_of_not_domain (fun D => absurd (D.bounded j h1 h2) (by omega))


theorem decodeHeader_isSome {v : List Nat} (D : DomainOk v) : ∃ h, decodeHeader v = some h := by
  unfold decodeHeader
  rw [if_pos (domainOkB_iff.mpr D)]
  exact ⟨_, rfl⟩


theorem sliceAt_getD (v : List Nat) (off w k : Nat) (hlen : off + w ≤ v.length) (hk : k < w) :
    (sliceAt v off w).getD k 0 = v.getD (off + k) 0 := by
  have h1 : k < (sliceAt v off w).length := by rw [sliceAt_length v off w hlen]; exact hk
  have h2 : off + k < v.length := by omega
  rw [Specie.GetD.eq_getElem _ _ h1, Specie.GetD.eq_getElem _ _ h2]
  simp [sliceAt]

theorem sliceAt_mem_lt (v : List Nat) (off w B : Nat) (hlen : off + w ≤ v.length)
    (hb : ∀ k, k < w → v.getD (off + k) 0 < B) : ∀ x ∈ sliceAt v off w, x < B := by
  intro x hx
  have hlx : (sliceAt v off w).length = w := sliceAt_length v off w hlen
  obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hx
  have hkw : k < w := by rw [← hlx]; exact hk
  have hx' : x = v.getD (off + k) 0 := by
    rw [← heq, ← Specie.GetD.eq_getElem _ _ hk, sliceAt_getD v off w k hlen hkw]
  rw [hx']
  exact hb k hkw

theorem decoded_scalar_lt {v : List Nat} (D : DomainOk v) (off w : Nat)
    (h1 : 1 ≤ off) (h2 : off + w ≤ 99)
    (hsc : ∀ k, k < w → limbBoundAt (off + k) = 65536) :
    fromU16s (sliceAt v off w) < 65536 ^ w := by
  have hv : off + w ≤ v.length := by rw [D.len]; unfold POW_LIMB_SLOTS; omega
  refine fromU16s_lt w _ (sliceAt_length v off w hv) ?_
  refine sliceAt_mem_lt v off w 65536 hv ?_
  intro k hk
  rw [← hsc k hk]
  exact D.bounded (off + k) (by omega) (by omega)

theorem decoded_digest_len {v : List Nat} (D : DomainOk v) (off : Nat) (h : off + 16 ≤ 99) :
    (unbytes16 (sliceAt v off 16)).length = 32 := by
  rw [unbytes16_length, sliceAt_length v off 16 (by rw [D.len]; unfold POW_LIMB_SLOTS; omega)]

theorem decoded_root_len {v : List Nat} (D : DomainOk v) (off : Nat) (h : off + 12 ≤ 99) :
    (unrootLimbs (sliceAt v off 12)).length = 48 := by
  rw [unrootLimbs_length, sliceAt_length v off 12 (by rw [D.len]; unfold POW_LIMB_SLOTS; omega)]


theorem decodeHeader_wf {v : List Nat} {h : RawHeader} (he : decodeHeader v = some h) :
    HeaderWF h := by
  unfold decodeHeader at he
  by_cases hb : domainOkB v
  · have hD : DomainOk v := domainOkB_iff.mp hb
    rw [if_pos hb] at he
    have heq := Option.some_inj.mp he
    subst heq
    unfold decodedHeader
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, unbytes16_bytes _, unbytes16_bytes _, unrootLimbs_bytes _,
      unrootLimbs_bytes _, unrootLimbs_bytes _, unrootLimbs_bytes _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact decoded_digest_len hD (wOff 2) (by decide)
    · exact decoded_digest_len hD (wOff 3) (by decide)
    · exact decoded_root_len hD (wOff 7) (by decide)
    · exact decoded_root_len hD (wOff 10) (by decide)
    · exact decoded_root_len hD (wOff 11) (by decide)
    · exact decoded_root_len hD (wOff 12) (by decide)
    · have hs := decoded_scalar_lt hD (wOff 1) 2 (by decide) (by decide)
        (fun k hk => limbBoundAt_scalar _ (by
          unfold wOff powWidths PW_OFF_STATEROOT PW_OFF_RINGROOT PW_OFF_BRIDGEROOT
          simp
          try omega))
      norm_num at hs ⊢
      try omega
    · have hs := decoded_scalar_lt hD (wOff 4) 2 (by decide) (by decide)
        (fun k hk => limbBoundAt_scalar _ (by
          unfold wOff powWidths PW_OFF_STATEROOT PW_OFF_RINGROOT PW_OFF_BRIDGEROOT
          simp
          try omega))
      norm_num at hs ⊢
      try omega
    · have hs := decoded_scalar_lt hD (wOff 5) 2 (by decide) (by decide)
        (fun k hk => limbBoundAt_scalar _ (by
          unfold wOff powWidths PW_OFF_STATEROOT PW_OFF_RINGROOT PW_OFF_BRIDGEROOT
          simp
          try omega))
      norm_num at hs ⊢
      try omega
    · have hs := decoded_scalar_lt hD (wOff 6) 2 (by decide) (by decide)
        (fun k hk => limbBoundAt_scalar _ (by
          unfold wOff powWidths PW_OFF_STATEROOT PW_OFF_RINGROOT PW_OFF_BRIDGEROOT
          simp
          try omega))
      norm_num at hs ⊢
      try omega
    · have hs := decoded_scalar_lt hD (wOff 8) 2 (by decide) (by decide)
        (fun k hk => limbBoundAt_scalar _ (by
          unfold wOff powWidths PW_OFF_STATEROOT PW_OFF_RINGROOT PW_OFF_BRIDGEROOT
          simp
          try omega))
      norm_num at hs ⊢
      try omega
    · have hs := decoded_scalar_lt hD (wOff 9) 4 (by decide) (by decide)
        (fun k hk => limbBoundAt_scalar _ (by
          unfold wOff powWidths PW_OFF_STATEROOT PW_OFF_RINGROOT PW_OFF_BRIDGEROOT
          simp
          try omega))
      norm_num at hs ⊢
      try omega
    · have hs := decoded_scalar_lt hD (wOff 13) 4 (by decide) (by decide)
        (fun k hk => limbBoundAt_scalar _ (by
          unfold wOff powWidths PW_OFF_STATEROOT PW_OFF_RINGROOT PW_OFF_BRIDGEROOT
          simp
          try omega))
      norm_num at hs ⊢
      try omega
  · rw [if_neg hb] at he
    exact absurd he (by simp)


theorem list_len_one {l : List Nat} (h : l.length = 1) : l = [l.getD 0 0] := by
  match l with
  | [] => simp at h
  | [a] => simp
  | a :: b :: t => simp at h

theorem list_len_two {l : List Nat} (h : l.length = 2) : l = [l.getD 0 0, l.getD 1 0] := by
  match l with
  | [] => simp at h
  | [a] => simp at h
  | [a, b] => simp
  | a :: b :: c :: t => simp at h

theorem fromU16s_sliceAt_two {v : List Nat} {off : Nat} (h : off + 2 ≤ v.length) :
    fromU16s (sliceAt v off 2) = v.getD off 0 + 65536 * v.getD (off + 1) 0 := by
  have hl : (sliceAt v off 2).length = 2 := sliceAt_length v off 2 h
  rw [list_len_two hl, sliceAt_getD v off 2 0 h (by omega),
    sliceAt_getD v off 2 1 h (by omega)]
  show v.getD (off + 0) 0 + 65536 * (v.getD (off + 1) 0 + 65536 * 0) = _
  rw [Nat.add_zero]
  omega

theorem sliceAt_zero_one {v : List Nat} (D : DomainOk v) : sliceAt v 0 1 = [DOM_POW] := by
  have hv : 1 ≤ v.length := by rw [D.len]; unfold POW_LIMB_SLOTS; omega
  have h1 : (sliceAt v 0 1).length = 1 := sliceAt_length v 0 1 (by omega)
  rw [list_len_one h1, sliceAt_getD v 0 1 0 (by omega) (by omega), Nat.add_zero]
  exact congrArg (fun x => [x]) D.dom

theorem slice_lt_16 {v : List Nat} (D : DomainOk v) (off w : Nat) (h1 : 1 ≤ off) (h2 : off + w ≤ 99)
    (hsc : ∀ k, k < w → limbBoundAt (off + k) = 65536) : ∀ x ∈ sliceAt v off w, x < 65536 := by
  refine sliceAt_mem_lt v off w 65536 (by rw [D.len]; unfold POW_LIMB_SLOTS; omega) ?_
  intro k hk
  rw [← hsc k hk]
  exact D.bounded (off + k) (by omega) (by omega)

theorem slice_lt_32 {v : List Nat} (D : DomainOk v) (off : Nat) (h1 : 1 ≤ off) (h2 : off + 12 ≤ 99)
    (hrt : ∀ k, k < 12 → limbBoundAt (off + k) = ORDER) :
    ∀ x ∈ sliceAt v off 12, x < 4294967296 := by
  refine sliceAt_mem_lt v off 12 4294967296 (by rw [D.len]; unfold POW_LIMB_SLOTS; omega) ?_
  intro k hk
  have hb := D.bounded (off + k) (by omega) (by omega)
  rw [hrt k hk] at hb
  unfold ORDER at hb
  omega

theorem reenc_scalar {v : List Nat} (D : DomainOk v) (off w : Nat) (h1 : 1 ≤ off)
    (h2 : off + w ≤ 99) (hsc : ∀ k, k < w → limbBoundAt (off + k) = 65536) :
    u16s (fromU16s (sliceAt v off w)) w = sliceAt v off w :=
  u16s_fromU16s w _ (sliceAt_length v off w (by rw [D.len]; unfold POW_LIMB_SLOTS; omega))
    (slice_lt_16 D off w h1 h2 hsc)

theorem reenc_digest {v : List Nat} (D : DomainOk v) (off : Nat) (h1 : 1 ≤ off)
    (h2 : off + 16 ≤ 99) (hsc : ∀ k, k < 16 → limbBoundAt (off + k) = 65536) :
    bytes16 (unbytes16 (sliceAt v off 16)) = sliceAt v off 16 :=
  bytes16_unbytes16 _ (slice_lt_16 D off 16 h1 h2 hsc)

theorem reenc_root {v : List Nat} (D : DomainOk v) (off : Nat) (h1 : 1 ≤ off)
    (h2 : off + 12 ≤ 99) (hrt : ∀ k, k < 12 → limbBoundAt (off + k) = ORDER) :
    rootLimbs (unrootLimbs (sliceAt v off 12)) = sliceAt v off 12 :=
  rootLimbs_unrootLimbs _ (slice_lt_32 D off h1 h2 hrt)


theorem powLimbsCore_decodedHeader {v : List Nat} (D : DomainOk v) :
    powLimbsCore (decodedHeader v) = v.take 99 := by
  have e0 : [DOM_POW] = sliceAt v 0 1 := (sliceAt_zero_one D).symm
  have sc : ∀ (off w : Nat), (∀ k, k < w → (off + k) < 41 ∨ (53 ≤ off + k ∧ off + k < 59)
      ∨ 95 ≤ off + k) → ∀ k, k < w → limbBoundAt (off + k) = 65536 := by
    intro off w hr k hk
    exact limbBoundAt_scalar _ (by
      unfold PW_OFF_STATEROOT PW_OFF_RINGROOT PW_OFF_BRIDGEROOT
      rcases hr k hk with h | h | h <;> omega)
  have rt : ∀ (off : Nat), (∀ k, k < 12 → (41 ≤ off + k ∧ off + k < 53)
      ∨ (59 ≤ off + k ∧ off + k < 95)) → ∀ k, k < 12 → limbBoundAt (off + k) = ORDER := by
    intro off hr k hk
    exact limbBoundAt_root _ (by
      unfold PW_OFF_STATEROOT PW_OFF_RINGROOT PW_OFF_BRIDGEROOT
      rcases hr k hk with h | h <;> omega)
  have e1 := reenc_scalar D 1 2 (by norm_num) (by norm_num) (sc 1 2 (by omega))
  have e2 := reenc_digest D 3 (by norm_num) (by norm_num) (sc 3 16 (by omega))
  have e3 := reenc_digest D 19 (by norm_num) (by norm_num) (sc 19 16 (by omega))
  have e4 := reenc_scalar D 35 2 (by norm_num) (by norm_num) (sc 35 2 (by omega))
  have e5 := reenc_scalar D 37 2 (by norm_num) (by norm_num) (sc 37 2 (by omega))
  have e6 := reenc_scalar D 39 2 (by norm_num) (by norm_num) (sc 39 2 (by omega))
  have e7 := reenc_root D 41 (by norm_num) (by norm_num) (rt 41 (by omega))
  have e8 := reenc_scalar D 53 2 (by norm_num) (by norm_num) (sc 53 2 (by omega))
  have e9 := reenc_scalar D 55 4 (by norm_num) (by norm_num) (sc 55 4 (by omega))
  have e10 := reenc_root D 59 (by norm_num) (by norm_num) (rt 59 (by omega))
  have e11 := reenc_root D 71 (by norm_num) (by norm_num) (rt 71 (by omega))
  have e12 := reenc_root D 83 (by norm_num) (by norm_num) (rt 83 (by omega))
  have e13 := reenc_scalar D 95 4 (by norm_num) (by norm_num) (sc 95 4 (by omega))
  rw [← catSlices_powWidths v]
  unfold powLimbsCore decodedHeader
  rw [show wOff 1 = 1 from by decide, show wOff 2 = 3 from by decide,
    show wOff 3 = 19 from by decide, show wOff 4 = 35 from by decide,
    show wOff 5 = 37 from by decide, show wOff 6 = 39 from by decide,
    show wOff 7 = 41 from by decide, show wOff 8 = 53 from by decide,
    show wOff 9 = 55 from by decide, show wOff 10 = 59 from by decide,
    show wOff 11 = 71 from by decide, show wOff 12 = 83 from by decide,
    show wOff 13 = 95 from by decide]
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e0]
  simp [catSlices, powWidths, List.append_assoc]

theorem powLimbs_decodedHeader {v : List Nat} (D : DomainOk v) : powLimbs (decodedHeader v) = v := by
  have hwf : HeaderWF (decodedHeader v) := by
    refine decodeHeader_wf (v := v) ?_
    unfold decodeHeader
    rw [if_pos (domainOkB_iff.mpr D)]
  have hlen : (powLimbs (decodedHeader v)).length = v.length := by
    rw [powLimbs_length hwf, D.len]
  refine List.ext_getElem hlen ?_
  intro i h1 h2
  rw [← Specie.GetD.eq_getElem _ (0 : Nat) h1, ← Specie.GetD.eq_getElem _ (0 : Nat) h2]
  rcases Nat.lt_or_ge i 99 with hi | hi
  ·
    rw [powLimbs_eq_core, Specie.GetD.append _ _ _ _ (by rw [powLimbsCore_length hwf]; exact hi),
      powLimbsCore_decodedHeader D]
    rw [Specie.GetD.eq_getElem _ (0 : Nat)
        (by rw [List.length_take, D.len]; unfold POW_LIMB_SLOTS; omega),
      Specie.GetD.eq_getElem _ (0 : Nat) h2, List.getElem_take]
  ·
    have hup : i < POW_LIMB_SLOTS := by rw [← D.len]; exact h2
    rw [powLimbs_padding hwf i hi hup, D.padding i hi hup]

theorem powLimbs_decodeHeader {v : List Nat} {h : RawHeader} (he : decodeHeader v = some h) :
    powLimbs h = v := by
  unfold decodeHeader at he
  by_cases hb : domainOkB v
  · rw [if_pos hb] at he
    rw [← Option.some_inj.mp he]
    exact powLimbs_decodedHeader (domainOkB_iff.mp hb)
  · rw [if_neg hb] at he
    exact absurd he (by simp)

theorem decodedHeader_eq_of_decode {v : List Nat} {h : RawHeader} (he : decodeHeader v = some h) :
    decodedHeader v = h := by
  unfold decodeHeader at he
  by_cases hb : domainOkB v
  · rw [if_pos hb] at he
    exact Option.some_inj.mp he
  · rw [if_neg hb] at he
    exact absurd he (by simp)


theorem getD_rangeMap_pow (n : Nat) (f : Nat → Nat) (j : Nat) (hj : j < n) :
    ((List.range n).map f).getD j 0 = f j := by
  rw [Specie.GetD.eq_getElem _ _ (by simpa using hj)]
  simp

def goodVector : List Nat :=
  (List.range POW_LIMB_SLOTS).map (fun j =>
    if j = 0 then DOM_POW
    else if 99 ≤ j then 0
    else if (41 ≤ j ∧ j < 53) ∨ (59 ≤ j ∧ j < 95) then 1000000
    else 258)

theorem goodVector_length : goodVector.length = POW_LIMB_SLOTS := by simp [goodVector]

theorem goodVector_domainOk : DomainOk goodVector := by
  refine ⟨goodVector_length, ?_, ?_, ?_⟩
  · rw [goodVector, getD_rangeMap_pow _ _ 0 (by unfold POW_LIMB_SLOTS; omega)]
    norm_num
  · intro j h1 h2
    rw [goodVector, getD_rangeMap_pow _ _ j (by unfold POW_LIMB_SLOTS at h2 ⊢; omega)]
    rw [if_neg (show ¬(j = 0) by omega), if_pos h1]
  · intro j h1 h2
    rw [goodVector, getD_rangeMap_pow _ _ j (by unfold POW_LIMB_SLOTS; omega)]
    rw [if_neg (show ¬(j = 0) by omega), if_neg (show ¬(99 ≤ j) by omega)]
    by_cases hr : (41 ≤ j ∧ j < 53) ∨ (59 ≤ j ∧ j < 95)
    · rw [if_pos hr, limbBoundAt_root j (by
        unfold PW_OFF_STATEROOT PW_OFF_RINGROOT PW_OFF_BRIDGEROOT; omega)]
      unfold ORDER; omega
    · rw [if_neg hr, limbBoundAt_scalar j (by
        unfold PW_OFF_STATEROOT PW_OFF_RINGROOT PW_OFF_BRIDGEROOT; omega)]
      omega

theorem goodVector_roundTrips :
    (∃ h, decodeHeader goodVector = some h)
    ∧ HeaderWF (decodedHeader goodVector)
    ∧ powLimbs (decodedHeader goodVector) = goodVector := by
  refine ⟨decodeHeader_isSome goodVector_domainOk, ?_,
    powLimbs_decodedHeader goodVector_domainOk⟩
  refine decodeHeader_wf (v := goodVector) ?_
  unfold decodeHeader
  rw [if_pos (domainOkB_iff.mpr goodVector_domainOk)]

theorem getD_set_self {l : List Nat} {i x : Nat} (h : i < l.length) : (l.set i x).getD i 0 = x := by
  rw [Specie.GetD.eq_getElem _ _ (by simpa using h)]
  simp

theorem reject_wrong_tag : decodeHeader (goodVector.set 0 (DOM_POW + 1)) = none := by
  refine decodeHeader_none_of_dom ?_
  rw [getD_set_self (by rw [goodVector_length]; unfold POW_LIMB_SLOTS; omega)]
  omega

theorem reject_nonzero_padding : decodeHeader (goodVector.set 99 1) = none := by
  refine decodeHeader_none_of_padding (j := 99) (by omega) (by unfold POW_LIMB_SLOTS; omega) ?_
  rw [getD_set_self (by rw [goodVector_length]; unfold POW_LIMB_SLOTS; omega)]
  omega

theorem reject_scalar_at_65536 : decodeHeader (goodVector.set 1 65536) = none := by
  refine decodeHeader_none_of_range (j := 1) (by omega) (by omega) ?_
  rw [getD_set_self (by rw [goodVector_length]; unfold POW_LIMB_SLOTS; omega),
    limbBoundAt_scalar 1 (by unfold PW_OFF_STATEROOT PW_OFF_RINGROOT PW_OFF_BRIDGEROOT; omega)]

theorem reject_root_at_order : decodeHeader (goodVector.set 41 ORDER) = none := by
  refine decodeHeader_none_of_range (j := 41) (by omega) (by omega) ?_
  rw [getD_set_self (by rw [goodVector_length]; unfold POW_LIMB_SLOTS; omega),
    limbBoundAt_root 41 (by unfold PW_OFF_STATEROOT PW_OFF_RINGROOT PW_OFF_BRIDGEROOT; omega)]



theorem bytes16_inj : ∀ (n : Nat) (l₁ l₂ : List Nat), l₁.length = 2 * n → l₂.length = 2 * n →
    Bytes l₁ → Bytes l₂ → bytes16 l₁ = bytes16 l₂ → l₁ = l₂ := by
  intro n
  induction n with
  | zero =>
      intro l₁ l₂ h1 h2 _ _ _
      match l₁, l₂ with
      | [], [] => rfl
      | [], _ :: _ => simp at h2
      | _ :: _, _ => simp at h1
  | succ m ih =>
      intro l₁ l₂ h1 h2 b1 b2 he
      match l₁, l₂ with
      | [], _ => simp at h1
      | [a], _ => simp at h1; omega
      | a :: b :: r, [] => simp at h2
      | a :: b :: r, [c] => simp at h2; omega
      | a :: b :: r, c :: d :: t =>
          simp only [bytes16, List.cons.injEq] at he
          have ha : a < 256 := b1 a (by simp)
          have hb : b < 256 := b1 b (by simp)
          have hc : c < 256 := b2 c (by simp)
          have hd : d < 256 := b2 d (by simp)
          have hac : a = c ∧ b = d := by omega
          have hrt : r = t := by
            refine ih r t (by simp at h1; omega) (by simp at h2; omega)
              (fun y hy => b1 y (by simp [hy])) (fun y hy => b2 y (by simp [hy])) he.2
          rw [hac.1, hac.2, hrt]

theorem rootLimbs_inj : ∀ (n : Nat) (l₁ l₂ : List Nat), l₁.length = 4 * n → l₂.length = 4 * n →
    Bytes l₁ → Bytes l₂ → rootLimbs l₁ = rootLimbs l₂ → l₁ = l₂ := by
  intro n
  induction n with
  | zero =>
      intro l₁ l₂ h1 h2 _ _ _
      match l₁, l₂ with
      | [], [] => rfl
      | [], _ :: _ => simp at h2
      | _ :: _, _ => simp at h1
  | succ m ih =>
      intro l₁ l₂ h1 h2 b1 b2 he
      match l₁, l₂ with
      | [], _ => simp at h1
      | [a], _ => simp at h1; omega
      | [a, b], _ => simp at h1; omega
      | [a, b, c], _ => simp at h1; omega
      | a :: b :: c :: d :: r, [] => simp at h2
      | a :: b :: c :: d :: r, [e] => simp at h2; omega
      | a :: b :: c :: d :: r, [e, f] => simp at h2; omega
      | a :: b :: c :: d :: r, [e, f, g] => simp at h2; omega
      | a :: b :: c :: d :: r, e :: f :: g :: i :: t =>
          simp only [rootLimbs, List.cons.injEq] at he
          have ha : a < 256 := b1 a (by simp)
          have hb : b < 256 := b1 b (by simp)
          have hc : c < 256 := b1 c (by simp)
          have hd : d < 256 := b1 d (by simp)
          have he1 : e < 256 := b2 e (by simp)
          have hf : f < 256 := b2 f (by simp)
          have hg : g < 256 := b2 g (by simp)
          have hi : i < 256 := b2 i (by simp)
          have hq : a = e ∧ b = f ∧ c = g ∧ d = i := by omega
          have hrt : r = t := by
            refine ih r t (by simp at h1; omega) (by simp at h2; omega)
              (fun y hy => b1 y (by simp [hy])) (fun y hy => b2 y (by simp [hy])) he.2
          rw [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, hrt]

/-- The four Word-root fields of a header have only canonical limbs. -/
def RootsCanonical (h : RawHeader) : Prop :=
  RootCanonical (rootLimbs h.stateRoot) ∧ RootCanonical (rootLimbs h.ringRoot)
  ∧ RootCanonical (rootLimbs h.executionRoot) ∧ RootCanonical (rootLimbs h.bridgeRoot)


theorem leBytes8_length (x : Nat) : (leBytes8 x).length = 8 := by simp [leBytes8]

theorem leToNat_leBytes8 (x : Nat) (h : x < 18446744073709551616) : leToNat (leBytes8 x) = x := by
  simp only [leBytes8, List.range, List.range.loop, List.map_cons, List.map_nil, leToNat]
  omega

/-- Equal serialized prefixes give equal header fields. -/
theorem serializePrefix_recovers_fields {h₁ h₂ : RawHeader} (W₁ : HeaderWF h₁) (W₂ : HeaderWF h₂)
    (he : serializePrefix h₁ = serializePrefix h₂) :
    h₁.nVersion = h₂.nVersion ∧ h₁.hashPrev = h₂.hashPrev ∧ h₁.payloadRoot = h₂.payloadRoot
    ∧ h₁.nTime = h₂.nTime ∧ h₁.nBits = h₂.nBits ∧ h₁.nNonce = h₂.nNonce
    ∧ h₁.stateRoot = h₂.stateRoot ∧ h₁.rulesVersion = h₂.rulesVersion
    ∧ h₁.extraNonce = h₂.extraNonce ∧ h₁.ringRoot = h₂.ringRoot
    ∧ h₁.executionRoot = h₂.executionRoot ∧ h₁.bridgeRoot = h₂.bridgeRoot
    ∧ h₁.baseFee = h₂.baseFee := by
  rw [serializePrefix, serializePrefix] at he
  obtain ⟨he, e_bf⟩ := List.append_inj' he (by simp [leBytes8_length])
  obtain ⟨he, e_br⟩ := List.append_inj' he (by rw [W₁.bridgeRoot_len, W₂.bridgeRoot_len])
  obtain ⟨he, e_xr⟩ := List.append_inj' he (by rw [W₁.executionRoot_len, W₂.executionRoot_len])
  obtain ⟨he, e_qr⟩ := List.append_inj' he (by rw [W₁.ringRoot_len, W₂.ringRoot_len])
  obtain ⟨he, e_en⟩ := List.append_inj' he (by simp [leBytes8_length])
  obtain ⟨he, e_rv⟩ := List.append_inj' he (by simp [leBytes4])
  obtain ⟨he, e_sr⟩ := List.append_inj' he (by rw [W₁.stateRoot_len, W₂.stateRoot_len])
  obtain ⟨he, e_nn⟩ := List.append_inj' he (by simp [leBytes4])
  obtain ⟨he, e_nb⟩ := List.append_inj' he (by simp [leBytes4])
  obtain ⟨he, e_nt⟩ := List.append_inj' he (by simp [leBytes4])
  obtain ⟨he, e_pr⟩ := List.append_inj' he (by rw [W₁.payloadRoot_len, W₂.payloadRoot_len])
  obtain ⟨he, e_hp⟩ := List.append_inj' he (by rw [W₁.hashPrev_len, W₂.hashPrev_len])
  have b4 : ∀ {x y : Nat}, x < 4294967296 → y < 4294967296 → leBytes4 x = leBytes4 y → x = y := by
    intro x y hx hy h
    rw [← leToNat_leBytes4 x hx, ← leToNat_leBytes4 y hy, h]
  have b8 : ∀ {x y : Nat}, x < 18446744073709551616 → y < 18446744073709551616 →
      leBytes8 x = leBytes8 y → x = y := by
    intro x y hx hy h
    rw [← leToNat_leBytes8 x hx, ← leToNat_leBytes8 y hy, h]
  exact ⟨b4 W₁.nVersion_u32 W₂.nVersion_u32 he, e_hp, e_pr,
    b4 W₁.nTime_u32 W₂.nTime_u32 e_nt, b4 W₁.nBits_u32 W₂.nBits_u32 e_nb,
    b4 W₁.nNonce_u32 W₂.nNonce_u32 e_nn, e_sr,
    b4 W₁.rulesVersion_u32 W₂.rulesVersion_u32 e_rv,
    b8 W₁.extraNonce_u64 W₂.extraNonce_u64 e_en, e_qr, e_xr, e_br,
    b8 W₁.baseFee_u64 W₂.baseFee_u64 e_bf⟩

/-- A raw header is determined by its serialized fields. -/
theorem rawHeader_eq_of_fields {h₁ h₂ : RawHeader}
    (e1 : h₁.nVersion = h₂.nVersion) (e2 : h₁.hashPrev = h₂.hashPrev)
    (e3 : h₁.payloadRoot = h₂.payloadRoot) (e4 : h₁.nTime = h₂.nTime)
    (e5 : h₁.nBits = h₂.nBits) (e6 : h₁.nNonce = h₂.nNonce)
    (e7 : h₁.stateRoot = h₂.stateRoot) (e8 : h₁.rulesVersion = h₂.rulesVersion)
    (e9 : h₁.extraNonce = h₂.extraNonce) (e10 : h₁.ringRoot = h₂.ringRoot)
    (e11 : h₁.executionRoot = h₂.executionRoot) (e12 : h₁.bridgeRoot = h₂.bridgeRoot)
    (e13 : h₁.baseFee = h₂.baseFee) : h₁ = h₂ := by
  cases h₁
  cases h₂
  simp only [RawHeader.mk.injEq]
  exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩

theorem rawHeader_eq_of_prefix_eq {h₁ h₂ : RawHeader} (W₁ : HeaderWF h₁) (W₂ : HeaderWF h₂)
    (he : serializePrefix h₁ = serializePrefix h₂) : h₁ = h₂ := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ :=
    serializePrefix_recovers_fields W₁ W₂ he
  exact rawHeader_eq_of_fields e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13

theorem powLimbs_eq_of_prefix_eq {h₁ h₂ : RawHeader} (W₁ : HeaderWF h₁) (W₂ : HeaderWF h₂)
    (he : serializePrefix h₁ = serializePrefix h₂) : powLimbs h₁ = powLimbs h₂ := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ :=
    serializePrefix_recovers_fields W₁ W₂ he
  rw [powLimbs_eq_core, powLimbs_eq_core]
  simp only [powLimbsCore]
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]

theorem prefix_ne_of_powLimbs_ne {h₁ h₂ : RawHeader} (W₁ : HeaderWF h₁) (W₂ : HeaderWF h₂)
    (hne : powLimbs h₁ ≠ powLimbs h₂) : serializePrefix h₁ ≠ serializePrefix h₂ :=
  fun he => hne (powLimbs_eq_of_prefix_eq W₁ W₂ he)

theorem powLimbs_recovers_fields {h₁ h₂ : RawHeader} (W₁ : HeaderWF h₁) (W₂ : HeaderWF h₂)
    (he : powLimbs h₁ = powLimbs h₂) :
    h₁.nVersion = h₂.nVersion ∧ h₁.hashPrev = h₂.hashPrev ∧ h₁.payloadRoot = h₂.payloadRoot
    ∧ h₁.nTime = h₂.nTime ∧ h₁.nBits = h₂.nBits ∧ h₁.nNonce = h₂.nNonce
    ∧ h₁.stateRoot = h₂.stateRoot ∧ h₁.rulesVersion = h₂.rulesVersion
    ∧ h₁.extraNonce = h₂.extraNonce ∧ h₁.ringRoot = h₂.ringRoot
    ∧ h₁.executionRoot = h₂.executionRoot ∧ h₁.bridgeRoot = h₂.bridgeRoot
    ∧ h₁.baseFee = h₂.baseFee := by
  have hcore : powLimbsCore h₁ = powLimbsCore h₂ := by
    rw [powLimbs_eq_core, powLimbs_eq_core] at he
    exact (List.append_inj he (by rw [powLimbsCore_length W₁, powLimbsCore_length W₂])).1
  rw [powLimbsCore, powLimbsCore] at hcore
  obtain ⟨hcore, e_bf⟩ := List.append_inj' hcore (by simp [u16s_length])
  obtain ⟨hcore, e_br⟩ := List.append_inj' hcore
    (by rw [rootLimbs_length 12 _ (by rw [W₁.bridgeRoot_len]),
      rootLimbs_length 12 _ (by rw [W₂.bridgeRoot_len])])
  obtain ⟨hcore, e_xr⟩ := List.append_inj' hcore
    (by rw [rootLimbs_length 12 _ (by rw [W₁.executionRoot_len]),
      rootLimbs_length 12 _ (by rw [W₂.executionRoot_len])])
  obtain ⟨hcore, e_qr⟩ := List.append_inj' hcore
    (by rw [rootLimbs_length 12 _ (by rw [W₁.ringRoot_len]),
      rootLimbs_length 12 _ (by rw [W₂.ringRoot_len])])
  obtain ⟨hcore, e_en⟩ := List.append_inj' hcore (by simp [u16s_length])
  obtain ⟨hcore, e_rv⟩ := List.append_inj' hcore (by simp [u16s_length])
  obtain ⟨hcore, e_sr⟩ := List.append_inj' hcore
    (by rw [rootLimbs_length 12 _ (by rw [W₁.stateRoot_len]),
      rootLimbs_length 12 _ (by rw [W₂.stateRoot_len])])
  obtain ⟨hcore, e_nn⟩ := List.append_inj' hcore (by simp [u16s_length])
  obtain ⟨hcore, e_nb⟩ := List.append_inj' hcore (by simp [u16s_length])
  obtain ⟨hcore, e_nt⟩ := List.append_inj' hcore (by simp [u16s_length])
  obtain ⟨hcore, e_pr⟩ := List.append_inj' hcore
    (by rw [bytes16_length 16 _ (by rw [W₁.payloadRoot_len]),
      bytes16_length 16 _ (by rw [W₂.payloadRoot_len])])
  obtain ⟨hcore, e_hp⟩ := List.append_inj' hcore
    (by rw [bytes16_length 16 _ (by rw [W₁.hashPrev_len]),
      bytes16_length 16 _ (by rw [W₂.hashPrev_len])])
  obtain ⟨-, e_nv⟩ := List.append_inj' hcore (by simp [u16s_length])
  have sc2 : ∀ {x y : Nat}, x < 4294967296 → y < 4294967296 → u16s x 2 = u16s y 2 → x = y := by
    intro x y hx hy h
    rw [← fromU16s_u16s 2 x (by norm_num; omega), ← fromU16s_u16s 2 y (by norm_num; omega), h]
  have sc4 : ∀ {x y : Nat}, x < 18446744073709551616 → y < 18446744073709551616 →
      u16s x 4 = u16s y 4 → x = y := by
    intro x y hx hy h
    rw [← fromU16s_u16s 4 x (by norm_num; omega), ← fromU16s_u16s 4 y (by norm_num; omega), h]
  exact ⟨sc2 W₁.nVersion_u32 W₂.nVersion_u32 e_nv,
    bytes16_inj 16 _ _ (by rw [W₁.hashPrev_len]) (by rw [W₂.hashPrev_len])
      W₁.hashPrev_bytes W₂.hashPrev_bytes e_hp,
    bytes16_inj 16 _ _ (by rw [W₁.payloadRoot_len]) (by rw [W₂.payloadRoot_len])
      W₁.payloadRoot_bytes W₂.payloadRoot_bytes e_pr,
    sc2 W₁.nTime_u32 W₂.nTime_u32 e_nt,
    sc2 W₁.nBits_u32 W₂.nBits_u32 e_nb,
    sc2 W₁.nNonce_u32 W₂.nNonce_u32 e_nn,
    rootLimbs_inj 12 _ _ (by rw [W₁.stateRoot_len]) (by rw [W₂.stateRoot_len])
      W₁.stateRoot_bytes W₂.stateRoot_bytes e_sr,
    sc2 W₁.rulesVersion_u32 W₂.rulesVersion_u32 e_rv,
    sc4 W₁.extraNonce_u64 W₂.extraNonce_u64 e_en,
    rootLimbs_inj 12 _ _ (by rw [W₁.ringRoot_len]) (by rw [W₂.ringRoot_len])
      W₁.ringRoot_bytes W₂.ringRoot_bytes e_qr,
    rootLimbs_inj 12 _ _ (by rw [W₁.executionRoot_len]) (by rw [W₂.executionRoot_len])
      W₁.executionRoot_bytes W₂.executionRoot_bytes e_xr,
    rootLimbs_inj 12 _ _ (by rw [W₁.bridgeRoot_len]) (by rw [W₂.bridgeRoot_len])
      W₁.bridgeRoot_bytes W₂.bridgeRoot_bytes e_br,
    sc4 W₁.baseFee_u64 W₂.baseFee_u64 e_bf⟩

/-- Limbs at the stateRoot positions are below the field order when roots are canonical. -/
theorem powLimbs_stateroot_lt {h : RawHeader} (W : HeaderWF h) (C : RootsCanonical h)
    (k : Nat) (hk : k < 12) : (powLimbs h).getD (PW_OFF_STATEROOT + k) 0 < ORDER := by
  rw [powLimbs_stateroot_slice W k hk]
  have hlen : (rootLimbs h.stateRoot).length = 12 := rootLimbs_length 12 _ (by rw [W.stateRoot_len])
  rw [Specie.GetD.eq_getElem _ _ (by rw [hlen]; exact hk)]
  exact C.1 _ (List.getElem_mem (by rw [hlen]; exact hk))

theorem powLimbs_ringroot_lt {h : RawHeader} (W : HeaderWF h) (C : RootsCanonical h)
    (k : Nat) (hk : k < 12) : (powLimbs h).getD (PW_OFF_RINGROOT + k) 0 < ORDER := by
  rw [powLimbs_ringroot_slice W k hk]
  have hlen : (rootLimbs h.ringRoot).length = 12 := rootLimbs_length 12 _ (by rw [W.ringRoot_len])
  rw [Specie.GetD.eq_getElem _ _ (by rw [hlen]; exact hk)]
  exact C.2.1 _ (List.getElem_mem (by rw [hlen]; exact hk))

theorem powLimbs_canonical {h : RawHeader} (W : HeaderWF h) (C : RootsCanonical h) :
    ∀ x ∈ powLimbs h, x < ORDER := by
  intro x hx
  rw [powLimbs_eq_core] at hx
  rcases List.mem_append.mp hx with hc | hp
  · have h16 : ∀ (y n : Nat), x ∈ u16s y n → x < ORDER :=
      fun y n hz => bytes16_limb_canonical _ (u16s_mem_lt hz)
    simp only [powLimbsCore, List.mem_append, List.mem_singleton] at hc
    rcases hc with (((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · subst h; unfold ORDER DOM_POW; norm_num
    · exact h16 _ _ h
    · exact bytes16_limb_canonical _
        (bytes16_mem_lt 16 _ (by rw [W.hashPrev_len]) W.hashPrev_bytes x h)
    · exact bytes16_limb_canonical _
        (bytes16_mem_lt 16 _ (by rw [W.payloadRoot_len]) W.payloadRoot_bytes x h)
    · exact h16 _ _ h
    · exact h16 _ _ h
    · exact h16 _ _ h
    · exact C.1 _ h
    · exact h16 _ _ h
    · exact h16 _ _ h
    · exact C.2.1 _ h
    · exact C.2.2.1 _ h
    · exact C.2.2.2 _ h
    · exact h16 _ _ h
  · rw [List.eq_of_mem_replicate hp]
    unfold ORDER; norm_num

def rootsCanonicalB (h : RawHeader) : Bool :=
  rootCanonicalB (rootLimbs h.stateRoot) && rootCanonicalB (rootLimbs h.ringRoot)
  && rootCanonicalB (rootLimbs h.executionRoot) && rootCanonicalB (rootLimbs h.bridgeRoot)

theorem rootsCanonicalB_iff {h : RawHeader} : rootsCanonicalB h = true ↔ RootsCanonical h := by
  simp [rootsCanonicalB, RootsCanonical, Bool.and_eq_true, rootCanonicalB_iff, and_assoc]

/-- The 12-limb Word starting at an offset of the limb stream. -/
def wordAt (l : List Nat) (off : Nat) : Word := fun i => (l.getD (off + i.val) 0 : Int)

/-- Groups the limb stream into Words; none exactly when a Word root is non-canonical. -/
def powWords (h : RawHeader) : Option (List Word) :=
  if rootsCanonicalB h then some ((List.range POW_WORDS).map (fun w => wordAt (powLimbs h) (w * 12)))
  else none

def foldWords : List Word → Option Word
  | [] => none
  | w :: r => some (r.foldl Specie.Poseidon2.PZ w)

def powDigest (h : RawHeader) : Option Word :=
  match powWords h with
  | none => none
  | some ws => foldWords ws

/-- The precommit digest as 48 bytes: 12 little-endian u32 limbs. -/
def powDigestBytes (d : Word) : List Nat :=
  (List.range 48).map (fun k => ((d ⟨k / 4 % 12, by omega⟩).toNat / 256 ^ (k % 4)) % 256)


structure Blake3Prim where
  blake3 : List Nat → List Nat
  blake3_len : ∀ b, (blake3 b).length = 32
  blake3_bytes : ∀ b, Bytes (blake3 b)

/-- The outer Blake3 preimage: tag, length, raw prefix, precommit; none on a non-canonical root. -/
def powPreimage (h : RawHeader) : Option (List Nat) :=
  (powDigest h).map (fun d =>
    beBytes4 DOM_POW_OUTER ++ leBytes4 PREFIX_LEN ++ serializePrefix h ++ powDigestBytes d)

theorem powDigestBytes_length (d : Word) : (powDigestBytes d).length = 48 := by
  simp [powDigestBytes]

theorem powPreimage_length {h : RawHeader} (W : HeaderWF h) {pre : List Nat}
    (hp : powPreimage h = some pre) : pre.length = 348 := by
  unfold powPreimage at hp
  cases hd : powDigest h with
  | none => rw [hd] at hp; simp at hp
  | some d =>
    rw [hd] at hp
    simp only [Option.map_some, Option.some.injEq] at hp
    subst hp
    simp [beBytes4, leBytes4, serializePrefix_len W, powDigestBytes_length, PREFIX_LEN]

/-- The preimage fits one 1024-byte Blake3 chunk. -/
theorem powPreimage_single_chunk {h : RawHeader} (W : HeaderWF h) {pre : List Nat}
    (hp : powPreimage h = some pre) : pre.length ≤ 1024 := by
  rw [powPreimage_length W hp]; omega


theorem serializePrefix_eq_of_preimage_eq {h₁ h₂ : RawHeader} {p₁ p₂ : List Nat}
    (hp₁ : powPreimage h₁ = some p₁) (hp₂ : powPreimage h₂ = some p₂) (he : p₁ = p₂) :
    serializePrefix h₁ = serializePrefix h₂ := by
  subst he
  unfold powPreimage at hp₁ hp₂
  cases hd₁ : powDigest h₁ with
  | none => rw [hd₁] at hp₁; simp at hp₁
  | some d₁ =>
    cases hd₂ : powDigest h₂ with
    | none => rw [hd₂] at hp₂; simp at hp₂
    | some d₂ =>
      rw [hd₁] at hp₁; rw [hd₂] at hp₂
      simp only [Option.map_some, Option.some.injEq] at hp₁ hp₂
      have hE : (beBytes4 DOM_POW_OUTER ++ leBytes4 PREFIX_LEN ++ serializePrefix h₁)
              ++ powDigestBytes d₁
          = (beBytes4 DOM_POW_OUTER ++ leBytes4 PREFIX_LEN ++ serializePrefix h₂)
              ++ powDigestBytes d₂ := by rw [hp₁, hp₂]
      have hlen : (powDigestBytes d₁).length = (powDigestBytes d₂).length := by
        rw [powDigestBytes_length, powDigestBytes_length]
      exact List.append_cancel_left (List.append_inj' hE hlen).1

theorem rawHeader_eq_of_preimage_eq {h₁ h₂ : RawHeader} (W₁ : HeaderWF h₁) (W₂ : HeaderWF h₂)
    {p₁ p₂ : List Nat} (hp₁ : powPreimage h₁ = some p₁) (hp₂ : powPreimage h₂ = some p₂)
    (he : p₁ = p₂) : h₁ = h₂ :=
  rawHeader_eq_of_prefix_eq W₁ W₂ (serializePrefix_eq_of_preimage_eq hp₁ hp₂ he)


theorem decoded_root_canonical {v : List Nat} (D : DomainOk v) (off : Nat)
    (h1 : 1 ≤ off) (h2 : off + 12 ≤ 99)
    (hr : ∀ k, k < 12 → limbBoundAt (off + k) = ORDER) :
    RootCanonical (rootLimbs (unrootLimbs (sliceAt v off 12))) := by
  have hb : ∀ k, k < 12 → v.getD (off + k) 0 < ORDER := by
    intro k hk
    have hx := D.bounded (off + k) (by omega) (by omega)
    rw [hr k hk] at hx; exact hx
  have hlen : off + 12 ≤ v.length := by rw [D.len]; unfold POW_LIMB_SLOTS; omega
  have hmem : ∀ x ∈ sliceAt v off 12, x < ORDER := sliceAt_mem_lt v off 12 ORDER hlen hb
  rw [rootLimbs_unrootLimbs _ (fun x hx => by have := hmem x hx; unfold ORDER at this; omega)]
  intro x hx; exact hmem x hx

theorem decodedHeader_rootsCanonical {v : List Nat} (D : DomainOk v) :
    RootsCanonical (decodedHeader v) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold decodedHeader <;> dsimp only
  · exact decoded_root_canonical D (wOff 7)
      (by rw [wOff_stateroot]; unfold PW_OFF_STATEROOT; omega)
      (by rw [wOff_stateroot]; unfold PW_OFF_STATEROOT; omega)
      (fun k hk => limbBoundAt_root _ (by
        rw [wOff_stateroot]; unfold PW_OFF_STATEROOT; omega))
  · exact decoded_root_canonical D (wOff 10)
      (by rw [wOff_ringroot]; unfold PW_OFF_RINGROOT; omega)
      (by rw [wOff_ringroot]; unfold PW_OFF_RINGROOT; omega)
      (fun k hk => limbBoundAt_root _ (by
        rw [wOff_ringroot]; unfold PW_OFF_RINGROOT PW_OFF_BRIDGEROOT; omega))
  · exact decoded_root_canonical D (wOff 11)
      (by rw [wOff_execroot]; unfold PW_OFF_EXECROOT; omega)
      (by rw [wOff_execroot]; unfold PW_OFF_EXECROOT; omega)
      (fun k hk => limbBoundAt_root _ (by
        rw [wOff_execroot]; unfold PW_OFF_EXECROOT PW_OFF_RINGROOT PW_OFF_BRIDGEROOT; omega))
  · exact decoded_root_canonical D (wOff 12)
      (by rw [wOff_bridgeroot]; unfold PW_OFF_BRIDGEROOT; omega)
      (by rw [wOff_bridgeroot]; unfold PW_OFF_BRIDGEROOT; omega)
      (fun k hk => limbBoundAt_root _ (by
        rw [wOff_bridgeroot]; unfold PW_OFF_BRIDGEROOT PW_OFF_RINGROOT; omega))

theorem foldWords_isSome {ws : List Word} (hne : ws ≠ []) : ∃ d, foldWords ws = some d := by
  cases ws with
  | nil => exact absurd rfl hne
  | cons w r => exact ⟨_, rfl⟩

theorem powDigest_isSome {h : RawHeader} (C : RootsCanonical h) : ∃ d, powDigest h = some d := by
  have hw : powWords h
      = some ((List.range POW_WORDS).map (fun w => wordAt (powLimbs h) (w * 12))) := by
    unfold powWords; rw [if_pos (rootsCanonicalB_iff.mpr C)]
  have hne : ((List.range POW_WORDS).map (fun w => wordAt (powLimbs h) (w * 12))) ≠ [] := by
    intro hnil
    have hl := congrArg List.length hnil
    simp [POW_WORDS] at hl
  unfold powDigest
  rw [hw]
  exact foldWords_isSome hne

theorem powPreimage_isSome {h : RawHeader} (C : RootsCanonical h) : ∃ p, powPreimage h = some p := by
  obtain ⟨d, hd⟩ := powDigest_isSome C
  exact ⟨beBytes4 DOM_POW_OUTER ++ leBytes4 PREFIX_LEN ++ serializePrefix h ++ powDigestBytes d,
    by unfold powPreimage; rw [hd]; rfl⟩

theorem powPreimage_isSome_of_decode {v : List Nat} {h : RawHeader} (he : decodeHeader v = some h) :
    ∃ p, powPreimage h = some p := by
  unfold decodeHeader at he
  by_cases hb : domainOkB v
  · rw [if_pos hb] at he
    have heq := Option.some_inj.mp he
    subst heq
    exact powPreimage_isSome (decodedHeader_rootsCanonical (domainOkB_iff.mp hb))
  · rw [if_neg hb] at he
    exact absurd he (by simp)

/-- Well-formed headers with different limb streams have different preimages. -/
theorem powPreimage_ne_of_powLimbs_ne {h₁ h₂ : RawHeader} (W₁ : HeaderWF h₁) (W₂ : HeaderWF h₂)
    (hne : powLimbs h₁ ≠ powLimbs h₂) {p₁ p₂ : List Nat}
    (hp₁ : powPreimage h₁ = some p₁) (hp₂ : powPreimage h₂ = some p₂) : p₁ ≠ p₂ :=
  fun he => prefix_ne_of_powLimbs_ne W₁ W₂ hne (serializePrefix_eq_of_preimage_eq hp₁ hp₂ he)

theorem powPreimage_ne_of_decode_ne {v₁ v₂ : List Nat} {h₁ h₂ : RawHeader}
    (hd₁ : decodeHeader v₁ = some h₁) (hd₂ : decodeHeader v₂ = some h₂) (hv : v₁ ≠ v₂)
    {p₁ p₂ : List Nat} (hp₁ : powPreimage h₁ = some p₁) (hp₂ : powPreimage h₂ = some p₂) :
    p₁ ≠ p₂ :=
  powPreimage_ne_of_powLimbs_ne (decodeHeader_wf hd₁) (decodeHeader_wf hd₂)
    (by rw [powLimbs_decodeHeader hd₁, powLimbs_decodeHeader hd₂]; exact hv) hp₁ hp₂

theorem powPreimage_separates_of_decode_ne {v₁ v₂ : List Nat} {h₁ h₂ : RawHeader}
    (hd₁ : decodeHeader v₁ = some h₁) (hd₂ : decodeHeader v₂ = some h₂) (hv : v₁ ≠ v₂) :
    ∃ p₁ p₂, powPreimage h₁ = some p₁ ∧ powPreimage h₂ = some p₂ ∧ p₁ ≠ p₂ := by
  obtain ⟨p₁, hp₁⟩ := powPreimage_isSome_of_decode hd₁
  obtain ⟨p₂, hp₂⟩ := powPreimage_isSome_of_decode hd₂
  exact ⟨p₁, p₂, hp₁, hp₂, powPreimage_ne_of_decode_ne hd₁ hd₂ hv hp₁ hp₂⟩


structure HashIdentified (hash : List Nat → List Nat) (digestOf : RawHeader → List Nat) : Prop where
  agrees : ∀ h p, powPreimage h = some p → digestOf h = hash p

theorem collision_of_decode_ne {hash : List Nat → List Nat} {digestOf : RawHeader → List Nat}
    (I : HashIdentified hash digestOf) {v₁ v₂ : List Nat} {h₁ h₂ : RawHeader}
    (hd₁ : decodeHeader v₁ = some h₁) (hd₂ : decodeHeader v₂ = some h₂) (hv : v₁ ≠ v₂)
    (heq : digestOf h₁ = digestOf h₂) :
    ∃ p₁ p₂, p₁ ≠ p₂ ∧ hash p₁ = hash p₂ := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hne⟩ := powPreimage_separates_of_decode_ne hd₁ hd₂ hv
  refine ⟨p₁, p₂, hne, ?_⟩
  rw [← I.agrees h₁ p₁ hp₁, ← I.agrees h₂ p₂ hp₂]
  exact heq

theorem blake3_collision_of_decode_ne {digestOf : RawHeader → List Nat}
    (I : HashIdentified Specie.Machines.Blake3.blake3Chunk digestOf) {v₁ v₂ : List Nat} {h₁ h₂ : RawHeader}
    (hd₁ : decodeHeader v₁ = some h₁) (hd₂ : decodeHeader v₂ = some h₂) (hv : v₁ ≠ v₂)
    (heq : digestOf h₁ = digestOf h₂) :
    ∃ p₁ p₂, p₁ ≠ p₂ ∧ Specie.Machines.Blake3.blake3Chunk p₁ = Specie.Machines.Blake3.blake3Chunk p₂ :=
  collision_of_decode_ne I hd₁ hd₂ hv heq

/-- A header's digest read as the hash of its constructed preimage. -/
def canonicalDigestOf (hash : List Nat → List Nat) (h : RawHeader) : List Nat :=
  match powPreimage h with
  | some p => hash p
  | none => List.replicate 32 0

theorem hashIdentified_canonical (hash : List Nat → List Nat) :
    HashIdentified hash (canonicalDigestOf hash) where
  agrees := by
    intro h p hp
    unfold canonicalDigestOf
    rw [hp]

-- spec: def:pow
/-- def:pow over one header: well-formed, canonical roots, decodable nBits, hash meets target. -/
def powValid (B : Blake3Prim) (h : RawHeader) : Prop :=
  HeaderWF h ∧ ∃ pre t, powPreimage h = some pre ∧ targetOfNBits h.nBits = some t
    ∧ meetsTarget (leToNat (B.blake3 pre)) t

/-- Executable checker: none if rejected before the comparison, else the comparison result. -/
def powValidB (B : Blake3Prim) (h : RawHeader) : Option Bool :=
  if headerWFB h then
    match powPreimage h, targetOfNBits h.nBits with
    | some pre, some t => some (meetsTargetB (leToNat (B.blake3 pre)) t)
    | _, _ => none
  else none

theorem powValidB_iff (B : Blake3Prim) (h : RawHeader) :
    powValidB B h = some true ↔ powValid B h := by
  constructor
  · intro hb
    unfold powValidB at hb
    by_cases hw : headerWFB h
    case neg => rw [if_neg hw] at hb; simp at hb
    rw [if_pos hw] at hb
    refine ⟨headerWFB_iff.mp hw, ?_⟩
    cases hp : powPreimage h with
    | none => rw [hp] at hb; simp at hb
    | some pre =>
      cases ht : targetOfNBits h.nBits with
      | none => rw [hp, ht] at hb; simp at hb
      | some t =>
        rw [hp, ht] at hb
        simp only [Option.some.injEq] at hb
        exact ⟨pre, t, rfl, rfl, meetsTargetB_iff.mp hb⟩
  · rintro ⟨W, pre, t, hp, ht, hm⟩
    unfold powValidB
    rw [if_pos (headerWFB_iff.mpr W), hp, ht]
    simp only [Option.some.injEq]
    exact meetsTargetB_iff.mpr hm


/-- A non-canonical Word root defeats the work, whatever the hash and target. -/
theorem powValid_false_of_noncanonical (B : Blake3Prim) (h : RawHeader)
    (hc : ¬ RootsCanonical h) : ¬ powValid B h := by
  rintro ⟨-, pre, t, hp, -, -⟩
  unfold powPreimage powDigest powWords at hp
  rw [if_neg (fun hb => hc (rootsCanonicalB_iff.mp hb))] at hp
  simp at hp

/-- An undecodable nBits defeats the work. -/
theorem powValid_false_of_nbits_none (B : Blake3Prim) (h : RawHeader)
    (hn : targetOfNBits h.nBits = none) : ¬ powValid B h := by
  rintro ⟨-, pre, t, -, ht, -⟩
  rw [hn] at ht
  cases ht

/-- A set nBits sign bit defeats the work, for every header. -/
theorem powValid_false_of_sign (B : Blake3Prim) (h : RawHeader)
    (hs : h.nBits % 16777216 ≥ 8388608) : ¬ powValid B h :=
  powValid_false_of_nbits_none B h (targetOfNBits_sign_rejected h.nBits hs)


/-- A legal `Blake3Prim` returning the all-zero digest, used only to show satisfiability. -/
def zeroBlake3 : Blake3Prim where
  blake3 := fun _ => List.replicate 32 0
  blake3_len := fun _ => by simp
  blake3_bytes := fun _ x hx => by
    have := List.eq_of_mem_replicate hx; omega

def realBlake3 : Blake3Prim where
  blake3 := Specie.Machines.Blake3.blake3Chunk
  blake3_len := Specie.Machines.Blake3.blake3Chunk_length
  blake3_bytes := fun b => Specie.Machines.Blake3.blake3Chunk_bytes b

def wfHeader (nBits : Nat) : RawHeader :=
  { nVersion := 1, hashPrev := List.replicate 32 0, payloadRoot := List.replicate 32 0,
    nTime := 1700000000, nBits := nBits, nNonce := 0, stateRoot := List.replicate 48 0,
    rulesVersion := 1, extraNonce := 0,
    ringRoot := List.replicate 48 0, executionRoot := List.replicate 48 0,
    bridgeRoot := List.replicate 48 0, baseFee := 2 }

theorem wfHeader_wf (nBits : Nat) (hn : nBits < 4294967296) : HeaderWF (wfHeader nBits) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (simp [wfHeader, Bytes]; done)
      | (norm_num [wfHeader]; done)
      | exact hn

theorem powValid_satisfiable :
    powValid zeroBlake3 (wfHeader 0x1e010000) := by
  refine ⟨wfHeader_wf _ (by norm_num), _, 65536 * 256 ^ 27, rfl, ?_, ?_⟩
  · show targetOfNBits 0x1e010000 = some (65536 * 256 ^ 27)
    norm_num [targetOfNBits]
  · show meetsTarget (leToNat (List.replicate 32 0)) _
    unfold meetsTarget
    have hz : ∀ n, leToNat (List.replicate n 0) = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, leToNat, ih]
    rw [hz]
    omega


theorem separation_control :
    ∃ p₁ p₂, powPreimage (wfHeader 0x1e010000) = some p₁
      ∧ powPreimage (wfHeader 0x1e010001) = some p₂ ∧ p₁ ≠ p₂ := by
  obtain ⟨p₁, hp₁⟩ : ∃ p, powPreimage (wfHeader 0x1e010000) = some p := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ p, powPreimage (wfHeader 0x1e010001) = some p := ⟨_, rfl⟩
  refine ⟨p₁, p₂, hp₁, hp₂, powPreimage_ne_of_powLimbs_ne (wfHeader_wf _ (by norm_num))
    (wfHeader_wf _ (by norm_num)) ?_ hp₁ hp₂⟩
  intro he
  have h1 := powLimbs_nbits_slice (wfHeader_wf 0x1e010000 (by norm_num)) 0 (by omega)
  have h2 := powLimbs_nbits_slice (wfHeader_wf 0x1e010001 (by norm_num)) 0 (by omega)
  rw [he, h2] at h1
  simp [wfHeader, u16s] at h1

/-- Reading a position other than the one just set returns the old value. -/
theorem getD_set_ne {l : List Nat} {i j x : Nat} (h : i ≠ j) :
    (l.set i x).getD j 0 = l.getD j 0 := by
  by_cases hj : j < l.length
  · rw [Specie.GetD.eq_getElem _ _ (by simpa using hj),
      Specie.GetD.eq_getElem _ _ hj, List.getElem_set_ne h]
  · rw [Specie.GetD.eq_default _ _ (by rw [List.length_set]; omega),
      Specie.GetD.eq_default _ _ (by omega)]

theorem domainOk_set {v : List Nat} (D : DomainOk v) {j x : Nat}
    (h1 : 1 ≤ j) (h2 : j < 99) (hx : x < limbBoundAt j) : DomainOk (v.set j x) := by
  have hjlen : j < v.length := by rw [D.len]; unfold POW_LIMB_SLOTS; omega
  refine ⟨by rw [List.length_set]; exact D.len, ?_, ?_, ?_⟩
  · rw [getD_set_ne (by omega)]; exact D.dom
  · intro k hk1 hk2
    rw [getD_set_ne (by omega)]; exact D.padding k hk1 hk2
  · intro k hk1 hk2
    by_cases hkj : j = k
    · subst hkj; rw [getD_set_self hjlen]; exact hx
    · rw [getD_set_ne hkj]; exact D.bounded k hk1 hk2

def goodVector2 : List Nat := goodVector.set 1 7

theorem goodVector2_domainOk : DomainOk goodVector2 :=
  domainOk_set goodVector_domainOk (j := 1) (by omega) (by omega)
    (by rw [limbBoundAt_scalar 1 (by unfold PW_OFF_STATEROOT PW_OFF_RINGROOT PW_OFF_BRIDGEROOT; omega)];
        omega)

theorem goodVector_ne_goodVector2 : goodVector ≠ goodVector2 := by
  intro he
  have h1 : goodVector.getD 1 0 = 258 := by
    rw [goodVector, getD_rangeMap_pow _ _ 1 (by unfold POW_LIMB_SLOTS; omega)]
    norm_num
  have h2 : goodVector2.getD 1 0 = 7 :=
    getD_set_self (by rw [goodVector_length]; unfold POW_LIMB_SLOTS; omega)
  rw [he, h2] at h1
  omega

theorem generic_reduction_control :
    ∃ p₁ p₂, p₁ ≠ p₂
      ∧ (fun _ : List Nat => List.replicate 32 0) p₁ = (fun _ : List Nat => List.replicate 32 0) p₂ := by
  refine collision_of_decode_ne (hash := fun _ => List.replicate 32 0)
    (digestOf := fun _ => List.replicate 32 0) ⟨fun _ _ _ => rfl⟩
    (v₁ := goodVector) (v₂ := goodVector2)
    (decodeHeader_isSome goodVector_domainOk).choose_spec
    (decodeHeader_isSome goodVector2_domainOk).choose_spec
    goodVector_ne_goodVector2 rfl

theorem powValidB_none_of_malformed (B : Blake3Prim) (h : RawHeader) (hw : ¬ HeaderWF h) :
    powValidB B h = none := by
  unfold powValidB
  rw [if_neg (fun hb => hw (headerWFB_iff.mp hb))]

end Specie.Machines.PowSpec
