import Specie.Machines.Poseidon2Spec
import Specie.Machines.PowSpec
import Specie.Machines.GetDLemmas

/-!
The nBits-to-target gadget correspondence.

The in-circuit gadget `c_nbits_to_target` decodes the header's compact `nBits` (two 16-bit limbs
of the PoW words) into 256 target bits that the caller connects to the work proof's target.
This module models only the constraints the builder emits (modulo p) and proves, as a theorem,
that they force the target to equal `Specie.Machines.PowSpec.targetOfNBits`.
The gadget is stricter than the decoder at one point: it rejects exponent 0, where the decoder
returns a zero target. The correspondence holds on the gadget's accepted domain (exponent 1..32).
A zero target is excluded elsewhere, by the node rule and the work proof's product equation.
-/

namespace Specie.Block.NBitsGadget

/-- The field modulus, shared with the Poseidon2 corpus. -/
abbrev p : Nat := Specie.Poseidon2.p

/-- Value of a witnessed bit vector, least-significant bit first. -/
def bitsVal : List Nat → Nat
  | [] => 0
  | b :: bs => b + 2 * bitsVal bs

/-- A bit vector splits at any prefix length into low and high parts. -/
theorem bitsVal_split : ∀ (d : Nat) (bs : List Nat),
    bitsVal bs = bitsVal (bs.take d) + 2 ^ d * bitsVal (bs.drop d) := by
  intro d
  induction d with
  | zero => intro bs; simp [bitsVal]
  | succ d ih =>
    intro bs
    cases bs with
    | nil => simp [bitsVal]
    | cons b bs =>
      simp only [List.take_succ_cons, List.drop_succ_cons, bitsVal, ih bs, pow_succ]
      ring

/-- A boolean bit vector's value is below 2 to its length. -/
theorem bitsVal_lt : ∀ {bs : List Nat}, (∀ b ∈ bs, b ≤ 1) → bitsVal bs < 2 ^ bs.length := by
  intro bs
  induction bs with
  | nil => intro _; simp [bitsVal]
  | cons b bs ih =>
    intro hb
    have h1 : b ≤ 1 := hb b (by simp)
    have h2 : bitsVal bs < 2 ^ bs.length := ih (fun v hv => hb v (by simp [hv]))
    simp only [bitsVal, List.length_cons, pow_succ]
    omega

theorem bitsVal_take_eq_mod {bs : List Nat} {h d : Nat}
    (hbool : ∀ b ∈ bs, b ≤ 1) (hrec : bitsVal bs = h) (hlen : d ≤ bs.length) :
    bitsVal (bs.take d) = h % 2 ^ d := by
  have hsplit := bitsVal_split d bs
  have hlow : bitsVal (bs.take d) < 2 ^ d := by
    have := bitsVal_lt (bs := bs.take d) (fun v hv => hbool v (List.mem_of_mem_take hv))
    have hle : (bs.take d).length ≤ d := by simp [List.length_take]
    calc bitsVal (bs.take d) < 2 ^ (bs.take d).length := this
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hle
  rw [← hrec, hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]

theorem two_pow_lt_p {d : Nat} (hd : d ≤ 24) : (2 : Nat) ^ d < p := by
  have : (2 : Nat) ^ d ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) hd
  unfold p Specie.Poseidon2.p
  omega


/-- The builder's per-exponent indicator product over the exponent bits. -/
def expInd : List Nat → Nat → Nat
  | [], _ => 1
  | b :: bs, e => (if e % 2 = 1 then b else 1 - b) * expInd bs (e / 2)

private theorem bit_match (b r X V : Nat) (hb : b = 0 ∨ b = 1) (hr : r = 0 ∨ r = 1) :
    (if r = 1 then b else 1 - b) * (if X = V then 1 else 0)
      = if r + 2 * X = b + 2 * V then 1 else 0 := by
  have hiff : (r + 2 * X = b + 2 * V) ↔ (r = b ∧ X = V) := by
    rcases hb with h | h <;> rcases hr with h2 | h2 <;> subst h <;> subst h2 <;>
      constructor <;> intro hh <;> omega
  simp only [hiff]
  rcases hb with h | h <;> rcases hr with h2 | h2 <;> subst h <;> subst h2 <;>
    by_cases hx : X = V <;> simp [hx]

/-- For boolean bits the indicator is 1 exactly when the bits spell the exponent. -/
theorem expInd_eq : ∀ (bs : List Nat), (∀ b ∈ bs, b = 0 ∨ b = 1) → ∀ e : Nat,
    expInd bs e = if e % 2 ^ bs.length = bitsVal bs then 1 else 0 := by
  intro bs
  induction bs with
  | nil =>
    intro _ e
    have h1 : e % 1 = 0 := Nat.mod_one e
    simp only [expInd, List.length_nil, pow_zero, h1, bitsVal, if_true]
  | cons b bs ih =>
    intro hb e
    have hbb : b = 0 ∨ b = 1 := hb b (List.mem_cons_self)
    have htl : ∀ x ∈ bs, x = 0 ∨ x = 1 := fun x hx => hb x (List.mem_cons_of_mem b hx)
    have hsplit : e % 2 ^ (bs.length + 1) = e % 2 + 2 * (e / 2 % 2 ^ bs.length) := by
      have h2 : (2 : Nat) ^ (bs.length + 1) = 2 * 2 ^ bs.length := by
        rw [pow_succ]; ring
      rw [h2, Nat.mod_mul]
    have hbv : bitsVal (b :: bs) = b + 2 * bitsVal bs := rfl
    rw [expInd, ih htl, List.length_cons, hsplit, hbv]
    exact bit_match b (e % 2) (e / 2 % 2 ^ bs.length) (bitsVal bs) hbb (by omega)

theorem sum_window_indicator : ∀ (n a v : Nat),
    (((List.range' a n).map (fun e => if e = v then 1 else 0)).sum)
      = if a ≤ v ∧ v < a + n then 1 else 0 := by
  intro n
  induction n with
  | zero =>
    intro a v
    simp only [List.range'_zero, List.map_nil, List.sum_nil]
    rw [if_neg (show ¬(a ≤ v ∧ v < a + 0) by omega)]
  | succ n ih =>
    intro a v
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih (a + 1) v]
    split_ifs <;> omega


/-- Value of a bit list read most-significant bit first. -/
def beValue : List Nat → Nat
  | [] => 0
  | b :: bs => b * 2 ^ bs.length + beValue bs

theorem beValue_append : ∀ (a c : List Nat),
    beValue (a ++ c) = beValue a * 2 ^ c.length + beValue c := by
  intro a c
  induction a with
  | nil => simp [beValue]
  | cons x xs ih =>
    simp only [List.cons_append, beValue, List.append_eq, List.length_append, ih, pow_add]
    ring

/-- A byte's value from its eight bits, indexed least-significant first. -/
def byteOf (ob : Nat → Nat) : Nat :=
  ob 0 + 2 * ob 1 + 4 * ob 2 + 8 * ob 3 + 16 * ob 4 + 32 * ob 5 + 64 * ob 6 + 128 * ob 7

theorem beValue_take8 : ∀ (bs : List Nat), 8 ≤ bs.length →
    beValue (bs.take 8)
      = bs.getD 7 0 + 2 * bs.getD 6 0 + 4 * bs.getD 5 0 + 8 * bs.getD 4 0
        + 16 * bs.getD 3 0 + 32 * bs.getD 2 0 + 64 * bs.getD 1 0 + 128 * bs.getD 0 0 := by
  intro bs h
  match bs with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest =>
    simp only [List.take_succ_cons, List.take_zero, beValue, List.getD_cons_zero,
      List.getD_cons_succ, List.length_cons, List.length_nil]
    norm_num
    ring
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] => simp at h

theorem byteOf_eq_sum (f : Nat → Nat) : byteOf f = ∑ k ∈ Finset.range 8, 2 ^ k * f k := by
  simp only [byteOf, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem bitsVal_append : ∀ (a c : List Nat),
    bitsVal (a ++ c) = bitsVal a + 2 ^ a.length * bitsVal c := by
  intro a c
  induction a with
  | nil => simp [bitsVal]
  | cons x xs ih =>
    simp only [List.cons_append, bitsVal, List.append_eq, List.length_cons, ih, pow_succ]
    ring

theorem bitsVal_take_getD : ∀ (d : Nat) (bs : List Nat), d ≤ bs.length →
    bitsVal (bs.take d) = ∑ k ∈ Finset.range d, 2 ^ k * bs.getD k 0 := by
  intro d
  induction d with
  | zero => intro bs _; simp [bitsVal]
  | succ d ih =>
    intro bs hd
    have hdl : d < bs.length := by omega
    have hsome : bs[d]? = some (bs.getD d 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdl]; rfl
    rw [List.take_succ, bitsVal_append, ih bs (by omega), List.length_take,
      Nat.min_eq_left (by omega), Finset.sum_range_succ, hsome]
    simp only [Option.toList_some, bitsVal]
    ring

theorem bitsVal_getD (bs : List Nat) :
    bitsVal bs = ∑ k ∈ Finset.range bs.length, 2 ^ k * bs.getD k 0 := by
  have h := bitsVal_take_getD bs.length bs (le_refl _)
  rwa [List.take_length] at h

/-- The gadget's output bits built from per-byte bits, most significant first. -/
def beBits (ob : Nat → Nat → Nat) (n : Nat) : List Nat :=
  (List.range n).flatMap
    (fun j => [ob j 7, ob j 6, ob j 5, ob j 4, ob j 3, ob j 2, ob j 1, ob j 0])

theorem beBits_succ (ob : Nat → Nat → Nat) (n : Nat) :
    beBits ob (n + 1) = beBits ob n
      ++ [ob n 7, ob n 6, ob n 5, ob n 4, ob n 3, ob n 2, ob n 1, ob n 0] := by
  rw [beBits, beBits, List.range_succ, List.flatMap_append]
  rfl

theorem beBits_len : ∀ (ob : Nat → Nat → Nat) (n : Nat), (beBits ob n).length = 8 * n := by
  intro ob n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [beBits_succ, List.length_append, ih]
    simp only [List.length_cons, List.length_nil]
    omega

theorem beBits_getD : ∀ (ob : Nat → Nat → Nat) (n j : Nat), j < n → ∀ bit, bit < 8 →
    (beBits ob n).getD (8 * j + 7 - bit) 0 = ob j bit := by
  intro ob n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj bit hbit
    rw [beBits_succ]
    rcases Nat.lt_or_ge j n with hjn | hjn
    · have hidx : 8 * j + 7 - bit < (beBits ob n).length := by rw [beBits_len]; omega
      rw [Specie.GetD.append _ _ _ _ hidx]
      exact ih j hjn bit hbit
    · have hj' : j = n := by omega
      subst hj'
      have hge : (beBits ob j).length ≤ 8 * j + 7 - bit := by rw [beBits_len]; omega
      rw [Specie.GetD.append_right _ _ _ _ hge, beBits_len]
      have hoff : 8 * j + 7 - bit - 8 * j = 7 - bit := by omega
      rw [hoff]
      interval_cases bit <;> rfl

/-- The index map: a bit vector wired byte-by-byte has the big-endian byte value. -/
theorem beValue_bytes : ∀ (n : Nat) (bs : List Nat) (ob : Nat → Nat → Nat),
    bs.length = 8 * n →
    (∀ j, j < n → ∀ bit, bit < 8 → bs.getD (8 * j + 7 - bit) 0 = ob j bit) →
    beValue bs = ∑ j ∈ Finset.range n, byteOf (ob j) * 256 ^ (n - 1 - j) := by
  intro n
  induction n with
  | zero =>
    intro bs ob hlen _
    rw [Nat.mul_zero] at hlen
    rw [List.eq_nil_of_length_eq_zero hlen]
    simp [beValue]
  | succ n ih =>
    intro bs ob hlen hw
    have h8 : 8 ≤ bs.length := by omega
    have hsplit : bs = bs.take 8 ++ bs.drop 8 := (List.take_append_drop 8 bs).symm
    have hdlen : (bs.drop 8).length = 8 * n := by
      rw [List.length_drop, hlen]; omega
    have hhead : beValue (bs.take 8) = byteOf (ob 0) := by
      have e : ∀ bit : Nat, bit < 8 → bs.getD (7 - bit) 0 = ob 0 bit := by
        intro bit hbit
        have hb := hw 0 (by omega) bit hbit
        simpa using hb
      have e0 : bs.getD 7 0 = ob 0 0 := by have := e 0 (by omega); simpa using this
      have e1 : bs.getD 6 0 = ob 0 1 := by have := e 1 (by omega); simpa using this
      have e2 : bs.getD 5 0 = ob 0 2 := by have := e 2 (by omega); simpa using this
      have e3 : bs.getD 4 0 = ob 0 3 := by have := e 3 (by omega); simpa using this
      have e4 : bs.getD 3 0 = ob 0 4 := by have := e 4 (by omega); simpa using this
      have e5 : bs.getD 2 0 = ob 0 5 := by have := e 5 (by omega); simpa using this
      have e6 : bs.getD 1 0 = ob 0 6 := by have := e 6 (by omega); simpa using this
      have e7 : bs.getD 0 0 = ob 0 7 := by have := e 7 (by omega); simpa using this
      rw [beValue_take8 bs h8, e0, e1, e2, e3, e4, e5, e6, e7, byteOf]
    have htail : ∀ j, j < n → ∀ bit, bit < 8 →
        (bs.drop 8).getD (8 * j + 7 - bit) 0 = ob (j + 1) bit := by
      intro j hj bit hbit
      have hidx : (bs.drop 8).getD (8 * j + 7 - bit) 0 = bs.getD (8 + (8 * j + 7 - bit)) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [hidx]
      have harith : 8 + (8 * j + 7 - bit) = 8 * (j + 1) + 7 - bit := by omega
      rw [harith]
      exact hw (j + 1) (by omega) bit hbit
    have hrec := ih (bs.drop 8) (fun j => ob (j + 1)) hdlen htail
    have hpow : (2 : Nat) ^ (8 * n) = 256 ^ n := by
      rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul, Nat.mul_comm]
    rw [hsplit, beValue_append, hhead, hdlen, hrec, hpow, Finset.sum_range_succ', add_comm]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    have hsum : (∑ j ∈ Finset.range n, byteOf (ob (j + 1)) * 256 ^ (n - (j + 1)))
        = ∑ j ∈ Finset.range n, byteOf (ob (j + 1)) * 256 ^ (n - 1 - j) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      have he : n - (j + 1) = n - 1 - j := by omega
      rw [he]
    rw [hsum]

theorem sum_window_zero : ∀ (n a v : Nat) (g : Nat → Nat), v < a →
    (((List.range' a n).map (fun e => (if e = v then 1 else 0) * g e)).sum) = 0 := by
  intro n
  induction n with
  | zero => intro a v g _; simp
  | succ n ih =>
    intro a v g h
    rw [List.range'_succ, List.map_cons, List.sum_cons,
      if_neg (show ¬(a = v) by omega), Nat.zero_mul, Nat.zero_add]
    exact ih (a + 1) v g (by omega)

theorem sum_window_select : ∀ (n a v : Nat) (g : Nat → Nat), a ≤ v → v < a + n →
    (((List.range' a n).map (fun e => (if e = v then 1 else 0) * g e)).sum) = g v := by
  intro n
  induction n with
  | zero => intro a v g h1 h2; omega
  | succ n ih =>
    intro a v g h1 h2
    rw [List.range'_succ, List.map_cons, List.sum_cons]
    by_cases ha : a = v
    · subst ha
      rw [if_pos rfl, Nat.one_mul, sum_window_zero n (a + 1) a g (by omega), Nat.add_zero]
    · rw [if_neg ha, Nat.zero_mul, Nat.zero_add]
      exact ih (a + 1) v g (by omega) (by omega)

theorem sum_delta (n c x : Nat) (f : Nat → Nat) :
    (∑ j ∈ Finset.range n, (if c = j then x else 0) * f j) = if c < n then x * f c else 0 := by
  have h : ∀ j, (if c = j then x else 0) * f j = if c = j then x * f j else 0 := by
    intro j; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun j _ => h j),
    Finset.sum_ite_eq (Finset.range n) c (fun j => x * f j)]
  simp only [Finset.mem_range]


/-- The gadget's witness: the two limbs, their bits, and the output bits. -/
structure NBitsWitness where
  nbitsLo : Nat
  nbitsHi : Nat
  loBits : List Nat
  hiBits : List Nat
  outByte : Nat → Nat → Nat
  piBits : List Nat

/-- The three mantissa bytes as the gadget slices them from the low limb. -/
def mantByte (w : NBitsWitness) : Nat → Nat → Nat
  | 0, bit => w.loBits.getD bit 0
  | 1, bit => w.loBits.getD (8 + bit) 0
  | 2, bit => if bit = 7 then 0 else w.hiBits.getD bit 0
  | _, _ => 0

/-- The exponent bits, the top byte of the high limb. -/
def expBits (w : NBitsWitness) : List Nat := w.hiBits.drop 8

/-- The exponent the witnessed bits spell. -/
def expVal (w : NBitsWitness) : Nat := bitsVal (expBits w)

/-- One exponent's contribution to output byte j, bit `bit`, from its mantissa byte. -/
def placeAt (w : NBitsWitness) (e j bit : Nat) : Nat :=
  (if 34 - e - 0 = j then mantByte w 0 bit else 0)
  + (if 34 - e - 1 = j then mantByte w 1 bit else 0)
  + (if 34 - e - 2 = j then mantByte w 2 bit else 0)

/-- The accumulated output over the builder's double loop. -/
def place (w : NBitsWitness) (j bit : Nat) : Nat :=
  (((List.range' 1 32).map (fun e => expInd (expBits w) e * placeAt w e j bit))).sum

/-- Exactly the constraints `c_nbits_to_target` emits, modulo p. -/
structure NBitsConstraints (w : NBitsWitness) : Prop where
  lo_len : w.loBits.length = 16
  hi_len : w.hiBits.length = 16
  lo_bool : ∀ b ∈ w.loBits, b = 0 ∨ b = 1
  hi_bool : ∀ b ∈ w.hiBits, b = 0 ∨ b = 1
  lo_sum_mod : bitsVal w.loBits % p = w.nbitsLo % p
  hi_sum_mod : bitsVal w.hiBits % p = w.nbitsHi % p
  lo_canon : w.nbitsLo < p
  hi_canon : w.nbitsHi < p
  sign_zero : w.hiBits.getD 7 0 = 0
  band_sum_mod : (((List.range' 1 32).map (expInd (expBits w))).sum) % p = 1
  placed : ∀ j, j < 32 → ∀ bit, bit < 8 → w.outByte j bit = place w j bit % p
  pi_len : w.piBits.length = 256
  pi_wiring : ∀ j, j < 32 → ∀ bit, bit < 8 → w.piBits.getD (8 * j + 7 - bit) 0 = w.outByte j bit

/-- The compact nBits the two limbs denote, little-endian. -/
def nbitsOf (w : NBitsWitness) : Nat := w.nbitsLo + 65536 * w.nbitsHi


theorem getD_le_one {l : List Nat} (h : ∀ b ∈ l, b = 0 ∨ b = 1) (i : Nat) : l.getD i 0 ≤ 1 := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · have hmem : l.getD i 0 ∈ l := by
      rw [Specie.GetD.eq_getElem _ _ hi]; exact List.getElem_mem hi
    rcases h _ hmem with e | e <;> omega
  · rw [Specie.GetD.eq_default _ _ hi]; omega

/-- The exponent bits are boolean, being a suffix of a bit split. -/
theorem expBits_bool (w : NBitsWitness) (C : NBitsConstraints w) :
    ∀ b ∈ expBits w, b = 0 ∨ b = 1 := by
  intro b hb
  exact C.hi_bool b (List.mem_of_mem_drop hb)

theorem expBits_len (w : NBitsWitness) (C : NBitsConstraints w) : (expBits w).length = 8 := by
  rw [expBits, List.length_drop, C.hi_len]

/-- The low limb equals exactly the value its bits spell. -/
theorem lo_exact (w : NBitsWitness) (C : NBitsConstraints w) : bitsVal w.loBits = w.nbitsLo := by
  have hlt : bitsVal w.loBits < p := by
    have h1 : bitsVal w.loBits < 2 ^ w.loBits.length :=
      bitsVal_lt (fun b hb => by rcases C.lo_bool b hb with e | e <;> omega)
    rw [C.lo_len] at h1
    have h2 : (2 : Nat) ^ 16 < p := two_pow_lt_p (by norm_num)
    omega
  rw [← Nat.mod_eq_of_lt hlt, ← Nat.mod_eq_of_lt C.lo_canon]
  exact C.lo_sum_mod

theorem hi_exact (w : NBitsWitness) (C : NBitsConstraints w) : bitsVal w.hiBits = w.nbitsHi := by
  have hlt : bitsVal w.hiBits < p := by
    have h1 : bitsVal w.hiBits < 2 ^ w.hiBits.length :=
      bitsVal_lt (fun b hb => by rcases C.hi_bool b hb with e | e <;> omega)
    rw [C.hi_len] at h1
    have h2 : (2 : Nat) ^ 16 < p := two_pow_lt_p (by norm_num)
    omega
  rw [← Nat.mod_eq_of_lt hlt, ← Nat.mod_eq_of_lt C.hi_canon]
  exact C.hi_sum_mod

/-- The exponent lies in 1..32, derived from the indicator-sum constraint. -/
theorem exp_band (w : NBitsWitness) (C : NBitsConstraints w) : 1 ≤ expVal w ∧ expVal w ≤ 32 := by
  have hmap : ((List.range' 1 32).map (expInd (expBits w)))
      = (List.range' 1 32).map (fun e => if e = expVal w then 1 else 0) := by
    apply List.map_congr_left
    intro e he
    have heb : 1 ≤ e ∧ e < 1 + 32 := by rw [List.mem_range'_1] at he; exact he
    rw [expInd_eq _ (expBits_bool w C) e, expBits_len w C,
      Nat.mod_eq_of_lt (show e < 2 ^ 8 by norm_num; omega)]
    rfl
  have hs := C.band_sum_mod
  rw [hmap, sum_window_indicator 32 1 (expVal w)] at hs
  by_cases hc : 1 ≤ expVal w ∧ expVal w < 1 + 32
  · exact ⟨hc.1, by omega⟩
  · rw [if_neg hc, Nat.zero_mod] at hs
    exact absurd hs (by norm_num)

/-- Only the selected exponent contributes to the accumulated placement. -/
theorem place_collapse_of (w : NBitsWitness) (hbool : ∀ b ∈ expBits w, b = 0 ∨ b = 1)
    (hlen : (expBits w).length = 8) (hb1 : 1 ≤ expVal w) (hb32 : expVal w ≤ 32) (j bit : Nat) :
    place w j bit = placeAt w (expVal w) j bit := by
  unfold place
  have hmap : (List.range' 1 32).map (fun e => expInd (expBits w) e * placeAt w e j bit)
      = (List.range' 1 32).map (fun e => (if e = expVal w then 1 else 0) * placeAt w e j bit) := by
    apply List.map_congr_left
    intro e he
    have heb : 1 ≤ e ∧ e < 1 + 32 := by rw [List.mem_range'_1] at he; exact he
    rw [expInd_eq _ hbool e, hlen, Nat.mod_eq_of_lt (show e < 2 ^ 8 by norm_num; omega)]
    rfl
  rw [hmap]
  exact sum_window_select 32 1 (expVal w) _ hb1 (by omega)

/-- The one-hot collapse of the placement under the full constraint set. -/
theorem place_collapse (w : NBitsWitness) (C : NBitsConstraints w) (j bit : Nat) :
    place w j bit = placeAt w (expVal w) j bit :=
  let ⟨hb1, hb32⟩ := exp_band w C
  place_collapse_of w (expBits_bool w C) (expBits_len w C) hb1 hb32 j bit

/-- Every in-band exponent satisfies the indicator-sum constraint. -/
theorem band_sum_of_in_band (bs : List Nat) (hbool : ∀ b ∈ bs, b = 0 ∨ b = 1) (hlen : bs.length = 8)
    (h1 : 1 ≤ bitsVal bs) (h32 : bitsVal bs ≤ 32) :
    (((List.range' 1 32).map (expInd bs)).sum) = 1 := by
  have hmap : ((List.range' 1 32).map (expInd bs))
      = (List.range' 1 32).map (fun e => if e = bitsVal bs then 1 else 0) := by
    apply List.map_congr_left
    intro e he
    have heb : 1 ≤ e ∧ e < 1 + 32 := by rw [List.mem_range'_1] at he; exact he
    rw [expInd_eq _ hbool e, hlen, Nat.mod_eq_of_lt (show e < 2 ^ 8 by norm_num; omega)]
  rw [hmap, sum_window_indicator 32 1 (bitsVal bs), if_pos (by omega)]

theorem mantByte_le_one_of (w : NBitsWitness) (hlo : ∀ b ∈ w.loBits, b = 0 ∨ b = 1)
    (hhi : ∀ b ∈ w.hiBits, b = 0 ∨ b = 1) (m bit : Nat) : mantByte w m bit ≤ 1 := by
  match m with
  | 0 => exact getD_le_one hlo bit
  | 1 => exact getD_le_one hlo (8 + bit)
  | 2 =>
    simp only [mantByte]
    split_ifs
    · omega
    · exact getD_le_one hhi bit
  | (_ + 3) => simp only [mantByte]; omega

theorem mantByte_le_one (w : NBitsWitness) (C : NBitsConstraints w) (m bit : Nat) :
    mantByte w m bit ≤ 1 := mantByte_le_one_of w C.lo_bool C.hi_bool m bit

theorem placeAt_le_three_of (w : NBitsWitness) (hlo : ∀ b ∈ w.loBits, b = 0 ∨ b = 1)
    (hhi : ∀ b ∈ w.hiBits, b = 0 ∨ b = 1) (e j bit : Nat) : placeAt w e j bit ≤ 3 := by
  have h0 := mantByte_le_one_of w hlo hhi 0 bit
  have h1 := mantByte_le_one_of w hlo hhi 1 bit
  have h2 := mantByte_le_one_of w hlo hhi 2 bit
  unfold placeAt
  split_ifs <;> omega

theorem placeAt_le_three (w : NBitsWitness) (C : NBitsConstraints w) (e j bit : Nat) :
    placeAt w e j bit ≤ 3 := placeAt_le_three_of w C.lo_bool C.hi_bool e j bit

/-- The accumulated output byte equals the selected exponent's placement. -/
theorem outByte_exact (w : NBitsWitness) (C : NBitsConstraints w) (j : Nat) (hj : j < 32)
    (bit : Nat) (hbit : bit < 8) : w.outByte j bit = placeAt w (expVal w) j bit := by
  rw [C.placed j hj bit hbit, place_collapse w C j bit]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (placeAt_le_three w C _ j bit)
    (by norm_num [p, Specie.Poseidon2.p]))

theorem byteOf_placeAt (w : NBitsWitness) (e j : Nat) :
    byteOf (placeAt w e j)
      = (if 34 - e - 0 = j then byteOf (mantByte w 0) else 0)
      + (if 34 - e - 1 = j then byteOf (mantByte w 1) else 0)
      + (if 34 - e - 2 = j then byteOf (mantByte w 2) else 0) := by
  unfold byteOf placeAt
  split_ifs <;> ring

/-- The output bits denote the placed mantissa bytes, dropping bytes past byte 31. -/
theorem target_value (w : NBitsWitness) (C : NBitsConstraints w) :
    beValue w.piBits
      = (if 34 - expVal w - 0 < 32 then
            byteOf (mantByte w 0) * 256 ^ (31 - (34 - expVal w - 0)) else 0)
      + (if 34 - expVal w - 1 < 32 then
            byteOf (mantByte w 1) * 256 ^ (31 - (34 - expVal w - 1)) else 0)
      + (if 34 - expVal w - 2 < 32 then
            byteOf (mantByte w 2) * 256 ^ (31 - (34 - expVal w - 2)) else 0) := by
  have hbb : beValue w.piBits = ∑ j ∈ Finset.range 32, byteOf (w.outByte j) * 256 ^ (32 - 1 - j) :=
    beValue_bytes 32 w.piBits w.outByte (by rw [C.pi_len]) C.pi_wiring
  have hbyte : ∀ j ∈ Finset.range 32, byteOf (w.outByte j) * 256 ^ (32 - 1 - j)
      = (if 34 - expVal w - 0 = j then byteOf (mantByte w 0) else 0) * 256 ^ (31 - j)
      + (if 34 - expVal w - 1 = j then byteOf (mantByte w 1) else 0) * 256 ^ (31 - j)
      + (if 34 - expVal w - 2 = j then byteOf (mantByte w 2) else 0) * 256 ^ (31 - j) := by
    intro j hj
    have hj' : j < 32 := Finset.mem_range.mp hj
    have hfun : byteOf (w.outByte j) = byteOf (placeAt w (expVal w) j) := by
      unfold byteOf
      rw [outByte_exact w C j hj' 0 (by omega), outByte_exact w C j hj' 1 (by omega),
        outByte_exact w C j hj' 2 (by omega), outByte_exact w C j hj' 3 (by omega),
        outByte_exact w C j hj' 4 (by omega), outByte_exact w C j hj' 5 (by omega),
        outByte_exact w C j hj' 6 (by omega), outByte_exact w C j hj' 7 (by omega)]
    rw [hfun, byteOf_placeAt, show 32 - 1 - j = 31 - j from by omega]
    split_ifs <;> ring
  rw [hbb, Finset.sum_congr rfl hbyte, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_delta, sum_delta, sum_delta]

/-- The low limb is the sum of the first two mantissa bytes. -/
theorem lo_decomp (w : NBitsWitness) (C : NBitsConstraints w) :
    w.nbitsLo = byteOf (mantByte w 0) + 256 * byteOf (mantByte w 1) := by
  have hsplit := bitsVal_split 8 w.loBits
  have hd8 : (w.loBits.drop 8).length = 8 := by rw [List.length_drop, C.lo_len]
  have htake : bitsVal (w.loBits.take 8) = byteOf (mantByte w 0) := by
    rw [bitsVal_take_getD 8 w.loBits (by rw [C.lo_len]; omega), byteOf_eq_sum]
    exact Finset.sum_congr rfl (fun k _ => rfl)
  have hdrop : bitsVal (w.loBits.drop 8) = byteOf (mantByte w 1) := by
    have h := bitsVal_getD (w.loBits.drop 8)
    rw [hd8] at h
    rw [h, byteOf_eq_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hidx : (w.loBits.drop 8).getD k 0 = w.loBits.getD (8 + k) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [hidx]
    rfl
  rw [← lo_exact w C, hsplit, htake, hdrop]
  norm_num

theorem hi_decomp (w : NBitsWitness) (C : NBitsConstraints w) :
    w.nbitsHi = byteOf (mantByte w 2) + 256 * expVal w := by
  have hsplit := bitsVal_split 8 w.hiBits
  have htake : bitsVal (w.hiBits.take 8) = byteOf (mantByte w 2) := by
    rw [bitsVal_take_getD 8 w.hiBits (by rw [C.hi_len]; omega), byteOf_eq_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hinner : w.hiBits.getD k 0 = mantByte w 2 k := by
      simp only [mantByte]
      split_ifs with h7
      · rw [h7]; exact C.sign_zero
      · rfl
    rw [hinner]
  rw [← hi_exact w C, hsplit, htake]
  simp only [expVal, expBits]
  norm_num

/-- Mantissa bytes are below 256, and the top one has its sign bit clear. -/
theorem mant_bounds (w : NBitsWitness) (C : NBitsConstraints w) :
    byteOf (mantByte w 0) < 256 ∧ byteOf (mantByte w 1) < 256 ∧ byteOf (mantByte w 2) < 128 := by
  have h0 := mantByte_le_one w C 0
  have h1 := mantByte_le_one w C 1
  have h2 := mantByte_le_one w C 2
  have hs : mantByte w 2 7 = 0 := by simp [mantByte]
  refine ⟨?_, ?_, ?_⟩ <;> unfold byteOf
  · have := h0 0; have := h0 1; have := h0 2; have := h0 3
    have := h0 4; have := h0 5; have := h0 6; have := h0 7
    omega
  · have := h1 0; have := h1 1; have := h1 2; have := h1 3
    have := h1 4; have := h1 5; have := h1 6; have := h1 7
    omega
  · have := h2 0; have := h2 1; have := h2 2; have := h2 3
    have := h2 4; have := h2 5; have := h2 6
    rw [hs]
    omega

/-- Every admitted witness's target bits denote `targetOfNBits` of the nBits. -/
theorem decode_correct (w : NBitsWitness) (C : NBitsConstraints w) :
    Specie.Machines.PowSpec.targetOfNBits (nbitsOf w) = some (beValue w.piBits) := by
  obtain ⟨hb1, hb32⟩ := exp_band w C
  obtain ⟨h0, h1, h2⟩ := mant_bounds w C
  have hL := lo_decomp w C
  have hH := hi_decomp w C
  have hv := target_value w C
  set M := byteOf (mantByte w 0) + 256 * byteOf (mantByte w 1) + 65536 * byteOf (mantByte w 2)
    with hM
  have hn : nbitsOf w = M + 16777216 * expVal w := by unfold nbitsOf; omega
  have hMlt : M < 8388608 := by omega
  have hmod24 : nbitsOf w % 16777216 = M := by
    rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hmod23 : nbitsOf w % 8388608 = M := by
    rw [hn, show (16777216 : Nat) * expVal w = 8388608 * (2 * expVal w) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hMlt]
  have hq : nbitsOf w / 16777216 = expVal w := by
    rw [hn, Nat.add_mul_div_left _ _ (show 0 < 16777216 by norm_num),
      Nat.div_eq_of_lt (by omega), Nat.zero_add]
  unfold Specie.Machines.PowSpec.targetOfNBits
  rw [hmod24, hmod23, hq, hv, if_neg (show ¬(M ≥ 8388608) by omega)]
  rcases Nat.lt_or_ge (expVal w) 4 with hsmall | hbig
  ·
    rw [if_pos (show expVal w ≤ 3 by omega)]
    have hcase : expVal w = 1 ∨ expVal w = 2 ∨ expVal w = 3 := by omega
    rcases hcase with he | he | he <;> rw [he] <;> norm_num <;> omega
  ·
    rw [if_neg (show ¬(expVal w ≤ 3) by omega), if_pos (show expVal w ≤ 32 by omega)]
    obtain ⟨t, ht⟩ : ∃ t, expVal w = t + 4 := ⟨expVal w - 4, by omega⟩
    have ht28 : t ≤ 28 := by omega
    rw [ht, if_pos (show 34 - (t + 4) - 0 < 32 by omega),
      if_pos (show 34 - (t + 4) - 1 < 32 by omega),
      if_pos (show 34 - (t + 4) - 2 < 32 by omega),
      show 31 - (34 - (t + 4) - 0) = t + 1 from by omega,
      show 31 - (34 - (t + 4) - 1) = t + 2 from by omega,
      show 31 - (34 - (t + 4) - 2) = t + 3 from by omega,
      show t + 4 - 3 = t + 1 from by omega, hM]
    congr 1
    ring

/-- On the accepted domain a nonzero mantissa decodes to a nonzero target. -/
theorem decoded_pos_of_mant_pos (w : NBitsWitness) (C : NBitsConstraints w)
    (hm : 0 < byteOf (mantByte w 2)) : 0 < beValue w.piBits := by
  obtain ⟨hb1, hb32⟩ := exp_band w C
  rw [target_value w C]
  have hc : 34 - expVal w - 2 < 32 := by omega
  rw [if_pos hc]
  have hp : 0 < (256 : Nat) ^ (31 - (34 - expVal w - 2)) := Nat.pow_pos (by norm_num)
  have := Nat.mul_pos hm hp
  omega



namespace Usable

/-- Worked example: low-limb bits for nBits 0x1e010000. -/
def loBitsA : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Worked example: high-limb bits, with sign bit clear and exponent 30. -/
def hiBitsA : List Nat := [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0]

/-- Worked example: the mantissa bytes, 0x01 in the high byte. -/
def mbA : Nat → Nat → Nat
  | 2, 0 => 1
  | _, _ => 0

/-- Worked example: the output bytes at the selected exponent's placements. -/
def obA (j bit : Nat) : Nat :=
  (if 34 - 30 - 0 = j then mbA 0 bit else 0)
  + (if 34 - 30 - 1 = j then mbA 1 bit else 0)
  + (if 34 - 30 - 2 = j then mbA 2 bit else 0)

def witA : NBitsWitness :=
  { nbitsLo := 0, nbitsHi := 7681, loBits := loBitsA, hiBits := hiBitsA,
    outByte := obA, piBits := beBits obA 32 }

theorem expBits_A : expBits witA = [0, 1, 1, 1, 1, 0, 0, 0] := by rfl

theorem expVal_A : expVal witA = 30 := by rfl

theorem expBits_bool_A : ∀ b ∈ expBits witA, b = 0 ∨ b = 1 := by decide

theorem expBits_len_A : (expBits witA).length = 8 := by rfl

theorem mantByte_A : ∀ m, m < 3 → ∀ bit, bit < 8 → mantByte witA m bit = mbA m bit := by
  intro m hm bit hbit
  interval_cases m <;> interval_cases bit <;> rfl

theorem placeAt_A : ∀ j bit, bit < 8 → placeAt witA 30 j bit = obA j bit := by
  intro j bit hbit
  unfold placeAt obA
  rw [mantByte_A 0 (by omega) bit hbit, mantByte_A 1 (by omega) bit hbit,
    mantByte_A 2 (by omega) bit hbit]

/-- The worked-example witness meets the full constraint set. -/
theorem constraints_A : NBitsConstraints witA :=
  { lo_len := by rfl
    hi_len := by rfl
    lo_bool := by decide
    hi_bool := by decide
    lo_sum_mod := by rfl
    hi_sum_mod := by rfl
    lo_canon := by norm_num [witA, p, Specie.Poseidon2.p]
    hi_canon := by norm_num [witA, p, Specie.Poseidon2.p]
    sign_zero := by rfl
    band_sum_mod := by
      rw [band_sum_of_in_band _ expBits_bool_A expBits_len_A
        (by have h : bitsVal (expBits witA) = 30 := expVal_A; omega)
        (by have h : bitsVal (expBits witA) = 30 := expVal_A; omega)]
      exact Nat.mod_eq_of_lt (by norm_num [p, Specie.Poseidon2.p])
    placed := by
      intro j hj bit hbit
      rw [place_collapse_of witA expBits_bool_A expBits_len_A
        (by rw [expVal_A]; omega) (by rw [expVal_A]; omega) j bit, expVal_A, placeAt_A j bit hbit]
      refine (Nat.mod_eq_of_lt ?_).symm
      have hle : obA j bit ≤ 3 := by
        rw [← placeAt_A j bit hbit]
        exact placeAt_le_three_of witA (by decide) (by decide) 30 j bit
      exact lt_of_le_of_lt hle (by norm_num [p, Specie.Poseidon2.p])
    pi_len := by rw [show witA.piBits = beBits obA 32 from rfl, beBits_len]
    pi_wiring := by
      intro j hj bit hbit
      exact beBits_getD obA 32 j hj bit hbit }

/-- The worked-example mantissa bytes as byte values. -/
theorem bytes_A : byteOf (mantByte witA 0) = 0 ∧ byteOf (mantByte witA 1) = 0
    ∧ byteOf (mantByte witA 2) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold byteOf <;> rfl

/-- The worked example decodes to 256 to the 29th, through the gadget model. -/
theorem target_A : beValue witA.piBits = 256 ^ 29 := by
  obtain ⟨b0, b1, b2⟩ := bytes_A
  rw [target_value witA constraints_A, expVal_A, b0, b1, b2]
  norm_num

/-- The worked-example limbs denote nBits 503382016. -/
theorem nbits_A : nbitsOf witA = 503382016 := by rfl

/-- The gadget model and the decoder spec agree on the example target 2^232. -/
theorem decode_agrees : Specie.Machines.PowSpec.targetOfNBits 503382016 = some (2 ^ 232) := by
  have hg : Specie.Machines.PowSpec.targetOfNBits (nbitsOf witA) = some (beValue witA.piBits) :=
    decode_correct witA constraints_A
  have hpow : (256 : Nat) ^ 29 = 2 ^ 232 := by
    rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul]
  rw [nbits_A, target_A, hpow] at hg
  exact hg

/-- The decoder spec evaluates to 2^232 on the example with no gadget model. -/
theorem decode_spec_direct : Specie.Machines.PowSpec.targetOfNBits 503382016 = some (2 ^ 232) := by
  unfold Specie.Machines.PowSpec.targetOfNBits
  norm_num

end Usable

end Specie.Block.NBitsGadget
