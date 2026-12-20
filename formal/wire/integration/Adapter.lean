import Aeneas
import FullV2W.Funs
import FullV2W.LeBridge
import FullV2W.Coinbase
import FullV2W.Compose
import FullV2W.Accept
import Specie.Block.BodyWireDecode

/-!
Adapter between the Aeneas translation of the tx_wire decoder and the model's
Specie.Block.BodyWireDecode, plus the composition theorem wire_correspondence_of_assumptions.
The model's decodeBody is parameterised on wordOf (bytes to a Word) and tail (everything after
the coinbase); the translated decoder leaves exactly those two things opaque, so instantiating
them from the Rust items lines the two statements up without assuming either side.
The result covers the prefix (emission, MAXCB * A_MAX reject, count byte, coinbase, canonicity reject).
The tail is identified, not verified, so the result is no evidence about the transaction grammar.
-/

namespace Specie.AeneasWire

open Aeneas Aeneas.Std Result
open Specie.CV2 Specie.Block.BodyWireDecode
open Specie.Machines.LockAuth (Word)
open Specie.Protocol (Tx Release)
open specie_prover

/-- Views model bytes as an Aeneas slice; needs a length bound. -/
def sliceOf (bs : BodyBytes) (h : bs.length ≤ Std.Usize.max) : Slice Std.U8 :=
  Slice.from (bs.map (fun b => (⟨b.toBitVec⟩ : Std.U8))) (by simpa using h)

/-- Converts an Aeneas slice back to model bytes. -/
def bytesOf (s : Slice Std.U8) : BodyBytes :=
  s.val.map (fun u => ⟨u.bv⟩)

/-- The two little-endian readers agree under the byte adapter. -/
theorem leNat_bytesOf (s : Slice Std.U8) : leNat (bytesOf s) = leNatU8 s.val := by
  simp only [bytesOf]
  induction s.val with
  | nil => simp [leNat, leNatU8]
  | cons u t ih =>
    simp only [List.map_cons, leNat, leNatU8]
    rw [ih]
    have hu : ({ toBitVec := u.bv } : UInt8).toNat = u.val := rfl
    rw [hu]

/-- The byte adapter at list level, so it passes through take and drop. -/
def listBytesOf (l : List Std.U8) : BodyBytes := l.map (fun u => (⟨u.bv⟩ : UInt8))

theorem bytesOf_eq_listBytesOf (s : Slice Std.U8) : bytesOf s = listBytesOf s.val := rfl

@[simp] theorem listBytesOf_length (l : List Std.U8) : (listBytesOf l).length = l.length := by
  simp [listBytesOf]

@[simp] theorem take_listBytesOf (n : Nat) (l : List Std.U8) :
    (listBytesOf l).take n = listBytesOf (l.take n) := by
  simp [listBytesOf, List.map_take]

@[simp] theorem drop_listBytesOf (n : Nat) (l : List Std.U8) :
    (listBytesOf l).drop n = listBytesOf (l.drop n) := by
  simp [listBytesOf, List.map_drop]

theorem leNat_listBytesOf (l : List Std.U8) : leNat (listBytesOf l) = leNatU8 l := by
  induction l with
  | nil => simp [listBytesOf, leNat, leNatU8]
  | cons u t ih =>
    simp only [listBytesOf, List.map_cons, leNat, leNatU8]
    rw [show (listBytesOf t) = t.map (fun u => (⟨u.bv⟩ : UInt8)) from rfl] at ih
    rw [ih]
    have hu : ({ toBitVec := u.bv } : UInt8).toNat = u.val := rfl
    rw [hu]

/-- The two coinbase readers agree under the byte adapter. -/
theorem decodeCoinbase_listBytesOf {W : Type} (modelWord : BodyBytes → Word)
    (wordOfBytes : List Std.U8 → W) (conv : W → Word)
    (hagree : ∀ l : List Std.U8, conv (wordOfBytes l) = modelWord (listBytesOf l))
    (aMax : Nat) (n : Nat) :
    ∀ (s rest : List Std.U8) (items : List (Nat × W)),
      decodeCoinbaseLocal wordOfBytes aMax n s = some (items, rest) →
      decodeCoinbase modelWord aMax n (listBytesOf s)
        = some (items.map (fun q => ((q.1 : Int), conv q.2)), listBytesOf rest) := by
  induction n with
  | zero =>
    intro s rest items h
    simp only [decodeCoinbaseLocal, Option.some.injEq, Prod.mk.injEq] at h
    simp only [decodeCoinbase, Option.some.injEq, Prod.mk.injEq]
    exact ⟨by rw [← h.1]; simp, by rw [← h.2]⟩
  | succ n ih =>
    intro s rest items h
    simp only [decodeCoinbaseLocal] at h
    by_cases h1 : s.length < 8
    · simp only [h1, if_true] at h; exact absurd h (by simp)
    by_cases h2 : leNatU8 (s.take 8) > aMax
    · simp only [h1, h2, if_true, if_false] at h; exact absurd h (by simp)
    by_cases h3 : (s.drop 8).length < 48
    · simp only [h1, h2, h3, if_true, if_false] at h; exact absurd h (by simp)
    simp only [h1, h2, h3, if_false] at h
    cases hrec : decodeCoinbaseLocal wordOfBytes aMax n ((s.drop 8).drop 48) with
    | none => rw [hrec] at h; exact absurd h (by simp)
    | some pr =>
      obtain ⟨cs, r3⟩ := pr
      rw [hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      have hih := ih _ _ _ hrec
      simp only [decodeCoinbase, take?, listBytesOf_length, take_listBytesOf, drop_listBytesOf,
                 leNat_listBytesOf, h1, h2, h3, if_false, hih, ← h.1, ← h.2]
      simp [hagree]

/-- Model bytes as a list of Aeneas U8; the inverse of listBytesOf. -/
def u8sOf (bs : BodyBytes) : List Std.U8 := bs.map (fun b => (⟨b.toBitVec⟩ : Std.U8))

@[simp] theorem u8sOf_listBytesOf (l : List Std.U8) : u8sOf (listBytesOf l) = l := by
  induction l with
  | nil => rfl
  | cons u t ih =>
    show _ :: u8sOf (listBytesOf t) = u :: t
    rw [ih]

@[simp] theorem listBytesOf_u8sOf (bs : BodyBytes) : listBytesOf (u8sOf bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b t ih =>
    show _ :: listBytesOf (u8sOf t) = b :: t
    rw [ih]

/-- A cast moves out through map and sum, relating the Nat and Int canonicity sums. -/
theorem int_cast_sum_map (l : List CbPair) :
    (((l.map (fun q => q.1.val)).sum : Nat) : Int)
      = (l.map (fun q => ((q.1.val : Nat) : Int))).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

/-- If drop n is a cons, then n is below the list length. -/
theorem lt_length_of_drop_eq_cons {α : Type} {l : List α} {n : Nat} {x : α} {t : List α}
    (h : l.drop n = x :: t) : n < l.length := by
  by_contra hc
  rw [List.drop_eq_nil_of_le (by omega)] at h
  exact absurd h (by simp)

@[simp] theorem u8sOf_length (bs : BodyBytes) : (u8sOf bs).length = bs.length := by
  simp [u8sOf]

@[simp] theorem sliceOf_val (bs : BodyBytes) (h : bs.length ≤ Std.Usize.max) :
    (sliceOf bs h).val = u8sOf bs := by
  simp [sliceOf, u8sOf]

/-- The model's tail decoder, derived from production's tail parsers. -/
noncomputable def tailFrom {Sig : Type} (mkTx : tx_wire.WireTx → Tx Sig)
    (mkRel : tx_wire.WireReleaseGross → Release) (mkWit : tx_wire.WireBatchWitness → WireWitness)
    (tailOf : List Std.U8 → Option (TailTuple × List Std.U8)) :
    BodyBytes → Option (TailDecoded Sig × BodyBytes) := fun bs =>
  match tailOf (u8sOf bs) with
  | none => none
  | some ((m, txs', rels', wits'), rest) =>
      some ({ maturedSlots := m.map (·.val), txs := txs'.map mkTx,
              releases := rels'.map mkRel, witnesses := wits'.map mkWit }, listBytesOf rest)

/-- The translated batch decoder as a function on model bytes; bodies beyond usize range are
rejected. -/
noncomputable def rustDecode {Sig : Type}
    (fieldToInt : p3_monty_31.monty_31.MontyField31
      p3_koala_bear.koala_bear.KoalaBearParameters → Int)
    (mkTx : tx_wire.WireTx → Tx Sig)
    (mkRel : tx_wire.WireReleaseGross → Release)
    (mkWit : tx_wire.WireBatchWitness → WireWitness)
    (bs : BodyBytes) : Option (Decoded Sig × BodyBytes) :=
  if h : bs.length + 56 ≤ Std.Usize.max then
    match (tx_wire.producer_body_batch_v2_rec (sliceOf bs (by omega))).match with
    | .ok (some (e, cb, mat, txs, rels, wits)) =>
        some ({ emission := e.val
                coinbase := cb.val.map (fun p => ((p.1.val : Int), wordOfArray p.2))
                maturedSlots := mat.val.map (·.val)
                txs := txs.val.map mkTx
                releases := rels.val.map mkRel
                witnesses := wits.val.map mkWit }, [])
    | _ => none
  else none
where
  wordOfArray (a : Std.Array (p3_monty_31.monty_31.MontyField31
      p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize) : Word :=
    fun i => (a.val[i.val]?).elim 0 fieldToInt

/-- Whenever the translated decoder accepts a body, decodeBody accepts it with the same components. -/
def WireCorrespondence {Sig : Type}
    (fieldToInt : p3_monty_31.monty_31.MontyField31
      p3_koala_bear.koala_bear.KoalaBearParameters → Int)
    (mkTx : tx_wire.WireTx → Tx Sig) (mkRel : tx_wire.WireReleaseGross → Release)
    (mkWit : tx_wire.WireBatchWitness → WireWitness)
    (wordOf : BodyBytes → Word) (aMax : Nat)
    (tail : BodyBytes → Option (TailDecoded Sig × BodyBytes)) : Prop :=
  DecodeCorrespondsToRust wordOf aMax tail (rustDecode fieldToInt mkTx mkRel mkWit)


/-- WireCorrespondence, conditional on the stated assumptions. -/
theorem wire_correspondence_of_assumptions {Sig : Type}
    (fieldToInt : p3_monty_31.monty_31.MontyField31
      p3_koala_bear.koala_bear.KoalaBearParameters → Int)
    (mkTx : tx_wire.WireTx → Tx Sig) (mkRel : tx_wire.WireReleaseGross → Release)
    (mkWit : tx_wire.WireBatchWitness → WireWitness)
    (wordOf : Std.Array Std.U8 48#usize → Std.Array (p3_monty_31.monty_31.MontyField31
      p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize)
    (wordOfBytes : List Std.U8 → Std.Array (p3_monty_31.monty_31.MontyField31
      p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize)
    (modelWord : BodyBytes → Word)
    (hwordok : ∀ a, ∃ o, tx_wire.word_from_bytes_checked_12 a = Aeneas.Std.Result.ok o)
    (hfaith : ∀ a w, tx_wire.word_from_bytes_checked_12 a = Aeneas.Std.Result.ok (some w) →
      w = wordOf a)
    (hwagree : ∀ a : Std.Array Std.U8 48#usize, wordOfBytes a.val = wordOf a)
    (hmodel : ∀ l : List Std.U8,
      rustDecode.wordOfArray fieldToInt (wordOfBytes l) = modelWord (listBytesOf l))
    (tailOf : List Std.U8 → Option (TailTuple × List Std.U8))
    (htail : TailAgrees tailOf) :
    WireCorrespondence fieldToInt mkTx mkRel mkWit modelWord 4294967295
      (tailFrom mkTx mkRel mkWit tailOf) := by
  unfold WireCorrespondence DecodeCorrespondsToRust
  intro bs d rest hrust
  unfold rustDecode at hrust
  split at hrust
  case isFalse h => exact absurd hrust (by simp)
  case isTrue hlen =>
    split at hrust
    case h_2 => exact absurd hrust (by simp)
    case h_1 e cb mat txs rels wits hmatch =>
      have hshape := accepted_shape wordOf wordOfBytes hwordok hfaith hwagree (sliceOf bs (by omega))
        (by simpa [Std.Slice.length, u8sOf_length] using hlen) e cb mat txs rels wits hmatch
      obtain ⟨hemis, hceil, hcount, hnbounds, hcontents, hcanon⟩ := hshape
      simp only [Option.some.injEq, Prod.mk.injEq] at hrust
      obtain ⟨hd, hrest⟩ := hrust
      subst hrest
      simp only [sliceOf_val] at hemis hcount hcontents
      obtain ⟨nb, hnb, hcblen⟩ := hcount
      have h8 : 8 < (u8sOf bs).length := lt_length_of_drop_eq_cons hnb
      have htake8 : take? 8 bs = some (bs.take 8, bs.drop 8) := by
        simp only [take?, if_neg]
        rw [if_neg (by simp only [u8sOf_length] at h8; omega)]
      have hleNat8 : leNat (bs.take 8) = e.val := by
        rw [hemis]
        rw [show bs.take 8 = listBytesOf ((u8sOf bs).take 8) by
              rw [← take_listBytesOf, listBytesOf_u8sOf]]
        exact leNat_listBytesOf _
      unfold decodeBody
      rw [htake8]
      dsimp only
      rw [hleNat8, if_neg (by unfold emissionCap MAXCB; omega)]
      have hnb' : bs.drop 8 = (⟨nb.bv⟩ : UInt8) :: bs.drop 9 := by
        rw [show bs.drop 8 = listBytesOf ((u8sOf bs).drop 8) by
              rw [← drop_listBytesOf, listBytesOf_u8sOf]]
        rw [hnb]
        simp only [listBytesOf, List.map_cons]
        rw [show ((u8sOf bs).drop 9).map (fun u => (⟨u.bv⟩ : UInt8)) = bs.drop 9 by
              rw [show (fun u : Std.U8 => (⟨u.bv⟩ : UInt8)) = _ from rfl,
                  ← listBytesOf, ← drop_listBytesOf, listBytesOf_u8sOf]]
      have htake1 : take? 1 (bs.drop 8) = some ([(⟨nb.bv⟩ : UInt8)], bs.drop 9) := by
        rw [hnb']
        simp [take?]
      have hleNat1 : leNat [(⟨nb.bv⟩ : UInt8)] = nb.val := by
        simp only [leNat]
        rfl
      rw [htake1]
      dsimp only
      rw [hleNat1]
      rw [if_neg (by
        have hmaxcb : Specie.Block.BodyWireDecode.MAXCB = 2 := rfl
        have hb1 := hnbounds.1
        have hb2 := hnbounds.2
        omega)]
      have hcb := decodeCoinbase_listBytesOf modelWord wordOfBytes
        (rustDecode.wordOfArray fieldToInt) hmodel 4294967295 cb.val.length
        ((u8sOf bs).drop 9) _ _ hcontents
      rw [← drop_listBytesOf, listBytesOf_u8sOf] at hcb
      rw [← hcblen, hcb]
      dsimp only
      simp only [List.map_map, Function.comp]
      rw [if_neg (by
        simp only [ne_eq, not_not, List.map_map, Function.comp_def]
        rw [← int_cast_sum_map]
        exact Nat.cast_inj.mpr hcanon)]
      have htl := htail (sliceOf bs (by omega)) e cb mat txs rels wits hmatch
      simp only [sliceOf_val] at htl
      unfold tailFrom
      rw [u8sOf_listBytesOf, htl]
      dsimp only
      rw [← hd]
      simp only [listBytesOf, List.map_nil, List.map_map, Function.comp_def]

end Specie.AeneasWire
