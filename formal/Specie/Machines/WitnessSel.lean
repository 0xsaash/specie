import Specie.Gen.WitnessBool

/-!
Which witness predicates the block determines.

`WitnessBool` makes the 0/1 columns structural; this file says WHICH predicate fills each one the
block settles. `selDataOfBlock` overrides twelve predicates of a `SelData` (op-type selectors,
lock/register transaction flags, second-coinbase flag, payload and load bit decompositions) and
takes everything else from `rest`, so `Bits` and `OpFacts` still apply unchanged.
Left in `rest`: membership bits on coinbase/bridge/padding rows, the byte-dominant branch selector,
message-block lane selectors, the XMSS path bit, and the index of the fork one-hot.
The segment list is a parameter: the AIR carries the block's own coinbase as a segment while
`ExecLink.opSpecs` does not, so `segSpecs` is supplied and `execSegSpecs` names the execution part.
-/

namespace Specie.Machines.WitnessSel

open Specie.Trace Specie.Lift Specie.Machines.WitnessInput Specie.Machines.WitnessCond
open Specie.Machines.WitnessOps Specie.Gen.WitnessBool

/-- The execution part of the segment list, in the canonical order `opTable` folds. -/
def execSegSpecs (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig) :
    List Specie.Protocol.ExecLink.OpSpec := Specie.Protocol.ExecLink.opSpecs H b

/-- The op type of the segment a row belongs to. -/
def otOf (segSpecs : List Specie.Protocol.ExecLink.OpSpec) (h : Nat) : OpAt :=
  fun r => (segSpecs[r / h]?).map (·.op)

/-- The 1-based tx index of a row's segment (`0` for a matured insert). -/
def txiOf (segSpecs : List Specie.Protocol.ExecLink.OpSpec) (h : Nat) (r : Nat) : Option Nat :=
  (segSpecs[r / h]?).map (·.txi)

def txVersionOf {Sig : Type} (segSpecs : List Specie.Protocol.ExecLink.OpSpec) (h : Nat)
    (b : Specie.Protocol.Body Sig) (r : Nat) : Option Nat :=
  match segSpecs[r / h]? with
  | some a => if 1 ≤ a.txi ∧ a.op ≠ 4 then (b.txs[a.txi - 1]?).map (fun tx => tx.kind.version) else none
  | none => none

/-- The path bit of a row as a natural number. -/
def bitN (b : Nat → Bool) (r : Nat) : Nat := if b r then 1 else 0

/-- The sum of `bit(start + i) * 2^i` over the first `m` path bits. -/
def accBits (b : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => accBits b start m + bitN b (start + m) * 2 ^ m

/-- The active-operation-with-a-path flag at row `e`. -/
def sopwAt (s : SelData) (h e : Nat) : Int :=
  (if s.pISACT e then 1 else 0) * (1 - (if e < h then 1 else 0) - (if s.pSCB2 e then 1 else 0)
    - (if s.pSLOCKW e then 1 else 0) - (if s.pSREGW e then 1 else 0))

/-- `IDXLO`: the low-half accumulator, `0` until the path starts at in-segment row 2. -/
def placeLo (s : SelData) (h r : Nat) : Int :=
  ((accBits s.pBIT (r / h * h + 2) (min (r % h - 2) 16) : Nat) : Int)
/-- `IDXHI`: the high-half accumulator. -/
def placeHi (s : SelData) (h r : Nat) : Int :=
  ((accBits s.pBIT (r / h * h + 18) (r % h - 18) : Nat) : Int)
/-- `IDXLO_W`: the slot's low half, constant across the segment, `0` unless it places. -/
def placeLoW (s : SelData) (h r : Nat) : Int :=
  sopwAt s h (r / h * h + (h - 1)) * ((accBits s.pBIT (r / h * h + 2) 16 : Nat) : Int)
/-- `IDXHI_W`: the slot's high half. -/
def placeHiW (s : SelData) (h r : Nat) : Int :=
  sopwAt s h (r / h * h + (h - 1)) * ((accBits s.pBIT (r / h * h + 18) (h - 18) : Nat) : Int)
/-- `HOSTW`: the next segment's lock-or-register flag, held across this one. -/
def hostAt (ss : List Specie.Protocol.ExecLink.OpSpec) (h r : Nat) : Bool :=
  decide (otOf ss h ((r / h + 1) * h) = some 3 ∨ otOf ss h ((r / h + 1) * h) = some 5)

/-- `HASNEXT`: whether the next segment is a real transaction's output. -/
def hasNextAt (ss : List Specie.Protocol.ExecLink.OpSpec) (h r : Nat) : Bool :=
  match ss[r / h + 1]? with
  | some b => decide (b.op = 1 ∧ 1 ≤ b.txi)
  | none => false

/-- `SLO_SEG`: the segment is a spend's last output or a lock or register tail. -/
def sloOf (slktx srgtx : Nat → Bool) (ss : List Specie.Protocol.ExecLink.OpSpec) (h : Nat) : Nat → Bool := fun r =>
  match ss[r / h]? with
  | some a => decide ((a.op = 1 ∧ 1 ≤ a.txi ∧ slktx r = false ∧ srgtx r = false ∧ hasNextAt ss h r = false)
      ∨ a.op = 3 ∨ a.op = 5)
  | none => false

def sloAt (s : SelData) (ss : List Specie.Protocol.ExecLink.OpSpec) (h : Nat) : Nat → Bool :=
  sloOf s.pSLKTX s.pSRGTX ss h

/-- The tree slot of a row's segment (`0` past the real segments). -/
def segSlot (segSpecs : List Specie.Protocol.ExecLink.OpSpec) (h r : Nat) : Nat :=
  ((segSpecs[r / h]?).map (·.slot)).getD 0

/-- The path bit at in-segment row `j >= 2`: bit `j - 2` of the segment's slot. -/
def slotBit (segSpecs : List Specie.Protocol.ExecLink.OpSpec) (h r : Nat) : Bool :=
  decide (2 ≤ r % h ∧ (segSlot segSpecs h r / 2 ^ (r % h - 2)) % 2 = 1)

/-- Only state operations have a block-recorded tree slot. -/
def hasBlockSlot (ss : List Specie.Protocol.ExecLink.OpSpec) (h r : Nat) : Bool :=
  match ss[r / h]? with
  | some a => decide (a.op = 0 ∨ a.op = 2 ∨ a.op = 4 ∨ (a.op = 1 ∧ 1 ≤ a.txi))
  | none => false

/-- The commit-row coin (amount word, owner, salt) of each segment, `none` for matured coins. -/
def commitCoins (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig) :
    List (Option (Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word)) :=
  b.coinbase.map (fun c => some (Specie.Protocol.amountWord c.amount, c.owner, c.salt))
  ++ b.matured.map (fun _ => none)
  ++ (List.range b.txs.length).flatMap (fun k => match b.txs[k]? with
      | some tx => tx.inputs.map (fun i => some (Specie.Protocol.amountWord i.coin.amount, i.coin.owner, i.coin.salt))
          ++ tx.outputs.map (fun o => some (Specie.Protocol.amountWord o.coin.amount, o.coin.owner, o.coin.salt))
          ++ (match tx.kind with
              | .spend => []
              | .lock a cid mc => [some (Specie.Protocol.amountWord a, mc, cid.chainId)]
              | .register cid _ => [some (cid, cid, Specie.Machines.LockAuth.ZERO)])
      | none => [])
  ++ b.releases.map (fun r => some (Specie.Protocol.amountWord (Specie.Protocol.releaseCoin H r).amount,
      (Specie.Protocol.releaseCoin H r).owner, (Specie.Protocol.releaseCoin H r).salt))

/-- Limb `i` of a word, `0` past the width. -/
def wlimb (W : Specie.Machines.LockAuth.Word) (i : Nat) : Int := if h : i < 12 then W ⟨i, h⟩ else 0

def inoOf (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig) (h : Nat) (rest : Nat → Nat → Int) :
    Nat → Nat → Int := fun r l =>
  match (commitCoins H b)[r / h]? with
  | some (some (aw, ow, sl)) =>
      if r % h = 0 then (if l < 12 then wlimb aw l else if l < 24 then wlimb ow (l - 12) else rest r l)
      else if r % h = 1 then
        (if l < 12 then wlimb (H.P aw ow) l else if l < 24 then wlimb sl (l - 12) else rest r l)
      else rest r l
  | none =>
      (if r % h = 0 then 0 else if r % h = 1 then (if l < 2 then wlimb (H.P Specie.Machines.LockAuth.ZERO Specie.Machines.LockAuth.ZERO) l else 0) else rest r l)
  | _ => rest r l

def segNF (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig) : List (Option Specie.Machines.LockAuth.Word) :=
  b.coinbase.map (fun _ => none) ++ b.matured.map (fun _ => none)
  ++ (List.range b.txs.length).flatMap (fun k => match b.txs[k]? with
      | some tx => (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).map (fun _ => none)
      | none => [])
  ++ b.releases.map (fun r => some r.nf)

def nfOf (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig) (h : Nat) (rest : Nat → Nat → Int) :
    Nat → Nat → Int := fun r l =>
  match (segNF H b)[r / h]? with
  | some (some nf) => wlimb nf l
  | _ => rest r l

def lastNonTail (ss : List Specie.Protocol.ExecLink.OpSpec) (k : Nat) : Bool :=
  match ss[k]? with
  | none => false
  | some a => decide (1 ≤ a.txi ∧ (a.op = 0 ∨ a.op = 1)) &&
      (match ss[k + 1]? with
       | none => true
       | some b => !decide (b.txi = a.txi ∧ (b.op = 0 ∨ b.op = 1)))

def stxewAt (ss : List Specie.Protocol.ExecLink.OpSpec) (h r : Nat) : Int :=
  if r % h = h - 1 ∧ lastNonTail ss (r / h) = true then 1 else 0

def firstDelAt (ss : List Specie.Protocol.ExecLink.OpSpec) (q : Nat) : Bool :=
  match ss[q]? with
  | some a => decide (a.op = 0) &&
      (match q with
       | 0 => true
       | q' + 1 => match ss[q']? with
         | some p => decide (p.op ≠ 0)
         | none => true)
  | none => false

def w0Lane {Sig : Type} (tx : Specie.Protocol.Tx Sig) (k : Nat) : Int :=
  if k = 0 then tx.inputs.length else if k = 1 then tx.outputs.length
  else if k = 2 then Specie.Protocol.lo16 tx.feeMax else if k = 3 then Specie.Protocol.hi16 tx.feeMax
  else if k = 4 then Specie.Protocol.lo16 tx.expiry else if k = 5 then Specie.Protocol.hi16 tx.expiry else 0

def w0fOf {Sig : Type} (b : Specie.Protocol.Body Sig) (ss : List Specie.Protocol.ExecLink.OpSpec) (h : Nat) : Nat → Nat → Int := fun r k =>
  if r % h = 1 ∧ firstDelAt ss (r / h) = true then
    (match ss[r / h]? with
     | some a => (match b.txs[a.txi - 1]? with
         | some tx => w0Lane tx k
         | none => 0)
     | none => 0)
  else 0

def GR (ver : Nat → Nat) (a b : Specie.Protocol.ExecLink.OpSpec) : Prop :=
  (b.op = 1 → 1 ≤ b.txi → (a.op = 0 ∨ a.op = 1) ∧ a.txi = b.txi ∧ 1 ≤ a.txi) ∧
  (a.op = 1 → 1 ≤ a.txi → b.txi = a.txi → (b.op = 0 ∨ b.op = 1 ∨ b.op = 3 ∨ b.op = 5) →
    (b.op = 1 ∨ b.op = 3 ∨ b.op = 5)) ∧
  (a.op = 0 → b.txi = a.txi ∧ (b.op = 0 ∨ b.op = 1 ∨ b.op = 3)) ∧
  (b.op = 0 → (a.op = 0 ∧ a.txi = b.txi) ∨ a.txi = 0 ∨ ((a.op = 1 ∨ a.op = 3 ∨ a.op = 5) ∧ a.txi + 1 = b.txi)) ∧
  a.txi ≤ b.txi ∧
  ((b.op = 3 ∨ b.op = 5) → (a.op = 0 ∨ a.op = 1) ∧ a.txi = b.txi ∧ 1 ≤ a.txi) ∧
  ((a.op = 0 ∨ a.op = 1) → 1 ≤ a.txi → ver a.txi ≠ 1 → ¬(b.txi = a.txi ∧ (b.op = 0 ∨ b.op = 1)) →
    (b.txi = a.txi ∧ ((ver a.txi = 2 ∧ b.op = 3) ∨ (ver a.txi = 3 ∧ b.op = 5)))) ∧
  ((b.op = 3 → ver b.txi = 2) ∧ (b.op = 5 → ver b.txi = 3)) ∧
  (a.op = 1 → b.op = 1 → a.txi = b.txi → 1 ≤ a.txi → ver a.txi = 1) ∧
  ((b.op = 3 ∨ b.op = 5) → a.op = 1)

def PubHas2 (pub : Specie.Machines.ColBuilder.Row) (s : SelData) (h : Nat) : Prop :=
  ∃ L, s.pSCB2 = (fun r => decide (r / h = 1 ∧ 2 ≤ L)) ∧ pub 144 = (if 2 ≤ L then 1 else 0)

structure PlaceRec (ss : List Specie.Protocol.ExecLink.OpSpec) (h : Nat) (s : SelData) : Prop where
  h19 : 19 ≤ h
  ot0 : otOf ss h 0 = some 1
  scb2 : ∃ L, s.pSCB2 = (fun r => decide (r / h = 1 ∧ 2 ≤ L)) ∧ (2 ≤ L → otOf ss h h = some 1)
  lo : s.dIDXLO = placeLo s h
  hi : s.dIDXHI = placeHi s h
  loW : s.dIDXLO_W = placeLoW s h
  hiW : s.dIDXHI_W = placeHiW s h
  host : s.pHOSTW = hostAt ss h
  hasnext : s.dHASNEXT = fun r => if hasNextAt ss h r then 1 else 0
  slo : s.pSLO_SEG = sloAt s ss h
  bit : ∀ r, hasBlockSlot ss h r = true → s.pBIT r = slotBit ss h r
  stxew : s.dSTXEW = stxewAt ss h
  cb0txi : ∀ a, ss[0]? = some a → a.txi = 0
  cb1txi : ∀ r, s.pSCB2 r = true → ∀ a, ss[r / h]? = some a → a.txi = 0
  verConst : ∀ r r', r / h = r' / h → s.pSLKTX r = s.pSLKTX r' ∧ s.pSRGTX r = s.pSRGTX r'
  verOut : ∀ r, ss.length ≤ r / h → s.pSLKTX r = false ∧ s.pSRGTX r = false
  seg : ∃ ver : Nat → Nat,
    (∀ (k : Nat) (a b : Specie.Protocol.ExecLink.OpSpec), ss[k]? = some a → ss[k + 1]? = some b → GR ver a b)
    ∧ (∀ (j k : Nat) (a b : Specie.Protocol.ExecLink.OpSpec), j ≤ k → ss[j]? = some a → ss[k]? = some b → a.txi ≤ b.txi)
    ∧ (∀ (k : Nat) (a : Specie.Protocol.ExecLink.OpSpec), ss[k]? = some a → ss[k + 1]? = none →
        a.op ≠ 0 ∧ (a.op = 1 → a.txi = 0 ∨ ver a.txi = 1))
    ∧ (∀ (r : Nat) (a : Specie.Protocol.ExecLink.OpSpec), ss[r / h]? = some a → s.pSLKTX r = decide (1 ≤ a.txi ∧ a.op ≠ 4 ∧ ver a.txi = 2))
    ∧ (∀ (r : Nat) (a : Specie.Protocol.ExecLink.OpSpec), ss[r / h]? = some a → s.pSRGTX r = decide (1 ≤ a.txi ∧ a.op ≠ 4 ∧ ver a.txi = 3))
    ∧ (∀ (k : Nat) (a : Specie.Protocol.ExecLink.OpSpec), ss[k]? = some a → a.op ≤ 5 ∧ (a.op = 0 → 1 ≤ a.txi))
    ∧ (∀ (k : Nat) (a : Specie.Protocol.ExecLink.OpSpec), ss[k]? = some a → a.op = 1 → a.txi = 0 → k ≤ 1)
    ∧ (∀ (a : Specie.Protocol.ExecLink.OpSpec), ss[1]? = some a → a.op = 1 → a.txi = 0 → ∀ r, r / h = 1 → s.pSCB2 r = true)

theorem row_div' (k h i : Nat) (hi : i + 2 < h) : (k * h + 2 + i) / h = k := by
  have hh : 0 < h := by omega
  have he : k * h + 2 + i = (2 + i) + h * k := by ring
  rw [he, Nat.add_mul_div_left _ _ hh, Nat.div_eq_of_lt (by omega)]
  omega

theorem row_mod' (k h i : Nat) (hi : i + 2 < h) : (k * h + 2 + i) % h = 2 + i := by
  have he : k * h + 2 + i = (2 + i) + h * k := by ring
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem slotBit_at (ss : List Specie.Protocol.ExecLink.OpSpec) (k h i : Nat) (hi : i + 2 < h) :
    slotBit ss h (k * h + 2 + i) = decide ((segSlot ss h (k * h) / 2 ^ i) % 2 = 1) := by
  have hh : 0 < h := by omega
  have e1 : segSlot ss h (k * h + 2 + i) = segSlot ss h (k * h) := by
    unfold segSlot; rw [row_div' k h i hi, Nat.mul_div_cancel _ hh]
  unfold slotBit
  rw [e1, row_mod' k h i hi]
  have : 2 + i - 2 = i := by omega
  rw [this]
  by_cases hc : (segSlot ss h (k * h) / 2 ^ i) % 2 = 1 <;> simp [hc]

/-- Reading `m` path bits from in-segment row 2 gives the low `m` bits of the slot. -/
theorem accBits_slot (ss : List Specie.Protocol.ExecLink.OpSpec) (k h : Nat) :
    ∀ m, m + 2 ≤ h → accBits (slotBit ss h) (k * h + 2) m = segSlot ss h (k * h) % 2 ^ m := by
  intro m
  induction m with
  | zero => intro _; simp [accBits, Nat.mod_one]
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    show accBits (slotBit ss h) (k * h + 2) m + bitN (slotBit ss h) (k * h + 2 + m) * 2 ^ m = _
    rw [ih']
    unfold bitN
    rw [slotBit_at ss k h m (by omega), Nat.mod_pow_succ]
    by_cases hc : (segSlot ss h (k * h) / 2 ^ m) % 2 = 1
    · simp [hc]
      try ring
    · have : (segSlot ss h (k * h) / 2 ^ m) % 2 = 0 := by omega
      simp [hc, this]

/-- Path bits from row 18 on give the slot divided by `2^16`. -/
theorem accBits_slot_hi (ss : List Specie.Protocol.ExecLink.OpSpec) (k h : Nat) :
    ∀ m, m + 18 ≤ h → accBits (slotBit ss h) (k * h + 18) m
      = (segSlot ss h (k * h) / 2 ^ 16) % 2 ^ m := by
  intro m
  induction m with
  | zero => intro _; simp [accBits, Nat.mod_one]
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    show accBits (slotBit ss h) (k * h + 18) m + bitN (slotBit ss h) (k * h + 18 + m) * 2 ^ m = _
    rw [ih']
    unfold bitN
    have e : k * h + 18 + m = k * h + 2 + (16 + m) := by ring
    rw [e, slotBit_at ss k h (16 + m) (by omega), Nat.mod_pow_succ,
        Nat.div_div_eq_div_mul, ← Nat.pow_add]
    by_cases hc : (segSlot ss h (k * h) / 2 ^ (16 + m)) % 2 = 1
    · have e2 : segSlot ss h (k * h) / (2 ^ 16 * 2 ^ m) = segSlot ss h (k * h) / 2 ^ (16 + m) := by
        rw [← Nat.pow_add]
      simp [hc, e2]
      try ring
    · have h0 : (segSlot ss h (k * h) / 2 ^ (16 + m)) % 2 = 0 := by omega
      have e2 : segSlot ss h (k * h) / (2 ^ 16 * 2 ^ m) = segSlot ss h (k * h) / 2 ^ (16 + m) := by
        rw [← Nat.pow_add]
      simp [hc, h0, e2]

/-- The signed lock words (mint, chain id, amount) a host segment carries before a lock/register tail. -/
def lkwOf (h : Nat) (ino : Nat → Nat → Int) : Nat → Nat → Int := fun r i =>
  if r % h = 2 then ino ((r / h + 1) * h) (12 + i) else if r % h = 3 then ino ((r / h + 1) * h + 1) (12 + i) else if r % h = 4 then ino ((r / h + 1) * h) i else 0

def releaseGrossBits (ss : List Specie.Protocol.ExecLink.OpSpec) (h r i : Nat) : Bool :=
  if r % h = 0 then
    match ss[r / h]? with
    | some a => decide (a.op = 4) && a.gross.testBit i
    | none => false
  else false

def releaseFeeBits {Sig : Type} (b : Specie.Protocol.Body Sig)
    (ss : List Specie.Protocol.ExecLink.OpSpec) (h r i : Nat) : Bool :=
  let j := r / h
  let start := ss.length - b.releases.length
  if r % h = 0 ∧ start ≤ j ∧ j < ss.length then
    match b.releases[j - start]? with
    | some rel => (rel.gross - rel.net).toNat.testBit i
    | none => false
  else false

/-- The block-determined predicates, with everything else taken from `rest`. -/
def selDataOfBlock (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig)
    (h : Nat) (segSpecs : List Specie.Protocol.ExecLink.OpSpec) (pl ld : Nat) (rest : SelData) : SelData :=
  let ot := otOf segSpecs h
  let s1 : SelData :=
  { rest with
    pDEL    := fun r => decide (ot r = some 0)
    pINS    := fun r => decide (ot r = some 1 ∨ ot r = some 4)
    pMAT    := fun r => decide (ot r = some 2)
    pSLOCKW := fun r => decide (ot r = some 3)
    pSREGW  := fun r => decide (ot r = some 5)
    pSRELW  := fun r => decide (ot r = some 4)
    pRELG_BITS := releaseGrossBits segSpecs h
    pRELFB := releaseFeeBits b segSpecs h
    pISACT  := fun r => decide (ot r = some 0 ∨ ot r = some 1 ∨ ot r = some 2 ∨ ot r = some 3
                               ∨ ot r = some 4 ∨ ot r = some 5)
    pSLKTX  := fun r => decide (txVersionOf segSpecs h b r = some 2)
    pSRGTX  := fun r => decide (txVersionOf segSpecs h b r = some 3)
    pSCB2   := fun r => decide (r / h = 1 ∧ 2 ≤ b.coinbase.length)
    pBFN_PL := fun _ i => decide ((pl / 2 ^ i) % 2 = 1)
    pBFN_LD := fun _ i => decide ((ld / 2 ^ i) % 2 = 1)
    pBIT    := fun r => if hasBlockSlot segSpecs h r then slotBit segSpecs h r else rest.pBIT r }
  { s1 with
    dIDXLO   := placeLo s1 h
    dIDXHI   := placeHi s1 h
    dIDXLO_W := placeLoW s1 h
    dIDXHI_W := placeHiW s1 h
    pHOSTW   := hostAt segSpecs h
    dHASNEXT := fun r => if hasNextAt segSpecs h r then 1 else 0
    dINO     := inoOf H b h rest.dINO
    dCPERM   := lkwOf h (inoOf H b h rest.dINO)
    dNF      := nfOf H b h rest.dNF
    pSLO_SEG := sloAt s1 segSpecs h
    dSTXEW   := stxewAt segSpecs h
    dW0F     := w0fOf b segSpecs h }

/-- The op predicates are the row's op type. -/
theorem opPreds_of_block (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig)
    (h : Nat) (segSpecs : List Specie.Protocol.ExecLink.OpSpec) (pl ld : Nat) (rest : SelData) :
    opPreds (otOf segSpecs h) (selDataOfBlock H b h segSpecs pl ld rest) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `OpFacts` holds for the block's witness with no further condition. -/
theorem opFacts_of_block (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig)
    (h : Nat) (segSpecs : List Specie.Protocol.ExecLink.OpSpec) (pl ld : Nat) (rest : SelData) :
    OpFacts (witOf (selDataOfBlock H b h segSpecs pl ld rest)) :=
  opFacts_of_selData (otOf segSpecs h) _ (opPreds_of_block H b h segSpecs pl ld rest)

/-- `Bits` holds as well; booleanity does not depend on which predicate fills a column. -/
theorem bits_of_block (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig)
    (h : Nat) (segSpecs : List Specie.Protocol.ExecLink.OpSpec) (pl ld : Nat) (rest : SelData) :
    Bits (witOf (selDataOfBlock H b h segSpecs pl ld rest)) :=
  bits_of _

/-- The `BFN_PL` lane is the binary decomposition of the payload length. -/
theorem bfn_pl_eq (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig)
    (h : Nat) (segSpecs : List Specie.Protocol.ExecLink.OpSpec) (pl ld : Nat) (rest : SelData) (r i : Nat) :
    (witOf (selDataOfBlock H b h segSpecs pl ld rest)).BFN_PL r i = bitAt pl i := by
  simp [witOf, selDataOfBlock, bitAt]

/-- `SRGTX` is zero on a block with no registration. -/
theorem srgtx_zero_of_no_register (H : Specie.Protocol.Prim) {Sig : Type}
    (b : Specie.Protocol.Body Sig) (h : Nat) (segSpecs : List Specie.Protocol.ExecLink.OpSpec)
    (pl ld : Nat) (rest : SelData) (r : Nat)
    (hno : txVersionOf segSpecs h b r ≠ some 3) :
    (witOf (selDataOfBlock H b h segSpecs pl ld rest)).SRGTX r = 0 := by
  simp [witOf, selDataOfBlock, hno]


def pFD_of (sel : Nat) : Nat → Nat → Bool := fun _ i => decide (i = sel)

/-- Exactly one fork-domain selector is set when the selected index is in range. -/
theorem fd_one_hot (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig)
    (h : Nat) (segSpecs : List Specie.Protocol.ExecLink.OpSpec) (pl ld sel : Nat) (rest : SelData) (r : Nat)
    (hsel : sel < 3) :
    (witOf (selDataOfBlock H b h segSpecs pl ld { rest with pFD_SEL := pFD_of sel })).FD_SEL r 0
    + (witOf (selDataOfBlock H b h segSpecs pl ld { rest with pFD_SEL := pFD_of sel })).FD_SEL r 1
    + (witOf (selDataOfBlock H b h segSpecs pl ld { rest with pFD_SEL := pFD_of sel })).FD_SEL r 2 = 1 := by
  simp only [witOf, selDataOfBlock, pFD_of]
  match sel, hsel with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp

/-- The block-determined predicates plus the bit-comparison and fork one-hot columns. -/
def selDataOfBlock' (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig)
    (h : Nat) (segSpecs : List Specie.Protocol.ExecLink.OpSpec) (pl ld sel : Nat) (rest : SelData) : SelData :=
  selDataOfBlock H b h segSpecs pl ld
    { rest with pFD_SEL := pFD_of sel }

theorem bits_of_block' (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig)
    (h : Nat) (segSpecs : List Specie.Protocol.ExecLink.OpSpec) (pl ld sel : Nat) (rest : SelData) :
    Bits (witOf (selDataOfBlock' H b h segSpecs pl ld sel rest)) := bits_of _

theorem opFacts_of_block' (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig)
    (h : Nat) (segSpecs : List Specie.Protocol.ExecLink.OpSpec) (pl ld sel : Nat) (rest : SelData) :
    OpFacts (witOf (selDataOfBlock' H b h segSpecs pl ld sel rest)) :=
  opFacts_of_block H b h segSpecs pl ld _



/-- The AIR's segment list: the block's coinbase segments, then execution ops in order. -/
def segSpecsOf (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig) :
    List Specie.Protocol.ExecLink.OpSpec :=
  b.coinbase.map (fun c => ⟨1, 0, 0, Specie.Protocol.commit H c, Specie.Protocol.commit H c, 0⟩)
  ++ Specie.Protocol.ExecLink.opSpecs H b

/-- A second coinbase coin makes segment 1 a coinbase segment with op `1`. -/
theorem ot1_segSpecsOf (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig) (h : Nat)
    (hh : 0 < h) (hL : 2 ≤ b.coinbase.length) : otOf (segSpecsOf H b) h h = some 1 := by
  unfold otOf segSpecsOf
  rw [Nat.div_self hh]
  have hl : 1 < (b.coinbase.map (fun c => (⟨1, 0, 0, Specie.Protocol.commit H c, Specie.Protocol.commit H c, 0⟩ : Specie.Protocol.ExecLink.OpSpec))).length := by
    simp only [List.length_map]; omega
  rw [List.getElem?_append_left hl]
  rw [List.getElem?_map]
  have : b.coinbase[1]? = some b.coinbase[1] := List.getElem?_eq_getElem (by omega)
  rw [this]; rfl

/-- The first segment belongs to no transaction: it is the block's own coinbase. -/
theorem segSpecsOf_cb0_txi (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig)
    (hcb : 1 ≤ b.coinbase.length) : ∀ a, (segSpecsOf H b)[0]? = some a → a.txi = 0 := by
  intro a ha
  unfold segSpecsOf at ha
  have hl : 0 < (b.coinbase.map (fun c => (⟨1, 0, 0, Specie.Protocol.commit H c, Specie.Protocol.commit H c, 0⟩ : Specie.Protocol.ExecLink.OpSpec))).length := by
    simp only [List.length_map]; omega
  rw [List.getElem?_append_left hl, List.getElem?_map] at ha
  have : b.coinbase[0]? = some b.coinbase[0] := List.getElem?_eq_getElem (by omega)
  rw [this] at ha
  simp at ha
  rw [← ha]

theorem segSpecsOf_cb1_txi (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig)
    (hL : 2 ≤ b.coinbase.length) : ∀ a, (segSpecsOf H b)[1]? = some a → a.txi = 0 := by
  intro a ha
  unfold segSpecsOf at ha
  have hl : 1 < (b.coinbase.map (fun c => (⟨1, 0, 0, Specie.Protocol.commit H c, Specie.Protocol.commit H c, 0⟩ : Specie.Protocol.ExecLink.OpSpec))).length := by
    simp only [List.length_map]; omega
  rw [List.getElem?_append_left hl, List.getElem?_map] at ha
  have : b.coinbase[1]? = some b.coinbase[1] := List.getElem?_eq_getElem (by omega)
  rw [this] at ha
  simp at ha
  rw [← ha]

/-- Segment 0 carries the own coinbase, so its op is `1`. -/
theorem otOf_segSpecsOf_zero (H : Specie.Protocol.Prim) {Sig : Type}
    (b : Specie.Protocol.Body Sig) (h : Nat) (c : Specie.Protocol.Coin)
    (cs : List Specie.Protocol.Coin) (hcb : b.coinbase = c :: cs) :
    otOf (segSpecsOf H b) h 0 = some 1 := by
  simp [otOf, segSpecsOf, hcb]

/-- The row-0 selectors come out as the gates require: `DEL = 0` and `INS = 1`. -/
theorem row0_selectors (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig)
    (h : Nat) (c : Specie.Protocol.Coin) (cs : List Specie.Protocol.Coin)
    (hcb : b.coinbase = c :: cs) :
    selDEL (otOf (segSpecsOf H b) h) 0 = 0
    ∧ selINS (otOf (segSpecsOf H b) h) 0 = 1
    ∧ selMAT (otOf (segSpecsOf H b) h) 0 = 0
    ∧ selSLOCKW (otOf (segSpecsOf H b) h) 0 = 0
    ∧ selSREGW (otOf (segSpecsOf H b) h) 0 = 0
    ∧ selSRELW (otOf (segSpecsOf H b) h) 0 = 0
    ∧ selISACT (otOf (segSpecsOf H b) h) 0 = 1 := by
  have h0 := otOf_segSpecsOf_zero H b h c cs hcb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [selDEL, selINS, selMAT, selSLOCKW, selSREGW, selSRELW, selISACT, h0]

/-- A block with no coinbase has no prefix, so segment 0 is the first execution op. -/
theorem segSpecsOf_nil (H : Specie.Protocol.Prim) {Sig : Type} (b : Specie.Protocol.Body Sig)
    (hcb : b.coinbase = []) :
    segSpecsOf H b = Specie.Protocol.ExecLink.opSpecs H b := by
  simp [segSpecsOf, hcb]

end Specie.Machines.WitnessSel
