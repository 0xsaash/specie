import Specie.Block.CompactChangeWord

/-!
Honest scheduling and operand binding for the seven users of physical permutation lane 3 in the
compact trace: the two coinbase salts, the operation leaf, the bridge extra folds, the fee, the
owner digest and the message expansion. It proves that at most one site requests the lane on any
row, that the request flags are boolean and match the wide schedule, that an active site's gated
inputs recover its wide operand, and that an honest row (flags, input window and 215 physical
cells) can always be constructed.
-/

namespace Specie.Block.CompactLane3

open Specie.Poseidon2 Specie.Gen.GenPermRaw

private instance : NeZero Specie.Poseidon2.p := ⟨by decide⟩

inductive Segment where
  | firstCoinbase | secondCoinbase | deletion | output | matured | lock | release | register | inactive
  deriving DecidableEq

inductive Version where
  | spend | lock | register
  deriving DecidableEq

inductive Site where
  | salt0 | salt1 | leaf | extra | fee | owner | expand
  deriving DecidableEq

/-- Position and transaction data used by the wide builder; end markers are left arbitrary. -/
structure Row where
  segment : Segment
  nextSegment : Segment
  version : Version
  pos : Nat
  height : Nat
  txEnd : Bool
  seedEnd : Bool

def lockHost (x : Row) : Prop :=
  (x.segment = .deletion ∨ x.segment = .output) ∧ x.version = .lock ∧ x.nextSegment = .lock

def regHost (x : Row) : Prop :=
  x.segment = .output ∧ x.version = .register ∧ x.nextSegment = .register

instance (x : Row) : Decidable (lockHost x) := by unfold lockHost; infer_instance
instance (x : Row) : Decidable (regHost x) := by unfold regHost; infer_instance

def seedSegment (x : Row) : Prop :=
  (x.segment = .output ∧ x.version = .spend ∧ x.seedEnd = true) ∨
    x.segment = .lock ∨ x.segment = .register

def wanted (x : Row) : Site → Prop
  | .salt0 => x.pos = 1 ∧ x.segment = .firstCoinbase
  | .salt1 => x.pos = 1 ∧ x.segment = .secondCoinbase
  | .leaf => x.pos = 1 ∧ x.segment ≠ .firstCoinbase ∧ x.segment ≠ .secondCoinbase ∧ x.segment ≠ .inactive
  | .extra => (lockHost x ∧ 2 ≤ x.pos ∧ x.pos ≤ 4) ∨ (regHost x ∧ x.pos = 2)
  | .fee => x.txEnd = true ∧ x.pos + 1 = x.height
  | .owner => x.segment = .deletion ∧ x.pos = 0
  | .expand => seedSegment x ∧ x.pos = 2 ∧ 19 ≤ x.height

/-- In a segment of height at least six, at most one lane-3 site is wanted on a row. -/
theorem exclusive (x : Row) (hh : 6 ≤ x.height) {i j : Site}
    (hi : wanted x i) (hj : wanted x j) : i = j := by
  cases i <;> cases j <;> first | rfl | (simp only [wanted, lockHost, regHost, seedSegment] at hi hj; grind)

structure RequestGates (r pp : Nat → K) : Prop where
  salt0 : (r 3743 - (pp 6 * pp 1)) = 0
  salt1 : (r 3744 - r 739) = 0
  leaf : (r 3746 - ((r 3747 + r 3748) - (r 3747 * r 3748))) = 0
  normalFold : (r 3747 - (((pp 1 - pp 32) - r 739) * r 373)) = 0
  bridgeFold : (r 3748 - (pp 1 * ((r 719 + r 720) + r 721))) = 0
  extra : (r 3749 - r 724) = 0
  fee : (r 3751 - r 383) = 0
  owner : (r 3752 - (r 376 * r 373)) = 0
  expand : (r 3757 - (r 448 * pp 33)) = 0

noncomputable def bit (p : Prop) : K := by classical exact if p then 1 else 0

def flag : Site → Nat
  | .salt0 => 3743 | .salt1 => 3744 | .leaf => 3746 | .extra => 3749
  | .fee => 3751 | .owner => 3752 | .expand => 3757

/-- Elementary row identifications needed to read the exported requests. -/
structure Selectors (r pp : Nat → K) (x : Row) : Prop where
  first : pp 6 = bit (x.segment = .firstCoinbase)
  secondRow : pp 1 = bit (x.pos = 1)
  firstAt1 : pp 32 = bit (x.segment = .firstCoinbase ∧ x.pos = 1)
  secondAt1 : r 739 = bit (x.segment = .secondCoinbase ∧ x.pos = 1)
  active : r 373 = bit (x.segment ≠ .inactive)
  lock : r 719 = bit (x.segment = .lock)
  release : r 720 = bit (x.segment = .release)
  register : r 721 = bit (x.segment = .register)
  extra : r 724 = bit (wanted x .extra)
  fee : r 383 = bit (wanted x .fee)
  deleteAt0 : r 376 = bit (x.segment = .deletion ∧ x.pos = 0)
  seed : r 448 = bit (seedSegment x)
  expandAt2 : pp 33 = bit (x.pos = 2 ∧ 19 ≤ x.height)

/-- Each request flag equals whether its site is wanted; the leaf flag is the OR of both folds. -/
theorem request_eq (g : RequestGates r pp) (s : Selectors r pp x) (i : Site) :
    r (flag i) = bit (wanted x i) := by
  classical
  cases i with
  | salt0 =>
    rw [flag, sub_eq_zero.mp g.salt0, s.first, s.secondRow]
    by_cases h : x.pos = 1 <;> simp [wanted, bit, h]
  | salt1 =>
    rw [flag, sub_eq_zero.mp g.salt1, s.secondAt1, wanted, and_comm]
  | leaf =>
    rw [flag, sub_eq_zero.mp g.leaf, sub_eq_zero.mp g.normalFold, sub_eq_zero.mp g.bridgeFold,
      s.firstAt1, s.secondAt1, s.active, s.secondRow, s.lock, s.release, s.register]
    cases he : x.segment <;> by_cases hp : x.pos = 1 <;> simp [wanted, bit, he, hp]
  | extra => exact (sub_eq_zero.mp g.extra).trans s.extra
  | fee => exact (sub_eq_zero.mp g.fee).trans s.fee
  | owner =>
    rw [flag, sub_eq_zero.mp g.owner, s.deleteAt0, s.active]
    cases he : x.segment <;> simp [wanted, bit, he]
  | expand =>
    rw [flag, sub_eq_zero.mp g.expand, s.seed, s.expandAt2]
    by_cases h : seedSegment x <;> simp [wanted, bit, h]

/-- The extra-fold selector follows from the builder's host flag and three fixed positions. -/
theorem extra_of_builder (x : Row) (free pp : Nat → Nat → Int) (pub : Nat → Int) (n : Nat)
    (host : free n 5422 = if lockHost x ∨ regHost x then 1 else 0)
    (reg : free n 4380 = if x.version = .register then 1 else 0)
    (p2 : pp n 40 = if x.pos = 2 then 1 else 0)
    (p3 : pp n 41 = if x.pos = 3 then 1 else 0)
    (p4 : pp n 42 = if x.pos = 4 then 1 else 0) :
    (Specie.Machines.ColBuilder.c4379 free pp pub n : K) = bit (wanted x .extra) := by
  classical
  rw [Specie.Machines.ColBuilder.c4379, host, reg, p2, p3, p4]
  by_cases hl : lockHost x
  · have hv := hl.2.1
    have hr : ¬regHost x := by simp [regHost, hv]
    simp only [wanted, bit, hl, hr, hv, true_and, false_and, or_false,
      reduceCtorEq, ite_true, ite_false]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · by_cases hr : regHost x
    · have hv := hr.2.1
      simp [wanted, bit, hl, hr, hv]
    · simp [wanted, bit, hl, hr]

/-- At an active site the gated inputs recover the wide operand, hence the same permutation. -/
theorem active_perm (g : RequestGates r pp) (s : Selectors r pp x) (hi : wanted x i)
    (block : RawPermBlock r 2548 (fun j => r (3623 + j))) (operands : Site → St)
    (routed : ∀ site j, j < 24 → r (flag site) * (r (3623 + j) - operands site j) = 0) :
    Specie.Machines.PermFaithful.PermBlock r 2548 (operands i) := by
  apply Specie.Block.CompactChangeWord.withInput (Specie.Gen.GenPermConnect.raw_to_perm block)
  intro j hj
  have eq := routed i j hj
  simpa [request_eq g s, bit, hi, sub_eq_zero] using eq

/-- An honest lane-3 block exists: active sites select their input, idle rows use the zero input. -/
theorem witness (g : RequestGates r pp) (s : Selectors r pp x) (hh : 6 ≤ x.height)
    (operands : Site → St) :
    ∃ (input : St) (cells : Nat → K), RawPermBlock cells 2548 input ∧
      (∀ i, r (flag i) = 1 → input = operands i) ∧
      ((∀ i, r (flag i) = 0) → input = fun _ => 0) := by
  classical
  have on (i : Site) : r (flag i) = 1 ↔ wanted x i := by
    rw [request_eq g s]; by_cases h : wanted x i <;> simp [bit, h, show (0 : K) ≠ 1 by decide]
  by_cases h : ∃ i, wanted x i
  · obtain ⟨i, hi⟩ := h
    refine ⟨operands i, _, Specie.Block.PermRawComplete.rawPermBlock_cellsOf _ _, ?_, ?_⟩
    · intro j hj
      rw [exclusive x hh hi ((on j).mp hj)]
    · intro off
      have := (on i).mpr hi
      exact ((show (0 : K) ≠ 1 by decide) ((off i).symm.trans this)).elim
  · refine ⟨fun _ => 0, _, Specie.Block.PermRawComplete.rawPermBlock_cellsOf _ _, ?_, fun _ => rfl⟩
    intro i hi
    exact (h ⟨i, (on i).mp hi⟩).elim


private def setRequests (r pp : Nat → K) (j : Nat) : K :=
  let normal := ((pp 1 - pp 32) - r 739) * r 373
  let bridge := pp 1 * ((r 719 + r 720) + r 721)
  match j with
  | 3743 => pp 6 * pp 1
  | 3744 => r 739
  | 3746 => normal + bridge - normal * bridge
  | 3747 => normal
  | 3748 => bridge
  | 3749 => r 724
  | 3751 => r 383
  | 3752 => r 376 * r 373
  | 3757 => r 448 * pp 33
  | _ => r j

private theorem installedGates (r pp : Nat → K) : RequestGates (setRequests r pp) pp := by
  constructor <;> simp [setRequests]

/-- Sum of the lane-3 request flags; the compact AIR requires it and each flag to be boolean. -/
def requestCount (r : Nat → K) : K :=
  r 3743 + r 3744 + r 3746 + r 3749 + r 3751 + r 3752 + r 3757

theorem count_boolean (hh : 6 ≤ x.height)
    (req : ∀ i, r (flag i) = bit (wanted x i)) :
    requestCount r * (requestCount r - 1) = 0 := by
  classical
  have count : requestCount r =
      bit (wanted x .salt0) + bit (wanted x .salt1) + bit (wanted x .leaf) +
      bit (wanted x .extra) + bit (wanted x .fee) + bit (wanted x .owner) + bit (wanted x .expand) :=
    by simp only [requestCount, ← req, flag]
  by_cases h : ∃ i, wanted x i
  · obtain ⟨i, hi⟩ := h
    have eq (j : Site) : wanted x j ↔ i = j :=
      ⟨fun hj => exclusive x hh hi hj, fun e => e ▸ hi⟩
    rw [count]
    cases i <;> simp [eq, bit]
  · have off (i : Site) : ¬wanted x i := fun hi => h ⟨i, hi⟩
    simp [count, bit, off]

def writtenColumns (j : Nat) : Prop :=
  (2548 ≤ j ∧ j < 2763) ∨ (3623 ≤ j ∧ j < 3647) ∨
    j ∈ ([3743,3744,3746,3747,3748,3749,3751,3752,3757] : List Nat)

/-- Row-local completeness: request flags, input window and physical cells can be built together. -/
theorem constructRow (s : Selectors r pp x) (hh : 6 ≤ x.height) (operands : Site → St) :
    ∃ row : Nat → K,
      RequestGates row pp ∧
      RawPermBlock row 2548 (fun j => row (3623 + j)) ∧
      (∀ i, row (flag i) = bit (wanted x i)) ∧
      (∀ i j, j < 24 → row (flag i) * (row (3623 + j) - operands i j) = 0) ∧
      ((∀ i, ¬wanted x i) → ∀ j, j < 24 → row (3623 + j) = 0) ∧
      (∀ j, ¬writtenColumns j → row j = r j) := by
  classical
  let f := setRequests r pp
  have g : RequestGates f pp := installedGates r pp
  have sf : Selectors f pp x :=
    ⟨s.first, s.secondRow, s.firstAt1, s.secondAt1, s.active, s.lock, s.release,
     s.register, s.extra, s.fee, s.deleteAt0, s.seed, s.expandAt2⟩
  obtain ⟨input, cells, block, active, idle⟩ := witness g sf hh operands
  let row : Nat → K := fun j =>
    if 2548 ≤ j ∧ j < 2763 then cells j else
    if 3623 ≤ j ∧ j < 3647 then input (j - 3623) else f j
  have hinput (j : Nat) (hj : j < 24) : row (3623 + j) = input j := by
    simp [row, show ¬ (2548 ≤ 3623+j ∧ 3623+j < 2763) by omega,
      show 3623 ≤ 3623+j ∧ 3623+j < 3647 by omega]
  have hflag (i : Site) : row (flag i) = f (flag i) := by cases i <;> rfl
  have pblock := Specie.Machines.PermComplete.permBlock_congr (c := row)
    (fun j lo hi => by simp [row, lo, hi]) (Specie.Gen.GenPermConnect.raw_to_perm block)
  refine ⟨row, ?_, ?_, fun i => (hflag i).trans (request_eq g sf i), ?_, ?_, ?_⟩
  · exact ⟨g.salt0, g.salt1, g.leaf, g.normalFold, g.bridgeFold, g.extra, g.fee, g.owner, g.expand⟩
  · exact Specie.Block.PermRawComplete.perm_to_raw
      (Specie.Block.CompactChangeWord.withInput pblock (fun j hj => (hinput j hj).symm))
  · intro i j hj
    rw [hflag, hinput j hj]
    by_cases h : wanted x i
    · have h1 : f (flag i) = 1 := by simp [request_eq g sf, bit, h]
      simp [active i h1]
    · simp [request_eq g sf, bit, h]
  · intro off j hj
    rw [hinput j hj, idle (fun i => by simp [request_eq g sf, bit, off i])]
  · intro j hj
    simp only [writtenColumns, not_or] at hj
    simp only [row, hj.1, hj.2.1, ite_false]
    have outside := hj.2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    unfold f setRequests
    split <;> first | rfl | grind

end Specie.Block.CompactLane3
