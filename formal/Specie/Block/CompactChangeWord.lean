import Specie.Machines.ColBuilder
import Specie.Block.PermRawComplete
import Specie.Gen.GenPermConnect
import Specie.Protocol.ValidBlock

/-!
Compact block AIR: the floating output's contribution to the signed transaction digest.
Proves that on an active row the two physical permutation windows fold the consensus change
word for the row's owner and salt into the digest, independently of the coin amount, and that
physical tag lane 6 carries at most one request per row (the change request or one of the two
bridge requests), with a witness for its 215 physical cells.
The Rust test `compact_change_word_matches_lean` checks the two permutation windows and prints
the scalar equations used here from the AIR's own expression trees.
All column numbers in this module refer to the compact block component.
-/

namespace Specie.Block.CompactChangeWord

open Specie.Poseidon2 Specie.Machines.PermFaithful Specie.Machines.LockAuth
open Specie.Gen.GenPermRaw Specie.Gen.GenPermConnect

private instance : NeZero Specie.Poseidon2.p := ⟨by decide⟩

structure RowGates (r : Nat → K) : Prop where
  tagBlock : RawPermBlock r 3193 (fun j => r (3695 + j))
  changeBlock : RawPermBlock r 3408 (fun j => r (3719 + j))
  tagRequest : (r 3755 - ((r 433 - r 724) * r 435)) = 0
  changeRequest : (r 3756 - ((r 433 - r 724) * r 435)) = 0
  tag0 : (r 3755 * (r 3695 - 1279349588)) = 0
  tag1 : (r 3755 * (r 3696 - 0)) = 0
  tag2 : (r 3755 * (r 3697 - 0)) = 0
  tag3 : (r 3755 * (r 3698 - 0)) = 0
  tag4 : (r 3755 * (r 3699 - 0)) = 0
  tag5 : (r 3755 * (r 3700 - 0)) = 0
  tag6 : (r 3755 * (r 3701 - 0)) = 0
  tag7 : (r 3755 * (r 3702 - 0)) = 0
  tag8 : (r 3755 * (r 3703 - 0)) = 0
  tag9 : (r 3755 * (r 3704 - 0)) = 0
  tag10 : (r 3755 * (r 3705 - 0)) = 0
  tag11 : (r 3755 * (r 3706 - 0)) = 0
  tag12 : (r 3755 * (r 3707 - r 436)) = 0
  tag13 : (r 3755 * (r 3708 - r 437)) = 0
  tag14 : (r 3755 * (r 3709 - r 438)) = 0
  tag15 : (r 3755 * (r 3710 - r 439)) = 0
  tag16 : (r 3755 * (r 3711 - r 440)) = 0
  tag17 : (r 3755 * (r 3712 - r 441)) = 0
  tag18 : (r 3755 * (r 3713 - r 442)) = 0
  tag19 : (r 3755 * (r 3714 - r 443)) = 0
  tag20 : (r 3755 * (r 3715 - r 444)) = 0
  tag21 : (r 3755 * (r 3716 - r 445)) = 0
  tag22 : (r 3755 * (r 3717 - r 446)) = 0
  tag23 : (r 3755 * (r 3718 - r 447)) = 0
  change0 : (r 3756 * (r 3719 - r 3384)) = 0
  change1 : (r 3756 * (r 3720 - r 3385)) = 0
  change2 : (r 3756 * (r 3721 - r 3386)) = 0
  change3 : (r 3756 * (r 3722 - r 3387)) = 0
  change4 : (r 3756 * (r 3723 - r 3388)) = 0
  change5 : (r 3756 * (r 3724 - r 3389)) = 0
  change6 : (r 3756 * (r 3725 - r 3390)) = 0
  change7 : (r 3756 * (r 3726 - r 3391)) = 0
  change8 : (r 3756 * (r 3727 - r 3392)) = 0
  change9 : (r 3756 * (r 3728 - r 3393)) = 0
  change10 : (r 3756 * (r 3729 - r 3394)) = 0
  change11 : (r 3756 * (r 3730 - r 3395)) = 0
  change12 : (r 3756 * (r 3731 - r 12)) = 0
  change13 : (r 3756 * (r 3732 - r 13)) = 0
  change14 : (r 3756 * (r 3733 - r 14)) = 0
  change15 : (r 3756 * (r 3734 - r 15)) = 0
  change16 : (r 3756 * (r 3735 - r 16)) = 0
  change17 : (r 3756 * (r 3736 - r 17)) = 0
  change18 : (r 3756 * (r 3737 - r 18)) = 0
  change19 : (r 3756 * (r 3738 - r 19)) = 0
  change20 : (r 3756 * (r 3739 - r 20)) = 0
  change21 : (r 3756 * (r 3740 - r 21)) = 0
  change22 : (r 3756 * (r 3741 - r 22)) = 0
  change23 : (r 3756 * (r 3742 - r 23)) = 0
  digest0 : (((r 433 - r 724) * r 435) * (r 421 - r 3599)) = 0
  digest1 : (((r 433 - r 724) * r 435) * (r 422 - r 3600)) = 0
  digest2 : (((r 433 - r 724) * r 435) * (r 423 - r 3601)) = 0
  digest3 : (((r 433 - r 724) * r 435) * (r 424 - r 3602)) = 0
  digest4 : (((r 433 - r 724) * r 435) * (r 425 - r 3603)) = 0
  digest5 : (((r 433 - r 724) * r 435) * (r 426 - r 3604)) = 0
  digest6 : (((r 433 - r 724) * r 435) * (r 427 - r 3605)) = 0
  digest7 : (((r 433 - r 724) * r 435) * (r 428 - r 3606)) = 0
  digest8 : (((r 433 - r 724) * r 435) * (r 429 - r 3607)) = 0
  digest9 : (((r 433 - r 724) * r 435) * (r 430 - r 3608)) = 0
  digest10 : (((r 433 - r 724) * r 435) * (r 431 - r 3609)) = 0
  digest11 : (((r 433 - r 724) * r 435) * (r 432 - r 3610)) = 0

/-- The transition out of commit row zero carries the output owner into the hash row. -/
structure OwnerTransition (r n : Nat → K) (pp : Nat → K) (transition : K) : Prop where
  owner0 : (transition * ((1 * pp 0) * (n 436 - r 12))) = 0
  owner1 : (transition * ((1 * pp 0) * (n 437 - r 13))) = 0
  owner2 : (transition * ((1 * pp 0) * (n 438 - r 14))) = 0
  owner3 : (transition * ((1 * pp 0) * (n 439 - r 15))) = 0
  owner4 : (transition * ((1 * pp 0) * (n 440 - r 16))) = 0
  owner5 : (transition * ((1 * pp 0) * (n 441 - r 17))) = 0
  owner6 : (transition * ((1 * pp 0) * (n 442 - r 18))) = 0
  owner7 : (transition * ((1 * pp 0) * (n 443 - r 19))) = 0
  owner8 : (transition * ((1 * pp 0) * (n 444 - r 20))) = 0
  owner9 : (transition * ((1 * pp 0) * (n 445 - r 21))) = 0
  owner10 : (transition * ((1 * pp 0) * (n 446 - r 22))) = 0
  owner11 : (transition * ((1 * pp 0) * (n 447 - r 23))) = 0

/-- The gate selecting the last output on a transaction digest row. -/
def active (r : Nat → K) : K := (r 433 - r 724) * r 435

private def wordAt (r : Nat → K) (offset : Nat) : St := fun i => r (offset + i)

private def tag : St := fun i => if i = 0 then 1279349588 else 0

private theorem enabled {f x y : K} (hf : f = 1) (h : f * (x - y) = 0) : x = y := by
  simpa [hf, sub_eq_zero] using h

/-- Only the 24 physical inputs influence a permutation block. -/
theorem withInput {r : Nat → K} {off : Nat} {x y : St}
    (b : PermBlock r off x) (eq : EqOn24 x y) : PermBlock r off y :=
  { b with beg0 := fun i hi =>
      (b.beg0 i hi).trans (fullRound_congr _ (extLin_congr eq) i hi) }

private theorem tagRouting {r : Nat → K} (g : RowGates r) (on : r 3755 = 1) :
    EqOn24 (wordAt r 3695) (packW tag (wordAt r 436)) := by
  intro i hi
  interval_cases i
  · exact enabled on (g.tag0)
  · exact enabled on (g.tag1)
  · exact enabled on (g.tag2)
  · exact enabled on (g.tag3)
  · exact enabled on (g.tag4)
  · exact enabled on (g.tag5)
  · exact enabled on (g.tag6)
  · exact enabled on (g.tag7)
  · exact enabled on (g.tag8)
  · exact enabled on (g.tag9)
  · exact enabled on (g.tag10)
  · exact enabled on (g.tag11)
  · exact enabled on (g.tag12)
  · exact enabled on (g.tag13)
  · exact enabled on (g.tag14)
  · exact enabled on (g.tag15)
  · exact enabled on (g.tag16)
  · exact enabled on (g.tag17)
  · exact enabled on (g.tag18)
  · exact enabled on (g.tag19)
  · exact enabled on (g.tag20)
  · exact enabled on (g.tag21)
  · exact enabled on (g.tag22)
  · exact enabled on (g.tag23)

private theorem changeRouting {r : Nat → K} (g : RowGates r) (on : r 3756 = 1) :
    EqOn24 (wordAt r 3719) (packW (wordAt r 3384) (wordAt r 12)) := by
  intro i hi
  interval_cases i
  · exact enabled on (g.change0)
  · exact enabled on (g.change1)
  · exact enabled on (g.change2)
  · exact enabled on (g.change3)
  · exact enabled on (g.change4)
  · exact enabled on (g.change5)
  · exact enabled on (g.change6)
  · exact enabled on (g.change7)
  · exact enabled on (g.change8)
  · exact enabled on (g.change9)
  · exact enabled on (g.change10)
  · exact enabled on (g.change11)
  · exact enabled on (g.change12)
  · exact enabled on (g.change13)
  · exact enabled on (g.change14)
  · exact enabled on (g.change15)
  · exact enabled on (g.change16)
  · exact enabled on (g.change17)
  · exact enabled on (g.change18)
  · exact enabled on (g.change19)
  · exact enabled on (g.change20)
  · exact enabled on (g.change21)
  · exact enabled on (g.change22)
  · exact enabled on (g.change23)

private theorem digestRouting {r : Nat → K} (g : RowGates r) (on : active r = 1) :
    ∀ i, i < 12 → r (421 + i) = r (3599 + i) := by
  intro i hi
  interval_cases i
  · exact enabled on (g.digest0)
  · exact enabled on (g.digest1)
  · exact enabled on (g.digest2)
  · exact enabled on (g.digest3)
  · exact enabled on (g.digest4)
  · exact enabled on (g.digest5)
  · exact enabled on (g.digest6)
  · exact enabled on (g.digest7)
  · exact enabled on (g.digest8)
  · exact enabled on (g.digest9)
  · exact enabled on (g.digest10)
  · exact enabled on (g.digest11)

/-- An active row adds the two protocol compressions of its owner and salt to the digest. -/
theorem digestLimb {r : Nat → K} (g : RowGates r) (on : active r = 1)
    (i : Nat) (hi : i < 12) :
    r (421 + i) = compress (compress tag (wordAt r 436)) (wordAt r 12) i := by
  have ht := (sub_eq_zero.mp g.tagRequest).trans on
  have hc := (sub_eq_zero.mp g.changeRequest).trans on
  have t := withInput (raw_to_perm g.tagBlock) (tagRouting g ht)
  have c := changeRouting g hc
  have outer : EqOn24 (wordAt r 3719)
      (packW (compress tag (wordAt r 436)) (wordAt r 12)) := by
    intro j hj
    rw [c j hj]
    by_cases h : j < 12
    · simp [packW, h]
      exact compress_faithful _ _ t j h
    · simp [packW, h]
  exact (digestRouting g on i hi).trans
    (compress_faithful _ _ (withInput (raw_to_perm g.changeBlock) outer) i hi)

/-- Interprets a physical word using the field's canonical integer representatives. -/
def readWord (r : Nat → K) (off : Nat) : Word := fun i => ((r (off + i.val)).val : Int)

private theorem read_limb (r : Nat → K) (off i : Nat) (hi : i < 12) :
    ofWord (readWord r off) i = wordAt r off i := by
  simp [ofWord, readWord, wordAt, hi]

/-- The word folded into the digest is the consensus change word for this row's owner and salt. -/
theorem digestWord {r : Nat → K} (g : RowGates r) (on : active r = 1)
    (Q : Specie.Protocol.Params) (H : Specie.Protocol.Prim)
    (hash : H.P = PZ) (domain : Q.DOM_LAST_OUTPUT = 1279349588) (amount : Int) :
    readWord r 421 = Specie.Protocol.changeWord Q H
      ⟨amount, readWord r 436, readWord r 12⟩ := by
  rw [Specie.Protocol.changeWord, hash, Specie.Protocol.lastOutTag_eq Q domain]
  have tagInputs : EqOn24 (packW tag (wordAt r 436))
      (packW (ofWord lastOutW) (ofWord (readWord r 436))) := by
    intro j hj
    by_cases h : j < 12
    · simp [packW, tag, ofWord, lastOutW, h]
    · simp [packW, h]
      exact (read_limb r 436 _ (by omega)).symm
  have t := withInput (raw_to_perm g.tagBlock)
    (fun j hj => (tagRouting g ((sub_eq_zero.mp g.tagRequest).trans on) j hj).trans (tagInputs j hj))
  have c := changeRouting g ((sub_eq_zero.mp g.changeRequest).trans on)
  have outer : EqOn24 (wordAt r 3719)
      (packW (ofWord (PZ lastOutW (readWord r 436))) (ofWord (readWord r 12))) := by
    intro j hj
    rw [c j hj]
    by_cases h : j < 12
    · simp [packW, h]
      simpa [ofWord, PZ, h, wordAt, ZMod.natCast_zmod_val] using compress_faithful _ _ t j h
    · simp [packW, h]
      exact (read_limb r 12 _ (by omega)).symm
  funext i
  exact congrArg (fun z : K => (z.val : Int)) ((digestRouting g on i.val i.isLt).trans
    (compress_faithful _ _ (withInput (raw_to_perm g.changeBlock) outer) i.val i.isLt))

/-- The digest uses the previous row's owner and the current row's salt, as consensus specifies. -/
theorem digestWord_of_transition {r n pp : Nat → K} (step : OwnerTransition r n pp 1)
    (first : pp 0 = 1) (g : RowGates n) (on : active n = 1)
    (Q : Specie.Protocol.Params) (H : Specie.Protocol.Prim)
    (hash : H.P = PZ) (domain : Q.DOM_LAST_OUTPUT = 1279349588) (amount : Int) :
    readWord n 421 = Specie.Protocol.changeWord Q H
      ⟨amount, readWord r 12, readWord n 12⟩ := by
  have owner : readWord n 436 = readWord r 12 := by
    funext j
    apply congrArg (fun z : K => (z.val : Int))
    obtain ⟨i, hi⟩ := j
    change n (436 + i) = r (12 + i)
    interval_cases i
    · simpa [first, sub_eq_zero] using step.owner0
    · simpa [first, sub_eq_zero] using step.owner1
    · simpa [first, sub_eq_zero] using step.owner2
    · simpa [first, sub_eq_zero] using step.owner3
    · simpa [first, sub_eq_zero] using step.owner4
    · simpa [first, sub_eq_zero] using step.owner5
    · simpa [first, sub_eq_zero] using step.owner6
    · simpa [first, sub_eq_zero] using step.owner7
    · simpa [first, sub_eq_zero] using step.owner8
    · simpa [first, sub_eq_zero] using step.owner9
    · simpa [first, sub_eq_zero] using step.owner10
    · simpa [first, sub_eq_zero] using step.owner11
  simpa only [owner] using digestWord g on Q H hash domain amount


/-- The three requests for physical lane 6. -/
structure Lane6Requests where
  release : Nat
  bridgeKey : Nat
  changeTag : Nat

private def indicator (b : Prop) [Decidable b] : Nat := if b then 1 else 0

/-- Lane-6 requests from the operation code and output flags; an absent operation is padding. -/
def lane6Requests (op : Option Nat) (pos height : Nat) (hasDel hasNext : Bool) : Lane6Requests :=
  ⟨indicator (op = some 4),
   indicator (op = some 3) *
       (indicator (pos = 0) + indicator (pos = 1) + indicator (pos + 2 = height)) +
     indicator (op = some 5) * indicator (pos = 0),
   indicator (op = some 1 ∧ pos = 1 ∧ hasDel = true ∧ hasNext = false)⟩

/-- Physical request fields for the other two tag-lane users; `pn` is the next preprocessed row. -/
structure Lane6Routing (r pp pn : Nat → K) : Prop where
  releaseRequest : (r 3745 - r 720) = 0
  keyRequest : (r 3750 - ((r 719 * ((pp 0 + pp 1) + pn 3)) + (r 721 * pp 0))) = 0

/-- Identifies the physical bridge requests from the operation and fixed row selectors. -/
theorem bridgeRequests_of_selectors {r pp pn : Nat → K} (g : Lane6Routing r pp pn)
    (op : Option Nat) (pos height : Nat) (hasDel hasNext : Bool)
    (rel : r 720 = (indicator (op = some 4) : K))
    (lock : r 719 = (indicator (op = some 3) : K))
    (reg : r 721 = (indicator (op = some 5) : K))
    (first : pp 0 = (indicator (pos = 0) : K)) (second : pp 1 = (indicator (pos = 1) : K))
    (penultimate : pn 3 = (indicator (pos + 2 = height) : K)) :
    let q := lane6Requests op pos height hasDel hasNext
    r 3745 = (q.release : K) ∧ r 3750 = (q.bridgeKey : K) := by
  constructor
  · exact (sub_eq_zero.mp g.releaseRequest).trans rel
  · simpa only [lane6Requests, Nat.cast_add, Nat.cast_mul, lock, reg, first, second, penultimate]
      using sub_eq_zero.mp g.keyRequest

/-- At most one lane-6 request is active, derived from the wide schedule alone. -/
theorem lane6_exclusive (op : Option Nat) (pos height : Nat) (hh : 4 ≤ height)
    (hasDel hasNext : Bool) :
    let q := lane6Requests op pos height hasDel hasNext
    q.release + q.bridgeKey + q.changeTag ≤ 1 := by
  dsimp [lane6Requests, indicator]
  split_ifs <;> simp_all <;> omega

/-- The wide-column builder yields exactly the change request used above. -/
theorem changeRequest_of_builder (free pp : Nat → Nat → Int) (pub : Nat → Int)
    (r pos height : Nat) (op : Option Nat) (hasDel hasNext : Bool)
    (sc1 : pp r 1 = (indicator (pos = 1) : Int))
    (del : free r 2954 = (indicator (op = some 0) : Int))
    (out : Specie.Machines.ColBuilder.c2959 free pp pub r = (indicator (op = some 1) : Int))
    (anyDel : Specie.Machines.ColBuilder.c2961 free pp pub r = (indicator (hasDel = true) : Int))
    (more : free r 2966 = (indicator (hasNext = true) : Int)) :
    (Specie.Machines.ColBuilder.c3443 free pp pub r - Specie.Machines.ColBuilder.c4379 free pp pub r) *
      Specie.Machines.ColBuilder.c3445 free pp pub r =
      ((lane6Requests op pos height hasDel hasNext).changeTag : Int) := by
  simp only [Specie.Machines.ColBuilder.c3445, Specie.Machines.ColBuilder.c3443, add_sub_cancel_right,
    sc1, del, out, anyDel, more, lane6Requests, indicator]
  split_ifs <;> simp_all

/-- On padding all three requests vanish, even when the preprocessed columns are padded. -/
theorem lane6_padding {r pp pn : Nat → K} (g : Lane6Routing r pp pn)
    (rel : r 720 = 0) (lock : r 719 = 0) (reg : r 721 = 0)
    (free pre : Nat → Nat → Int) (pub : Nat → Int) (i : Nat)
    (out : Specie.Machines.ColBuilder.c2959 free pre pub i = 0) :
    r 3745 = 0 ∧ r 3750 = 0 ∧
    (Specie.Machines.ColBuilder.c3443 free pre pub i - Specie.Machines.ColBuilder.c4379 free pre pub i) *
      Specie.Machines.ColBuilder.c3445 free pre pub i = 0 := by
  refine ⟨(sub_eq_zero.mp g.releaseRequest).trans rel, ?_, ?_⟩
  · simpa [lock, reg] using sub_eq_zero.mp g.keyRequest
  · simp [Specie.Machines.ColBuilder.c3445, out]

/-- Constructs the 215 physical cells for the unique active request, or for zero input when idle. -/
theorem lane6_witness (op : Option Nat) (pos height : Nat) (hh : 4 ≤ height)
    (hasDel hasNext : Bool) (release bridgeKey changeTag : St) :
    let q := lane6Requests op pos height hasDel hasNext
    ∃ (input : St) (cells : Nat → K), RawPermBlock cells 3193 input ∧
      (q.release = 1 → input = release) ∧ (q.bridgeKey = 1 → input = bridgeKey) ∧
      (q.changeTag = 1 → input = changeTag) ∧
      (q.release + q.bridgeKey + q.changeTag = 0 → input = fun _ => 0) := by
  let q := lane6Requests op pos height hasDel hasNext
  have bound : q.release + q.bridgeKey + q.changeTag ≤ 1 :=
    lane6_exclusive op pos height hh hasDel hasNext
  let input : St := if q.release = 1 then release else if q.bridgeKey = 1 then bridgeKey
    else if q.changeTag = 1 then changeTag else fun _ => 0
  refine ⟨input, _, Specie.Block.PermRawComplete.rawPermBlock_cellsOf input 3193, ?_, ?_, ?_, ?_⟩
  · intro h
    change q.release = 1 at h
    simp [input, h]
  · intro h
    change q.bridgeKey = 1 at h
    have hr : q.release ≠ 1 := by omega
    simp [input, hr, h]
  · intro h
    change q.changeTag = 1 at h
    have hr : q.release ≠ 1 := by omega
    have hb : q.bridgeKey ≠ 1 := by omega
    simp [input, hr, hb, h]
  · intro h
    change q.release + q.bridgeKey + q.changeTag = 0 at h
    have hr : q.release ≠ 1 := by omega
    have hb : q.bridgeKey ≠ 1 := by omega
    have hc : q.changeTag ≠ 1 := by omega
    simp [input, hr, hb, hc]

end Specie.Block.CompactChangeWord
