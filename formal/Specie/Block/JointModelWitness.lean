import Specie.Block.JointModelPIs
import Specie.Block.WorkPinnedModel

/-!
Joint model: one witness satisfying every component bundle, and soundness over it.

Earlier modules supply the accumulator values, the identifier shape, the header vectors and the
aggregate public-input family. This module assembles them into one proof system `V` and one step
witness `wit`, derived from `Usable.wit` field by field (so a new `StepWitness` field breaks the
build instead of defaulting). The verification predicate `WF` pins the new family, not the zero-work
one `Usable.V` accepts, and the work wrap's public inputs are the chosen vector `pisJoint`.
It proves the header, work, nBits, ring/bridge and block component bundles, `StepConstraints` at the
base and recursive heights, and `Soundness` for the model. Native genesis identity, native header
validity and `ValidBlock.pow` remain open.
-/

set_option autoImplicit false

namespace Specie.Block.JointModelWitness

open Specie.Block.AggInterface

/-- Verification predicate: height 1 or 2 and the public inputs are the joint family. -/
def WF (v : AggPIs) : Prop := (v.height = 1 ∨ v.height = 2) ∧ v = Specie.Block.JointModelPIs.vec v.height

/-- The joint proof system: accepts the joint family and pins the work wrap's inputs. -/
@[reducible] noncomputable def V (pis : List Nat) : ProofSystem :=
  { Specie.Block.AggDescent.Usable.V with
      VerifyOk := fun _ v => WF v
      InnerVerified := fun _ v => WF v
      CompVerified := fun tag c =>
        (tag = Specie.JointModel.cfg.workVkTag → c = pis)
          ∧ ∀ g, g < 16 → ((c.drop 256).take 16).getD g 0 < Specie.Machines.WorkSpec.groupBase }

/-- Component public inputs are the component itself. -/
@[simp] theorem compPis_eq (pis c : List Nat) : (V pis).compPis c = c := rfl

/-- The public-input extractor is the identity. -/
@[simp] theorem pisOf_eq (pis : List Nat) (v : AggPIs) : (V pis).pisOf v = v := rfl

/-- The new predicate accepts the joint family at both heights. -/
theorem wf_vec (h : Nat) (hh : h = 1 ∨ h = 2) : WF (Specie.Block.JointModelPIs.vec h) := by
  refine ⟨?_, ?_⟩
  · rcases hh with rfl | rfl <;> simp
  · rw [Specie.Block.JointModelPIs.vec_height]


/-- The work wrap's public inputs: target bits, work groups, and eight zero limbs. -/
def pisJoint : List Nat :=
  Specie.Block.NBitsGadget.Usable.witA.piBits ++ Specie.Block.JointAccumulator.workG ++ List.replicate 8 0

/-- `pisJoint` has 280 limbs. -/
theorem pisJoint_len : pisJoint.length = 280 := by
  unfold pisJoint
  rw [List.length_append, List.length_append, Specie.Block.AggDescent.Usable.witA_pis_len,
    Specie.Block.JointAccumulator.workG_len]
  simp

/-- `pisJoint`'s target slice is the anchor's target bits. -/
theorem pisJoint_target :
    Specie.Block.WorkPinnedModel.targetOf pisJoint = Specie.Block.NBitsGadget.Usable.witA.piBits := by
  unfold Specie.Block.WorkPinnedModel.targetOf pisJoint
  rw [List.append_assoc, List.take_append_of_le_length (by
    rw [Specie.Block.AggDescent.Usable.witA_pis_len]), List.take_of_length_le (by
    rw [Specie.Block.AggDescent.Usable.witA_pis_len])]

/-- `pisJoint`'s work-group slice is the accumulator's work groups. -/
theorem pisJoint_work :
    Specie.Block.WorkPinnedModel.workOf pisJoint = Specie.Block.JointAccumulator.workG := by
  unfold Specie.Block.WorkPinnedModel.workOf pisJoint
  rw [List.append_assoc,
    List.drop_append_of_le_length (by rw [Specie.Block.AggDescent.Usable.witA_pis_len]),
    show Specie.Block.NBitsGadget.Usable.witA.piBits.drop 256 = [] from
      List.drop_eq_nil_of_le (by rw [Specie.Block.AggDescent.Usable.witA_pis_len]),
    List.nil_append,
    List.take_append_of_le_length (by rw [Specie.Block.JointAccumulator.workG_len]),
    List.take_of_length_le (by rw [Specie.Block.JointAccumulator.workG_len])]

/-- The parent window per height: genesis zeros at the base, `idOf pw0` at height 2. -/
noncomputable def hashPrevAt (h : Nat) : List Nat :=
  if h = 2 then Specie.Block.JointIdentifier.idOf Specie.Block.JointHeaders.pw0 else List.replicate 16 0

/-- The height's header vector is `pwAt` of its parent window. -/
theorem pwH_eq (h : Nat) : Specie.Block.JointModelPIs.pwH h = Specie.Block.JointHeaders.pwAt (hashPrevAt h) := by
  unfold Specie.Block.JointModelPIs.pwH hashPrevAt Specie.Block.JointHeaders.pw1 Specie.Block.JointHeaders.pw0
  split <;> rfl

/-- Each parent window has sixteen limbs. -/
theorem hashPrevAt_len (h : Nat) : (hashPrevAt h).length = 16 := by
  unfold hashPrevAt
  split
  · exact Specie.Block.JointIdentifier.idOf_len _
  · simp

/-- Each parent window limb is under 2^16. -/
theorem hashPrevAt_bounded (h : Nat) : ∀ z ∈ hashPrevAt h, z < 65536 := by
  unfold hashPrevAt
  split
  · exact Specie.Block.JointIdentifier.idOf_bounded _
  · intro z hz; simp only [List.mem_replicate] at hz; omega

/-- The joint step witness, built from `Usable.wit` with the joint overrides. -/
noncomputable def wit (pis : List Nat) (h hi c : Nat) : StepWitness (V pis) :=
  let u := Specie.Block.AggDescent.Usable.wit h hi c
  { inner := Specie.Block.JointModelPIs.vec hi
    oldRoot := u.oldRoot
    hashPrev := hashPrevAt h
    enteringQ := u.enteringQ
    slot := u.slot
    heightBits := u.heightBits
    workGroups := Specie.Block.JointAccumulator.workG
    targetBits := u.targetBits
    nbitsLo := u.nbitsLo
    nbitsHi := u.nbitsHi
    cond := c
    ringP := u.ringP
    workP := pis
    classProofs := u.classProofs
    sels := u.sels
    accBits := Specie.Block.JointAccumulator.bitsAt h
    accCarry := Specie.Block.JointAccumulator.carryAt h
    aggRegIn := u.aggRegIn
    aggNullIn := u.aggNullIn
    aggRegOut := u.aggRegOut
    aggNullOut := u.aggNullOut
    enteringPeaks := u.enteringPeaks
    histLeaf0 := u.histLeaf0
    histLeafH := u.histLeafH
    histCarry := u.histCarry
    bridgeRootHdr := u.bridgeRootHdr
    bridgeP := u.bridgeP
    blockDigest := u.blockDigest
    powWords := Specie.Block.JointModelPIs.pwH h
    nbits := u.nbits }

@[simp] theorem wit_powWords (pis : List Nat) (h hi c : Nat) :
    (wit pis h hi c).powWords = Specie.Block.JointModelPIs.pwH h := rfl

@[simp] theorem wit_hashPrev (pis : List Nat) (h hi c : Nat) :
    (wit pis h hi c).hashPrev = hashPrevAt h := rfl

/-- The witness's `nBits` limbs are 0 and 7681. -/
theorem wit_nbits (pis : List Nat) (h hi c : Nat) :
    (wit pis h hi c).nbitsLo = 0 ∧ (wit pis h hi c).nbitsHi = 7681 := ⟨rfl, rfl⟩

@[simp] theorem wit_targetBits (pis : List Nat) (h hi c : Nat) :
    (wit pis h hi c).targetBits = Specie.Block.NBitsGadget.Usable.witA.piBits := rfl

@[simp] theorem wit_workGroups (pis : List Nat) (h hi c : Nat) :
    (wit pis h hi c).workGroups = Specie.Block.JointAccumulator.workG := rfl

@[simp] theorem wit_workP (pis : List Nat) (h hi c : Nat) : (wit pis h hi c).workP = pis := rfl

/-- The work bundle holds over the joint witness. -/
theorem workComponents (h hi c : Nat) :
    WorkComponents (V pisJoint) Specie.JointModel.cfg (wit pisJoint h hi c) where
  work_verified := by
    refine ⟨fun _ => rfl, ?_⟩
    intro g hg
    rw [wit_workP, show ((pisJoint.drop 256).take 16) = Specie.Block.JointAccumulator.workG from
      pisJoint_work]
    exact Specie.Block.JointAccumulator.workG_bounded g hg
  work_pis_len := by rw [compPis_eq, wit_workP]; exact pisJoint_len
  target_is_work_pi := by
    rw [wit_targetBits]
    show (((pisJoint).drop 0).take 256) = _
    rw [List.drop_zero]
    exact pisJoint_target
  work_is_work_pi := by
    rw [wit_workGroups]
    show (((pisJoint).drop 256).take 16) = _
    exact pisJoint_work

/-- Work-field trace evidence follows from a satisfying exported trace with matching inputs. -/
theorem workFieldTraceOf_of_trace (t : Specie.Trace.Trace)
    (hc : Specie.Block.WorkFieldLift.CanonW t)
    (hs : Specie.Lift.SatAllModP t Specie.Extracted.WorkIndex.allGates)
    (hT : 0 < t.T)
    (htb : ∀ s, s < 256 →
      t.pub_ s = ((Specie.Block.NBitsGadget.Usable.witA.piBits).getD s 0 : Int))
    (hwg : ∀ g, g < 16 →
      t.pub_ (256 + g) = ((Specie.Block.JointAccumulator.workG).getD g 0 : Int)) :
    Specie.Block.AggWorkWeld.WorkFieldTraceOf (V pisJoint) Specie.JointModel.cfg := by
  refine ⟨fun w SW => ⟨t, hc, hs, hT, ?_, ?_⟩⟩
  · have hp : w.workP = pisJoint := SW.work_verified.1 rfl
    have ht : w.targetBits = Specie.Block.NBitsGadget.Usable.witA.piBits := by
      have h := SW.target_is_work_pi
      rw [show airSlice (V pisJoint) w.workP 0 256
          = Specie.Block.NBitsGadget.Usable.witA.piBits from by
        simp only [airSlice, compPis_eq, hp, List.drop_zero]
        exact pisJoint_target] at h
      exact h.symm
    rw [ht]; exact htb
  · have hp : w.workP = pisJoint := SW.work_verified.1 rfl
    have hw : w.workGroups = Specie.Block.JointAccumulator.workG := by
      have h := SW.work_is_work_pi
      rw [show airSlice (V pisJoint) w.workP 256 16
          = Specie.Block.JointAccumulator.workG from by
        simp only [airSlice, compPis_eq, hp]
        exact pisJoint_work] at h
      exact h.symm
    rw [hw]; exact hwg

/-- The header bundle holds over the joint witness. -/
theorem powWordsComponents (pis : List Nat) (h hi c : Nat) :
    PowWordsComponents (V pis) Specie.JointModel.cfg (Specie.Block.JointModelPIs.vec h)
      (wit pis h hi c) where
  len := by
    rw [wit_powWords, pwH_eq]
    exact Specie.Block.JointHeaders.pwAt_len (hashPrevAt_len h)
  dom := by
    rw [wit_powWords, pwH_eq]
    exact Specie.Block.JointHeaders.pwAt_dom _
  bounded := by
    intro j hj
    rw [wit_powWords, pwH_eq]
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · exact Specie.Block.JointHeaders.pwAt_bounded_zero _
    · show _ < Specie.Block.AggDescent.prodPowLimbBound j
      rw [show Specie.Block.AggDescent.prodPowLimbBound j = Specie.Machines.PowSpec.limbBoundAt j from by
        unfold Specie.Block.AggDescent.prodPowLimbBound; rw [if_neg (by omega)]]
      exact Specie.Block.JointHeaders.pwAt_bounded (hashPrevAt_len h) (hashPrevAt_bounded h) j hpos hj
  padding := by
    intro j h1 h2
    rw [wit_powWords, pwH_eq]
    exact Specie.Block.JointHeaders.pwAt_padding (hashPrevAt_len h) j h1 h2
  nbits_lo := by
    rw [wit_powWords, pwH_eq, (wit_nbits pis h hi c).1,
      show Specie.JointModel.cfg.pwOffNBits = 37 from rfl]
    exact Specie.Block.JointHeaders.pwAt_nbits_lo (hashPrevAt_len h)
  nbits_hi := by
    rw [wit_powWords, pwH_eq, (wit_nbits pis h hi c).2,
      show Specie.JointModel.cfg.pwOffNBits + 1 = 38 from rfl]
    exact Specie.Block.JointHeaders.pwAt_nbits_hi (hashPrevAt_len h)
  hash_prev := by
    intro k hk
    rw [wit_powWords, wit_hashPrev, pwH_eq,
      show Specie.JointModel.cfg.pwOffHashPrev = 3 from rfl]
    rw [Specie.Block.JointHeaders.pwAt_window (hashPrevAt_len h) (3 + k) (by omega) (by omega),
      show 3 + k - 3 = k from by omega]
  state_root := by
    intro i hi'
    rw [wit_powWords, pwH_eq]
    rw [show Specie.JointModel.cfg.pwOffStateRoot = 41 from rfl,
      Specie.Block.JointHeaders.pwAt_state_zero (hashPrevAt_len h) i hi',
      show (Specie.Block.JointModelPIs.vec h).rLatest = List.replicate 12 0 from rfl,
      Specie.Block.JointHeaders.getD_replicate_zero]
  ring_root := by
    intro i hi'
    rw [wit_powWords, pwH_eq]
    rw [show Specie.JointModel.cfg.pwOffRingRoot = 59 from rfl,
      Specie.Block.JointHeaders.pwAt_ring_zero (hashPrevAt_len h) i hi',
      show (Specie.Block.JointModelPIs.vec h).qLatest = List.replicate 12 0 from rfl,
      Specie.Block.JointHeaders.getD_replicate_zero]
  id_combined := by
    rw [wit_powWords]
    exact Specie.Block.JointModelPIs.id_combined h


/-- A wrap that is not the work wrap and has at most 256 limbs is component-verified. -/
theorem compVerified_short {pis c : List Nat} {tag : Nat}
    (htag : tag ≠ Specie.JointModel.cfg.workVkTag) (hc : c.length ≤ 256) :
    (V pis).CompVerified tag c := by
  refine ⟨fun h => absurd h htag, ?_⟩
  intro g _
  rw [show c.drop 256 = [] from List.drop_eq_nil_of_le hc]
  simp only [List.take_nil, List.getD_nil]
  unfold Specie.Machines.WorkSpec.groupBase
  norm_num

/-- The nBits bundle holds over the joint witness. -/
theorem nbitsComponents (pis : List Nat) (h hi c : Nat) :
    NBitsComponents (V pis) (wit pis h hi c) where
  constraints := (Specie.Block.AggDescent.Usable.mk_sn h hi c).constraints
  lo_is_header := (Specie.Block.AggDescent.Usable.mk_sn h hi c).lo_is_header
  hi_is_header := (Specie.Block.AggDescent.Usable.mk_sn h hi c).hi_is_header
  target_welded := (Specie.Block.AggDescent.Usable.mk_sn h hi c).target_welded

/-- The ring and bridge bundle holds over the joint witness. -/
theorem stepComponents (pis : List Nat) (h hi c : Nat) :
    StepComponents (V pis) Specie.JointModel.cfg (Specie.Block.JointModelPIs.vec h)
      (wit pis h hi c) where
  ring_verified := compVerified_short (by decide) (by
    show (Specie.Block.AggDescent.Usable.ringPis h).length ≤ 256
    simp [Specie.Block.AggDescent.Usable.ringPis])
  ring_pis_len := (Specie.Block.AggDescent.Usable.mk_sk h hi c).ring_pis_len
  slot_is_ring_pi := (Specie.Block.AggDescent.Usable.mk_sk h hi c).slot_is_ring_pi
  enteringQ_is_ring_q := (Specie.Block.AggDescent.Usable.mk_sk h hi c).enteringQ_is_ring_q
  qLatest_is_ring_qnew := (Specie.Block.AggDescent.Usable.mk_sk h hi c).qLatest_is_ring_qnew
  ring_preproc_pinned := (Specie.Block.AggDescent.Usable.mk_sk h hi c).ring_preproc_pinned
  bridge_verified := fun _ => compVerified_short (by decide) (by
    show (List.replicate 72 (0 : Nat)).length ≤ 256
    simp)
  bridge_pis_len := (Specie.Block.AggDescent.Usable.mk_sk h hi c).bridge_pis_len
  bridge_width_covers := (Specie.Block.AggDescent.Usable.mk_sk h hi c).bridge_width_covers
  aggRegIn_is_pi := (Specie.Block.AggDescent.Usable.mk_sk h hi c).aggRegIn_is_pi
  aggNullIn_is_pi := (Specie.Block.AggDescent.Usable.mk_sk h hi c).aggNullIn_is_pi
  aggRegOut_is_pi := (Specie.Block.AggDescent.Usable.mk_sk h hi c).aggRegOut_is_pi
  aggNullOut_is_pi := (Specie.Block.AggDescent.Usable.mk_sk h hi c).aggNullOut_is_pi
  bdIn_is_zero := (Specie.Block.AggDescent.Usable.mk_sk h hi c).bdIn_is_zero
  bdOut_is_block_digest := (Specie.Block.AggDescent.Usable.mk_sk h hi c).bdOut_is_block_digest

/-- The block bundle holds over the joint witness. -/
theorem blockComponents (pis : List Nat) (h hi c : Nat) :
    BlockComponents (V pis) Specie.JointModel.cfg (wit pis h hi c) where
  classes_len := (Specie.Block.AggDescent.Usable.mk_sb h hi c).classes_len
  sels_len := (Specie.Block.AggDescent.Usable.mk_sb h hi c).sels_len
  classVkTags_len := (Specie.Block.AggDescent.Usable.mk_sb h hi c).classVkTags_len
  classPreproc_len := (Specie.Block.AggDescent.Usable.mk_sb h hi c).classPreproc_len
  classPreproc_widths := (Specie.Block.AggDescent.Usable.mk_sb h hi c).classPreproc_widths
  sels_bool := (Specie.Block.AggDescent.Usable.mk_sb h hi c).sels_bool
  sels_sum_mod := (Specie.Block.AggDescent.Usable.mk_sb h hi c).sels_sum_mod
  class_pis_len := (Specie.Block.AggDescent.Usable.mk_sb h hi c).class_pis_len
  blockWrapLen_eq := (Specie.Block.AggDescent.Usable.mk_sb h hi c).blockWrapLen_eq
  blockAirLen_ge := (Specie.Block.AggDescent.Usable.mk_sb h hi c).blockAirLen_ge
  selected_verified := fun i pr hs hp => by
    have hsl : (wit pis h hi c).sels = [1, 0, 0, 0] := rfl
    rw [hsl] at hs
    have hi0 : i = 0 := by
      match i with
      | 0 => rfl
      | 1 => simp at hs
      | 2 => simp at hs
      | 3 => simp at hs
      | (n + 4) => simp at hs
    subst hi0
    have hcp : (wit pis h hi c).classProofs
        = [Specie.Block.AggDescent.Usable.blockPis, Specie.Block.AggDescent.Usable.blockPis,
           Specie.Block.AggDescent.Usable.blockPis, Specie.Block.AggDescent.Usable.blockPis] := rfl
    rw [hcp] at hp
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
    subst hp
    exact compVerified_short (by decide) (by simp [Specie.Block.AggDescent.Usable.blockPis])
  oldRoot_routed_mod := (Specie.Block.AggDescent.Usable.mk_sb h hi c).oldRoot_routed_mod
  blockDigest_routed_mod := (Specie.Block.AggDescent.Usable.mk_sb h hi c).blockDigest_routed_mod
  bridgeDigest_in_air := (Specie.Block.AggDescent.Usable.mk_sb h hi c).bridgeDigest_in_air
  blockDigest_canon := (Specie.Block.AggDescent.Usable.mk_sb h hi c).blockDigest_canon
  preproc_pinned_mod := (Specie.Block.AggDescent.Usable.mk_sb h hi c).preproc_pinned_mod
  class_pis_canon := (Specie.Block.AggDescent.Usable.mk_sb h hi c).class_pis_canon
  oldRoot_canon := (Specie.Block.AggDescent.Usable.mk_sb h hi c).oldRoot_canon
  classPreproc_canon := (Specie.Block.AggDescent.Usable.mk_sb h hi c).classPreproc_canon

/-- `StepConstraints` holds at the base height (condition 0). -/
theorem stepConstraints_base (pis : List Nat)
    (hc1 : (0 : Nat) = 0 ∨ (0 : Nat) = 1)
    (hh1 : (Specie.Block.AggDescent.Usable.vec 1).height
      = (0 * (Specie.Block.AggDescent.Usable.vec 1).height + 1) % Specie.Block.AggInterface.p)
    (hrec1 : Specie.Block.NBitsGadget.bitsVal (Specie.Block.AggDescent.Usable.bitsOf 1)
      = (Specie.Block.AggDescent.Usable.vec 1).height) :
    StepConstraints (V pis) Specie.JointModel.cfg (Specie.Block.JointModelPIs.vec 1)
      (wit pis 1 1 0) where
  cond_bool := Or.inl rfl
  height_field := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).height_field
  r_initial_threaded := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).r_initial_threaded
  id_initial_threaded := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).id_initial_threaded
  cum_len := Specie.Block.JointAccumulator.cumAt_len 1
  cum_bounded := Specie.Block.JointAccumulator.cumAt_bounded 1
  inner_cum_len := Specie.Block.JointAccumulator.cumAt_len 1
  acc_bits_len := fun g _ => Specie.Block.JointAccumulator.bitsAt_len 1 g
  acc_bits_bool := fun g _ => Specie.Block.JointAccumulator.bitsAt_bool 1 g
  acc_split_mod := Specie.Block.JointAccumulator.split_base
  acc_out_mod := Specie.Block.JointAccumulator.out_base
  acc_carry_step := fun g hg => (Specie.Block.JointAccumulator.carryAt_step g hg).1
  reg_initial_pinned := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).reg_initial_pinned
  null_initial_pinned := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).null_initial_pinned
  reg_entering_mod := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).reg_entering_mod
  null_entering_mod := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).null_entering_mod
  regLatest_is_agg_out := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).regLatest_is_agg_out
  nullLatest_is_agg_out := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).nullLatest_is_agg_out
  regInitial_len := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).regInitial_len
  inner_regLatest_len := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).inner_regLatest_len
  nullInitial_len := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).nullInitial_len
  inner_nullLatest_len := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).inner_nullLatest_len
  regInitial_canon := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).regInitial_canon
  inner_regLatest_canon := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).inner_regLatest_canon
  nullInitial_canon := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).nullInitial_canon
  inner_nullLatest_canon := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).inner_nullLatest_canon
  peaks_len := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).peaks_len
  inner_peaks_len := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).inner_peaks_len
  entering_peaks_len := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).entering_peaks_len
  f1_slot0 := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).f1_slot0
  hist_carry_init := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).hist_carry_init
  hist_carry_step := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).hist_carry_step
  hist_carry_final := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).hist_carry_final
  peaks_entering_mod := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).peaks_entering_mod
  peaks_slot_len := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).peaks_slot_len
  histLeaf0_is_leaf := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).histLeaf0_is_leaf
  histLeafH_is_leaf := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).histLeafH_is_leaf
  peaks_exit_is_append := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).peaks_exit_is_append
  bridgeRoot_is_bridgeRootOf := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).bridgeRoot_is_bridgeRootOf
  peaks_slot_canon := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).peaks_slot_canon
  histLeaf0_canon := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).histLeaf0_canon
  acc_carry_zero := Specie.Block.JointAccumulator.carryAt_zero 1
  acc_carry_final := Specie.Block.JointAccumulator.carryAt_final 1
  work_groups_len := Specie.Block.JointAccumulator.workG_len
  root_select_mod := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).root_select_mod
  id_select_mod := Specie.Block.JointModelPIs.id_select_base 1
  rInitial_canon := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).rInitial_canon
  inner_rLatest_canon := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).inner_rLatest_canon
  idInitial_canon := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).idInitial_canon
  inner_idLatest_canon := by
    show ∀ v ∈ Specie.Block.JointIdentifier.idOf (Specie.Block.JointModelPIs.pwH 1), v < Specie.Block.AggInterface.p
    exact Specie.Block.JointModelPIs.idOf_canon_p _
  q_initial_threaded := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).q_initial_threaded
  q_select_mod := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).q_select_mod
  qInitial_canon := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).qInitial_canon
  inner_qLatest_canon := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).inner_qLatest_canon
  qInitial_len := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).qInitial_len
  inner_qLatest_len := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).inner_qLatest_len
  q_genesis_pinned := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).q_genesis_pinned
  reg_initial_threaded := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).reg_initial_threaded
  null_initial_threaded := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).null_initial_threaded
  heightBits_bool := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).heightBits_bool
  heightBits_len := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).heightBits_len
  height_recon := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).height_recon
  slot_connect_mod := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).slot_connect_mod
  ringDepth_le := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).ringDepth_le
  rInitial_len := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).rInitial_len
  inner_rLatest_len := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).inner_rLatest_len
  idInitial_len := (Specie.Block.AggDescent.Usable.mk_sc hc1 hh1 hrec1).idInitial_len
  inner_idLatest_len := by
    show (Specie.Block.JointIdentifier.idOf (Specie.Block.JointModelPIs.pwH 1)).length = 16
    exact Specie.Block.JointIdentifier.idOf_len _

/-- `StepConstraints` holds at the recursive height (condition 1). -/
theorem stepConstraints_rec (pis : List Nat)
    (hc2 : (1 : Nat) = 0 ∨ (1 : Nat) = 1)
    (hh2 : (Specie.Block.AggDescent.Usable.vec 2).height
      = (1 * (Specie.Block.AggDescent.Usable.vec 1).height + 1) % Specie.Block.AggInterface.p)
    (hrec2 : Specie.Block.NBitsGadget.bitsVal (Specie.Block.AggDescent.Usable.bitsOf 2)
      = (Specie.Block.AggDescent.Usable.vec 2).height) :
    StepConstraints (V pis) Specie.JointModel.cfg (Specie.Block.JointModelPIs.vec 2)
      (wit pis 2 1 1) where
  cond_bool := Or.inr rfl
  height_field := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).height_field
  r_initial_threaded := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).r_initial_threaded
  id_initial_threaded := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).id_initial_threaded
  cum_len := Specie.Block.JointAccumulator.cumAt_len 2
  cum_bounded := Specie.Block.JointAccumulator.cumAt_bounded 2
  inner_cum_len := Specie.Block.JointAccumulator.cumAt_len 1
  acc_bits_len := fun g _ => Specie.Block.JointAccumulator.bitsAt_len 2 g
  acc_bits_bool := fun g _ => Specie.Block.JointAccumulator.bitsAt_bool 2 g
  acc_split_mod := Specie.Block.JointAccumulator.split_rec
  acc_out_mod := Specie.Block.JointAccumulator.out_rec
  acc_carry_step := fun g hg => (Specie.Block.JointAccumulator.carryAt_step g hg).2
  reg_initial_pinned := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).reg_initial_pinned
  null_initial_pinned := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).null_initial_pinned
  reg_entering_mod := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).reg_entering_mod
  null_entering_mod := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).null_entering_mod
  regLatest_is_agg_out := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).regLatest_is_agg_out
  nullLatest_is_agg_out := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).nullLatest_is_agg_out
  regInitial_len := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).regInitial_len
  inner_regLatest_len := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).inner_regLatest_len
  nullInitial_len := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).nullInitial_len
  inner_nullLatest_len := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).inner_nullLatest_len
  regInitial_canon := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).regInitial_canon
  inner_regLatest_canon := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).inner_regLatest_canon
  nullInitial_canon := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).nullInitial_canon
  inner_nullLatest_canon := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).inner_nullLatest_canon
  peaks_len := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).peaks_len
  inner_peaks_len := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).inner_peaks_len
  entering_peaks_len := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).entering_peaks_len
  f1_slot0 := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).f1_slot0
  hist_carry_init := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).hist_carry_init
  hist_carry_step := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).hist_carry_step
  hist_carry_final := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).hist_carry_final
  peaks_entering_mod := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).peaks_entering_mod
  peaks_slot_len := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).peaks_slot_len
  histLeaf0_is_leaf := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).histLeaf0_is_leaf
  histLeafH_is_leaf := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).histLeafH_is_leaf
  peaks_exit_is_append := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).peaks_exit_is_append
  bridgeRoot_is_bridgeRootOf := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).bridgeRoot_is_bridgeRootOf
  peaks_slot_canon := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).peaks_slot_canon
  histLeaf0_canon := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).histLeaf0_canon
  acc_carry_zero := Specie.Block.JointAccumulator.carryAt_zero 2
  acc_carry_final := Specie.Block.JointAccumulator.carryAt_final 2
  work_groups_len := Specie.Block.JointAccumulator.workG_len
  root_select_mod := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).root_select_mod
  id_select_mod := Specie.Block.JointModelPIs.id_select_rec
  rInitial_canon := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).rInitial_canon
  inner_rLatest_canon := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).inner_rLatest_canon
  idInitial_canon := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).idInitial_canon
  inner_idLatest_canon := by
    show ∀ v ∈ Specie.Block.JointIdentifier.idOf (Specie.Block.JointModelPIs.pwH 1), v < Specie.Block.AggInterface.p
    exact Specie.Block.JointModelPIs.idOf_canon_p _
  q_initial_threaded := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).q_initial_threaded
  q_select_mod := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).q_select_mod
  qInitial_canon := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).qInitial_canon
  inner_qLatest_canon := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).inner_qLatest_canon
  qInitial_len := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).qInitial_len
  inner_qLatest_len := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).inner_qLatest_len
  q_genesis_pinned := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).q_genesis_pinned
  reg_initial_threaded := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).reg_initial_threaded
  null_initial_threaded := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).null_initial_threaded
  heightBits_bool := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).heightBits_bool
  heightBits_len := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).heightBits_len
  height_recon := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).height_recon
  slot_connect_mod := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).slot_connect_mod
  ringDepth_le := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).ringDepth_le
  rInitial_len := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).rInitial_len
  inner_rLatest_len := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).inner_rLatest_len
  idInitial_len := (Specie.Block.AggDescent.Usable.mk_sc hc2 hh2 hrec2).idInitial_len
  inner_idLatest_len := by
    show (Specie.Block.JointIdentifier.idOf (Specie.Block.JointModelPIs.pwH 1)).length = 16
    exact Specie.Block.JointIdentifier.idOf_len _


theorem hh_base : (Specie.Block.AggDescent.Usable.vec 1).height
    = (0 * (Specie.Block.AggDescent.Usable.vec 1).height + 1) % Specie.Block.AggInterface.p := by
  simp [Specie.Block.AggDescent.Usable.vec, Specie.Block.AggInterface.p, Specie.Poseidon2.p]

theorem hh_rec : (Specie.Block.AggDescent.Usable.vec 2).height
    = (1 * (Specie.Block.AggDescent.Usable.vec 1).height + 1) % Specie.Block.AggInterface.p := by
  simp [Specie.Block.AggDescent.Usable.vec, Specie.Block.AggInterface.p, Specie.Poseidon2.p]

theorem hrec_base : Specie.Block.NBitsGadget.bitsVal (Specie.Block.AggDescent.Usable.bitsOf 1)
    = (Specie.Block.AggDescent.Usable.vec 1).height := by
  simp [Specie.Block.AggDescent.Usable.bitsOf, Specie.Block.NBitsGadget.bitsVal, Specie.Block.AggDescent.Usable.vec]

theorem hrec_rec : Specie.Block.NBitsGadget.bitsVal (Specie.Block.AggDescent.Usable.bitsOf 2)
    = (Specie.Block.AggDescent.Usable.vec 2).height := by
  simp [Specie.Block.AggDescent.Usable.bitsOf, Specie.Block.NBitsGadget.bitsVal, Specie.Block.AggDescent.Usable.vec]

/-- `StepConstraints` at the base height with all hypotheses discharged. -/
theorem sc_base (pis : List Nat) :
    StepConstraints (V pis) Specie.JointModel.cfg (Specie.Block.JointModelPIs.vec 1) (wit pis 1 1 0) :=
  stepConstraints_base pis (Or.inl rfl) hh_base hrec_base

/-- `StepConstraints` at the recursive height with all hypotheses discharged. -/
theorem sc_rec (pis : List Nat) :
    StepConstraints (V pis) Specie.JointModel.cfg (Specie.Block.JointModelPIs.vec 2) (wit pis 2 1 1) :=
  stepConstraints_rec pis (Or.inr rfl) hh_rec hrec_rec

/-- A `WF` aggregate is accepted at its tip. -/
theorem accepted_of_wf {v : AggPIs} (hw : WF v) :
    Accepted (V pisJoint) Specie.JointModel.cfg (Specie.Block.AggDescent.Usable.tipOf v) v := by
  refine ⟨trivial, trivial, hw, ?_, fun _ => trivial⟩
  obtain ⟨-, hv⟩ := hw
  refine ⟨?_, rfl, ?_, rfl, rfl, rfl⟩
  · rw [hv]; rfl
  · rw [hv]; rfl

theorem accepted_two :
    Accepted (V pisJoint) Specie.JointModel.cfg
      (Specie.Block.AggDescent.Usable.tipOf (Specie.Block.JointModelPIs.vec 2))
      (Specie.Block.JointModelPIs.vec 2) :=
  accepted_of_wf (wf_vec 2 (Or.inr rfl))

/-- `Soundness` holds for the joint model. -/
theorem soundness : Soundness (V pisJoint) Specie.JointModel.cfg := by
  refine ⟨fun _ _ hacc => hacc.2.2.1, ?_, ?_⟩
  · intro agg hver
    obtain ⟨hh, hv⟩ := hver
    rcases hh with h1 | h2
    · refine ⟨wit pisJoint 1 1 0, ?_, ?_, ?_, ?_, nbitsComponents pisJoint 1 1 0, ?_,
        by simp [wit]⟩
      · rw [pisOf_eq, hv, h1]; exact sc_base pisJoint
      · rw [pisOf_eq, hv, h1]; exact stepComponents pisJoint 1 1 0
      · exact workComponents 1 1 0
      · exact blockComponents pisJoint 1 1 0
      · rw [pisOf_eq, hv, h1]
        exact powWordsComponents pisJoint 1 1 0
    · refine ⟨wit pisJoint 2 1 1, ?_, ?_, ?_, ?_, nbitsComponents pisJoint 2 1 1, ?_,
        fun _ => ⟨Specie.Block.JointModelPIs.vec 1, ⟨Or.inl rfl, rfl⟩, rfl⟩⟩
      · rw [pisOf_eq, hv, h2]; exact sc_rec pisJoint
      · rw [pisOf_eq, hv, h2]; exact stepComponents pisJoint 2 1 1
      · exact workComponents 2 1 1
      · exact blockComponents pisJoint 2 1 1
      · rw [pisOf_eq, hv, h2]
        exact powWordsComponents pisJoint 2 1 1
  · intro _ agg hver
    rcases hver.1 with h | h <;>
      (unfold HeightBounded; rw [pisOf_eq, h]) <;> norm_num


end Specie.Block.JointModelWitness
