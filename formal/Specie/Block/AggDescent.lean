import Specie.Block.AggInterface
import Specie.Machines.GetDLemmas

/-!
Height descent for an accepted aggregate, derived from the interface definitions alone.
Starting from an accepted aggregate, the chain of predecessor steps reaches a step whose condition
is disabled (the base). No finite history, fuel parameter or supplied base case is assumed: the
termination comes from a strict decrease of a natural-number height under strong induction.
The field equation `height = (cond * inner_height + 1) % p` does not descend by itself, since it
wraps at `p - 1`. The history-enabled bound `height < 2^24`, applied to the predecessor (which is
itself an accepted aggregate), makes the sum smaller than `p`, so the equation holds over `Nat`.
The module also retains the path, builds the fold-side index families from it, and derives the
root, identifier and cumulative-work continuity facts and the base-step facts used downstream.
Scope: `history`-enabled builds. Conditional on the circuit-model correspondence.
-/

set_option autoImplicit false

namespace Specie.Block.AggDescent

open Specie.Block.AggInterface
open Specie.Block.NBitsGadget (bitsVal bitsVal_split bitsVal_lt bitsVal_take_eq_mod two_pow_lt_p beValue
  beBits beBits_len NBitsWitness NBitsConstraints)


/-- Control: the field equation alone allows the height to wrap to 0, so it is not a measure. -/
theorem wrap_without_the_bound : (1 * (p - 1) + 1) % p = 0 := by
  unfold p Specie.Poseidon2.p
  norm_num

theorem wrap_witness_is_not_height_bounded : ¬ (p - 1 < 2 ^ 24) := by
  unfold p Specie.Poseidon2.p
  norm_num


/-- With the predecessor height bounded, the field equation is the natural successor equation. -/
theorem height_succ_of_enabled {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hc : w.cond = 1) (hb : HeightBounded w.inner) :
    cur.height = w.inner.height + 1 := by
  have h := SC.height_field
  rw [hc, one_mul] at h
  have hlt : w.inner.height + 1 < p := by
    unfold HeightBounded at hb; unfold p Specie.Poseidon2.p; omega
  rw [Nat.mod_eq_of_lt hlt] at h
  exact h

/-- At an enabled step the predecessor height is strictly smaller than the step height. -/
theorem height_lt_of_enabled {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hc : w.cond = 1) (hb : HeightBounded w.inner) :
    w.inner.height < cur.height := by
  rw [height_succ_of_enabled SC hc hb]; omega


/-- The predecessor-path relation over shared step witnesses at enabled conditions. -/
inductive Path (V : ProofSystem) (cfg : Config) : AggPIs → AggPIs → Prop
  | refl (v : AggPIs) : Path V cfg v v
  | link {v last : AggPIs} {w : StepWitness V}
      (SC : StepConstraints V cfg v w) (hc : w.cond = 1) (tail : Path V cfg w.inner last) :
      Path V cfg v last

theorem rInitial_of_path {V : ProofSystem} {cfg : Config} :
    ∀ {v last : AggPIs}, Path V cfg v last → last.rInitial = v.rInitial := by
  intro v last h
  induction h with
  | refl => rfl
  | link SC hc _ ih => rw [ih, SC.r_initial_threaded]

theorem idInitial_of_path {V : ProofSystem} {cfg : Config} :
    ∀ {v last : AggPIs}, Path V cfg v last → last.idInitial = v.idInitial := by
  intro v last h
  induction h with
  | refl => rfl
  | link SC hc _ ih => rw [ih, SC.id_initial_threaded]


inductive VPath (V : ProofSystem) (cfg : Config) : V.Proof → V.Proof → Prop
  | refl (a : V.Proof) : VPath V cfg a a
  | link {a a' last : V.Proof} {w : StepWitness V}
      (hv : V.InnerVerified cfg.vkTag a)
      (SC : StepConstraints V cfg (V.pisOf a) w)
      (SK : StepComponents V cfg (V.pisOf a) w)
      (SW : WorkComponents V cfg w)
      (SB : BlockComponents V cfg w)
      (SN : NBitsComponents V w)
      (SP : PowWordsComponents V cfg (V.pisOf a) w)
      (hc : w.cond = 1)
      (hpis : V.pisOf a' = w.inner)
      (hv' : V.InnerVerified cfg.vkTag a')
      (tail : VPath V cfg a' last) : VPath V cfg a last

/-- A verified predecessor path projects to the plain path relation. -/
theorem path_of_vpath {V : ProofSystem} {cfg : Config} :
    ∀ {a last : V.Proof}, VPath V cfg a last → Path V cfg (V.pisOf a) (V.pisOf last) := by
  intro a last h
  induction h with
  | refl => exact Path.refl _
  | link hv SC SK SW SB SN SP hc hpis hv' tail ih =>
    exact Path.link SC hc (by rw [← hpis]; exact ih)


/-- Descent from a verified aggregate terminates at a disabled step and retains the path. -/
theorem reaches_base_of_verified {V : ProofSystem} {cfg : Config}
    (S : Soundness V cfg) (hist : cfg.historyEnabled = true) :
    ∀ (agg : V.Proof), V.InnerVerified cfg.vkTag agg →
      ∃ (base : V.Proof) (wb : StepWitness V),
        V.InnerVerified cfg.vkTag base
        ∧ VPath V cfg agg base
        ∧ StepConstraints V cfg (V.pisOf base) wb
        ∧ StepComponents V cfg (V.pisOf base) wb
        ∧ WorkComponents V cfg wb
        ∧ BlockComponents V cfg wb
        ∧ NBitsComponents V wb
        ∧ PowWordsComponents V cfg (V.pisOf base) wb
        ∧ wb.cond = 0 := by
  have key : ∀ (n : Nat) (agg : V.Proof), V.InnerVerified cfg.vkTag agg →
      (V.pisOf agg).height = n →
      ∃ (base : V.Proof) (wb : StepWitness V),
        V.InnerVerified cfg.vkTag base
        ∧ VPath V cfg agg base
        ∧ StepConstraints V cfg (V.pisOf base) wb
        ∧ StepComponents V cfg (V.pisOf base) wb
        ∧ WorkComponents V cfg wb
        ∧ BlockComponents V cfg wb
        ∧ NBitsComponents V wb
        ∧ PowWordsComponents V cfg (V.pisOf base) wb
        ∧ wb.cond = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro agg hver hn
      obtain ⟨w, SC, SK, SW, SB, SN, SP, hnext⟩ := S.descend agg hver
      rcases SC.cond_bool with h0 | h1
      · exact ⟨agg, w, hver, VPath.refl _, SC, SK, SW, SB, SN, SP, h0⟩
      · obtain ⟨agg', hver', hpis⟩ := hnext h1
        have hbin : HeightBounded w.inner := by
          have := S.height_bounded_of_verified hist agg' hver'
          rwa [hpis] at this
        have hlt : w.inner.height < n := by
          have := height_lt_of_enabled SC h1 hbin
          omega
        obtain ⟨base, wb, hvb, hpath, hsc, hsk, hsw, hsb, hsn, hsp, hc0⟩ :=
          ih w.inner.height hlt agg' hver' (by rw [hpis])
        exact ⟨base, wb, hvb, VPath.link hver SC SK SW SB SN SP h1 hpis hver' hpath,
          hsc, hsk, hsw, hsb, hsn, hsp, hc0⟩
  intro agg hver
  exact key (V.pisOf agg).height agg hver rfl

/-- The same descent, entered from external acceptance of an aggregate. -/
theorem reaches_base {V : ProofSystem} {cfg : Config}
    (S : Soundness V cfg) (hist : cfg.historyEnabled = true)
    (tip : TipValues) (agg : V.Proof) (hacc : Accepted V cfg tip agg) :
    ∃ (base : V.Proof) (wb : StepWitness V),
      V.InnerVerified cfg.vkTag base
      ∧ VPath V cfg agg base
      ∧ StepConstraints V cfg (V.pisOf base) wb
      ∧ StepComponents V cfg (V.pisOf base) wb
      ∧ WorkComponents V cfg wb
      ∧ BlockComponents V cfg wb
      ∧ NBitsComponents V wb
      ∧ PowWordsComponents V cfg (V.pisOf base) wb
      ∧ wb.cond = 0 :=
  reaches_base_of_verified S hist agg (S.verified_of_accepted tip agg hacc)


/-- The fold-side content of an aligned witness, as propositions over index families. -/
structure FoldAligned (V : ProofSystem) (cfg : Config) (agg : V.Proof)
    (len : Nat) (pf : Nat → V.Proof) (wit : Nat → StepWitness V) : Prop where
  len_pos : 0 < len
  top : pf (len - 1) = agg
  verified : ∀ i, i < len → V.InnerVerified cfg.vkTag (pf i)
  constraints : ∀ i, i < len → StepConstraints V cfg (V.pisOf (pf i)) (wit i)
  stepComps : ∀ i, i < len → StepComponents V cfg (V.pisOf (pf i)) (wit i)
  workComps : ∀ i, i < len → WorkComponents V cfg (wit i)
  blockComps : ∀ i, i < len → BlockComponents V cfg (wit i)
  nbitsComps : ∀ i, i < len → NBitsComponents V (wit i)
  powComps : ∀ i, i < len → PowWordsComponents V cfg (V.pisOf (pf i)) (wit i)
  base_cond : (wit 0).cond = 0
  link_cond : ∀ i, 0 < i → i < len → (wit i).cond = 1
  pred : ∀ i, i + 1 < len → V.pisOf (pf i) = (wit (i + 1)).inner

def BaseData (V : ProofSystem) (cfg : Config) (last : V.Proof) : Prop :=
  V.InnerVerified cfg.vkTag last
    ∧ ∃ wb, StepConstraints V cfg (V.pisOf last) wb
        ∧ StepComponents V cfg (V.pisOf last) wb
        ∧ WorkComponents V cfg wb
        ∧ BlockComponents V cfg wb
        ∧ NBitsComponents V wb
        ∧ PowWordsComponents V cfg (V.pisOf last) wb ∧ wb.cond = 0

/-- A retained path yields the index families, extended at the top so index 0 is the base. -/
theorem foldAligned_of_vpath {V : ProofSystem} {cfg : Config} :
    ∀ {a last : V.Proof}, VPath V cfg a last → BaseData V cfg last →
      ∃ len pf wit, FoldAligned V cfg a len pf wit := by
  intro a last hp
  induction hp with
  | refl b =>
      intro hb
      obtain ⟨hv, wb, SCb, SKb, SWb, SBb, SNb, SPb, hcb⟩ := hb
      refine ⟨1, fun _ => b, fun _ => wb, ?_⟩
      exact
        { len_pos := Nat.one_pos
          top := rfl
          verified := fun i _ => hv
          constraints := fun i _ => SCb
          stepComps := fun i _ => SKb
          workComps := fun i _ => SWb
          blockComps := fun i _ => SBb
          nbitsComps := fun i _ => SNb
          powComps := fun i _ => SPb
          base_cond := hcb
          link_cond := fun i h1 h2 => (by omega : False).elim
          pred := fun i h => (by omega : False).elim }
  | @link nodeA predA lst w hv SC SK SW SB SN SP hc hpis hv' tail ih =>
      intro hb
      obtain ⟨len, pf, wit, F⟩ := ih hb
      have hlen : 0 < len := F.len_pos
      refine ⟨len + 1, fun i => if i = len then nodeA else pf i,
        fun i => if i = len then w else wit i, ?_⟩
      have htop : (if len = len then nodeA else pf len) = nodeA := by rw [if_pos rfl]
      have hbase : (if (0 : Nat) = len then w else wit 0) = wit 0 := by
        rw [if_neg (by omega : ¬ ((0 : Nat) = len))]
      refine
        { len_pos := by omega
          top := ?_
          verified := ?_
          constraints := ?_
          stepComps := ?_
          workComps := ?_
          blockComps := ?_
          nbitsComps := ?_
          powComps := ?_
          base_cond := ?_
          link_cond := ?_
          pred := ?_ }
      · show (if len + 1 - 1 = len then nodeA else pf (len + 1 - 1)) = nodeA
        rw [show len + 1 - 1 = len from by omega, if_pos rfl]
      · intro i hi
        show V.InnerVerified cfg.vkTag (if i = len then nodeA else pf i)
        by_cases he : i = len
        · rw [if_pos he]; exact hv
        · rw [if_neg he]; exact F.verified i (by omega)
      · intro i hi
        show StepConstraints V cfg (V.pisOf (if i = len then nodeA else pf i))
          (if i = len then w else wit i)
        by_cases he : i = len
        · rw [if_pos he, if_pos he]; exact SC
        · rw [if_neg he, if_neg he]; exact F.constraints i (by omega)
      · intro i hi
        show StepComponents V cfg (V.pisOf (if i = len then nodeA else pf i))
          (if i = len then w else wit i)
        by_cases he : i = len
        · rw [if_pos he, if_pos he]; exact SK
        · rw [if_neg he, if_neg he]; exact F.stepComps i (by omega)
      · intro i hi
        show WorkComponents V cfg (if i = len then w else wit i)
        by_cases he : i = len
        · rw [if_pos he]; exact SW
        · rw [if_neg he]; exact F.workComps i (by omega)
      · intro i hi
        show BlockComponents V cfg (if i = len then w else wit i)
        by_cases he : i = len
        · rw [if_pos he]; exact SB
        · rw [if_neg he]; exact F.blockComps i (by omega)
      · intro i hi
        show NBitsComponents V (if i = len then w else wit i)
        by_cases he : i = len
        · rw [if_pos he]; exact SN
        · rw [if_neg he]; exact F.nbitsComps i (by omega)
      · intro i hi
        show PowWordsComponents V cfg (V.pisOf (if i = len then nodeA else pf i))
          (if i = len then w else wit i)
        by_cases he : i = len
        · rw [if_pos he, if_pos he]; exact SP
        · rw [if_neg he, if_neg he]; exact F.powComps i (by omega)
      · show (if (0 : Nat) = len then w else wit 0).cond = 0
        rw [hbase]
        exact F.base_cond
      · intro i h1 h2
        show (if i = len then w else wit i).cond = 1
        by_cases he : i = len
        · rw [if_pos he]; exact hc
        · rw [if_neg he]; exact F.link_cond i h1 (by omega)
      · intro i hi
        show V.pisOf (if i = len then nodeA else pf i)
          = (if i + 1 = len then w else wit (i + 1)).inner
        have hine : ¬ (i = len) := by omega
        by_cases he : i + 1 = len
        · rw [if_neg hine, if_pos he, show i = len - 1 from by omega, F.top]
          exact hpis
        · rw [if_neg hine, if_neg he]
          exact F.pred i (by omega)

/-- An accepted aggregate has a constructed fold-side aligned witness. -/
theorem foldAligned_of_accepted {V : ProofSystem} {cfg : Config}
    (S : Soundness V cfg) (hist : cfg.historyEnabled = true)
    (tip : TipValues) (agg : V.Proof) (hacc : Accepted V cfg tip agg) :
    ∃ len pf wit, FoldAligned V cfg agg len pf wit := by
  obtain ⟨base, wb, hvb, hpath, SCb, SKb, SWb, SBb, SNb, SPb, hcb⟩ := reaches_base S hist tip agg hacc
  exact foldAligned_of_vpath hpath ⟨hvb, wb, SCb, SKb, SWb, SBb, SNb, SPb, hcb⟩

/-- Every node of the constructed family satisfies the height bound. -/
theorem heightBounded_of_foldAligned {V : ProofSystem} {cfg : Config}
    (S : Soundness V cfg) (hist : cfg.historyEnabled = true)
    {agg : V.Proof} {len : Nat} {pf : Nat → V.Proof} {wit : Nat → StepWitness V}
    (F : FoldAligned V cfg agg len pf wit) :
    ∀ i, i < len → HeightBounded (V.pisOf (pf i)) :=
  fun i hi => S.height_bounded_of_verified hist (pf i) (F.verified i hi)

/-- The fold height at position i is i + 1. -/
theorem fold_height_of_fields {V : ProofSystem} {cfg : Config}
    {len : Nat} {pf : Nat → V.Proof} {wit : Nat → StepWitness V}
    (constraints : ∀ i, i < len → StepConstraints V cfg (V.pisOf (pf i)) (wit i))
    (base_cond : (wit 0).cond = 0)
    (link_cond : ∀ i, 0 < i → i < len → (wit i).cond = 1)
    (pred : ∀ i, i + 1 < len → V.pisOf (pf i) = (wit (i + 1)).inner)
    (HB : ∀ i, i < len → HeightBounded (V.pisOf (pf i))) :
    ∀ i, i < len → (V.pisOf (pf i)).height = i + 1 := by
  intro i
  induction i with
  | zero =>
      intro h0
      have h := (constraints 0 h0).height_field
      rw [base_cond] at h
      have hp1 : (1 : Nat) % p = 1 := Nat.mod_eq_of_lt (by unfold p Specie.Poseidon2.p; norm_num)
      rw [h]
      simp [hp1]
  | succ m ih =>
      intro hm1
      have hm : m < len := by omega
      have hb : HeightBounded (wit (m + 1)).inner := by
        rw [← pred m hm1]
        exact HB m hm
      have h := height_succ_of_enabled (constraints (m + 1) hm1)
        (link_cond (m + 1) (by omega) hm1) hb
      rw [h, ← pred m hm1, ih hm]

/-- The length of the constructed chain equals the accepted tip height. -/
theorem foldAligned_len_eq_tip_height {V : ProofSystem} {cfg : Config}
    (S : Soundness V cfg) (hist : cfg.historyEnabled = true)
    {tip : TipValues} {agg : V.Proof} (hacc : Accepted V cfg tip agg)
    {len : Nat} {pf : Nat → V.Proof} {wit : Nat → StepWitness V}
    (F : FoldAligned V cfg agg len pf wit) : len = tip.height := by
  have hlen : 0 < len := F.len_pos
  have h := fold_height_of_fields F.constraints F.base_cond F.link_cond F.pred
    (heightBounded_of_foldAligned S hist F) (len - 1) (by omega)
  rw [F.top] at h
  rw [height_of_accepted hacc] at h
  omega


theorem foldAligned_rInitial_base {V : ProofSystem} {cfg : Config} {agg : V.Proof}
    {len : Nat} {pf : Nat → V.Proof} {wit : Nat → StepWitness V}
    (F : FoldAligned V cfg agg len pf wit) :
    ∀ i, i < len → (V.pisOf (pf 0)).rInitial = (V.pisOf (pf i)).rInitial := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ m ih =>
      intro hm1
      have hm : m < len := by omega
      rw [ih hm, (F.constraints (m + 1) hm1).r_initial_threaded, ← F.pred m hm1]

theorem foldAligned_base_oldRoot {V : ProofSystem} {cfg : Config} {agg : V.Proof}
    {len : Nat} {pf : Nat → V.Proof} {wit : Nat → StepWitness V}
    (F : FoldAligned V cfg agg len pf wit) :
    (wit 0).oldRoot = (V.pisOf (pf 0)).rInitial := by
  have SC := F.constraints 0 F.len_pos
  have h := root_select SC
  rw [F.base_cond, selList_zero (by rw [SC.inner_rLatest_len, SC.rInitial_len])] at h
  exact h.symm

theorem foldAligned_base_enteringQ {V : ProofSystem} {cfg : Config} {agg : V.Proof}
    {len : Nat} {pf : Nat → V.Proof} {wit : Nat → StepWitness V}
    (F : FoldAligned V cfg agg len pf wit) :
    (wit 0).enteringQ = (V.pisOf (pf 0)).qInitial := by
  have SC := F.constraints 0 F.len_pos
  have h := q_select SC
  rw [F.base_cond, selList_zero (by rw [SC.inner_qLatest_len, SC.qInitial_len])] at h
  exact h.symm

/-- The base step enters at the configured genesis state root. -/
theorem foldAligned_base_oldRoot_eq_genesis {V : ProofSystem} {cfg : Config}
    {tip : TipValues} {agg : V.Proof} (hacc : Accepted V cfg tip agg)
    {len : Nat} {pf : Nat → V.Proof} {wit : Nat → StepWitness V}
    (F : FoldAligned V cfg agg len pf wit) :
    (wit 0).oldRoot = cfg.genesisRoot := by
  rw [foldAligned_base_oldRoot F,
    foldAligned_rInitial_base F (len - 1) (by have := F.len_pos; omega), F.top]
  exact hacc.2.2.2.1.1

/-- The base step enters at the in-circuit ring genesis value. -/
theorem foldAligned_base_enteringQ_eq_qGenesis {V : ProofSystem} {cfg : Config} {agg : V.Proof}
    {len : Nat} {pf : Nat → V.Proof} {wit : Nat → StepWitness V}
    (F : FoldAligned V cfg agg len pf wit) :
    (wit 0).enteringQ = cfg.qGenesis := by
  rw [foldAligned_base_enteringQ F]
  exact (F.constraints 0 F.len_pos).q_genesis_pinned



/-- At an enabled step the entering state root is the predecessor's exiting root. -/
theorem root_continuity {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hc : w.cond = 1) :
    w.oldRoot = w.inner.rLatest := by
  rw [← root_select SC, hc, selList_one (by rw [SC.inner_rLatest_len, SC.rInitial_len])]

/-- At an enabled step the header parent-hash groups are the predecessor's exiting identifier. -/
theorem id_continuity {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hc : w.cond = 1) :
    w.hashPrev = w.inner.idLatest := by
  rw [← id_select SC, hc, selList_one (by rw [SC.inner_idLatest_len, SC.idInitial_len])]

/-- At an enabled step the entering ring value is the predecessor's exiting ring value. -/
theorem q_continuity {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hc : w.cond = 1) :
    w.enteringQ = w.inner.qLatest := by
  rw [← q_select SC, hc, selList_one (by rw [SC.inner_qLatest_len, SC.qInitial_len])]

theorem continuity {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hc : w.cond = 1) (hb : HeightBounded w.inner) :
    w.oldRoot = w.inner.rLatest
    ∧ w.hashPrev = w.inner.idLatest
    ∧ w.enteringQ = w.inner.qLatest
    ∧ cur.height = w.inner.height + 1
    ∧ cur.rInitial = w.inner.rInitial
    ∧ cur.idInitial = w.inner.idInitial
    ∧ cur.qInitial = w.inner.qInitial
    ∧ (cfg.bridgeEnabled = true → cur.regInitial = w.inner.regInitial)
    ∧ (cfg.bridgeEnabled = true → cur.nullInitial = w.inner.nullInitial)
    ∧ (cfg.bridgeEnabled = true → w.aggRegIn = w.inner.regLatest)
    ∧ (cfg.bridgeEnabled = true → w.aggNullIn = w.inner.nullLatest)
    ∧ (cfg.historyEnabled = true →
        ∀ s, s < 24 → w.enteringPeaks.getD s [] = w.inner.histPeaks.getD s []) := by
  exact ⟨root_continuity SC hc, id_continuity SC hc, q_continuity SC hc,
    height_succ_of_enabled SC hc hb, SC.r_initial_threaded,
    SC.id_initial_threaded, SC.q_initial_threaded, SC.reg_initial_threaded,
    SC.null_initial_threaded, fun hbr => (bridge_continuity SC hbr hc).1,
    fun hbr => (bridge_continuity SC hbr hc).2, fun hh => hist_continuity SC hh hc⟩

theorem qInitial_is_pinned {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) : cur.qInitial = cfg.qGenesis := SC.q_genesis_pinned


theorem base_height {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hc : w.cond = 0) : cur.height = 1 := by
  have h := SC.height_field
  rw [hc, zero_mul] at h
  simpa [p, Specie.Poseidon2.p] using h

theorem base_oldRoot {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hc : w.cond = 0) : w.oldRoot = cur.rInitial := by
  have h := root_select SC
  rw [hc, selList_zero (by rw [SC.inner_rLatest_len, SC.rInitial_len])] at h
  exact h.symm

theorem base_hashPrev {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hc : w.cond = 0) : w.hashPrev = cur.idInitial := by
  have h := id_select SC
  rw [hc, selList_zero (by rw [SC.inner_idLatest_len, SC.idInitial_len])] at h
  exact h.symm

/-- At the base step the effective entering cumulative work is zero. -/
theorem base_effEntering {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hc : w.cond = 0) :
    effEntering w.cond w.inner.cum = List.replicate 16 0 := by
  have hlen : w.inner.cum.length = 16 := SC.inner_cum_len
  unfold effEntering
  rw [hc, show (fun g => 0 * g) = (fun _ : Nat => 0) from by funext g; simp]
  rw [List.map_const', hlen]


theorem inner_cum_bounded {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (S : Soundness V cfg) (SC : StepConstraints V cfg cur w)
    (hnext : w.cond = 1 → ∃ (agg' : V.Proof),
      V.InnerVerified cfg.vkTag agg' ∧ V.pisOf agg' = w.inner) :
    ∀ g, g < 16 → w.cond * (w.inner.cum.getD g 0) < Specie.Machines.WorkSpec.groupBase := by
  intro g hg
  rcases SC.cond_bool with h0 | h1
  · rw [h0, Nat.zero_mul]; unfold Specie.Machines.WorkSpec.groupBase; norm_num
  · obtain ⟨agg', hver', hpis⟩ := hnext h1
    obtain ⟨w', SC', -, -, -, -, -, -⟩ := S.descend agg' hver'
    have hlen : w.inner.cum.length = 16 := SC.inner_cum_len
    have hmem : w.inner.cum.getD g 0 ∈ w.inner.cum := by
      have hlt : g < w.inner.cum.length := by rw [hlen]; exact hg
      rw [Specie.GetD.eq_getElem _ _ hlt]; exact List.getElem_mem hlt
    have hmem' : w.inner.cum.getD g 0 ∈ (V.pisOf agg').cum := by rw [hpis]; exact hmem
    rw [h1, Nat.one_mul]
    exact SC'.cum_bounded _ hmem'


/-- The base step's exiting cumulative work is its own block's work. -/
theorem base_cum_is_block_work {V : ProofSystem} {cfg : Config}
    (S : Soundness V cfg) (WR : Work24Range V cfg) (hist : cfg.historyEnabled = true)
    (tip : TipValues) (agg : V.Proof) (hacc : Accepted V cfg tip agg) :
    ∃ (base : V.Proof) (wb : StepWitness V),
      V.InnerVerified cfg.vkTag base
      ∧ VPath V cfg agg base
      ∧ StepConstraints V cfg (V.pisOf base) wb
      ∧ WorkComponents V cfg wb
      ∧ NBitsComponents V wb
      ∧ wb.cond = 0
      ∧ Specie.Machines.WorkSpec.ofGroups (V.pisOf base).cum = Specie.Machines.WorkSpec.ofGroups wb.workGroups := by
  obtain ⟨base, wb, hvb, hvpath, hsc, hsk, hsw, hsb, hsn, -, hc0⟩ :=
    reaches_base S hist tip agg hacc
  exact ⟨base, wb, hvb, hvpath, hsc, hsw, hsn, hc0,
    cum_advance_base hsc hsw (WR.work_groups_bounded wb hsw) hc0⟩

/-- At an enabled step the cumulative work advances by the step's own work. -/
theorem link_cum_advance {V : ProofSystem} {cfg : Config}
    (S : Soundness V cfg) (WR : Work24Range V cfg)
    {a a' : V.Proof} {w : StepWitness V}
    (SC : StepConstraints V cfg (V.pisOf a) w) (SW : WorkComponents V cfg w)
    (hc : w.cond = 1) (hpis : V.pisOf a' = w.inner) (hv' : V.InnerVerified cfg.vkTag a') :
    Specie.Machines.WorkSpec.ofGroups (V.pisOf a).cum
      = Specie.Machines.WorkSpec.ofGroups w.inner.cum + Specie.Machines.WorkSpec.ofGroups w.workGroups := by
  have hein := inner_cum_bounded S SC (fun _ => ⟨a', hv', hpis⟩)
  have h := cum_advance SC SW (WR.work_groups_bounded w SW) hein
  rw [hc, effEntering_one] at h
  exact h

theorem base_facts {V : ProofSystem} {cfg : Config}
    (S : Soundness V cfg) (hist : cfg.historyEnabled = true)
    (tip : TipValues) (agg : V.Proof) (hacc : Accepted V cfg tip agg) :
    ∃ (base : V.Proof) (wb : StepWitness V),
      V.InnerVerified cfg.vkTag base
      ∧ VPath V cfg agg base
      ∧ StepConstraints V cfg (V.pisOf base) wb
      ∧ StepComponents V cfg (V.pisOf base) wb
      ∧ WorkComponents V cfg wb
      ∧ BlockComponents V cfg wb
      ∧ NBitsComponents V wb
      ∧ wb.cond = 0
      ∧ (V.pisOf base).height = 1
      ∧ wb.oldRoot = cfg.genesisRoot
      ∧ wb.hashPrev = cfg.genesisId
      ∧ effEntering wb.cond wb.inner.cum = List.replicate 16 0
      ∧ (cfg.bridgeEnabled = true → wb.aggRegIn = cfg.regGenesis)
      ∧ (cfg.bridgeEnabled = true → wb.aggNullIn = cfg.nullGenesis)
      ∧ (wb.enteringPeaks.getD 0 [] = cfg.histLeafOf (V.pisOf base).idInitial
          ∧ ∀ s, 0 < s → s < 24 → wb.enteringPeaks.getD s [] = List.replicate 12 0) := by
  obtain ⟨base, wb, hvb, hvpath, hsc, hsk, hsw, hsb, hsn, -, hc0⟩ :=
    reaches_base S hist tip agg hacc
  have hpath := path_of_vpath hvpath
  obtain ⟨habi_r, -, habi_i, -, -, -⟩ := hacc.2.2.2.1
  refine ⟨base, wb, hvb, hvpath, hsc, hsk, hsw, hsb, hsn, hc0, base_height hsc hc0, ?_, ?_,
    base_effEntering hsc hc0, fun hbr => (base_bridge hsc hbr hc0).1,
    fun hbr => (base_bridge hsc hbr hc0).2, base_frontier hsc hist hc0⟩
  · rw [base_oldRoot hsc hc0, rInitial_of_path hpath, habi_r]
  · rw [base_hashPrev hsc hc0, idInitial_of_path hpath, habi_i]


/-- At the base step the work proof's target bits decode from the step's header nBits limbs. -/
theorem base_target_decodes {V : ProofSystem} {cfg : Config}
    (S : Soundness V cfg) (hist : cfg.historyEnabled = true)
    (tip : TipValues) (agg : V.Proof) (hacc : Accepted V cfg tip agg) :
    ∃ (base : V.Proof) (wb : StepWitness V),
      V.InnerVerified cfg.vkTag base
      ∧ VPath V cfg agg base
      ∧ StepConstraints V cfg (V.pisOf base) wb
      ∧ StepComponents V cfg (V.pisOf base) wb
      ∧ WorkComponents V cfg wb
      ∧ BlockComponents V cfg wb
      ∧ NBitsComponents V wb
      ∧ wb.cond = 0
      ∧ Specie.Machines.PowSpec.targetOfNBits (wb.nbitsLo + 65536 * wb.nbitsHi)
          = some (beValue (airSlice V wb.workP 0 256)) := by
  obtain ⟨base, wb, hvb, hvpath, hsc, hsk, hsw, hsb, hsn, -, hc0⟩ :=
    reaches_base S hist tip agg hacc
  exact ⟨base, wb, hvb, hvpath, hsc, hsk, hsw, hsb, hsn, hc0, step_target_decodes hsn hsw⟩


namespace Usable

set_option maxRecDepth 8000

def vec (h : Nat) : AggPIs :=
  { height := h, cum := List.replicate 16 0,
    rInitial := List.replicate 12 0, rLatest := List.replicate 12 0,
    idInitial := List.replicate 16 0, idLatest := List.replicate 16 0,
    regLatest := List.replicate 12 0, nullLatest := List.replicate 12 0,
    histPeaks := List.replicate 24 (List.replicate 12 0),
    qInitial := List.replicate 12 0, qLatest := List.replicate 12 0,
    regInitial := List.replicate 12 0, nullInitial := List.replicate 12 0 }

def WF (v : AggPIs) : Prop := (v.height = 1 ∨ v.height = 2) ∧ v = vec v.height

@[reducible] noncomputable def V : ProofSystem where
  Proof := AggPIs
  DecodeOk := fun _ _ => True
  CyclicVdBound := fun _ _ => True
  VerifyOk := fun _ v => WF v
  InnerVerified := fun _ v => WF v
  HistLayoutOk := fun _ _ => True
  pisOf := id
  Comp := List Nat
  CompVerified := fun _ c => ∀ g, g < 16 → ((c.drop 256).take 16).getD g 0 < Specie.Machines.WorkSpec.groupBase
  compPis := id

@[simp] theorem pisOf_eq (v : AggPIs) : V.pisOf v = v := rfl
@[simp] theorem compPis_eq (c : List Nat) : V.compPis c = c := rfl

def cfg : Config :=
  { historyEnabled := true, ringDepth := 7, vkTag := 0, ringVkTag := 1, workVkTag := 2,
    classVkTags := [10, 11, 12, 13], classPreproc := [List.replicate 8 0, List.replicate 8 0, List.replicate 8 0,
                     List.replicate 8 0],
    blockAirLen := 72, blockWrapLen := 80,
    genesisRoot := List.replicate 12 0, genesisId := List.replicate 16 0,
    bridgeEnabled := true, bridgeVkTag := 3, bridgeWrapLen := 72, bridgeDigestOff := 54,
    histLeafOf := fun _ => List.replicate 12 0,
    histAppendOf := histAppendFromRun (List.replicate 12 0) (fun _ _ => List.replicate 12 0),
    bridgeRootOf := fun _ _ _ => List.replicate 12 0,
    nodeOf := fun _ _ => List.replicate 12 0,
    regGenesis := List.replicate 12 0, nullGenesis := List.replicate 12 0,
    qGenesis := List.replicate 12 0, ringPreproc := List.replicate 8 0,
    powWordsLen := 108, powMeaningful := 99, domPow := Specie.Machines.PowSpec.DOM_POW,
    limbBound := fun _ => Specie.Block.AggInterface.p,
    pwOffHashPrev := 3, pwOffNBits := 37,
    pwOffStateRoot := 41, pwOffRingRoot := 59,
    powIdOf := fun _ => List.replicate 16 0 }

def tipOf (v : AggPIs) : TipValues :=
  { stateRoot := v.rLatest, id := v.idLatest, cumWork := v.cum, height := v.height }

theorem bitsVal_zeros : ∀ n, bitsVal (List.replicate n 0) = 0 := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bitsVal, ih]

def bitsOf : Nat → List Nat
  | 1 => 1 :: List.replicate 30 0
  | _ => 0 :: 1 :: List.replicate 29 0

theorem bitsOf_bool : ∀ (h : Nat), ∀ b ∈ bitsOf h, b ≤ 1 := by
  intro h b hb
  match h with
  | 1 => simp only [bitsOf, List.mem_cons, List.mem_replicate] at hb; omega
  | 0 | (n+2) => simp only [bitsOf, List.mem_cons, List.mem_replicate] at hb <;> omega

theorem bitsOf_len : ∀ (h : Nat), (bitsOf h).length = 31 := by
  intro h; match h with
  | 1 => simp [bitsOf]
  | 0 | (n+2) => simp [bitsOf]

def slotVal (h : Nat) : Nat := bitsVal ((bitsOf h).take cfg.ringDepth) % Specie.Block.AggInterface.p

def ringPis (h : Nat) : List Nat := List.replicate 48 0 ++ [slotVal h] ++ List.replicate 8 0

def workPis : List Nat := Specie.Block.NBitsGadget.Usable.witA.piBits ++ List.replicate 24 0

theorem witA_pis_len : Specie.Block.NBitsGadget.Usable.witA.piBits.length = 256 := by
  rw [show Specie.Block.NBitsGadget.Usable.witA.piBits = beBits Specie.Block.NBitsGadget.Usable.obA 32 from rfl, beBits_len]

theorem workPis_len : workPis.length = 280 := by
  rw [workPis, List.length_append, witA_pis_len]; simp

def blockPis : List Nat := List.replicate 80 0

theorem block_suffix_is_eight_past_the_root :
    (blockPis.drop cfg.blockAirLen).length = 8 ∧ 12 ≤ cfg.blockAirLen := by
  constructor
  · simp [blockPis, cfg]
  · norm_num [cfg]

theorem drop48_has_nine_limbs (h : Nat) : ((ringPis h).drop 48).length = 9 := by simp [ringPis]

theorem drop49_is_the_preproc (h : Nat) : ((ringPis h).drop 49).length = 8 := by simp [ringPis]

theorem work_tail_is_eight : (workPis.drop 272).length = 8 := by
  rw [List.length_drop, workPis_len]

theorem getD_zeros : ∀ (n j : Nat), (List.replicate n 0).getD j 0 = 0
  | 0, _ => rfl
  | (_ + 1), 0 => rfl
  | (n + 1), (j + 1) => by
      rw [List.replicate_succ]
      simpa [List.getD] using getD_zeros n j

theorem selModList_zeros (c n : Nat) :
    selModList c (List.replicate n 0) (List.replicate n 0) = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, selModList, sel, ih]

theorem zeros_canon {n : Nat} : ∀ v ∈ List.replicate n 0, v < Specie.Block.AggInterface.p := by
  intro v hv
  simp only [List.mem_replicate] at hv
  rw [hv.2]; unfold Specie.Block.AggInterface.p Specie.Poseidon2.p; norm_num

noncomputable def wit (h hi c : Nat) : StepWitness V :=
  { inner := vec hi
    oldRoot := List.replicate 12 0
    hashPrev := List.replicate 16 0
    enteringQ := List.replicate 12 0
    slot := [slotVal h]
    heightBits := bitsOf h
    workGroups := List.replicate 16 0
    targetBits := Specie.Block.NBitsGadget.Usable.witA.piBits
    nbitsLo := 0
    nbitsHi := 7681
    cond := c
    ringP := ringPis h
    workP := workPis
    classProofs := [blockPis, blockPis, blockPis, blockPis]
    sels := [1, 0, 0, 0]
    accBits := fun _ => List.replicate 17 0
    accCarry := fun _ => 0
    aggRegIn := List.replicate 12 0
    aggNullIn := List.replicate 12 0
    aggRegOut := List.replicate 12 0
    aggNullOut := List.replicate 12 0
    enteringPeaks := List.replicate 24 (List.replicate 12 0)
    histLeaf0 := List.replicate 12 0
    histLeafH := List.replicate 12 0
    histCarry := fun i => if i = 0 then 1 else if i = 1 then (bitsOf h).getD 0 0 else 0
    bridgeRootHdr := List.replicate 12 0
    bridgeP := List.replicate 72 0
    blockDigest := List.replicate 12 0
    powWords := (List.range 108).map
      (fun i => if i = 0 then Specie.Machines.PowSpec.DOM_POW else if i = 38 then 7681 else 0)
    nbits := Specie.Block.NBitsGadget.Usable.witA }

theorem mk_sc {h hi c : Nat} (hc : c = 0 ∨ c = 1)
    (hh : (vec h).height = (c * (vec hi).height + 1) % Specie.Block.AggInterface.p)
    (hrec : bitsVal (bitsOf h) = (vec h).height) :
    StepConstraints V cfg (vec h) (wit h hi c) :=
  { cond_bool := hc
    height_field := hh
    r_initial_threaded := rfl
    id_initial_threaded := rfl
    cum_len := by simp [vec]
    cum_bounded := by
      intro g hg
      simp only [vec, List.mem_replicate] at hg
      rw [hg.2]; unfold Specie.Machines.WorkSpec.groupBase; norm_num
    inner_cum_len := by simp [wit, vec]
    work_groups_len := by simp [wit]
    root_select_mod := by simp only [wit, vec]; exact selModList_zeros c 12
    id_select_mod := by simp only [wit, vec]; exact selModList_zeros c 16
    rInitial_canon := zeros_canon
    inner_rLatest_canon := by simp only [wit, vec]; exact zeros_canon
    idInitial_canon := zeros_canon
    inner_idLatest_canon := by simp only [wit, vec]; exact zeros_canon
    q_initial_threaded := rfl
    q_select_mod := by simp only [wit, vec]; exact selModList_zeros c 12
    qInitial_canon := zeros_canon
    inner_qLatest_canon := by simp only [wit, vec]; exact zeros_canon
    qInitial_len := by simp [vec]
    inner_qLatest_len := by simp [wit, vec]
    q_genesis_pinned := rfl
    reg_initial_threaded := fun _ => rfl
    null_initial_threaded := fun _ => rfl
    reg_initial_pinned := fun _ => rfl
    null_initial_pinned := fun _ => rfl
    reg_entering_mod := by intro _; simp only [wit, vec]; exact selModList_zeros c 12
    null_entering_mod := by intro _; simp only [wit, vec]; exact selModList_zeros c 12
    regLatest_is_agg_out := fun _ => rfl
    nullLatest_is_agg_out := fun _ => rfl
    regInitial_len := by simp [vec]
    inner_regLatest_len := by simp [wit, vec]
    nullInitial_len := by simp [vec]
    inner_nullLatest_len := by simp [wit, vec]
    regInitial_canon := zeros_canon
    inner_regLatest_canon := by simp only [wit, vec]; exact zeros_canon
    nullInitial_canon := zeros_canon
    inner_nullLatest_canon := by simp only [wit, vec]; exact zeros_canon
    peaks_len := by simp [vec]
    inner_peaks_len := by simp [wit, vec]
    entering_peaks_len := by simp [wit]
    f1_slot0 := by simp [wit]
    hist_carry_init := fun _ => rfl
    hist_carry_step := by
      intro _ i hi
      show (if i + 1 = 0 then 1 else if i + 1 = 1 then (bitsOf h).getD 0 0 else 0)
        = (if i = 0 then 1 else if i = 1 then (bitsOf h).getD 0 0 else 0) * (bitsOf h).getD i 0
      match i with
      | 0 => simp
      | 1 =>
        simp only [if_neg (show ¬(2 = 0) by norm_num), if_neg (show ¬(2 = 1) by norm_num),
          if_neg (show ¬(1 = 0) by norm_num), if_pos rfl]
        match h with
        | 1 => simp [bitsOf]
        | 0 => simp [bitsOf]
        | (n + 2) => simp [bitsOf]
      | (k + 2) =>
        simp only [if_neg (show ¬(k + 2 + 1 = 0) by omega), if_neg (show ¬(k + 2 + 1 = 1) by omega),
          if_neg (show ¬(k + 2 = 0) by omega), if_neg (show ¬(k + 2 = 1) by omega), Nat.zero_mul]
    hist_carry_final := fun _ => by
      show (if (24:Nat) = 0 then 1 else if (24:Nat) = 1 then (bitsOf h).getD 0 0 else 0) = 0
      norm_num
    peaks_entering_mod := by
      intro _ s hs
      have hin : (vec hi).histPeaks.getD s [] = List.replicate 12 0 := by
        rw [show (vec hi).histPeaks = List.replicate 24 (List.replicate 12 0) from rfl]
        rw [Specie.GetD.eq_getElem _ _ (by rw [List.length_replicate]; exact hs)]
        exact List.getElem_replicate _
      have hent : (wit h hi c).enteringPeaks.getD s [] = List.replicate 12 0 := by
        rw [show (wit h hi c).enteringPeaks = List.replicate 24 (List.replicate 12 0) from rfl]
        rw [Specie.GetD.eq_getElem _ _ (by rw [List.length_replicate]; exact hs)]
        exact List.getElem_replicate _
      rw [show (wit h hi c).inner = vec hi from rfl, hin, hent,
        show (wit h hi c).histLeaf0 = List.replicate 12 0 from rfl]
      split_ifs <;> exact selModList_zeros c 12
    peaks_slot_len := by
      intro s hs
      rw [show (wit h hi c).inner = vec hi from rfl,
        show (vec hi).histPeaks = List.replicate 24 (List.replicate 12 0) from rfl,
        Specie.GetD.eq_getElem _ _ (by rw [List.length_replicate]; exact hs),
        List.getElem_replicate, List.length_replicate]
    peaks_slot_canon := by
      intro s hs
      rw [show (wit h hi c).inner = vec hi from rfl,
        show (vec hi).histPeaks = List.replicate 24 (List.replicate 12 0) from rfl,
        Specie.GetD.eq_getElem _ _ (by rw [List.length_replicate]; exact hs),
        List.getElem_replicate]
      exact zeros_canon
    histLeaf0_canon := by simp only [wit]; exact zeros_canon
    histLeaf0_is_leaf := fun _ => rfl
    histLeafH_is_leaf := fun _ => rfl
    peaks_exit_is_append := by
      intro _
      show (vec h).histPeaks
        = histAppendFromRun (List.replicate 12 0) (fun _ _ => List.replicate 12 0)
            (wit h hi c).enteringPeaks ((wit h hi c).heightBits.take 24) (wit h hi c).histLeafH
      show List.replicate 24 (List.replicate 12 0)
        = histAppendFromRun (List.replicate 12 0) (fun _ _ => List.replicate 12 0)
            (List.replicate 24 (List.replicate 12 0)) ((bitsOf h).take 24) (List.replicate 12 0)
      rw [histAppendFromRun_const _ _ _ (fun i hi24 => by
        rw [Specie.GetD.eq_getElem _ _ (by rw [List.length_replicate]; exact hi24),
          List.getElem_replicate])]
    bridgeRoot_is_bridgeRootOf := fun _ => rfl
    acc_bits_len := by intro g _; simp [wit]
    acc_bits_bool := by
      intro g _ b hb
      simp only [wit, List.mem_replicate] at hb
      exact Or.inl hb.2
    acc_split_mod := by
      intro g _
      simp only [wit, vec, bitsVal_zeros, getD_zeros, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    acc_out_mod := by
      intro g _
      simp only [wit, vec, getD_zeros, List.take_replicate, bitsVal_zeros, Nat.zero_mod]
    acc_carry_step := by
      intro g _
      simp only [wit, getD_zeros]
    acc_carry_zero := rfl
    acc_carry_final := rfl
    heightBits_bool := bitsOf_bool h
    heightBits_len := bitsOf_len h
    height_recon := hrec
    slot_connect_mod := rfl
    ringDepth_le := by norm_num [cfg]
    rInitial_len := by simp [vec]
    inner_rLatest_len := by simp [wit, vec]
    idInitial_len := by simp [vec]
    inner_idLatest_len := by simp [wit, vec] }

theorem short_comp_verified {c : List Nat} (hc : c.length ≤ 256) :
    V.CompVerified 0 c := by
  intro g _
  have : c.drop 256 = [] := List.drop_eq_nil_of_le hc
  rw [this]
  simp only [List.take_nil, List.getD_nil]
  unfold Specie.Machines.WorkSpec.groupBase; norm_num

theorem mk_sk (h hi c : Nat) : StepComponents V cfg (vec h) (wit h hi c) :=
  { ring_verified := short_comp_verified (by simp [wit, ringPis])
    ring_pis_len := by simp [wit, ringPis]
    slot_is_ring_pi := by simp [wit, ringPis]
    enteringQ_is_ring_q := by simp [wit, ringPis]
    qLatest_is_ring_qnew := by simp [wit, ringPis, vec]
    ring_preproc_pinned := by simp [wit, ringPis, cfg]
    bridge_verified := fun _ => short_comp_verified (by simp [wit])
    bridge_pis_len := fun _ => by simp [wit, cfg]
    bridge_width_covers := fun _ => by norm_num [cfg]
    aggRegIn_is_pi := fun _ => by
      simp only [wit, bridgeRegIn, airSlice, compPis_eq, List.drop_replicate, List.take_replicate]; norm_num
    aggNullIn_is_pi := fun _ => by
      simp only [wit, bridgeNullIn, airSlice, compPis_eq, List.drop_replicate, List.take_replicate]; norm_num
    aggRegOut_is_pi := fun _ => by
      simp only [wit, bridgeRegOut, airSlice, compPis_eq, List.drop_replicate, List.take_replicate]; norm_num
    aggNullOut_is_pi := fun _ => by
      simp only [wit, bridgeNullOut, airSlice, compPis_eq, List.drop_replicate, List.take_replicate]; norm_num
    bdIn_is_zero := fun _ => by
      simp only [wit, bridgeBdIn, airSlice, compPis_eq, List.drop_replicate, List.take_replicate]; norm_num
    bdOut_is_block_digest := fun _ => by
      simp only [wit, bridgeBdOut, airSlice, compPis_eq, List.drop_replicate, List.take_replicate]; norm_num }

theorem mk_sw (h hi c : Nat) : WorkComponents V cfg (wit h hi c) :=
  { work_verified := by
      intro g hg
      show ((workPis.drop 256).take 16).getD g 0 < Specie.Machines.WorkSpec.groupBase
      rw [workPis, List.drop_left' witA_pis_len,
        show (24 : Nat) = 16 + 8 from by norm_num, List.replicate_add, List.take_left'
          (by rw [List.length_replicate])]
      simp only [getD_zeros]
      unfold Specie.Machines.WorkSpec.groupBase; norm_num
    work_pis_len := by
      show workPis.length = 280
      exact workPis_len
    target_is_work_pi := by
      show (workPis.drop 0).take 256 = Specie.Block.NBitsGadget.Usable.witA.piBits
      rw [List.drop_zero, workPis, List.take_left' witA_pis_len]
    work_is_work_pi := by
      show (workPis.drop 256).take 16 = List.replicate 16 0
      rw [workPis, List.drop_left' witA_pis_len]
      rw [show (24 : Nat) = 16 + 8 from by norm_num, List.replicate_add, List.take_left']
      rw [List.length_replicate] }

theorem mk_sn (h hi c : Nat) : NBitsComponents V (wit h hi c) :=
  { constraints := Specie.Block.NBitsGadget.Usable.constraints_A
    lo_is_header := by rfl
    hi_is_header := by rfl
    target_welded := by rfl }

theorem weld_usable (h hi c : Nat) :
    Specie.Machines.PowSpec.targetOfNBits ((wit h hi c).nbitsLo + 65536 * (wit h hi c).nbitsHi)
      = some (beValue (airSlice V (wit h hi c).workP 0 256)) :=
  step_target_decodes (mk_sn h hi c) (mk_sw h hi c)

theorem weld_usable_value (h hi c : Nat) :
    Specie.Machines.PowSpec.targetOfNBits ((wit h hi c).nbitsLo + 65536 * (wit h hi c).nbitsHi) = some (2 ^ 232) := by
  have h1 := weld_usable h hi c
  rw [(mk_sw h hi c).target_is_work_pi,
    show (wit h hi c).targetBits = Specie.Block.NBitsGadget.Usable.witA.piBits from rfl,
    Specie.Block.NBitsGadget.Usable.target_A] at h1
  rw [h1, show (256 : Nat) ^ 29 = 2 ^ 232 from by
    rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul]]

theorem p_pos : 0 < Specie.Block.AggInterface.p := by norm_num [Specie.Block.AggInterface.p, Specie.Poseidon2.p]

theorem mk_sb (h hi c : Nat) : BlockComponents V cfg (wit h hi c) :=
  { classes_len := by simp [wit]
    sels_len := by simp [wit]
    classVkTags_len := by simp [cfg]
    classPreproc_len := by simp [cfg]
    classPreproc_widths := by
      intro c hc
      simp only [cfg, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h | h | h | h <;> (rw [h]; simp)
    sels_bool := by
      intro s hs
      simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with h | h | h | h <;> omega
    sels_sum_mod := by
      simp only [wit, List.sum_cons, List.sum_nil]
      exact Nat.mod_eq_of_lt (by norm_num [Specie.Block.AggInterface.p, Specie.Poseidon2.p])
    class_pis_len := by
      intro q hq
      simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h | h | h | h <;> (rw [h]; simp [blockPis, cfg])
    blockWrapLen_eq := by norm_num [cfg]
    blockAirLen_ge := by norm_num [cfg]
    selected_verified := by
      intro i pr _ hp
      have hlen : pr.length ≤ 256 := by
        simp only [wit, List.getElem?_cons_zero, List.getElem?_cons_succ] at hp
        match i, hp with
        | 0, hp | 1, hp | 2, hp | 3, hp => rw [← Option.some_inj.mp hp]; simp [blockPis]
        | (_ + 4), hp => simp at hp
      exact short_comp_verified hlen
    oldRoot_routed_mod := by
      intro j hj
      simp only [wit, oneHotAt, compPis_eq, id_eq, blockPis, List.map_cons, List.map_nil,
        List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil, getD_zeros,
        Nat.mul_zero, Nat.add_zero, Nat.zero_mod]
    bridgeDigest_in_air := fun _ => by norm_num [cfg]
    blockDigest_canon := by simp only [wit]; exact zeros_canon
    blockDigest_routed_mod := by
      intro _ j hj
      simp only [wit, oneHotAt, compPis_eq, id_eq, blockPis, List.map_cons, List.map_nil,
        List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil, getD_zeros,
        Nat.mul_zero, Nat.add_zero, Nat.zero_mod]
    preproc_pinned_mod := by
      intro k hk
      simp only [wit, oneHotPreproc, oneHotCanon, compPis_eq, id_eq, blockPis, cfg, List.map_cons,
        List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil,
        getD_zeros, Nat.mul_zero, Nat.add_zero]
    class_pis_canon := by
      intro q hq v hv
      simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h | h | h | h <;>
        (rw [h] at hv; simp only [compPis_eq, id_eq, blockPis, List.mem_replicate] at hv;
         rw [hv.2]; exact p_pos)
    oldRoot_canon := by
      intro v hv
      simp only [wit, List.mem_replicate] at hv
      rw [hv.2]; exact p_pos
    classPreproc_canon := by
      intro c hc v hv
      simp only [cfg, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h | h | h | h <;>
        (rw [h] at hv; simp only [List.mem_replicate] at hv; rw [hv.2]; exact p_pos) }


theorem powLayout_usable : PowLayoutOk cfg := by
  refine ⟨by norm_num [cfg], by norm_num [cfg], by norm_num [cfg], by norm_num [cfg],
    by norm_num [cfg], by norm_num [cfg], ?_⟩
  intro j _
  norm_num [cfg]

theorem mk_pw (h hi c : Nat) : PowWordsComponents V cfg (vec h) (wit h hi c) := by
  have hpw : (wit h hi c).powWords
      = (List.range 108).map
          (fun i => if i = 0 then Specie.Machines.PowSpec.DOM_POW else if i = 38 then 7681 else 0) :=
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpw]; norm_num [cfg]
  · rw [hpw, getD_rangeMap 108 _ 0 (by norm_num)]
    norm_num [cfg]
  · intro j hj
    have hj' : j < 108 := by simp only [cfg] at hj; omega
    rw [hpw, getD_rangeMap 108 _ j hj']
    split_ifs <;> norm_num [cfg, Specie.Machines.PowSpec.DOM_POW, Specie.Block.AggInterface.p, Specie.Poseidon2.p]
  · intro j h1 h2
    simp only [cfg] at h1 h2
    rw [hpw, getD_rangeMap 108 _ j h2, if_neg (show ¬(j = 0) by omega),
      if_neg (show ¬(j = 38) by omega)]
  · rw [hpw, show cfg.pwOffNBits = 37 from rfl, getD_rangeMap 108 _ 37 (by norm_num)]
    norm_num [wit]
  · rw [hpw, show cfg.pwOffNBits + 1 = 38 from rfl, getD_rangeMap 108 _ 38 (by norm_num)]
    norm_num [wit]
  · intro k hk
    rw [hpw, show cfg.pwOffHashPrev = 3 from rfl, getD_rangeMap 108 _ (3 + k) (by omega),
      if_neg (show ¬(3 + k = 0) by omega), if_neg (show ¬(3 + k = 38) by omega)]
    exact (getD_zeros 16 k).symm
  · intro i hi'
    rw [hpw, show cfg.pwOffStateRoot = 41 from rfl, getD_rangeMap 108 _ (41 + i) (by omega),
      if_neg (show ¬(41 + i = 0) by omega), if_neg (show ¬(41 + i = 38) by omega)]
    exact (getD_zeros 12 i).symm
  · intro i hi'
    rw [hpw, show cfg.pwOffRingRoot = 59 from rfl, getD_rangeMap 108 _ (59 + i) (by omega),
      if_neg (show ¬(59 + i = 0) by omega), if_neg (show ¬(59 + i = 38) by omega)]
    exact (getD_zeros 12 i).symm
  · norm_num [cfg, vec]


theorem bridge_offsets_not_witnessed (h hi c : Nat) :
    bridgeRegOut V (wit h hi c).bridgeP = bridgeBdIn V (wit h hi c).bridgeP := by
  simp only [wit, bridgeRegOut, bridgeBdIn, airSlice, compPis_eq, List.drop_replicate,
    List.take_replicate]
  norm_num


theorem histOps_usable : HistOpsSemantics cfg :=
  histOpsSemantics_of_run (node := fun _ _ => List.replicate 12 0) rfl rfl

theorem hist_exit_usable {F : Specie.History.Frontier (List Nat)}
    (hR : FrontierRepL F (wit 1 1 0).enteringPeaks (bitsVal ((wit 1 1 0).heightBits.take 24))) :
    ∃ G, Specie.History.append cfg.nodeOf F (wit 1 1 0).histLeafH = some G
      ∧ FrontierRepL G (vec 1).histPeaks (bitsVal ((wit 1 1 0).heightBits.take 24) + 1) :=
  hist_exit_is_model_append
    (mk_sc (h := 1) (hi := 1) (c := 0) (Or.inl rfl)
      (by simp [vec, Specie.Block.AggInterface.p, Specie.Poseidon2.p])
      (by simp [bitsOf, bitsVal, bitsVal_zeros, vec]))
    histOps_usable rfl hR

def bridgeFixture : List Nat :=
  List.replicate 12 1 ++ List.replicate 12 2 ++ List.replicate 12 3
    ++ List.replicate 12 4 ++ List.replicate 12 5 ++ List.replicate 12 6

theorem bridgeFixture_len : bridgeFixture.length = 72 := by
  simp [bridgeFixture]

theorem fixture_slices_are_distinct :
    bridgeRegIn V bridgeFixture = List.replicate 12 1
    ∧ bridgeNullIn V bridgeFixture = List.replicate 12 2
    ∧ bridgeBdIn V bridgeFixture = List.replicate 12 3
    ∧ bridgeRegOut V bridgeFixture = List.replicate 12 4
    ∧ bridgeNullOut V bridgeFixture = List.replicate 12 5
    ∧ bridgeBdOut V bridgeFixture = List.replicate 12 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [bridgeRegIn, bridgeNullIn, bridgeBdIn, bridgeRegOut, bridgeNullOut, bridgeBdOut,
      airSlice, compPis_eq, bridgeFixture] <;> decide

theorem fixture_refutes_the_aliasing :
    bridgeRegOut V bridgeFixture ≠ bridgeBdIn V bridgeFixture := by
  obtain ⟨-, -, h24, h36, -, -⟩ := fixture_slices_are_distinct
  rw [h24, h36]
  decide

theorem block_binding_usable (h hi c : Nat) :
    ∃ (i : Nat) (pr : V.Comp),
      (wit h hi c).sels[i]? = some 1 ∧ (wit h hi c).classProofs[i]? = some pr
      ∧ V.CompVerified (cfg.classVkTags.getD i 0) pr
      ∧ (∀ j, j < 12 → (wit h hi c).oldRoot.getD j 0 = (V.compPis pr).getD j 0)
      ∧ (∀ k, k < 8 → (V.compPis pr).getD (cfg.blockAirLen + k) 0
            = (cfg.classPreproc.getD i []).getD k 0)
      ∧ (cfg.bridgeEnabled = true → ∀ j, j < 12 →
            (wit h hi c).blockDigest.getD j 0 = (V.compPis pr).getD (cfg.bridgeDigestOff + j) 0) :=
  selected_block_binding (mk_sb h hi c)

theorem accepted_of_wf {v : AggPIs} (h : WF v) : Accepted V cfg (tipOf v) v := by
  refine ⟨trivial, trivial, h, ?_, fun _ => trivial⟩
  obtain ⟨-, hv⟩ := h
  refine ⟨?_, rfl, ?_, rfl, rfl, rfl⟩
  · rw [hv]; rfl
  · rw [hv]; rfl

theorem wf_two : WF (vec 2) := ⟨Or.inr rfl, rfl⟩

theorem accepted_two : Accepted V cfg (tipOf (vec 2)) (vec 2) := accepted_of_wf wf_two

theorem soundness : Soundness V cfg := by
  refine ⟨fun _ _ hacc => hacc.2.2.1, ?_, ?_⟩
  · intro agg hver
    obtain ⟨hh, hv⟩ := hver
    rcases hh with h1 | h2
    · refine ⟨wit 1 1 0, ?_, ?_, ?_, ?_, mk_sn 1 1 0, ?_, by simp [wit]⟩
      · rw [pisOf_eq, hv, h1]
        exact mk_sc (Or.inl rfl) (by simp [vec, Specie.Block.AggInterface.p, Specie.Poseidon2.p])
          (by simp [bitsOf, bitsVal, bitsVal_zeros, vec])
      · rw [pisOf_eq, hv, h1]; exact mk_sk 1 1 0
      · exact mk_sw 1 1 0
      · exact mk_sb 1 1 0
      · rw [pisOf_eq, hv, h1]; exact mk_pw 1 1 0
    · refine ⟨wit 2 1 1, ?_, ?_, ?_, ?_, mk_sn 2 1 1, ?_,
        fun _ => ⟨vec 1, ⟨Or.inl rfl, rfl⟩, by simp [wit]⟩⟩
      · rw [pisOf_eq, hv, h2]
        exact mk_sc (Or.inr rfl) (by simp [vec, Specie.Block.AggInterface.p, Specie.Poseidon2.p])
          (by simp [bitsOf, bitsVal, bitsVal_zeros, vec])
      · rw [pisOf_eq, hv, h2]; exact mk_sk 2 1 1
      · exact mk_sw 2 1 1
      · exact mk_sb 2 1 1
      · rw [pisOf_eq, hv, h2]; exact mk_pw 2 1 1
  · intro _ agg hver
    rcases hver.1 with h | h <;> (unfold HeightBounded; rw [pisOf_eq, h]) <;> norm_num

theorem base_content :
    ∃ (base : V.Proof) (wb : StepWitness V),
      V.InnerVerified cfg.vkTag base
      ∧ VPath V cfg (vec 2) base
      ∧ StepConstraints V cfg (V.pisOf base) wb
      ∧ StepComponents V cfg (V.pisOf base) wb
      ∧ WorkComponents V cfg wb
      ∧ BlockComponents V cfg wb
      ∧ NBitsComponents V wb
      ∧ wb.cond = 0
      ∧ (V.pisOf base).height = 1
      ∧ wb.oldRoot = cfg.genesisRoot
      ∧ wb.hashPrev = cfg.genesisId
      ∧ effEntering wb.cond wb.inner.cum = List.replicate 16 0
      ∧ (cfg.bridgeEnabled = true → wb.aggRegIn = cfg.regGenesis)
      ∧ (cfg.bridgeEnabled = true → wb.aggNullIn = cfg.nullGenesis)
      ∧ (wb.enteringPeaks.getD 0 [] = cfg.histLeafOf (V.pisOf base).idInitial
          ∧ ∀ s, 0 < s → s < 24 → wb.enteringPeaks.getD s [] = List.replicate 12 0) :=
  base_facts soundness rfl (tipOf (vec 2)) (vec 2) accepted_two

theorem work24_range : Work24Range V cfg :=
  { work_groups_bounded := by
      intro w SW g hg
      rw [← SW.work_is_work_pi]
      exact SW.work_verified g hg }

theorem base_cum_usable :
    ∃ (base : V.Proof) (wb : StepWitness V),
      V.InnerVerified cfg.vkTag base
      ∧ VPath V cfg (vec 2) base
      ∧ StepConstraints V cfg (V.pisOf base) wb
      ∧ WorkComponents V cfg wb
      ∧ NBitsComponents V wb
      ∧ wb.cond = 0
      ∧ Specie.Machines.WorkSpec.ofGroups (V.pisOf base).cum = Specie.Machines.WorkSpec.ofGroups wb.workGroups :=
  base_cum_is_block_work soundness work24_range rfl (tipOf (vec 2)) (vec 2) accepted_two

theorem link_cum_usable :
    Specie.Machines.WorkSpec.ofGroups (V.pisOf (vec 2)).cum
      = Specie.Machines.WorkSpec.ofGroups (wit 2 1 1).inner.cum + Specie.Machines.WorkSpec.ofGroups (wit 2 1 1).workGroups :=
  link_cum_advance soundness work24_range
    (by
      rw [pisOf_eq]
      refine mk_sc (Or.inr rfl) ?_ ?_
      · simp [vec, Specie.Block.AggInterface.p, Specie.Poseidon2.p]
      · simp [bitsOf, bitsVal, bitsVal_zeros, vec])
    (a' := vec 1) (mk_sw 2 1 1) (by simp [wit]) (by rw [pisOf_eq]; rfl) ⟨Or.inl rfl, rfl⟩

theorem base_weld_usable :
    ∃ (base : V.Proof) (wb : StepWitness V),
      V.InnerVerified cfg.vkTag base
      ∧ VPath V cfg (vec 2) base
      ∧ StepConstraints V cfg (V.pisOf base) wb
      ∧ StepComponents V cfg (V.pisOf base) wb
      ∧ WorkComponents V cfg wb
      ∧ BlockComponents V cfg wb
      ∧ NBitsComponents V wb
      ∧ wb.cond = 0
      ∧ Specie.Machines.PowSpec.targetOfNBits (wb.nbitsLo + 65536 * wb.nbitsHi)
          = some (beValue (airSlice V wb.workP 0 256)) :=
  base_target_decodes soundness rfl (tipOf (vec 2)) (vec 2) accepted_two

end Usable


theorem powWords_of_verified {V : ProofSystem} {cfg : Config} (S : Soundness V cfg)
    (R : ProductionPowLayout cfg) (agg : V.Proof) (hver : V.InnerVerified cfg.vkTag agg) :
    ∃ (w : StepWitness V) (h : Specie.Machines.PowSpec.RawHeader),
      PowWordsComponents V cfg (V.pisOf agg) w
      ∧ Specie.Machines.PowSpec.DomainOk w.powWords
      ∧ Specie.Machines.PowSpec.decodeHeader w.powWords = some h
      ∧ Specie.Machines.PowSpec.HeaderWF h
      ∧ Specie.Machines.PowSpec.powLimbs h = w.powWords
      ∧ cfg.powIdOf w.powWords = (V.pisOf agg).idLatest := by
  obtain ⟨w, -, -, -, -, -, SP, -⟩ := S.descend agg hver
  obtain ⟨h, hd, hwf, hrec⟩ := powWords_decodes SP R
  exact ⟨w, h, SP, domainOk_of_powWords SP R, hd, hwf, hrec, SP.id_combined⟩

/-- The header limb vector of an accepted aggregate decodes and hashes to the accepted tip id. -/
theorem powWords_of_accepted {V : ProofSystem} {cfg : Config} (S : Soundness V cfg)
    (R : ProductionPowLayout cfg) {tip : TipValues} {agg : V.Proof}
    (hacc : Accepted V cfg tip agg) :
    ∃ (w : StepWitness V) (h : Specie.Machines.PowSpec.RawHeader),
      PowWordsComponents V cfg (V.pisOf agg) w
      ∧ Specie.Machines.PowSpec.DomainOk w.powWords
      ∧ Specie.Machines.PowSpec.decodeHeader w.powWords = some h
      ∧ Specie.Machines.PowSpec.HeaderWF h
      ∧ Specie.Machines.PowSpec.powLimbs h = w.powWords
      ∧ cfg.powIdOf w.powWords = tip.id := by
  obtain ⟨w, h, SP, D, hd, hwf, hrec, hid⟩ :=
    powWords_of_verified S R agg (S.verified_of_accepted tip agg hacc)
  exact ⟨w, h, SP, D, hd, hwf, hrec, by rw [hid]; exact hacc.2.2.2.1.2.2.2.1⟩

/-- Equal accepted ids give the same header vector, or a Blake3 collision. -/
theorem powWords_same_or_blake3_collision {V : ProofSystem} {cfg : Config} (S : Soundness V cfg)
    (R : ProductionPowLayout cfg) (I : PowIdIdentified cfg) {tip : TipValues} {agg₁ agg₂ : V.Proof}
    (h₁ : Accepted V cfg tip agg₁) (h₂ : Accepted V cfg tip agg₂) :
    ∃ w₁ w₂ : StepWitness V,
      PowWordsComponents V cfg (V.pisOf agg₁) w₁
      ∧ PowWordsComponents V cfg (V.pisOf agg₂) w₂
      ∧ (w₁.powWords = w₂.powWords
          ∨ ∃ p₁ p₂, p₁ ≠ p₂
              ∧ Specie.Machines.Blake3.blake3Chunk p₁ = Specie.Machines.Blake3.blake3Chunk p₂) := by
  obtain ⟨w₁, -, P₁, D₁, -, -, -, hid₁⟩ := powWords_of_accepted S R h₁
  obtain ⟨w₂, -, P₂, D₂, -, -, -, hid₂⟩ := powWords_of_accepted S R h₂
  refine ⟨w₁, w₂, P₁, P₂, ?_⟩
  by_cases he : w₁.powWords = w₂.powWords
  · exact Or.inl he
  · exact Or.inr (blake3_collision_of_powId_eq I D₁ D₂ he (by rw [hid₁, hid₂]))


theorem usable_not_productionPowLayout : ¬ Specie.Block.AggInterface.ProductionPowLayout Usable.cfg := by
  intro R
  have h := R.bounds 1 (by omega) (by omega)
  have hsc : Specie.Machines.PowSpec.limbBoundAt 1 = 65536 := by
    refine Specie.Machines.PowSpec.limbBoundAt_scalar 1 ?_
    unfold Specie.Machines.PowSpec.PW_OFF_STATEROOT Specie.Machines.PowSpec.PW_OFF_RINGROOT Specie.Machines.PowSpec.PW_OFF_BRIDGEROOT
    omega
  rw [show Usable.cfg.limbBound 1 = Specie.Block.AggInterface.p from rfl, hsc] at h
  unfold Specie.Block.AggInterface.p Specie.Poseidon2.p at h
  omega

theorem usable_productionPowOffsets : Specie.Block.AggInterface.ProductionPowOffsets Usable.cfg :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The production limb-bound table: the 16-bit table except position 0, which holds a domain tag. -/
def prodPowLimbBound (j : Nat) : Nat := if j = 0 then Specie.Block.AggInterface.p else Specie.Machines.PowSpec.limbBoundAt j

def prodLayoutCfg : Specie.Block.AggInterface.Config := { Usable.cfg with limbBound := prodPowLimbBound }

theorem prodLayoutCfg_productionPowLayout : Specie.Block.AggInterface.ProductionPowLayout prodLayoutCfg where
  slots := rfl
  meaningful := rfl
  dom := rfl
  bounds := by
    intro j h1 _
    show prodPowLimbBound j = Specie.Machines.PowSpec.limbBoundAt j
    unfold prodPowLimbBound
    rw [if_neg (by omega)]

theorem prodLayoutCfg_powLayoutOk : Specie.Block.AggInterface.PowLayoutOk prodLayoutCfg where
  meaningful_le := by norm_num [prodLayoutCfg, Usable.cfg]
  dom_fits := by norm_num [prodLayoutCfg, Usable.cfg]
  hashPrev_fits := by norm_num [prodLayoutCfg, Usable.cfg]
  nbits_fits := by norm_num [prodLayoutCfg, Usable.cfg]
  stateRoot_fits := by norm_num [prodLayoutCfg, Usable.cfg]
  ringRoot_fits := by norm_num [prodLayoutCfg, Usable.cfg]
  bound_le_p := by
    intro j _
    show prodPowLimbBound j ≤ Specie.Block.AggInterface.p
    unfold prodPowLimbBound Specie.Machines.PowSpec.limbBoundAt Specie.Block.AggInterface.p Specie.Poseidon2.p Specie.Machines.PowSpec.ORDER
    split_ifs <;> omega


end Specie.Block.AggDescent