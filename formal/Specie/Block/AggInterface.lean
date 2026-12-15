import Specie.Machines.WorkSpec
import Specie.Machines.Poseidon2Spec
import Specie.Block.NBitsGadget
import Specie.Block.HistoryAccumulator
import Specie.Block.HistoryConcrete
import Specie.Machines.GetDLemmas

/-!
Aggregate acceptance, the trusted soundness interfaces, and the step constraints.
Three layers are kept separate so no conclusion is smuggled in as a definition:
(1) `Accepted` is defined from the verifier's own checks: the proof system's verdict plus the ABI's
public-input bindings. It says nothing about a history existing.
(2) `Soundness` names the trusted proof-system interfaces. They are supplied, never proved here.
(3) `StepConstraints` is a hand-written model of what the classed fold builder emits for one step.
Nothing application-level is derived from the proof system here; height descent is in `AggDescent`.
Everything is conditional on the circuit-model correspondence: nothing mechanizes the claim that
the production builder emits exactly these constraints. The module also derives the one-hot,
accumulator, history-append and header-decoding facts that the later modules consume.
-/

set_option autoImplicit false

namespace Specie.Block.AggInterface

open Specie.Block.NBitsGadget (bitsVal bitsVal_split bitsVal_lt bitsVal_take_eq_mod bitsVal_append
  two_pow_lt_p beValue byteOf beBits NBitsWitness NBitsConstraints nbitsOf decode_correct)

/-- KoalaBear's modulus, reused from the Poseidon2 module. -/
abbrev p : Nat := Specie.Poseidon2.p

theorem p_eq : p = 2130706433 := rfl


/-- The pinned verification configuration. -/
structure Config where
  historyEnabled : Bool
  ringDepth : Nat
  vkTag : Nat
  genesisRoot : List Nat
  genesisId : List Nat
  ringVkTag : Nat
  classVkTags : List Nat
  blockAirLen : Nat
  blockWrapLen : Nat
  classPreproc : List (List Nat)
  workVkTag : Nat
  ringPreproc : List Nat
  bridgeEnabled : Bool
  bridgeVkTag : Nat
  bridgeWrapLen : Nat
  bridgeDigestOff : Nat
  histLeafOf : List Nat → List Nat
  histAppendOf : List (List Nat) → List Nat → List Nat → List (List Nat)
  bridgeRootOf : List Nat → List Nat → List Nat → List Nat
  nodeOf : List Nat → List Nat → List Nat
  powWordsLen : Nat
  powMeaningful : Nat
  domPow : Nat
  limbBound : Nat → Nat
  pwOffHashPrev : Nat
  pwOffNBits : Nat
  pwOffStateRoot : Nat
  pwOffRingRoot : Nat
  powIdOf : List Nat → List Nat
  regGenesis : List Nat
  nullGenesis : List Nat
  qGenesis : List Nat


/-- The public-input values of one aggregate, as canonical naturals. -/
structure AggPIs where
  height : Nat
  cum : List Nat
  rInitial : List Nat
  rLatest : List Nat
  idInitial : List Nat
  idLatest : List Nat
  qInitial : List Nat
  qLatest : List Nat
  regInitial : List Nat
  regLatest : List Nat
  nullInitial : List Nat
  nullLatest : List Nat
  histPeaks : List (List Nat)

/-- The tip values the caller binds the aggregate against. -/
structure TipValues where
  stateRoot : List Nat
  id : List Nat
  cumWork : List Nat
  height : Nat

/-- The abstract proof system: the plonky2 primitives this corpus does not model. -/
structure ProofSystem where
  Proof : Type
  DecodeOk : Nat → Proof → Prop
  CyclicVdBound : Nat → Proof → Prop
  VerifyOk : Nat → Proof → Prop
  InnerVerified : Nat → Proof → Prop
  HistLayoutOk : Config → Proof → Prop
  pisOf : Proof → AggPIs
  Comp : Type
  CompVerified : Nat → Comp → Prop
  compPis : Comp → List Nat

/-- The ABI's public-input bindings between the tip values and the aggregate's inputs. -/
def PiBindingsOk (cfg : Config) (tip : TipValues) (pis : AggPIs) : Prop :=
  pis.rInitial = cfg.genesisRoot
  ∧ pis.rLatest = tip.stateRoot
  ∧ pis.idInitial = cfg.genesisId
  ∧ pis.idLatest = tip.id
  ∧ pis.cum = tip.cumWork
  ∧ pis.height = tip.height

/-- Acceptance: the proof verifies under the baked key and its public inputs match the tip. -/
def Accepted (V : ProofSystem) (cfg : Config) (tip : TipValues) (agg : V.Proof) : Prop :=
  V.DecodeOk cfg.vkTag agg
  ∧ V.CyclicVdBound cfg.vkTag agg
  ∧ V.VerifyOk cfg.vkTag agg
  ∧ PiBindingsOk cfg tip (V.pisOf agg)
  ∧ (cfg.historyEnabled = true → V.HistLayoutOk cfg agg)

/-- Acceptance pins the tip height to the aggregate's height public input. -/
theorem height_of_accepted {V : ProofSystem} {cfg : Config} {tip : TipValues} {agg : V.Proof}
    (h : Accepted V cfg tip agg) : (V.pisOf agg).height = tip.height :=
  h.2.2.2.1.2.2.2.2.2


/-- The circuit's mux: cond * x + (1 - cond) * y over the naturals. -/
def sel (cond x y : Nat) : Nat := cond * x + (1 - cond) * y

/-- The mux applied limb by limb. -/
def selList (cond : Nat) (xs ys : List Nat) : List Nat := List.zipWith (sel cond) xs ys

/-- At a disabled condition the mux selects the initial side. -/
theorem selList_zero : ∀ {xs ys : List Nat}, xs.length = ys.length →
    selList 0 xs ys = ys := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys with
    | nil => rfl
    | cons b bs => simp at h
  | cons a as ih =>
    intro ys h
    cases ys with
    | nil => simp at h
    | cons b bs =>
      simp only [selList, List.zipWith_cons_cons, List.cons.injEq]
      refine ⟨by simp [sel], ?_⟩
      exact ih (by simpa using h)

/-- At an enabled condition the mux selects the predecessor's latest side. -/
theorem selList_one : ∀ {xs ys : List Nat}, xs.length = ys.length →
    selList 1 xs ys = xs := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys with
    | nil => rfl
    | cons b bs => simp at h
  | cons a as ih =>
    intro ys h
    cases ys with
    | nil => simp at h
    | cons b bs =>
      simp only [selList, List.zipWith_cons_cons, List.cons.injEq]
      refine ⟨by simp [sel], ?_⟩
      exact ih (by simpa using h)




/-- The mux as the circuit's field arithmetic leaves it, reduced mod p. -/
def selModList (cond : Nat) (xs ys : List Nat) : List Nat :=
  List.zipWith (fun x y => sel cond x y % p) xs ys

/-- A boolean selector picks one canonical representative. -/
theorem sel_zero (x y : Nat) : sel 0 x y = y := by simp [sel]

theorem sel_one (x y : Nat) : sel 1 x y = x := by simp [sel]

theorem selMod_eq_sel {cond x y : Nat} (hc : cond = 0 ∨ cond = 1) (hx : x < p) (hy : y < p) :
    sel cond x y % p = sel cond x y := by
  rcases hc with h | h <;> subst h
  · rw [sel_zero]; exact Nat.mod_eq_of_lt hy
  · rw [sel_one]; exact Nat.mod_eq_of_lt hx

theorem selModList_eq_selList {cond : Nat} (hc : cond = 0 ∨ cond = 1) :
    ∀ {xs ys : List Nat}, (∀ v ∈ xs, v < p) → (∀ v ∈ ys, v < p) →
      selModList cond xs ys = selList cond xs ys := by
  intro xs
  induction xs with
  | nil => intro ys _ _; rfl
  | cons a as ih =>
    intro ys hx hy
    cases ys with
    | nil => rfl
    | cons b bs =>
      simp only [selModList, selList, List.zipWith_cons_cons, List.cons.injEq]
      refine ⟨selMod_eq_sel hc (hx a (by simp)) (hy b (by simp)), ?_⟩
      exact ih (fun v hv => hx v (by simp [hv])) (fun v hv => hy v (by simp [hv]))


/-- The witness values one step's constraints and component evidence are stated over. -/
structure StepWitness (V : ProofSystem) where
  inner : AggPIs
  oldRoot : List Nat
  hashPrev : List Nat
  enteringQ : List Nat
  slot : List Nat
  heightBits : List Nat
  workGroups : List Nat
  targetBits : List Nat
  nbitsLo : Nat
  nbitsHi : Nat
  cond : Nat
  ringP : V.Comp
  workP : V.Comp
  classProofs : List V.Comp
  sels : List Nat
  aggRegIn : List Nat
  aggNullIn : List Nat
  aggRegOut : List Nat
  aggNullOut : List Nat
  bridgeP : V.Comp
  blockDigest : List Nat
  histCarry : Nat → Nat
  enteringPeaks : List (List Nat)
  histLeaf0 : List Nat
  histLeafH : List Nat
  bridgeRootHdr : List Nat
  accBits : Nat → List Nat
  accCarry : Nat → Nat
  powWords : List Nat
  nbits : NBitsWitness

/-- One step's emitted constraints, over canonical naturals. -/
structure StepConstraints (V : ProofSystem) (cfg : Config) (cur : AggPIs) (w : StepWitness V) : Prop where
  cond_bool : w.cond = 0 ∨ w.cond = 1
  height_field : cur.height = (w.cond * w.inner.height + 1) % p
  r_initial_threaded : cur.rInitial = w.inner.rInitial
  id_initial_threaded : cur.idInitial = w.inner.idInitial
  cum_len : cur.cum.length = 16
  cum_bounded : ∀ g ∈ cur.cum, g < Specie.Machines.WorkSpec.groupBase
  inner_cum_len : w.inner.cum.length = 16
  acc_bits_len : ∀ g, g < 16 → (w.accBits g).length = 17
  acc_bits_bool : ∀ g, g < 16 → ∀ b ∈ w.accBits g, b = 0 ∨ b = 1
  acc_split_mod : ∀ g, g < 16 →
    bitsVal (w.accBits g) % p
      = (w.cond * (w.inner.cum.getD g 0) + w.workGroups.getD g 0 + w.accCarry g) % p
  acc_out_mod : ∀ g, g < 16 → cur.cum.getD g 0 = bitsVal ((w.accBits g).take 16) % p
  acc_carry_step : ∀ g, g < 16 → w.accCarry (g + 1) = (w.accBits g).getD 16 0
  reg_initial_pinned : cfg.bridgeEnabled = true → cur.regInitial = cfg.regGenesis
  null_initial_pinned : cfg.bridgeEnabled = true → cur.nullInitial = cfg.nullGenesis
  reg_entering_mod : cfg.bridgeEnabled = true →
    selModList w.cond w.inner.regLatest cur.regInitial = w.aggRegIn
  null_entering_mod : cfg.bridgeEnabled = true →
    selModList w.cond w.inner.nullLatest cur.nullInitial = w.aggNullIn
  regLatest_is_agg_out : cfg.bridgeEnabled = true → cur.regLatest = w.aggRegOut
  nullLatest_is_agg_out : cfg.bridgeEnabled = true → cur.nullLatest = w.aggNullOut
  regInitial_len : cur.regInitial.length = 12
  inner_regLatest_len : w.inner.regLatest.length = 12
  nullInitial_len : cur.nullInitial.length = 12
  inner_nullLatest_len : w.inner.nullLatest.length = 12
  regInitial_canon : ∀ v ∈ cur.regInitial, v < p
  inner_regLatest_canon : ∀ v ∈ w.inner.regLatest, v < p
  nullInitial_canon : ∀ v ∈ cur.nullInitial, v < p
  inner_nullLatest_canon : ∀ v ∈ w.inner.nullLatest, v < p
  peaks_len : cur.histPeaks.length = 24
  inner_peaks_len : w.inner.histPeaks.length = 24
  entering_peaks_len : w.enteringPeaks.length = 24
  f1_slot0 : w.histLeaf0.length = 12
  hist_carry_init : cfg.historyEnabled = true → w.histCarry 0 = 1
  hist_carry_step : cfg.historyEnabled = true → ∀ i, i < 24 →
    w.histCarry (i + 1) = w.histCarry i * w.heightBits.getD i 0
  hist_carry_final : cfg.historyEnabled = true → w.histCarry 24 = 0
  peaks_entering_mod : cfg.historyEnabled = true → ∀ s, s < 24 →
    selModList w.cond (w.inner.histPeaks.getD s [])
      (if s = 0 then w.histLeaf0 else List.replicate 12 0) = w.enteringPeaks.getD s []
  peaks_slot_len : ∀ s, s < 24 → (w.inner.histPeaks.getD s []).length = 12
  histLeaf0_is_leaf : cfg.historyEnabled = true → w.histLeaf0 = cfg.histLeafOf cur.idInitial
  histLeafH_is_leaf : cfg.historyEnabled = true → w.histLeafH = cfg.histLeafOf cur.idLatest
  peaks_exit_is_append : cfg.historyEnabled = true →
    cur.histPeaks = cfg.histAppendOf w.enteringPeaks (w.heightBits.take 24) w.histLeafH
  bridgeRoot_is_bridgeRootOf : cfg.bridgeEnabled = true →
    w.bridgeRootHdr = cfg.bridgeRootOf cur.regLatest cur.nullLatest w.blockDigest
  peaks_slot_canon : ∀ s, s < 24 → ∀ v ∈ w.inner.histPeaks.getD s [], v < p
  histLeaf0_canon : ∀ v ∈ w.histLeaf0, v < p
  acc_carry_zero : w.accCarry 0 = 0
  acc_carry_final : w.accCarry 16 = 0
  work_groups_len : w.workGroups.length = 16
  root_select_mod : selModList w.cond w.inner.rLatest cur.rInitial = w.oldRoot
  id_select_mod : selModList w.cond w.inner.idLatest cur.idInitial = w.hashPrev
  rInitial_canon : ∀ v ∈ cur.rInitial, v < p
  inner_rLatest_canon : ∀ v ∈ w.inner.rLatest, v < p
  idInitial_canon : ∀ v ∈ cur.idInitial, v < p
  inner_idLatest_canon : ∀ v ∈ w.inner.idLatest, v < p
  q_initial_threaded : cur.qInitial = w.inner.qInitial
  q_select_mod : selModList w.cond w.inner.qLatest cur.qInitial = w.enteringQ
  qInitial_canon : ∀ v ∈ cur.qInitial, v < p
  inner_qLatest_canon : ∀ v ∈ w.inner.qLatest, v < p
  qInitial_len : cur.qInitial.length = 12
  inner_qLatest_len : w.inner.qLatest.length = 12
  q_genesis_pinned : cur.qInitial = cfg.qGenesis
  reg_initial_threaded : cfg.bridgeEnabled = true → cur.regInitial = w.inner.regInitial
  null_initial_threaded : cfg.bridgeEnabled = true → cur.nullInitial = w.inner.nullInitial
  heightBits_bool : ∀ b ∈ w.heightBits, b ≤ 1
  heightBits_len : w.heightBits.length = 31
  height_recon : bitsVal w.heightBits = cur.height
  slot_connect_mod : w.slot = [bitsVal (w.heightBits.take cfg.ringDepth) % p]
  ringDepth_le : cfg.ringDepth ≤ 24
  rInitial_len : cur.rInitial.length = 12
  inner_rLatest_len : w.inner.rLatest.length = 12
  idInitial_len : cur.idInitial.length = 16
  inner_idLatest_len : w.inner.idLatest.length = 16


def airSlice (V : ProofSystem) (p : V.Comp) (off len : Nat) : List Nat :=
  ((V.compPis p).drop off).take len


def bridgeRegIn (V : ProofSystem) (c : V.Comp) : List Nat := airSlice V c 0 12
def bridgeNullIn (V : ProofSystem) (c : V.Comp) : List Nat := airSlice V c 12 12
def bridgeBdIn (V : ProofSystem) (c : V.Comp) : List Nat := airSlice V c 24 12
def bridgeRegOut (V : ProofSystem) (c : V.Comp) : List Nat := airSlice V c 36 12
def bridgeNullOut (V : ProofSystem) (c : V.Comp) : List Nat := airSlice V c 48 12
def bridgeBdOut (V : ProofSystem) (c : V.Comp) : List Nat := airSlice V c 60 12

/-- The component evidence at one step for the ring wrap. -/
structure StepComponents (V : ProofSystem) (cfg : Config) (cur : AggPIs) (w : StepWitness V) : Prop where
  ring_verified : V.CompVerified cfg.ringVkTag w.ringP
  ring_pis_len : (V.compPis w.ringP).length = 57
  slot_is_ring_pi : ((V.compPis w.ringP).drop 48).take 1 = w.slot
  enteringQ_is_ring_q : ((V.compPis w.ringP).drop 24).take 12 = w.enteringQ
  qLatest_is_ring_qnew : ((V.compPis w.ringP).drop 36).take 12 = cur.qLatest
  ring_preproc_pinned : (V.compPis w.ringP).drop 49 = cfg.ringPreproc
  bridge_verified : cfg.bridgeEnabled = true → V.CompVerified cfg.bridgeVkTag w.bridgeP
  bridge_pis_len : cfg.bridgeEnabled = true → (V.compPis w.bridgeP).length = cfg.bridgeWrapLen
  bridge_width_covers : cfg.bridgeEnabled = true → 72 ≤ cfg.bridgeWrapLen
  aggRegIn_is_pi : cfg.bridgeEnabled = true → bridgeRegIn V w.bridgeP = w.aggRegIn
  aggNullIn_is_pi : cfg.bridgeEnabled = true → bridgeNullIn V w.bridgeP = w.aggNullIn
  aggRegOut_is_pi : cfg.bridgeEnabled = true → bridgeRegOut V w.bridgeP = w.aggRegOut
  aggNullOut_is_pi : cfg.bridgeEnabled = true → bridgeNullOut V w.bridgeP = w.aggNullOut
  bdIn_is_zero : cfg.bridgeEnabled = true → bridgeBdIn V w.bridgeP = List.replicate 12 0
  bdOut_is_block_digest : cfg.bridgeEnabled = true → bridgeBdOut V w.bridgeP = w.blockDigest



/-- The component evidence for the work24 wrap. -/
structure WorkComponents (V : ProofSystem) (cfg : Config) (w : StepWitness V) : Prop where
  work_verified : V.CompVerified cfg.workVkTag w.workP
  work_pis_len : (V.compPis w.workP).length = 280
  target_is_work_pi : airSlice V w.workP 0 256 = w.targetBits
  work_is_work_pi : airSlice V w.workP 256 16 = w.workGroups


def oneHotAt (V : ProofSystem) (sels : List Nat) (ps : List V.Comp) (idx : Nat) : Nat :=
  (List.zipWith (· * ·) sels (ps.map (fun p => (V.compPis p).getD idx 0))).sum

def oneHotPreproc (V : ProofSystem) (sels : List Nat) (ps : List V.Comp) (airLen k : Nat) : Nat :=
  (List.zipWith (· * ·) sels (ps.map (fun p => (V.compPis p).getD (airLen + k) 0))).sum

def oneHotCanon (sels : List Nat) (cs : List (List Nat)) (k : Nat) : Nat :=
  (List.zipWith (· * ·) sels (cs.map (fun c => c.getD k 0))).sum


theorem all_zero_of_sum_zero : ∀ {l : List Nat}, l.sum = 0 → ∀ x ∈ l, x = 0 := by
  intro l
  induction l with
  | nil => intro _ x hx; simp at hx
  | cons a as ih =>
    intro hs x hx
    simp only [List.sum_cons] at hs
    have ha : a = 0 := by omega
    have has : as.sum = 0 := by omega
    rcases List.mem_cons.mp hx with h | h
    · rw [h, ha]
    · exact ih has x h

theorem zipWith_mul_sum_zero : ∀ (sels vals : List Nat), sels.sum = 0 →
    (List.zipWith (· * ·) sels vals).sum = 0 := by
  intro sels
  induction sels with
  | nil => intro vals _; rfl
  | cons a as ih =>
    intro vals hs
    cases vals with
    | nil => rfl
    | cons v vs =>
      simp only [List.sum_cons] at hs
      have ha : a = 0 := by omega
      have has : as.sum = 0 := by omega
      simp only [List.zipWith_cons_cons, List.sum_cons, ha, Nat.zero_mul, Nat.zero_add]
      exact ih vs has

theorem sum_le_length_of_bool : ∀ {l : List Nat}, (∀ s ∈ l, s = 0 ∨ s = 1) → l.sum ≤ l.length := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a as ih =>
    intro hb
    have h1 : a ≤ 1 := by rcases hb a (List.mem_cons_self) with h | h <;> omega
    have h2 : as.sum ≤ as.length := ih (fun v hv => hb v (List.mem_cons_of_mem a hv))
    simp only [List.sum_cons, List.length_cons]
    omega

/-- With boolean selectors summing to one, a one-hot combination is the selected value. -/
theorem oneHot_collapse : ∀ (sels vals : List Nat), (∀ s ∈ sels, s = 0 ∨ s = 1) → sels.sum = 1 →
    ∃ i : Nat, sels[i]? = some 1
      ∧ (List.zipWith (· * ·) sels vals).sum = vals.getD i 0 := by
  intro sels
  induction sels with
  | nil => intro vals _ hs; exfalso; simp only [List.sum_nil] at hs; exact absurd hs (by norm_num)
  | cons a as ih =>
    intro vals hb hs
    cases vals with
    | nil =>
      rcases hb a (List.mem_cons_self) with h0 | h1
      · have has : as.sum = 1 := by simp only [List.sum_cons, h0, Nat.zero_add] at hs; exact hs
        obtain ⟨i, hi, -⟩ := ih [] (fun v hv => hb v (List.mem_cons_of_mem a hv)) has
        exact ⟨i + 1, by rw [List.getElem?_cons_succ]; exact hi, by simp⟩
      · exact ⟨0, by rw [List.getElem?_cons_zero, h1], by simp⟩
    | cons v vs =>
      rcases hb a (List.mem_cons_self) with h0 | h1
      · have has : as.sum = 1 := by simp only [List.sum_cons, h0, Nat.zero_add] at hs; exact hs
        obtain ⟨i, hi, hv⟩ := ih vs (fun x hx => hb x (List.mem_cons_of_mem a hx)) has
        refine ⟨i + 1, by rw [List.getElem?_cons_succ]; exact hi, ?_⟩
        simp only [List.zipWith_cons_cons, List.sum_cons, h0, Nat.zero_mul, Nat.zero_add, hv]
        simp [List.getD]
      · have has : as.sum = 0 := by simp only [List.sum_cons, h1] at hs; omega
        refine ⟨0, by rw [List.getElem?_cons_zero, h1], ?_⟩
        simp only [List.zipWith_cons_cons, List.sum_cons, h1, Nat.one_mul,
          zipWith_mul_sum_zero as vs has, Nat.add_zero]
        simp [List.getD]

theorem getD_map_zero {α : Type} (f : α → Nat) (d : α) (hf : f d = 0) (l : List α) (i : Nat) :
    (l.map f).getD i 0 = f (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simp [hf]
  | some c => simp


/-- The entering cumulative-work groups as the accumulator reads them: cond times inner. -/
def effEntering (cond : Nat) (innerCum : List Nat) : List Nat := innerCum.map (fun g => cond * g)

theorem effEntering_getD (cond : Nat) (innerCum : List Nat) (g : Nat) :
    (effEntering cond innerCum).getD g 0 = cond * (innerCum.getD g 0) :=
  getD_map_zero (fun x => cond * x) 0 (by simp) innerCum g

theorem effEntering_len (cond : Nat) (innerCum : List Nat) :
    (effEntering cond innerCum).length = innerCum.length := by
  rw [effEntering, List.length_map]

theorem effEntering_one (innerCum : List Nat) : effEntering 1 innerCum = innerCum := by
  rw [effEntering, show (fun g => 1 * g) = (fun g : Nat => g) from by funext g; simp]
  exact List.map_id _

/-- Supplied: a verified work wrap's work-group public inputs are 16-bit values. -/
structure Work24Range (V : ProofSystem) (cfg : Config) : Prop where
  work_groups_bounded : ∀ (w : StepWitness V), WorkComponents V cfg w →
    ∀ g, g < 16 → w.workGroups.getD g 0 < Specie.Machines.WorkSpec.groupBase

/-- Per-group equations of the emitted loop give the limb-chain relation. -/
theorem accChain_of_groups : ∀ (n : Nat) (is ws os : List Nat) (carry : Nat → Nat),
    is.length = n → ws.length = n → os.length = n →
    (∀ g, g < n → is.getD g 0 < Specie.Machines.WorkSpec.groupBase) →
    (∀ g, g < n → ws.getD g 0 < Specie.Machines.WorkSpec.groupBase) →
    (∀ g, g < n → os.getD g 0 < Specie.Machines.WorkSpec.groupBase) →
    (∀ g, g ≤ n → carry g ≤ 1) →
    (∀ g, g < n → is.getD g 0 + ws.getD g 0 + carry g
        = os.getD g 0 + Specie.Machines.WorkSpec.groupBase * carry (g + 1)) →
    Specie.Machines.WorkSpec.AccChain 1 is ws os (carry 0) (carry n) := by
  intro n
  induction n with
  | zero =>
    intro is ws os carry hi hw ho _ _ _ _ _
    rw [List.eq_nil_of_length_eq_zero hi, List.eq_nil_of_length_eq_zero hw,
      List.eq_nil_of_length_eq_zero ho]
    exact Specie.Machines.WorkSpec.AccChain.nil
  | succ n ih =>
    intro is ws os carry hil hwl hol hib hwb hob hcb hsp
    match is, ws, os with
    | i :: is', w :: ws', o :: os' =>
      have hil' : is'.length = n := by simpa using hil
      have hwl' : ws'.length = n := by simpa using hwl
      have hol' : os'.length = n := by simpa using hol
      refine Specie.Machines.WorkSpec.AccChain.cons (by simpa using hib 0 (by omega))
        (by simpa using hwb 0 (by omega)) (by simpa using hob 0 (by omega))
        (hcb 1 (by omega)) ?_ ?_
      · have h := hsp 0 (by omega)
        simp only [List.getD_cons_zero, Nat.one_mul] at h ⊢
        exact h
      · have hrec := ih is' ws' os' (fun g => carry (g + 1)) hil' hwl' hol'
          (fun g hg => by simpa using hib (g + 1) (by omega))
          (fun g hg => by simpa using hwb (g + 1) (by omega))
          (fun g hg => by simpa using hob (g + 1) (by omega))
          (fun g hg => hcb (g + 1) (by omega))
          (fun g hg => by
            have h := hsp (g + 1) (by omega)
            simpa using h)
        exact hrec
    | [], _, _ => exact absurd hil (by simp)
    | _ :: _, [], _ => exact absurd hwl (by simp)
    | _ :: _, _ :: _, [] => exact absurd hol (by simp)

theorem acc_carry_control :
    Specie.Machines.WorkSpec.AccChain 1 (65535 :: List.replicate 15 0) (1 :: List.replicate 15 0)
      (0 :: 1 :: List.replicate 14 0) 0 0 := by
  have h := accChain_of_groups 16 (65535 :: List.replicate 15 0) (1 :: List.replicate 15 0)
    (0 :: 1 :: List.replicate 14 0) (fun g => if g = 1 then 1 else 0)
    (by simp) (by simp) (by simp)
    (by intro g hg; interval_cases g <;> norm_num [Specie.Machines.WorkSpec.groupBase, List.getD])
    (by intro g hg; interval_cases g <;> norm_num [Specie.Machines.WorkSpec.groupBase, List.getD])
    (by intro g hg; interval_cases g <;> norm_num [Specie.Machines.WorkSpec.groupBase, List.getD])
    (by intro g hg; split_ifs <;> omega)
    (by intro g hg; interval_cases g <;> norm_num [Specie.Machines.WorkSpec.groupBase, List.getD])
  simpa using h

theorem acc_carry_control_value :
    Specie.Machines.WorkSpec.ofGroups (0 :: 1 :: List.replicate 14 0) = 65536 := by
  have hz : Specie.Machines.WorkSpec.ofGroups (List.replicate 14 0) = 0 := by
    induction (14 : Nat) with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ]; simp [Specie.Machines.WorkSpec.ofGroups, ih]
  simp only [Specie.Machines.WorkSpec.ofGroups, hz, Specie.Machines.WorkSpec.groupBase]

theorem work_groups_len_of_components {V : ProofSystem} {cfg : Config} {w : StepWitness V}
    (W : WorkComponents V cfg w) : w.workGroups.length = 16 := by
  rw [← W.work_is_work_pi, airSlice, List.length_take, List.length_drop, W.work_pis_len]
  norm_num

theorem acc_carry_le_one {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) : ∀ g, g ≤ 16 → w.accCarry g ≤ 1 := by
  intro g
  induction g with
  | zero => intro _; rw [SC.acc_carry_zero]; omega
  | succ g ih =>
    intro hg
    rw [SC.acc_carry_step g (by omega)]
    have hb : (w.accBits g).getD 16 0 = 0 ∨ (w.accBits g).getD 16 0 = 1 := by
      have hlen : 16 < (w.accBits g).length := by rw [SC.acc_bits_len g (by omega)]; omega
      have hmem : (w.accBits g).getD 16 0 ∈ w.accBits g := by
        rw [Specie.GetD.eq_getElem _ _ hlen]; exact List.getElem_mem hlen
      exact SC.acc_bits_bool g (by omega) _ hmem
    rcases hb with h | h <;> omega

/-- The step's emitted 17-bit-split accumulator loop is a valid accumulation chain. -/
theorem acc_chain_of_step {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (W : WorkComponents V cfg w)
    (hwork : ∀ g, g < 16 → w.workGroups.getD g 0 < Specie.Machines.WorkSpec.groupBase)
    (hein : ∀ g, g < 16 → w.cond * (w.inner.cum.getD g 0) < Specie.Machines.WorkSpec.groupBase) :
    Specie.Machines.WorkSpec.AccChain 1 (effEntering w.cond w.inner.cum) w.workGroups cur.cum 0 0 := by
  have hcb := acc_carry_le_one SC
  have hstep : ∀ g, g < 16 →
      (effEntering w.cond w.inner.cum).getD g 0 + w.workGroups.getD g 0 + w.accCarry g
        = cur.cum.getD g 0 + Specie.Machines.WorkSpec.groupBase * w.accCarry (g + 1) := by
    intro g hg
    have hbool : ∀ b ∈ w.accBits g, b ≤ 1 := fun b hb => by
      rcases SC.acc_bits_bool g hg b hb with h | h <;> omega
    have hlen17 : (w.accBits g).length = 17 := SC.acc_bits_len g hg
    have hblt : bitsVal (w.accBits g) < 2 ^ 17 := by
      have := bitsVal_lt hbool; rw [hlen17] at this; exact this
    have hsum : w.cond * (w.inner.cum.getD g 0) + w.workGroups.getD g 0 + w.accCarry g < 2 ^ 17 := by
      have h1 := hein g hg
      have h2 := hwork g hg
      have h3 := hcb g (by omega)
      unfold Specie.Machines.WorkSpec.groupBase at h1 h2
      omega
    have hp17 : (2 : Nat) ^ 17 < p := two_pow_lt_p (by norm_num)
    have hexact : bitsVal (w.accBits g)
        = w.cond * (w.inner.cum.getD g 0) + w.workGroups.getD g 0 + w.accCarry g := by
      have h := SC.acc_split_mod g hg
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      exact h
    have hlo : bitsVal ((w.accBits g).take 16) = bitsVal (w.accBits g) % 2 ^ 16 :=
      bitsVal_take_eq_mod hbool rfl (by omega)
    have hlolt : bitsVal ((w.accBits g).take 16) < 2 ^ 16 := by
      rw [hlo]; exact Nat.mod_lt _ (by norm_num)
    have hout : cur.cum.getD g 0 = bitsVal (w.accBits g) % 2 ^ 16 := by
      have h := SC.acc_out_mod g hg
      rw [hlo] at h
      rw [h, Nat.mod_eq_of_lt (by omega)]
    have hhi : w.accCarry (g + 1) = bitsVal (w.accBits g) / 2 ^ 16 := by
      rw [SC.acc_carry_step g hg]
      have hsp := bitsVal_split 16 (w.accBits g)
      have htail : (w.accBits g).drop 16 = [(w.accBits g).getD 16 0] := by
        have hlen : ((w.accBits g).drop 16).length = 1 := by
          rw [List.length_drop, hlen17]
        match hd : (w.accBits g).drop 16 with
        | [x] =>
          have hx : x = (w.accBits g).getD 16 0 := by
            have h0 : ((w.accBits g).drop 16).getD 0 0 = (w.accBits g).getD (16 + 0) 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
            rw [hd] at h0
            simpa using h0
          rw [hx]
        | [] => rw [hd] at hlen; simp at hlen
        | _ :: _ :: _ => rw [hd] at hlen; simp at hlen
      rw [htail] at hsp
      simp only [bitsVal, Nat.mul_zero, Nat.add_zero] at hsp
      rw [hlo] at hsp
      omega
    rw [effEntering_getD, hout, hhi]
    have hdm : bitsVal (w.accBits g) % 2 ^ 16
        + Specie.Machines.WorkSpec.groupBase * (bitsVal (w.accBits g) / 2 ^ 16) = bitsVal (w.accBits g) := by
      unfold Specie.Machines.WorkSpec.groupBase
      rw [show (65536 : Nat) = 2 ^ 16 by norm_num, Nat.add_comm]
      exact Nat.div_add_mod _ _
    rw [hdm, hexact]
  have hchain := accChain_of_groups 16 (effEntering w.cond w.inner.cum) w.workGroups cur.cum
    w.accCarry (by rw [effEntering_len, SC.inner_cum_len]) (work_groups_len_of_components W) SC.cum_len
    (fun g hg => by rw [effEntering_getD]; exact hein g hg) hwork
    (fun g hg => SC.cum_bounded _ (by
      have hlt : g < cur.cum.length := by rw [SC.cum_len]; exact hg
      rw [Specie.GetD.eq_getElem _ _ hlt]; exact List.getElem_mem hlt))
    hcb hstep
  rw [SC.acc_carry_zero, SC.acc_carry_final] at hchain
  exact hchain

/-- The exiting cumulative work is the entering cumulative work plus the step's work. -/
theorem cum_advance {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (W : WorkComponents V cfg w)
    (hwork : ∀ g, g < 16 → w.workGroups.getD g 0 < Specie.Machines.WorkSpec.groupBase)
    (hein : ∀ g, g < 16 → w.cond * (w.inner.cum.getD g 0) < Specie.Machines.WorkSpec.groupBase) :
    Specie.Machines.WorkSpec.ofGroups cur.cum
      = Specie.Machines.WorkSpec.ofGroups (effEntering w.cond w.inner.cum) + Specie.Machines.WorkSpec.ofGroups w.workGroups := by
  have h := Specie.Machines.WorkSpec.AccChain.exact_from_zero (acc_chain_of_step SC W hwork hein)
  rw [Nat.one_mul] at h
  exact h

/-- At a disabled condition the entering groups vanish, so the exit is the step's work. -/
theorem cum_advance_base {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (W : WorkComponents V cfg w)
    (hwork : ∀ g, g < 16 → w.workGroups.getD g 0 < Specie.Machines.WorkSpec.groupBase) (hc : w.cond = 0) :
    Specie.Machines.WorkSpec.ofGroups cur.cum = Specie.Machines.WorkSpec.ofGroups w.workGroups := by
  have hein : ∀ g, g < 16 → w.cond * (w.inner.cum.getD g 0) < Specie.Machines.WorkSpec.groupBase := by
    intro g _
    rw [hc, Nat.zero_mul]
    unfold Specie.Machines.WorkSpec.groupBase; norm_num
  have h := cum_advance SC W hwork hein
  have hz : Specie.Machines.WorkSpec.ofGroups (effEntering w.cond w.inner.cum) = 0 := by
    rw [effEntering, hc, show (fun g => 0 * g) = (fun _ : Nat => 0) from by funext g; simp,
      List.map_const', SC.inner_cum_len]
    clear h
    induction (16 : Nat) with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ]; simp [Specie.Machines.WorkSpec.ofGroups, ih]
  rw [h, hz, Nat.zero_add]


/-- The step's nBits weld over the step's own gadget witness. -/
structure NBitsComponents (V : ProofSystem) (w : StepWitness V) : Prop where
  constraints : NBitsConstraints w.nbits
  lo_is_header : w.nbits.nbitsLo = w.nbitsLo
  hi_is_header : w.nbits.nbitsHi = w.nbitsHi
  target_welded : w.nbits.piBits = w.targetBits


/-- The pow-words layout is well-formed: every meaningful bound is at most p. -/
structure PowLayoutOk (cfg : Config) : Prop where
  meaningful_le : cfg.powMeaningful ≤ cfg.powWordsLen
  dom_fits : 0 < cfg.powMeaningful
  hashPrev_fits : cfg.pwOffHashPrev + 16 ≤ cfg.powMeaningful
  nbits_fits : cfg.pwOffNBits + 2 ≤ cfg.powMeaningful
  stateRoot_fits : cfg.pwOffStateRoot + 12 ≤ cfg.powMeaningful
  ringRoot_fits : cfg.pwOffRingRoot + 12 ≤ cfg.powMeaningful
  bound_le_p : ∀ j, j < cfg.powMeaningful → cfg.limbBound j ≤ p

theorem getD_rangeMap (n : Nat) (f : Nat → Nat) (j : Nat) (hj : j < n) :
    ((List.range n).map f).getD j 0 = f j := by
  rw [Specie.GetD.eq_getElem _ _ (by simpa using hj)]
  simp

theorem getD_past_end_is_zero (l : List Nat) (j : Nat) (h : l.length ≤ j) : l.getD j 0 = 0 := by
  rw [Specie.GetD.eq_default]
  exact h

/-- The emitted facts of the header limb vector over its production domain. -/
structure PowWordsComponents (V : ProofSystem) (cfg : Config) (cur : AggPIs) (w : StepWitness V) :
    Prop where
  len : w.powWords.length = cfg.powWordsLen
  dom : w.powWords.getD 0 0 = cfg.domPow
  bounded : ∀ j, j < cfg.powMeaningful → w.powWords.getD j 0 < cfg.limbBound j
  padding : ∀ j, cfg.powMeaningful ≤ j → j < cfg.powWordsLen → w.powWords.getD j 0 = 0
  nbits_lo : w.powWords.getD cfg.pwOffNBits 0 = w.nbitsLo
  nbits_hi : w.powWords.getD (cfg.pwOffNBits + 1) 0 = w.nbitsHi
  hash_prev : ∀ k, k < 16 → w.powWords.getD (cfg.pwOffHashPrev + k) 0 = w.hashPrev.getD k 0
  state_root : ∀ i, i < 12 → w.powWords.getD (cfg.pwOffStateRoot + i) 0 = cur.rLatest.getD i 0
  ring_root : ∀ i, i < 12 → w.powWords.getD (cfg.pwOffRingRoot + i) 0 = cur.qLatest.getD i 0
  id_combined : cfg.powIdOf w.powWords = cur.idLatest

/-- Every meaningful header limb is below p. -/
theorem powWords_canon {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (L : PowLayoutOk cfg) (P : PowWordsComponents V cfg cur w) :
    ∀ j, j < cfg.powWordsLen → w.powWords.getD j 0 < p := by
  intro j hj
  rcases Nat.lt_or_ge j cfg.powMeaningful with h | h
  · exact Nat.lt_of_lt_of_le (P.bounded j h) (L.bound_le_p j h)
  · rw [P.padding j h hj]
    unfold p Specie.Poseidon2.p
    norm_num

theorem powWords_reads_in_range {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (L : PowLayoutOk cfg) (P : PowWordsComponents V cfg cur w) :
    ∀ j, j < cfg.powMeaningful → j < w.powWords.length := by
  intro j hj
  rw [P.len]
  exact Nat.lt_of_lt_of_le hj L.meaningful_le


theorem combiner_collision_of_mismatch {cfg : Config} {x y : List Nat}
    (hid : cfg.powIdOf x = cfg.powIdOf y) (hne : x ≠ y) :
    ∃ u v : List Nat, u ≠ v ∧ cfg.powIdOf u = cfg.powIdOf v :=
  ⟨x, y, hne, hid⟩

/-- Injectivity of the modelled combiner restricted to a named finite set. -/
structure CombinerInjectiveOn (cfg : Config) (S : List (List Nat)) : Prop where
  inj_on : ∀ x ∈ S, ∀ y ∈ S, cfg.powIdOf x = cfg.powIdOf y → x = y

theorem powWords_eq_of_id_eq {cfg : Config} {S : List (List Nat)} (CI : CombinerInjectiveOn cfg S)
    {x y : List Nat} (hx : x ∈ S) (hy : y ∈ S) (hid : cfg.powIdOf x = cfg.powIdOf y) : x = y :=
  CI.inj_on x hx y hy hid


/-- The configuration's layout fields are the production ones. -/
structure ProductionPowLayout (cfg : Config) : Prop where
  slots : cfg.powWordsLen = Specie.Machines.PowSpec.POW_LIMB_SLOTS
  meaningful : cfg.powMeaningful = 99
  dom : cfg.domPow = Specie.Machines.PowSpec.DOM_POW
  bounds : ∀ j, 1 ≤ j → j < 99 → cfg.limbBound j = Specie.Machines.PowSpec.limbBoundAt j

/-- The extracted header vector satisfies the decoder's domain. -/
theorem domainOk_of_powWords {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (P : PowWordsComponents V cfg cur w) (R : ProductionPowLayout cfg) :
    Specie.Machines.PowSpec.DomainOk w.powWords where
  len := by rw [P.len, R.slots]
  dom := by rw [P.dom, R.dom]
  padding := by
    intro j h1 h2
    exact P.padding j (by rw [R.meaningful]; exact h1) (by rw [R.slots]; exact h2)
  bounded := by
    intro j h1 h2
    have hb := P.bounded j (by rw [R.meaningful]; exact h2)
    rwa [R.bounds j h1 h2] at hb

/-- The step's header vector decodes to a well-formed header. -/
theorem powWords_decodes {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (P : PowWordsComponents V cfg cur w) (R : ProductionPowLayout cfg) :
    ∃ h, Specie.Machines.PowSpec.decodeHeader w.powWords = some h ∧ Specie.Machines.PowSpec.HeaderWF h
      ∧ Specie.Machines.PowSpec.powLimbs h = w.powWords := by
  obtain ⟨h, hd⟩ := Specie.Machines.PowSpec.decodeHeader_isSome (domainOk_of_powWords P R)
  exact ⟨h, hd, Specie.Machines.PowSpec.decodeHeader_wf hd, Specie.Machines.PowSpec.powLimbs_decodeHeader hd⟩

/-- The configured identifier function is the concrete Blake3 combiner. -/
structure PowIdIdentified (cfg : Config) : Prop where
  agrees : ∀ v h pre, Specie.Machines.PowSpec.decodeHeader v = some h → Specie.Machines.PowSpec.powPreimage h = some pre →
    cfg.powIdOf v = Specie.Machines.PowSpec.bytes16 (Specie.Machines.Blake3.blake3Chunk pre)

theorem blake3_collision_of_powId_eq_prov {cfg : Config} (I : PowIdIdentified cfg)
    {v₁ v₂ : List Nat}
    (D₁ : Specie.Machines.PowSpec.DomainOk v₁) (D₂ : Specie.Machines.PowSpec.DomainOk v₂) (hv : v₁ ≠ v₂)
    (hid : cfg.powIdOf v₁ = cfg.powIdOf v₂) :
    ∃ (h₁ h₂ : Specie.Machines.PowSpec.RawHeader) (p₁ p₂ : List Nat),
      Specie.Machines.PowSpec.decodeHeader v₁ = some h₁ ∧ Specie.Machines.PowSpec.decodeHeader v₂ = some h₂
        ∧ Specie.Machines.PowSpec.powPreimage h₁ = some p₁ ∧ Specie.Machines.PowSpec.powPreimage h₂ = some p₂
        ∧ p₁ ≠ p₂ ∧ Specie.Machines.Blake3.blake3Chunk p₁ = Specie.Machines.Blake3.blake3Chunk p₂ := by
  obtain ⟨h₁, hd₁⟩ := Specie.Machines.PowSpec.decodeHeader_isSome D₁
  obtain ⟨h₂, hd₂⟩ := Specie.Machines.PowSpec.decodeHeader_isSome D₂
  obtain ⟨p₁, p₂, hp₁, hp₂, hne⟩ := Specie.Machines.PowSpec.powPreimage_separates_of_decode_ne hd₁ hd₂ hv
  refine ⟨h₁, h₂, p₁, p₂, hd₁, hd₂, hp₁, hp₂, hne, ?_⟩
  have e₁ := I.agrees v₁ h₁ p₁ hd₁ hp₁
  have e₂ := I.agrees v₂ h₂ p₂ hd₂ hp₂
  exact Specie.Machines.PowSpec.bytes16_inj 16 _ _
    (by rw [Specie.Machines.Blake3.blake3Chunk_length]) (by rw [Specie.Machines.Blake3.blake3Chunk_length])
    (Specie.Machines.Blake3.blake3Chunk_bytes p₁) (Specie.Machines.Blake3.blake3Chunk_bytes p₂)
    (by rw [← e₁, ← e₂]; exact hid)

theorem blake3_collision_of_powId_eq {cfg : Config} (I : PowIdIdentified cfg) {v₁ v₂ : List Nat}
    (D₁ : Specie.Machines.PowSpec.DomainOk v₁) (D₂ : Specie.Machines.PowSpec.DomainOk v₂) (hv : v₁ ≠ v₂)
    (hid : cfg.powIdOf v₁ = cfg.powIdOf v₂) :
    ∃ p₁ p₂, p₁ ≠ p₂ ∧ Specie.Machines.Blake3.blake3Chunk p₁ = Specie.Machines.Blake3.blake3Chunk p₂ := by
  obtain ⟨-, -, p₁, p₂, -, -, -, -, hne, heq⟩ := blake3_collision_of_powId_eq_prov I D₁ D₂ hv hid
  exact ⟨p₁, p₂, hne, heq⟩

/-- Two steps with equal emitted ids and different header vectors exhibit a Blake3 collision. -/
theorem blake3_collision_of_step_id_eq {V : ProofSystem} {cfg : Config} {cur₁ cur₂ : AggPIs}
    {w₁ w₂ : StepWitness V} (R : ProductionPowLayout cfg) (I : PowIdIdentified cfg)
    (P₁ : PowWordsComponents V cfg cur₁ w₁) (P₂ : PowWordsComponents V cfg cur₂ w₂)
    (hv : w₁.powWords ≠ w₂.powWords) (hid : cur₁.idLatest = cur₂.idLatest) :
    ∃ p₁ p₂, p₁ ≠ p₂ ∧ Specie.Machines.Blake3.blake3Chunk p₁ = Specie.Machines.Blake3.blake3Chunk p₂ :=
  blake3_collision_of_powId_eq I (domainOk_of_powWords P₁ R) (domainOk_of_powWords P₂ R) hv
    (by rw [P₁.id_combined, P₂.id_combined]; exact hid)


/-- Each configured field offset is the gate-checked production offset. -/
structure ProductionPowOffsets (cfg : Config) : Prop where
  hashPrev : cfg.pwOffHashPrev = Specie.Machines.PowSpec.PW_OFF_HASHPREV
  nbits : cfg.pwOffNBits = Specie.Machines.PowSpec.PW_OFF_NBITS
  stateRoot : cfg.pwOffStateRoot = Specie.Machines.PowSpec.PW_OFF_STATEROOT
  ringRoot : cfg.pwOffRingRoot = Specie.Machines.PowSpec.PW_OFF_RINGROOT

/-- The decoded header's nBits is the step's recorded difficulty. -/
theorem decoded_nBits {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (P : PowWordsComponents V cfg cur w) (R : ProductionPowLayout cfg)
    (O : ProductionPowOffsets cfg) :
    (Specie.Machines.PowSpec.decodedHeader w.powWords).nBits = w.nbitsLo + 65536 * w.nbitsHi := by
  have hlen : Specie.Machines.PowSpec.wOff 5 + 2 ≤ w.powWords.length := by
    rw [P.len, R.slots, Specie.Machines.PowSpec.wOff_nbits]
    unfold Specie.Machines.PowSpec.PW_OFF_NBITS Specie.Machines.PowSpec.POW_LIMB_SLOTS; omega
  show Specie.Machines.PowSpec.fromU16s (Specie.Machines.PowSpec.sliceAt w.powWords (Specie.Machines.PowSpec.wOff 5) 2) = _
  rw [Specie.Machines.PowSpec.fromU16s_sliceAt_two hlen, Specie.Machines.PowSpec.wOff_nbits, ← O.nbits, P.nbits_lo, P.nbits_hi]

/-- The decoded header's state-root limbs are the step's exiting state root. -/
theorem decoded_stateRoot_at {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (P : PowWordsComponents V cfg cur w) (R : ProductionPowLayout cfg)
    (O : ProductionPowOffsets cfg) (i : Nat) (hi : i < 12) :
    (Specie.Machines.PowSpec.rootLimbs (Specie.Machines.PowSpec.decodedHeader w.powWords).stateRoot).getD i 0
      = cur.rLatest.getD i 0 := by
  have D := domainOk_of_powWords P R
  have hlen : Specie.Machines.PowSpec.wOff 7 + 12 ≤ w.powWords.length := by
    rw [P.len, R.slots, Specie.Machines.PowSpec.wOff_stateroot]
    unfold Specie.Machines.PowSpec.PW_OFF_STATEROOT Specie.Machines.PowSpec.POW_LIMB_SLOTS; omega
  have hb : ∀ x ∈ Specie.Machines.PowSpec.sliceAt w.powWords (Specie.Machines.PowSpec.wOff 7) 12, x < 4294967296 := by
    refine Specie.Machines.PowSpec.sliceAt_mem_lt _ _ _ _ hlen (fun k hk => ?_)
    have hbd := D.bounded (Specie.Machines.PowSpec.wOff 7 + k)
      (by rw [Specie.Machines.PowSpec.wOff_stateroot]; unfold Specie.Machines.PowSpec.PW_OFF_STATEROOT; omega)
      (by rw [Specie.Machines.PowSpec.wOff_stateroot]; unfold Specie.Machines.PowSpec.PW_OFF_STATEROOT; omega)
    rw [Specie.Machines.PowSpec.limbBoundAt_root _ (by
      rw [Specie.Machines.PowSpec.wOff_stateroot]; unfold Specie.Machines.PowSpec.PW_OFF_STATEROOT; omega)] at hbd
    have : Specie.Machines.PowSpec.ORDER < 4294967296 := by unfold Specie.Machines.PowSpec.ORDER; omega
    omega
  show (Specie.Machines.PowSpec.rootLimbs (Specie.Machines.PowSpec.unrootLimbs
    (Specie.Machines.PowSpec.sliceAt w.powWords (Specie.Machines.PowSpec.wOff 7) 12))).getD i 0 = _
  rw [Specie.Machines.PowSpec.rootLimbs_unrootLimbs _ hb,
    Specie.Machines.PowSpec.sliceAt_getD w.powWords (Specie.Machines.PowSpec.wOff 7) 12 i hlen hi,
    Specie.Machines.PowSpec.wOff_stateroot, ← O.stateRoot]
  exact P.state_root i hi

/-- The decoded header's ring-root limbs are the step's exiting ring root. -/
theorem decoded_ringRoot_at {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (P : PowWordsComponents V cfg cur w) (R : ProductionPowLayout cfg)
    (O : ProductionPowOffsets cfg) (i : Nat) (hi : i < 12) :
    (Specie.Machines.PowSpec.rootLimbs (Specie.Machines.PowSpec.decodedHeader w.powWords).ringRoot).getD i 0
      = cur.qLatest.getD i 0 := by
  have D := domainOk_of_powWords P R
  have hlen : Specie.Machines.PowSpec.wOff 10 + 12 ≤ w.powWords.length := by
    rw [P.len, R.slots, Specie.Machines.PowSpec.wOff_ringroot]
    unfold Specie.Machines.PowSpec.PW_OFF_RINGROOT Specie.Machines.PowSpec.POW_LIMB_SLOTS; omega
  have hb : ∀ x ∈ Specie.Machines.PowSpec.sliceAt w.powWords (Specie.Machines.PowSpec.wOff 10) 12, x < 4294967296 := by
    refine Specie.Machines.PowSpec.sliceAt_mem_lt _ _ _ _ hlen (fun k hk => ?_)
    have hbd := D.bounded (Specie.Machines.PowSpec.wOff 10 + k)
      (by rw [Specie.Machines.PowSpec.wOff_ringroot]; unfold Specie.Machines.PowSpec.PW_OFF_RINGROOT; omega)
      (by rw [Specie.Machines.PowSpec.wOff_ringroot]; unfold Specie.Machines.PowSpec.PW_OFF_RINGROOT; omega)
    rw [Specie.Machines.PowSpec.limbBoundAt_root _ (by
      rw [Specie.Machines.PowSpec.wOff_ringroot]
      unfold Specie.Machines.PowSpec.PW_OFF_RINGROOT Specie.Machines.PowSpec.PW_OFF_BRIDGEROOT; omega)] at hbd
    have : Specie.Machines.PowSpec.ORDER < 4294967296 := by unfold Specie.Machines.PowSpec.ORDER; omega
    omega
  show (Specie.Machines.PowSpec.rootLimbs (Specie.Machines.PowSpec.unrootLimbs
    (Specie.Machines.PowSpec.sliceAt w.powWords (Specie.Machines.PowSpec.wOff 10) 12))).getD i 0 = _
  rw [Specie.Machines.PowSpec.rootLimbs_unrootLimbs _ hb,
    Specie.Machines.PowSpec.sliceAt_getD w.powWords (Specie.Machines.PowSpec.wOff 10) 12 i hlen hi,
    Specie.Machines.PowSpec.wOff_ringroot, ← O.ringRoot]
  exact P.ring_root i hi

/-- The decoded parent pointer is the step's hashPrev limbs split into bytes. -/
theorem decoded_hashPrev_split {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (P : PowWordsComponents V cfg cur w) (R : ProductionPowLayout cfg)
    (O : ProductionPowOffsets cfg) :
    (Specie.Machines.PowSpec.decodedHeader w.powWords).hashPrev
        = Specie.Machines.PowSpec.unbytes16 (Specie.Machines.PowSpec.sliceAt w.powWords Specie.Machines.PowSpec.PW_OFF_HASHPREV 16)
      ∧ (Specie.Machines.PowSpec.sliceAt w.powWords Specie.Machines.PowSpec.PW_OFF_HASHPREV 16).length = 16
      ∧ ∀ k, k < 16 →
          (Specie.Machines.PowSpec.sliceAt w.powWords Specie.Machines.PowSpec.PW_OFF_HASHPREV 16).getD k 0 = w.hashPrev.getD k 0 := by
  have hlen : Specie.Machines.PowSpec.wOff 2 + 16 ≤ w.powWords.length := by
    rw [P.len, R.slots, Specie.Machines.PowSpec.wOff_hashprev]
    unfold Specie.Machines.PowSpec.PW_OFF_HASHPREV Specie.Machines.PowSpec.POW_LIMB_SLOTS; omega
  refine ⟨?_, ?_, ?_⟩
  · show Specie.Machines.PowSpec.unbytes16 (Specie.Machines.PowSpec.sliceAt w.powWords (Specie.Machines.PowSpec.wOff 2) 16) = _
    rw [Specie.Machines.PowSpec.wOff_hashprev]
  · rw [← Specie.Machines.PowSpec.wOff_hashprev]
    exact Specie.Machines.PowSpec.sliceAt_length _ _ _ hlen
  · intro k hk
    rw [← Specie.Machines.PowSpec.wOff_hashprev,
      Specie.Machines.PowSpec.sliceAt_getD w.powWords (Specie.Machines.PowSpec.wOff 2) 16 k hlen hk,
      Specie.Machines.PowSpec.wOff_hashprev, ← O.hashPrev]
    exact P.hash_prev k hk

theorem powId_len_and_bounded {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (P : PowWordsComponents V cfg cur w) (R : ProductionPowLayout cfg) (I : PowIdIdentified cfg) :
    cur.idLatest.length = 16 ∧ ∀ x ∈ cur.idLatest, x < 65536 := by
  obtain ⟨h, hd, -, -⟩ := powWords_decodes P R
  obtain ⟨pre, hpre⟩ := Specie.Machines.PowSpec.powPreimage_isSome_of_decode hd
  have he : cur.idLatest = Specie.Machines.PowSpec.bytes16 (Specie.Machines.Blake3.blake3Chunk pre) := by
    rw [← P.id_combined]
    exact I.agrees _ _ _ hd hpre
  rw [he]
  exact ⟨Specie.Machines.PowSpec.bytes16_length 16 _ (by rw [Specie.Machines.Blake3.blake3Chunk_length]),
    Specie.Machines.PowSpec.bytes16_mem_lt 16 _ (by rw [Specie.Machines.Blake3.blake3Chunk_length])
      (Specie.Machines.Blake3.blake3Chunk_bytes pre)⟩

/-- The step's work-proof target bits decode from the step's header nBits. -/
theorem step_target_decodes {V : ProofSystem} {cfg : Config} {w : StepWitness V}
    (N : NBitsComponents V w) (W : WorkComponents V cfg w) :
    Specie.Machines.PowSpec.targetOfNBits (w.nbitsLo + 65536 * w.nbitsHi)
      = some (beValue (airSlice V w.workP 0 256)) := by
  have hd := decode_correct w.nbits N.constraints
  rw [nbitsOf, N.lo_is_header, N.hi_is_header, N.target_welded, ← W.target_is_work_pi] at hd
  exact hd

theorem step_target_bits_decode {V : ProofSystem} {w : StepWitness V}
    (N : NBitsComponents V w) :
    Specie.Machines.PowSpec.targetOfNBits (w.nbitsLo + 65536 * w.nbitsHi) = some (beValue w.targetBits) := by
  have hd := decode_correct w.nbits N.constraints
  rw [nbitsOf, N.lo_is_header, N.hi_is_header, N.target_welded] at hd
  exact hd

theorem witness_target_is_header_decode {V : ProofSystem} {w : StepWitness V}
    (N : NBitsComponents V w) {hdrNBits T : Nat}
    (henc : w.nbitsLo + 65536 * w.nbitsHi = hdrNBits)
    (hdec : Specie.Machines.PowSpec.targetOfNBits hdrNBits = some T) :
    beValue w.targetBits = T := by
  have hgad := step_target_bits_decode N
  rw [henc, hdec] at hgad
  exact (Option.some_inj.mp hgad).symm

/-- The component evidence for the class-selected block wrap. -/
structure BlockComponents (V : ProofSystem) (cfg : Config) (w : StepWitness V) : Prop where
  classes_len : w.classProofs.length = 4
  sels_len : w.sels.length = 4
  classVkTags_len : cfg.classVkTags.length = 4
  classPreproc_len : cfg.classPreproc.length = 4
  classPreproc_widths : ∀ c ∈ cfg.classPreproc, c.length = 8
  sels_bool : ∀ s ∈ w.sels, s = 0 ∨ s = 1
  sels_sum_mod : w.sels.sum % p = 1
  class_pis_len : ∀ pr ∈ w.classProofs, (V.compPis pr).length = cfg.blockWrapLen
  blockWrapLen_eq : cfg.blockWrapLen = cfg.blockAirLen + 8
  blockAirLen_ge : 12 ≤ cfg.blockAirLen
  selected_verified : ∀ (i : Nat) (pr : V.Comp), w.sels[i]? = some 1 → w.classProofs[i]? = some pr →
    V.CompVerified (cfg.classVkTags.getD i 0) pr
  oldRoot_routed_mod : ∀ j, j < 12 → w.oldRoot.getD j 0 = oneHotAt V w.sels w.classProofs j % p
  blockDigest_routed_mod : cfg.bridgeEnabled = true → ∀ j, j < 12 →
    w.blockDigest.getD j 0 = oneHotAt V w.sels w.classProofs (cfg.bridgeDigestOff + j) % p
  bridgeDigest_in_air : cfg.bridgeEnabled = true → cfg.bridgeDigestOff + 12 ≤ cfg.blockAirLen
  blockDigest_canon : ∀ v ∈ w.blockDigest, v < p
  preproc_pinned_mod : ∀ k, k < 8 →
    oneHotPreproc V w.sels w.classProofs cfg.blockAirLen k % p
      = oneHotCanon w.sels cfg.classPreproc k % p
  class_pis_canon : ∀ pr ∈ w.classProofs, ∀ v ∈ V.compPis pr, v < p
  oldRoot_canon : ∀ v ∈ w.oldRoot, v < p
  classPreproc_canon : ∀ c ∈ cfg.classPreproc, ∀ v ∈ c, v < p

theorem sels_sum_one {V : ProofSystem} {cfg : Config} {w : StepWitness V}
    (B : BlockComponents V cfg w) : w.sels.sum = 1 := by
  have hle : w.sels.sum ≤ 4 := by
    have := sum_le_length_of_bool B.sels_bool
    rw [B.sels_len] at this; exact this
  have hlt : w.sels.sum < p := by
    have : (4 : Nat) < p := by norm_num [p, Specie.Poseidon2.p]
    omega
  rw [← Nat.mod_eq_of_lt hlt]; exact B.sels_sum_mod

theorem exists_selected : ∀ (sels : List Nat), (∀ s ∈ sels, s = 0 ∨ s = 1) → sels.sum = 1 →
    ∃ i : Nat, sels[i]? = some 1 := by
  intro sels
  induction sels with
  | nil => intro _ hs; exfalso; simp only [List.sum_nil] at hs; exact absurd hs (by norm_num)
  | cons a as ih =>
    intro hb hs
    rcases hb a (List.mem_cons_self) with h0 | h1
    · refine ?_
      have hsum : as.sum = 1 := by
        simp only [List.sum_cons, h0, Nat.zero_add] at hs; exact hs
      obtain ⟨i, hi⟩ := ih (fun v hv => hb v (List.mem_cons_of_mem a hv)) hsum
      exact ⟨i + 1, by rw [List.getElem?_cons_succ]; exact hi⟩
    · exact ⟨0, by rw [List.getElem?_cons_zero, h1]⟩

theorem selected_unique : ∀ (sels : List Nat), (∀ s ∈ sels, s = 0 ∨ s = 1) → sels.sum = 1 →
    ∀ i j : Nat, sels[i]? = some 1 → sels[j]? = some 1 → i = j := by
  intro sels
  induction sels with
  | nil => intro _ hs; exfalso; simp only [List.sum_nil] at hs; exact absurd hs (by norm_num)
  | cons a as ih =>
    intro hb hs i j hi hj
    rcases hb a (List.mem_cons_self) with h0 | h1
    ·
      have hsum : as.sum = 1 := by simp only [List.sum_cons, h0, Nat.zero_add] at hs; exact hs
      have hbt : ∀ s ∈ as, s = 0 ∨ s = 1 := fun v hv => hb v (List.mem_cons_of_mem a hv)
      match i, j with
      | 0, _ => rw [List.getElem?_cons_zero, h0] at hi; exact absurd hi (by norm_num)
      | _, 0 => rw [List.getElem?_cons_zero, h0] at hj; exact absurd hj (by norm_num)
      | i' + 1, j' + 1 =>
        rw [List.getElem?_cons_succ] at hi hj
        exact congrArg (· + 1) (ih hbt hsum i' j' hi hj)
    ·
      have hsum : as.sum = 0 := by simp only [List.sum_cons, h1] at hs; omega
      have hz : ∀ x ∈ as, x = 0 := all_zero_of_sum_zero hsum
      have hno : ∀ k : Nat, as[k]? ≠ some 1 := by
        intro k hk
        have hmem : (1 : Nat) ∈ as := List.mem_of_getElem? hk
        exact absurd (hz 1 hmem) (by norm_num)
      match i, j with
      | 0, 0 => rfl
      | 0, j' + 1 => rw [List.getElem?_cons_succ] at hj; exact absurd hj (hno j')
      | i' + 1, _ => rw [List.getElem?_cons_succ] at hi; exact absurd hi (hno i')

/-- One selected class index and its block proof, with the bindings they carry. -/
theorem selected_block_binding {V : ProofSystem} {cfg : Config} {w : StepWitness V}
    (B : BlockComponents V cfg w) :
    ∃ (i : Nat) (pr : V.Comp),
      w.sels[i]? = some 1 ∧ w.classProofs[i]? = some pr
      ∧ V.CompVerified (cfg.classVkTags.getD i 0) pr
      ∧ (∀ j, j < 12 → w.oldRoot.getD j 0 = (V.compPis pr).getD j 0)
      ∧ (∀ k, k < 8 → (V.compPis pr).getD (cfg.blockAirLen + k) 0
            = (cfg.classPreproc.getD i []).getD k 0)
      ∧ (cfg.bridgeEnabled = true → ∀ j, j < 12 →
            w.blockDigest.getD j 0 = (V.compPis pr).getD (cfg.bridgeDigestOff + j) 0) := by
  have hsum := sels_sum_one B
  obtain ⟨i, hi⟩ := exists_selected w.sels B.sels_bool hsum
  have hilt : i < w.sels.length := by
    rcases List.getElem?_eq_some_iff.mp hi with ⟨h, -⟩; exact h
  have hplt : i < w.classProofs.length := by rw [B.classes_len]; rw [B.sels_len] at hilt; exact hilt
  have hp : w.classProofs[i]? = some w.classProofs[i] := List.getElem?_eq_getElem hplt
  set pr := w.classProofs[i] with hpr
  have hcollapse : ∀ (vals : List Nat), vals.length = 4 →
      (List.zipWith (· * ·) w.sels vals).sum = vals.getD i 0 := by
    intro vals hvl
    obtain ⟨i', hi', hval⟩ := oneHot_collapse w.sels vals B.sels_bool hsum
    have : i' = i := selected_unique w.sels B.sels_bool hsum i' i hi' hi
    rw [hval, this]
  refine ⟨i, pr, hi, hp, B.selected_verified i pr hi hp, ?_, ?_, ?_⟩
  ·
    intro j hj
    have hmux : oneHotAt V w.sels w.classProofs j
        = (w.classProofs.map (fun q => (V.compPis q).getD j 0)).getD i 0 := by
      refine hcollapse _ ?_
      rw [List.length_map, B.classes_len]
    have hsel : (w.classProofs.map (fun q => (V.compPis q).getD j 0)).getD i 0
        = (V.compPis pr).getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hp]; rfl
    have hcan : (V.compPis pr).getD j 0 < p := by
      rcases Nat.lt_or_ge j ((V.compPis pr).length) with hlt | hge
      · exact B.class_pis_canon pr (List.mem_of_getElem? hp) _
          (Specie.GetD.eq_getElem _ _ hlt ▸ List.getElem_mem hlt)
      · rw [Specie.GetD.eq_default _ _ hge]; exact Nat.pos_of_ne_zero (by norm_num [p, Specie.Poseidon2.p])
    rw [B.oldRoot_routed_mod j hj, hmux, hsel, Nat.mod_eq_of_lt hcan]
  ·
    intro k hk
    have hmuxL : oneHotPreproc V w.sels w.classProofs cfg.blockAirLen k
        = (V.compPis pr).getD (cfg.blockAirLen + k) 0 := by
      have h := hcollapse (w.classProofs.map (fun q => (V.compPis q).getD (cfg.blockAirLen + k) 0))
        (by rw [List.length_map, B.classes_len])
      rw [oneHotPreproc, h, List.getD_eq_getElem?_getD, List.getElem?_map, hp]; rfl
    have hmuxR : oneHotCanon w.sels cfg.classPreproc k
        = (cfg.classPreproc.getD i []).getD k 0 := by
      have h := hcollapse (cfg.classPreproc.map (fun c => c.getD k 0))
        (by rw [List.length_map, B.classPreproc_len])
      rw [oneHotCanon, h, getD_map_zero (fun c => c.getD k 0) [] (by simp)]
    have hcanL : (V.compPis pr).getD (cfg.blockAirLen + k) 0 < p := by
      have hlt : cfg.blockAirLen + k < (V.compPis pr).length := by
        rw [B.class_pis_len pr (List.mem_of_getElem? hp), B.blockWrapLen_eq]; omega
      exact B.class_pis_canon pr (List.mem_of_getElem? hp) _
        (Specie.GetD.eq_getElem _ _ hlt ▸ List.getElem_mem hlt)
    have hcanR : (cfg.classPreproc.getD i []).getD k 0 < p := by
      rcases Nat.lt_or_ge i cfg.classPreproc.length with hlt | hge
      · have hmem : cfg.classPreproc.getD i [] ∈ cfg.classPreproc := by
          rw [Specie.GetD.eq_getElem _ _ hlt]; exact List.getElem_mem hlt
        have hwk : k < (cfg.classPreproc.getD i []).length := by
          rw [B.classPreproc_widths _ hmem]; exact hk
        exact B.classPreproc_canon _ hmem _
          (Specie.GetD.eq_getElem _ _ hwk ▸ List.getElem_mem hwk)
      · rw [Specie.GetD.eq_default _ _ hge]
        simp only [List.getD_nil]
        exact Nat.pos_of_ne_zero (by norm_num [p, Specie.Poseidon2.p])
    have hpin := B.preproc_pinned_mod k hk
    rw [hmuxL, hmuxR, Nat.mod_eq_of_lt hcanL, Nat.mod_eq_of_lt hcanR] at hpin
    exact hpin
  ·
    intro hbr j hj
    have hmux : oneHotAt V w.sels w.classProofs (cfg.bridgeDigestOff + j)
        = (V.compPis pr).getD (cfg.bridgeDigestOff + j) 0 := by
      have h := hcollapse (w.classProofs.map
        (fun q => (V.compPis q).getD (cfg.bridgeDigestOff + j) 0))
        (by rw [List.length_map, B.classes_len])
      rw [oneHotAt, h, List.getD_eq_getElem?_getD, List.getElem?_map, hp]; rfl
    have hcan : (V.compPis pr).getD (cfg.bridgeDigestOff + j) 0 < p := by
      have hlt : cfg.bridgeDigestOff + j < (V.compPis pr).length := by
        rw [B.class_pis_len pr (List.mem_of_getElem? hp), B.blockWrapLen_eq]
        have := B.bridgeDigest_in_air hbr
        omega
      exact B.class_pis_canon pr (List.mem_of_getElem? hp) _
        (Specie.GetD.eq_getElem _ _ hlt ▸ List.getElem_mem hlt)
    rw [B.blockDigest_routed_mod hbr j hj, hmux, Nat.mod_eq_of_lt hcan]

/-- The selected slot's block wrap is verified under its class's baked key. -/
theorem selected_block_verified {V : ProofSystem} {cfg : Config} {w : StepWitness V}
    (B : BlockComponents V cfg w) :
    ∃ (i : Nat) (pr : V.Comp), w.sels[i]? = some 1 ∧ w.classProofs[i]? = some pr
      ∧ V.CompVerified (cfg.classVkTags.getD i 0) pr := by
  obtain ⟨i, pr, hi, hp, hv, -, -⟩ := selected_block_binding B
  exact ⟨i, pr, hi, hp, hv⟩


/-- The state-root mux as an exact equality. -/
theorem root_select {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) :
    selList w.cond w.inner.rLatest cur.rInitial = w.oldRoot := by
  rw [← SC.root_select_mod]
  exact (selModList_eq_selList SC.cond_bool SC.inner_rLatest_canon SC.rInitial_canon).symm

/-- The identifier mux as an exact equality. -/
theorem id_select {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) :
    selList w.cond w.inner.idLatest cur.idInitial = w.hashPrev := by
  rw [← SC.id_select_mod]
  exact (selModList_eq_selList SC.cond_bool SC.inner_idLatest_canon SC.idInitial_canon).symm

/-- The ring mux as an exact equality. -/
theorem q_select {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) :
    selList w.cond w.inner.qLatest cur.qInitial = w.enteringQ := by
  rw [← SC.q_select_mod]
  exact (selModList_eq_selList SC.cond_bool SC.inner_qLatest_canon SC.qInitial_canon).symm



theorem bitsVal_bit : ∀ (bs : List Nat), (∀ b ∈ bs, b ≤ 1) → ∀ j, j < bs.length →
    bitsVal bs / 2 ^ j % 2 = bs.getD j 0 := by
  intro bs hb j
  induction bs generalizing j with
  | nil => intro h; simp at h
  | cons b bs ih =>
    intro hj
    have hb1 : b ≤ 1 := hb b (List.mem_cons_self)
    have hbt : ∀ x ∈ bs, x ≤ 1 := fun x hx => hb x (List.mem_cons_of_mem b hx)
    match j with
    | 0 =>
      show (b + 2 * bitsVal bs) / 1 % 2 = b
      rw [Nat.div_one]
      omega
    | (k + 1) =>
      have hk : k < bs.length := by simpa using hj
      show bitsVal (b :: bs) / 2 ^ (k + 1) % 2 = bs.getD k 0
      have hbv : bitsVal (b :: bs) = b + 2 * bitsVal bs := rfl
      have hhalf : bitsVal (b :: bs) / 2 = bitsVal bs := by rw [hbv]; omega
      rw [pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, hhalf]
      exact ih hbt k hk

theorem trailingOnes_le_of_bit_zero : ∀ (k j n : Nat), j < k → n / 2 ^ j % 2 = 0 →
    Specie.History.trailingOnes k n ≤ j := by
  intro k
  induction k with
  | zero => intro j n hj; omega
  | succ k ih =>
    intro j n hj hbit
    match j with
    | 0 =>
      show Specie.History.trailingOnes (k + 1) n ≤ 0
      rw [Specie.History.trailingOnes]
      rw [if_neg (by simpa using hbit)]
    | (m + 1) =>
      rw [Specie.History.trailingOnes]
      by_cases hodd : n % 2 = 1
      · rw [if_pos hodd]
        have hbit' : (n / 2) / 2 ^ m % 2 = 0 := by
          rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← pow_succ]
          exact hbit
        have := ih m (n / 2) (by omega) hbit'
        omega
      · rw [if_neg hodd]; omega

theorem hist_carry_one_of_all_bits {V : ProofSystem} {cfg : Config} {cur : AggPIs}
    {w : StepWitness V} (SC : StepConstraints V cfg cur w) (hh : cfg.historyEnabled = true) :
    ∀ i, i ≤ 24 → (∀ j, j < i → w.heightBits.getD j 0 = 1) → w.histCarry i = 1 := by
  intro i
  induction i with
  | zero => intro _ _; exact SC.hist_carry_init hh
  | succ i ih =>
    intro hle hall
    rw [SC.hist_carry_step hh i (by omega), ih (by omega) (fun j hj => hall j (by omega)),
      hall i (by omega)]

theorem hist_some_bit_clear {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hh : cfg.historyEnabled = true) :
    ∃ j, j < 24 ∧ w.heightBits.getD j 0 = 0 := by
  by_contra hno
  push_neg at hno
  have hall : ∀ j, j < 24 → w.heightBits.getD j 0 = 1 := by
    intro j hj
    have hb : w.heightBits.getD j 0 ≤ 1 := by
      rcases Nat.lt_or_ge j w.heightBits.length with hlt | hge
      · exact SC.heightBits_bool _ (by
          rw [Specie.GetD.eq_getElem _ _ hlt]; exact List.getElem_mem hlt)
      · rw [Specie.GetD.eq_default _ _ hge]; omega
    have hne := hno j hj
    omega
  have h1 := hist_carry_one_of_all_bits SC hh 24 (by omega) hall
  rw [SC.hist_carry_final hh] at h1
  exact absurd h1 (by norm_num)

theorem hist_count_bit_clear {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hh : cfg.historyEnabled = true) :
    ∃ j, j < 24 ∧ bitsVal (w.heightBits.take 24) / 2 ^ j % 2 = 0 := by
  obtain ⟨j, hj, hz⟩ := hist_some_bit_clear SC hh
  have hlen : (w.heightBits.take 24).length = 24 := by
    rw [List.length_take, SC.heightBits_len]; norm_num
  have htk : (w.heightBits.take 24).getD j 0 = w.heightBits.getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
    rw [if_pos hj]
  refine ⟨j, hj, ?_⟩
  rw [bitsVal_bit _ (fun b hb => SC.heightBits_bool b (List.mem_of_mem_take hb)) j
    (by rw [hlen]; exact hj), htk]
  exact hz

/-- The history count is a 24-bit value with a clear bit, so an append is defined. -/
theorem hist_canAppend {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hh : cfg.historyEnabled = true) :
    Specie.Block.HistoryConcrete.CanAppend (bitsVal (w.heightBits.take 24)) := by
  obtain ⟨j, hj, hbit⟩ := hist_count_bit_clear SC hh
  have hlen : (w.heightBits.take 24).length = 24 := by
    rw [List.length_take, SC.heightBits_len]; norm_num
  have hlt : bitsVal (w.heightBits.take 24) < 2 ^ 24 := by
    have := bitsVal_lt (bs := w.heightBits.take 24)
      (fun b hb => SC.heightBits_bool b (List.mem_of_mem_take hb))
    rw [hlen] at this; exact this
  have hne : bitsVal (w.heightBits.take 24) ≠ 16777215 := by
    intro heq
    rw [heq] at hbit
    interval_cases j <;> simp at hbit
  unfold Specie.Block.HistoryConcrete.CanAppend Specie.Block.HistoryConcrete.HIST_MAX_HEIGHT
  omega

/-- The carry constraint implies the history append succeeds. -/
theorem hist_append_succeeds {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hh : cfg.historyEnabled = true)
    (node : List Nat → List Nat → List Nat) (F : Specie.History.Frontier (List Nat))
    (hcount : F.count = bitsVal (w.heightBits.take 24)) (leaf : List Nat) :
    ∃ G, Specie.History.append node F leaf = some G := by
  obtain ⟨j, hj, hz⟩ := hist_some_bit_clear SC hh
  have hlen : (w.heightBits.take 24).length = 24 := by
    rw [List.length_take, SC.heightBits_len]; norm_num
  have htk : (w.heightBits.take 24).getD j 0 = w.heightBits.getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
    rw [if_pos hj]
  have hbit : bitsVal (w.heightBits.take 24) / 2 ^ j % 2 = 0 := by
    rw [bitsVal_bit _ (fun b hb => SC.heightBits_bool b (List.mem_of_mem_take hb)) j
      (by rw [hlen]; exact hj), htk]
    exact hz
  have hto : Specie.History.trailingOnes Specie.History.PEAKS F.count < Specie.History.PEAKS := by
    rw [hcount]
    have := trailingOnes_le_of_bit_zero 24 j (bitsVal (w.heightBits.take 24)) hj hbit
    show Specie.History.trailingOnes 24 _ < 24
    omega
  rw [Specie.History.append, if_pos hto]
  exact ⟨_, rfl⟩


/-- The step's peaks list represents frontier F at count n. -/
def FrontierRepL (F : Specie.History.Frontier (List Nat)) (peaks : List (List Nat)) (n : Nat) : Prop :=
  F.count = n ∧ ∀ i, i < 24 → F.slot i = if Nat.testBit n i then some (peaks.getD i []) else none

theorem repL_occupied {F : Specie.History.Frontier (List Nat)} {peaks : List (List Nat)} {n i : Nat}
    (R : FrontierRepL F peaks n) (hi : i < 24) (hb : Nat.testBit n i) :
    F.slot i = some (peaks.getD i []) := by
  rw [R.2 i hi, if_pos hb]

theorem repL_empty {F : Specie.History.Frontier (List Nat)} {peaks : List (List Nat)} {n i : Nat}
    (R : FrontierRepL F peaks n) (hi : i < 24) (hb : ¬ Nat.testBit n i) :
    F.slot i = none := by
  rw [R.2 i hi, if_neg hb]

theorem repL_occupied_zero_peak {n i : Nat} (hi : i < 24) (hb : Nat.testBit n i) :
    ∃ (F : Specie.History.Frontier (List Nat)) (peaks : List (List Nat)),
      FrontierRepL F peaks n ∧ peaks.getD i [] = List.replicate 12 0
        ∧ F.slot i = some (List.replicate 12 0) := by
  refine ⟨{ slot := fun j => if Nat.testBit n j then some (List.replicate 12 0) else none, count := n },
          List.replicate 24 (List.replicate 12 0), ⟨rfl, fun j hj => ?_⟩, ?_, ?_⟩
  · rw [Specie.GetD.eq_getElem _ _ (by rw [List.length_replicate]; exact hj), List.getElem_replicate]
  · rw [Specie.GetD.eq_getElem _ _ (by rw [List.length_replicate]; exact hi), List.getElem_replicate]
  · simp only []
    rw [if_pos hb]


def slotsToList (f : Nat → List Nat) : List (List Nat) := (List.range 24).map f

theorem slotsToList_len (f : Nat → List Nat) : (slotsToList f).length = 24 := by
  rw [slotsToList, List.length_map, List.length_range]

theorem slotsToList_get (f : Nat → List Nat) (i : Nat) (hi : i < 24) :
    (slotsToList f).getD i [] = f i := by
  rw [slotsToList, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [List.length_range]; exact hi), List.getElem_range]
  rfl

theorem frontierRepL_of_rep {F : Specie.History.Frontier (List Nat)} {f : Nat → List Nat} {n : Nat}
    (R : Specie.Block.HistoryConcrete.FrontierRep F f n) : FrontierRepL F (slotsToList f) n := by
  refine ⟨R.1, fun i hi => ?_⟩
  rw [slotsToList_get f i hi]
  exact R.2 i (by rw [Specie.Block.HistoryConcrete.HIST_PEAKS]; exact hi)

theorem rep_of_frontierRepL {F : Specie.History.Frontier (List Nat)} {peaks : List (List Nat)}
    {n : Nat} (R : FrontierRepL F peaks n) :
    Specie.Block.HistoryConcrete.FrontierRep F (fun i => peaks.getD i []) n := by
  refine ⟨R.1, fun i hi => ?_⟩
  exact R.2 i (by rw [Specie.Block.HistoryConcrete.HIST_PEAKS] at hi; exact hi)

def slotFixture : Nat → List Nat :=
  fun i => if i = 0 then [1] else if i = 23 then [23] else if i = 24 then [24] else []

theorem slotsToList_asymmetric :
    (slotsToList slotFixture).getD 0 [] = [1]
    ∧ (slotsToList slotFixture).getD 23 [] = [23]
    ∧ (slotsToList slotFixture).getD 24 [] = []
    ∧ slotFixture 24 = [24] := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · rw [slotsToList_get _ 0 (by omega)]; rfl
  · rw [slotsToList_get _ 23 (by omega)]; rfl
  · rw [Specie.GetD.eq_default _ _ (by rw [slotsToList_len])]

/-- The configured append, defined from the fixed-width append run. -/
def histAppendFromRun (zero : List Nat) (node : List Nat → List Nat → List Nat)
    (peaks : List (List Nat)) (bits leaf : List Nat) : List (List Nat) :=
  slotsToList (Specie.Block.HistoryConcrete.appendRun zero node (bitsVal bits)
    ⟨fun i => peaks.getD i [], true, leaf⟩ Specie.Block.HistoryConcrete.HIST_PEAKS).peaks

theorem histAppendFromRun_len (zero : List Nat) (node : List Nat → List Nat → List Nat)
    (peaks : List (List Nat)) (bits leaf : List Nat) :
    (histAppendFromRun zero node peaks bits leaf).length = 24 := by
  rw [histAppendFromRun, slotsToList_len]

/-- Supplied: the configured append agrees with `Specie.History.append` on representable inputs. -/
structure HistOpsSemantics (cfg : Config) : Prop where
  append_represents : ∀ (peaks : List (List Nat)) (bits leaf : List Nat)
      (F G : Specie.History.Frontier (List Nat)),
    Specie.Block.HistoryConcrete.CanAppend (bitsVal bits) →
    FrontierRepL F peaks (bitsVal bits) →
    Specie.History.append cfg.nodeOf F leaf = some G →
      FrontierRepL G (cfg.histAppendOf peaks bits leaf) (bitsVal bits + 1)
  append_width : ∀ (peaks : List (List Nat)) (bits leaf : List Nat),
    (cfg.histAppendOf peaks bits leaf).length = 24


theorem appendRun_const (c : List Nat) (n : Nat) (f : Nat → List Nat)
    (hf : ∀ i, i < 24 → f i = c) :
    ∀ k, k ≤ 24 →
      (Specie.Block.HistoryConcrete.appendRun c (fun _ _ => c) n ⟨f, true, c⟩ k).carryVal = c
      ∧ ∀ i, i < 24 →
          (Specie.Block.HistoryConcrete.appendRun c (fun _ _ => c) n ⟨f, true, c⟩ k).peaks i = c := by
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, fun i hi => hf i hi⟩
  | succ k ih =>
    intro hk
    obtain ⟨hv, hp⟩ := ih (by omega)
    have hstep : Specie.Block.HistoryConcrete.appendRun c (fun _ _ => c) n ⟨f, true, c⟩ (k + 1)
        = Specie.Block.HistoryConcrete.appendStep c (fun _ _ => c) n
            (Specie.Block.HistoryConcrete.appendRun c (fun _ _ => c) n ⟨f, true, c⟩ k) k := rfl
    refine ⟨?_, ?_⟩
    · rw [hstep]
      unfold Specie.Block.HistoryConcrete.appendStep
      simp only []
      split_ifs
      · rfl
      · exact hv
    · intro i hi
      rw [hstep]
      unfold Specie.Block.HistoryConcrete.appendStep
      simp only []
      split_ifs with h1 h2 h3
      · rfl
      · exact hv
      · exact hp k (by omega)
      · exact hp i hi

theorem histAppendFromRun_const (c : List Nat) (peaks : List (List Nat)) (bits : List Nat)
    (hp : ∀ i, i < 24 → peaks.getD i [] = c) :
    histAppendFromRun c (fun _ _ => c) peaks bits c = List.replicate 24 c := by
  obtain ⟨-, hall⟩ := appendRun_const c (bitsVal bits) (fun i => peaks.getD i []) hp 24 (le_refl _)
  refine List.ext_getElem (by rw [histAppendFromRun_len, List.length_replicate]) ?_
  intro m h1 h2
  have hm : m < 24 := by rw [histAppendFromRun_len] at h1; exact h1
  rw [List.getElem_replicate]
  have := slotsToList_get (Specie.Block.HistoryConcrete.appendRun c (fun _ _ => c) (bitsVal bits)
    ⟨fun i => peaks.getD i [], true, c⟩ Specie.Block.HistoryConcrete.HIST_PEAKS).peaks m hm
  rw [← Specie.GetD.eq_getElem _ _ h1, histAppendFromRun, this]
  exact hall m hm


theorem concreteAppend_eq_run {α : Type} (zero : α) (node : α → α → α) (f : Nat → α) (n : Nat) (x : α)
    (hn : Specie.Block.HistoryConcrete.CanAppend n) :
    Specie.Block.HistoryConcrete.concreteAppend zero node f n x
      = some ((Specie.Block.HistoryConcrete.appendRun zero node n ⟨f, true, x⟩
          Specie.Block.HistoryConcrete.HIST_PEAKS).peaks, n + 1) := by
  unfold Specie.Block.HistoryConcrete.CanAppend at hn
  rw [Specie.Block.HistoryConcrete.concreteAppend, if_pos hn]

theorem append_represents_of_run {zero : List Nat} {node : List Nat → List Nat → List Nat}
    (peaks : List (List Nat)) (bits leaf : List Nat)
    (F G : Specie.History.Frontier (List Nat))
    (hn : Specie.Block.HistoryConcrete.CanAppend (bitsVal bits))
    (hR : FrontierRepL F peaks (bitsVal bits))
    (hG : Specie.History.append node F leaf = some G) :
    FrontierRepL G (histAppendFromRun zero node peaks bits leaf) (bitsVal bits + 1) := by
  obtain ⟨p', hp, hr⟩ := Specie.Block.HistoryConcrete.concreteAppend_agrees zero node leaf
    (rep_of_frontierRepL hR) hn hG
  rw [concreteAppend_eq_run zero node _ _ leaf hn] at hp
  have hpe : (Specie.Block.HistoryConcrete.appendRun zero node (bitsVal bits)
      ⟨fun i => peaks.getD i [], true, leaf⟩ Specie.Block.HistoryConcrete.HIST_PEAKS).peaks = p' := by
    injection hp with hp
    exact (Prod.mk.injEq _ _ _ _ ▸ hp).1
  rw [histAppendFromRun, hpe]
  exact frontierRepL_of_rep hr

/-- Any configuration whose append is the defined one satisfies the semantics. -/
theorem histOpsSemantics_of_run {cfg : Config} {node : List Nat → List Nat → List Nat}
    (hnode : cfg.nodeOf = node)
    (happ : cfg.histAppendOf = histAppendFromRun (List.replicate 12 0) node) :
    HistOpsSemantics cfg := by
  refine ⟨?_, ?_⟩
  · intro peaks bits leaf F G hn hR hG
    rw [happ]
    rw [hnode] at hG
    exact append_represents_of_run peaks bits leaf F G hn hR hG
  · intro peaks bits leaf
    rw [happ, histAppendFromRun_len]


theorem reg_entering_select {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hb : cfg.bridgeEnabled = true) :
    selList w.cond w.inner.regLatest cur.regInitial = w.aggRegIn := by
  rw [← SC.reg_entering_mod hb]
  exact (selModList_eq_selList SC.cond_bool SC.inner_regLatest_canon SC.regInitial_canon).symm

theorem null_entering_select {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hb : cfg.bridgeEnabled = true) :
    selList w.cond w.inner.nullLatest cur.nullInitial = w.aggNullIn := by
  rw [← SC.null_entering_mod hb]
  exact (selModList_eq_selList SC.cond_bool SC.inner_nullLatest_canon SC.nullInitial_canon).symm

theorem peaks_entering_select {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hh : cfg.historyEnabled = true) (s : Nat) (hs : s < 24) :
    selList w.cond (w.inner.histPeaks.getD s [])
        (if s = 0 then w.histLeaf0 else List.replicate 12 0)
      = w.enteringPeaks.getD s [] := by
  rw [← SC.peaks_entering_mod hh s hs]
  refine (selModList_eq_selList SC.cond_bool (SC.peaks_slot_canon s hs) ?_).symm
  by_cases h0 : s = 0
  · rw [if_pos h0]; exact SC.histLeaf0_canon
  · rw [if_neg h0]
    intro v hv
    simp only [List.mem_replicate] at hv
    rw [hv.2]; unfold p Specie.Poseidon2.p; norm_num

/-- At an enabled step the entering bridge pair is the predecessor's exiting pair. -/
theorem bridge_continuity {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hb : cfg.bridgeEnabled = true) (hc : w.cond = 1) :
    w.aggRegIn = w.inner.regLatest ∧ w.aggNullIn = w.inner.nullLatest := by
  refine ⟨?_, ?_⟩
  · rw [← reg_entering_select SC hb, hc,
      selList_one (by rw [SC.inner_regLatest_len, SC.regInitial_len])]
  · rw [← null_entering_select SC hb, hc,
      selList_one (by rw [SC.inner_nullLatest_len, SC.nullInitial_len])]

/-- At an enabled step the entering history frontier is the predecessor's exiting one. -/
theorem hist_continuity {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hh : cfg.historyEnabled = true) (hc : w.cond = 1) :
    ∀ s, s < 24 → w.enteringPeaks.getD s [] = w.inner.histPeaks.getD s [] := by
  intro s hs
  have hlen : (w.inner.histPeaks.getD s []).length
      = (if s = 0 then w.histLeaf0 else List.replicate 12 0).length := by
    by_cases h0 : s = 0
    · rw [if_pos h0, SC.f1_slot0, SC.peaks_slot_len s hs]
    · rw [if_neg h0, List.length_replicate, SC.peaks_slot_len s hs]
  rw [← peaks_entering_select SC hh s hs, hc, selList_one hlen]

theorem hist_bits_are_the_height {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hb : cur.height < 2 ^ 24) :
    bitsVal (w.heightBits.take 24) = cur.height := by
  have h := bitsVal_take_eq_mod (bs := w.heightBits) (h := cur.height) (d := 24)
    SC.heightBits_bool SC.height_recon (by rw [SC.heightBits_len]; omega)
  rw [h]
  exact Nat.mod_eq_of_lt hb


theorem append_slots {node : List Nat → List Nat → List Nat}
    {F G : Specie.History.Frontier (List Nat)} {leaf : List Nat}
    (hG : Specie.History.append node F leaf = some G) :
    (∀ i, i < Specie.History.trailingOnes Specie.History.PEAKS F.count → G.slot i = none)
    ∧ G.slot (Specie.History.trailingOnes Specie.History.PEAKS F.count)
        = some (Specie.History.mergeUp node F leaf
            (Specie.History.trailingOnes Specie.History.PEAKS F.count))
    ∧ (∀ i, Specie.History.trailingOnes Specie.History.PEAKS F.count < i → G.slot i = F.slot i) := by
  rw [Specie.History.append] at hG
  split_ifs at hG with hlt
  injection hG with hG
  subst hG
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; simp only []; rw [if_pos hi]
  · simp only []
    rw [if_neg (by omega), if_true]
  · intro i hi
    simp only []
    rw [if_neg (by omega), if_neg (by omega)]

/-- The exit frontier represents the modelled append at the advanced count. -/
theorem hist_exit_is_model_append {V : ProofSystem} {cfg : Config} {cur : AggPIs}
    {w : StepWitness V} (SC : StepConstraints V cfg cur w) (HS : HistOpsSemantics cfg)
    (hh : cfg.historyEnabled = true) {F : Specie.History.Frontier (List Nat)}
    (hR : FrontierRepL F w.enteringPeaks (bitsVal (w.heightBits.take 24))) :
    ∃ G, Specie.History.append cfg.nodeOf F w.histLeafH = some G
      ∧ FrontierRepL G cur.histPeaks (bitsVal (w.heightBits.take 24) + 1) := by
  obtain ⟨G, hG⟩ := hist_append_succeeds SC hh cfg.nodeOf F hR.1 w.histLeafH
  refine ⟨G, hG, ?_⟩
  rw [SC.peaks_exit_is_append hh]
  exact HS.append_represents w.enteringPeaks (w.heightBits.take 24) w.histLeafH F G
    (hist_canAppend SC hh) hR hG

theorem hist_append_chain {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hh : cfg.historyEnabled = true) (hc : w.cond = 1)
    (hlen : w.enteringPeaks.length = 24) :
    cur.histPeaks
      = cfg.histAppendOf w.inner.histPeaks (w.heightBits.take 24) (cfg.histLeafOf cur.idLatest) := by
  have hpeaks : w.enteringPeaks = w.inner.histPeaks := by
    refine List.ext_getElem (by rw [hlen, SC.inner_peaks_len]) ?_
    intro n h1 h2
    have hn : n < 24 := by rw [hlen] at h1; exact h1
    have := hist_continuity SC hh hc n hn
    rwa [Specie.GetD.eq_getElem _ _ h1, Specie.GetD.eq_getElem _ _ h2] at this
  rw [SC.peaks_exit_is_append hh, hpeaks, SC.histLeafH_is_leaf hh]

/-- The base step's entering bridge state. -/
theorem base_bridge {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hb : cfg.bridgeEnabled = true) (hc : w.cond = 0) :
    w.aggRegIn = cfg.regGenesis ∧ w.aggNullIn = cfg.nullGenesis := by
  refine ⟨?_, ?_⟩
  · rw [← reg_entering_select SC hb, hc,
      selList_zero (by rw [SC.inner_regLatest_len, SC.regInitial_len]), SC.reg_initial_pinned hb]
  · rw [← null_entering_select SC hb, hc,
      selList_zero (by rw [SC.inner_nullLatest_len, SC.nullInitial_len]), SC.null_initial_pinned hb]

/-- The base step's entering frontier, up to the configured leaf function. -/
theorem base_frontier {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (hh : cfg.historyEnabled = true) (hc : w.cond = 0) :
    w.enteringPeaks.getD 0 [] = cfg.histLeafOf cur.idInitial
      ∧ ∀ s, 0 < s → s < 24 → w.enteringPeaks.getD s [] = List.replicate 12 0 := by
  refine ⟨?_, ?_⟩
  · rw [← SC.histLeaf0_is_leaf hh,
      ← peaks_entering_select SC hh 0 (by omega), hc, if_pos rfl,
      selList_zero (by rw [SC.peaks_slot_len 0 (by omega), SC.f1_slot0])]
  · intro s hpos hs
    rw [← peaks_entering_select SC hh s hs, hc, if_neg (show ¬(s = 0) by omega),
      selList_zero (by rw [SC.peaks_slot_len s hs, List.length_replicate])]

/-- The ring slot is the natural-number remainder of the height. -/
theorem slot_eq_mod {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) :
    w.slot = [cur.height % 2 ^ cfg.ringDepth] := by
  have hd : cfg.ringDepth ≤ w.heightBits.length := by
    rw [SC.heightBits_len]; exact le_trans SC.ringDepth_le (by norm_num)
  have hlow := bitsVal_take_eq_mod SC.heightBits_bool SC.height_recon hd
  have hlt : bitsVal (w.heightBits.take cfg.ringDepth) < p := by
    rw [hlow]
    exact Nat.lt_trans (Nat.mod_lt _ (Nat.pow_pos (by norm_num)))
      (two_pow_lt_p SC.ringDepth_le)
  rw [SC.slot_connect_mod, Nat.mod_eq_of_lt hlt, hlow]

theorem slot_lt_p {V : ProofSystem} {cfg : Config} {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) :
    ∀ s ∈ w.slot, s < 2 ^ cfg.ringDepth ∧ s < p := by
  intro s hs
  rw [slot_eq_mod SC] at hs
  simp only [List.mem_singleton] at hs
  subst hs
  refine ⟨Nat.mod_lt _ (Nat.pow_pos (by norm_num)), ?_⟩
  exact Nat.lt_trans (Nat.mod_lt _ (Nat.pow_pos (by norm_num))) (two_pow_lt_p SC.ringDepth_le)

/-- The history-enabled height bound: the height is below 2^24. -/
def HeightBounded (pis : AggPIs) : Prop := pis.height < 2 ^ 24

theorem heightBounded_lt_p {pis : AggPIs} (h : HeightBounded pis) : pis.height < p := by
  unfold HeightBounded at h; unfold p Specie.Poseidon2.p; omega


/-- The trusted proof-system interfaces: descent and the internal verified relation. -/
structure Soundness (V : ProofSystem) (cfg : Config) : Prop where
  verified_of_accepted :
    ∀ (tip : TipValues) (agg : V.Proof), Accepted V cfg tip agg → V.InnerVerified cfg.vkTag agg
  descend :
    ∀ (agg : V.Proof), V.InnerVerified cfg.vkTag agg →
      ∃ w : StepWitness V,
        StepConstraints V cfg (V.pisOf agg) w
        ∧ StepComponents V cfg (V.pisOf agg) w
        ∧ WorkComponents V cfg w
        ∧ BlockComponents V cfg w
        ∧ NBitsComponents V w
        ∧ PowWordsComponents V cfg (V.pisOf agg) w
        ∧ (w.cond = 1 → ∃ (agg' : V.Proof),
            V.InnerVerified cfg.vkTag agg' ∧ V.pisOf agg' = w.inner)
  height_bounded_of_verified :
    cfg.historyEnabled = true →
    ∀ (agg : V.Proof), V.InnerVerified cfg.vkTag agg → HeightBounded (V.pisOf agg)



end Specie.Block.AggInterface
