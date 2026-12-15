
import Specie.Machines.CanonFree
import Specie.Machines.CoinCorr
import Specie.Machines.CompletenessAtBlock
import Specie.Machines.LaneInv
import Specie.Machines.Merkle
import Specie.Machines.MerklePath
import Specie.Machines.PermWiring
import Specie.Machines.Poseidon2Spec
import Specie.Machines.RailRecord
import Specie.Machines.RestInv
import Specie.Machines.SigLanes
import Specie.Protocol.SigVerifyInst
import Specie.Machines.WitnessSel

/-!
Canonicity of the block-determined selector lanes: every field-element cell the witness record
takes from the block body is a reduced value (below the field modulus 2130706433) and every
amount fits in 32 bits. The wire decoder guarantees this for the body; the lemmas here carry it
through the commit rows, placement, rail lanes, block record, layered rest, own record and
amount lanes sections (one namespace each), ending in canonicity of the block's own record.
-/



set_option maxHeartbeats 4000000

namespace Specie.Machines.SelCanon.CommitRows

open Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.LockAuth

/-- A word whose twelve limbs are all field elements. -/
def WCanon (w : Word) : Prop := ∀ i : Fin 12, 0 ≤ w i ∧ w i < 2130706433

theorem wcanon_PZ (a b : Word) : WCanon (Specie.Poseidon2.PZ a b) := fun i =>
  Specie.Machines.PermWiring.toInt_canon (Specie.Poseidon2.compress (Specie.Poseidon2.ofWord a) (Specie.Poseidon2.ofWord b) i.val)

theorem wcanon_ZERO : WCanon ZERO := fun i => ⟨le_refl _, by simp [ZERO]⟩

theorem wcanon_amount (a : Int) (h0 : 0 ≤ a) (h1 : a ≤ 4294967295) : WCanon (amountWord a) := by
  intro i
  unfold amountWord Specie.Protocol.w
  by_cases h : i.val = 0
  · simp only [h, if_true, lo16]; constructor <;> omega
  by_cases h' : i.val = 1
  · simp only [h', h, if_true, if_false, hi16]; constructor <;> omega
  · simp [h, h']

theorem wlimb_canon {W : Word} (hW : WCanon W) (l : Nat) : 0 ≤ wlimb W l ∧ wlimb W l < 2130706433 := by
  unfold wlimb
  by_cases h : l < 12
  · rw [dif_pos h]; exact hW ⟨l, h⟩
  · rw [dif_neg h]; constructor <;> norm_num

/-- The body's words and amounts are canonical, as the wire decoder enforces. -/
structure BodyCanon {Sig : Type} (H : Prim) (b : Body Sig) : Prop where
  cb : ∀ c ∈ b.coinbase, WCanon c.owner ∧ WCanon c.salt ∧ 0 ≤ c.amount ∧ c.amount ≤ 4294967295
  tin : ∀ tx ∈ b.txs, ∀ i ∈ tx.inputs, WCanon i.coin.owner ∧ WCanon i.coin.salt ∧ 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295
  tout : ∀ tx ∈ b.txs, ∀ o ∈ tx.outputs, WCanon o.coin.owner ∧ WCanon o.coin.salt ∧ 0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295
  tlock : ∀ tx ∈ b.txs, ∀ a cid mc, tx.kind = .lock a cid mc → WCanon mc ∧ WCanon cid.chainId ∧ 0 ≤ a ∧ a ≤ 4294967295
  treg : ∀ tx ∈ b.txs, ∀ cid p, tx.kind = .register cid p → WCanon cid
  mat : ∀ m ∈ b.matured, WCanon m.1
  rel : ∀ r ∈ b.releases, WCanon r.nf ∧ WCanon r.dest ∧ WCanon (H.releaseSalt r.nf) ∧ 0 ≤ r.net ∧ r.net ≤ 4294967295

/-- Every coin tuple the commit record lists is canonical. -/
theorem commitCoins_canon {Sig : Type} {H : Prim} {b : Body Sig} (BC : BodyCanon H b) :
    ∀ e ∈ commitCoins H b, ∀ x, e = some x → WCanon x.1 ∧ WCanon x.2.1 ∧ WCanon x.2.2 := by
  intro e he x hx
  subst hx
  unfold commitCoins at he
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at he
  rcases he with ((⟨c, hc, hce⟩ | ⟨m, -, hme⟩) | ⟨k, hk, hke⟩) | ⟨r, hr, hre⟩
  · obtain ⟨o1, o2, o3, o4⟩ := BC.cb c hc
    simp only [Option.some.injEq] at hce; subst hce
    exact ⟨wcanon_amount _ o3 o4, o1, o2⟩
  · exact absurd hme (by simp)
  · obtain ⟨tx, htx⟩ : ∃ tx, b.txs[k]? = some tx := ⟨_, List.getElem?_eq_getElem hk⟩
    rw [htx] at hke
    simp only [List.mem_append, List.mem_map] at hke
    have htxm := List.mem_of_getElem? htx
    rcases hke with (⟨i, hi, hie⟩ | ⟨o, ho, hoe⟩) | hke
    · obtain ⟨o1, o2, o3, o4⟩ := BC.tin tx htxm i hi
      simp only [Option.some.injEq] at hie; subst hie
      exact ⟨wcanon_amount _ o3 o4, o1, o2⟩
    · obtain ⟨o1, o2, o3, o4⟩ := BC.tout tx htxm o ho
      simp only [Option.some.injEq] at hoe; subst hoe
      exact ⟨wcanon_amount _ o3 o4, o1, o2⟩
    · cases hk' : tx.kind with
      | spend => rw [hk'] at hke; simp at hke
      | lock a cid mc =>
        rw [hk'] at hke
        simp only [List.mem_singleton, Option.some.injEq] at hke; subst hke
        obtain ⟨l1, l2, l3, l4⟩ := BC.tlock tx htxm a cid mc hk'
        exact ⟨wcanon_amount _ l3 l4, l1, l2⟩
      | register cid p =>
        rw [hk'] at hke
        simp only [List.mem_singleton, Option.some.injEq] at hke; subst hke
        exact ⟨BC.treg tx htxm cid p hk', BC.treg tx htxm cid p hk', wcanon_ZERO⟩
  · obtain ⟨o1, o2, o3, o4, o5⟩ := BC.rel r hr
    simp only [Option.some.injEq] at hre; subst hre
    exact ⟨wcanon_amount _ o4 o5, o2, o3⟩

def Cn (x : Int) : Prop := 0 ≤ x ∧ x < 2130706433

theorem inoOf_canon {Sig : Type} {H : Prim} {b : Body Sig} (BC : BodyCanon H b) (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y)
    (h : Nat) (rest : Nat → Nat → Int) (hr : ∀ r l, Cn (rest r l)) : ∀ r l, Cn (inoOf H b h rest r l) := by
  intro r l
  have zero : Cn 0 := ⟨le_refl _, by norm_num⟩
  unfold inoOf
  cases hc : (commitCoins H b)[r / h]? with
  | none =>
    simp only []
    split_ifs <;> first | exact zero | exact hr r l | exact wlimb_canon (by rw [hHP]; exact wcanon_PZ _ _) _
  | some e =>
    cases e with
    | none => simp only []; exact hr r l
    | some x =>
      obtain ⟨aw, ow, sl⟩ := x
      have hm : (commitCoins H b)[r / h]? = some (some (aw, ow, sl)) := hc
      have hcan := commitCoins_canon BC (some (aw, ow, sl)) (List.mem_of_getElem? hm) (aw, ow, sl) rfl
      obtain ⟨c1, c2, c3⟩ := hcan
      simp only []
      split_ifs <;> first | exact wlimb_canon c1 _ | exact wlimb_canon c2 _ | exact wlimb_canon c3 _ | exact wlimb_canon (by rw [hHP]; exact wcanon_PZ _ _) _ | exact hr r l | exact zero

theorem lkwOf_canon (h : Nat) (ino : Nat → Nat → Int) (hi : ∀ r l, Cn (ino r l)) : ∀ r l, Cn (lkwOf h ino r l) := by
  intro r l
  unfold lkwOf
  split_ifs
  · exact hi _ _
  · exact hi _ _
  · exact hi _ _
  · exact ⟨le_refl _, by norm_num⟩

theorem nfOf_canon {Sig : Type} {H : Prim} {b : Body Sig} (BC : BodyCanon H b) (h : Nat) (rest : Nat → Nat → Int) (hr : ∀ r l, Cn (rest r l)) :
    ∀ r l, Cn (nfOf H b h rest r l) := by
  intro r l
  unfold nfOf
  cases hc : (segNF H b)[r / h]? with
  | none => exact hr r l
  | some e =>
    cases e with
    | none => exact hr r l
    | some nf =>
      have hm : (segNF H b)[r / h]? = some (some nf) := hc
      have hmem := List.mem_of_getElem? hm
      unfold segNF at hmem
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hmem
      rcases hmem with ((⟨c, -, hce⟩ | ⟨m, -, hme⟩) | ⟨k, -, hke⟩) | ⟨rl, hrl, hre⟩
      · exact absurd hce (by simp)
      · exact absurd hme (by simp)
      · cases hk : b.txs[k]? with
        | none => rw [hk] at hke; simp at hke
        | some tx => rw [hk] at hke; simp only [List.mem_map] at hke; obtain ⟨_, -, hh⟩ := hke; exact absurd hh (by simp)
      · simp only [Option.some.injEq] at hre; subst hre
        exact wlimb_canon (BC.rel rl hrl).1 l

end Specie.Machines.SelCanon.CommitRows



set_option maxHeartbeats 4000000

namespace Specie.Machines.SelCanon.Placement

open Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.SelCanon.CommitRows

theorem accBits_lt (b : Nat → Bool) (st : Nat) : ∀ m, accBits b st m < 2 ^ m := by
  intro m
  induction m with
  | zero => simp [accBits]
  | succ m ih =>
    simp only [accBits, pow_succ]
    have : bitN b (st + m) ≤ 1 := by unfold bitN; split_ifs <;> omega
    nlinarith [Nat.pow_pos (n := m) (by norm_num : 0 < 2)]

theorem accBits_cn (b : Nat → Bool) (st m : Nat) (hm : m ≤ 30) : Cn ((accBits b st m : Nat) : Int) := by
  have h1 := accBits_lt b st m
  have h2 : 2 ^ m ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hm
  constructor
  · exact Int.natCast_nonneg _
  · have : accBits b st m < 2130706433 := by omega
    exact_mod_cast this

theorem sopw_01 {ss : List Specie.Protocol.ExecLink.OpSpec} {h : Nat} {s : SelData} (hpl : PlaceRec ss h s) (hop : opPreds (otOf ss h) s) (e : Nat) :
    sopwAt s h e = 0 ∨ sopwAt s h e = 1 := by
  obtain ⟨-, -, -, hL, hG, -, -⟩ := hop
  obtain ⟨L, hscb, hL1⟩ := hpl.scb2
  have ot0 := hpl.ot0
  unfold sopwAt
  have hA : e < h → s.pSLOCKW e = false ∧ s.pSREGW e = false := by
    intro he
    have : otOf ss h e = some 1 := by
      unfold otOf at ot0 ⊢
      rw [Nat.div_eq_of_lt he]; simpa using ot0
    rw [hL, hG]; simp [this]
  have hB : s.pSCB2 e = true → s.pSLOCKW e = false ∧ s.pSREGW e = false ∧ ¬ e < h := by
    intro hb
    rw [hscb] at hb
    simp only [decide_eq_true_eq] at hb
    obtain ⟨hb1, hb2⟩ := hb
    have : otOf ss h e = some 1 := by
      have := hL1 hb2
      have hh1 : h / h = 1 := Nat.div_self (by have := hpl.h19; omega)
      unfold otOf at this ⊢
      rw [hb1]; rw [hh1] at this; exact this
    refine ⟨?_, ?_, ?_⟩
    · rw [hL]; simp [this]
    · rw [hG]; simp [this]
    · intro hlt; have := Nat.div_eq_of_lt hlt; omega
  have hCD : s.pSLOCKW e = false ∨ s.pSREGW e = false := by
    rw [hL, hG]; by_cases h3 : otOf ss h e = some 3
    · right; simp [h3]
    · left; simp [h3]
  by_cases ha : s.pISACT e = true
  · simp only [ha, if_true, one_mul]
    by_cases hA' : e < h
    · obtain ⟨c1, c2⟩ := hA hA'
      have : s.pSCB2 e = false := by
        by_contra hb; have := (hB (by simpa using hb)).2.2; exact this hA'
      simp [hA', c1, c2, this]
    · by_cases hb : s.pSCB2 e = true
      · obtain ⟨c1, c2, -⟩ := hB hb
        simp [hA', hb, c1, c2]
      · have hb' : s.pSCB2 e = false := by simpa using hb
        have eA : (if e < h then (1 : Int) else 0) = 0 := if_neg hA'
        have eB : (if s.pSCB2 e = true then (1 : Int) else 0) = 0 := by rw [hb']; simp
        rw [eA, eB]
        rcases hCD with c | c
        · rw [c]; by_cases d : s.pSREGW e = true <;> simp [d]
        · rw [c]; by_cases d : s.pSLOCKW e = true <;> simp [d]
  · have : s.pISACT e = false := by simpa using ha
    simp [this]

theorem place_cn {ss : List Specie.Protocol.ExecLink.OpSpec} {h : Nat} {s : SelData} (hpl : PlaceRec ss h s) (hop : opPreds (otOf ss h) s) (hh32 : h ≤ 32) :
    (∀ r, Cn (s.dIDXLO r)) ∧ (∀ r, Cn (s.dIDXHI r)) ∧ (∀ r, Cn (s.dIDXLO_W r)) ∧ (∀ r, Cn (s.dIDXHI_W r))
    ∧ (∀ r, Cn (s.dHASNEXT r)) ∧ (∀ r, Cn (s.dSTXEW r)) := by
  have h19 := hpl.h19
  have one : ∀ (c : Prop) [Decidable c], Cn (if c then (1 : Int) else 0) := fun c _ => by
    by_cases hc : c <;> simp [hc, Cn]
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_⟩
  · rw [hpl.lo]; exact accBits_cn _ _ _ (by omega)
  · rw [hpl.hi]; unfold placeHi; exact accBits_cn _ _ _ (by have := Nat.mod_lt r (show 0 < h by omega); omega)
  · rw [hpl.loW]; unfold placeLoW
    have c1 := accBits_cn s.pBIT (r / h * h + 2) 16 (by norm_num)
    rcases sopw_01 hpl hop (r / h * h + (h - 1)) with e | e <;> rw [e] <;> first | (simpa using c1) | simp [Cn]
  · rw [hpl.hiW]; unfold placeHiW
    have c1 := accBits_cn s.pBIT (r / h * h + 18) (h - 18) (by omega)
    rcases sopw_01 hpl hop (r / h * h + (h - 1)) with e | e <;> rw [e] <;> first | (simpa using c1) | simp [Cn]
  · rw [hpl.hasnext]; exact one _
  · rw [hpl.stxew]; unfold stxewAt; exact one _

/-- The STXEW lane is 0 or 1 on every row. -/
theorem stxew_bit {ss : List Specie.Protocol.ExecLink.OpSpec} {h : Nat} {s : SelData} (hpl : PlaceRec ss h s) : ∀ r, s.dSTXEW r = 0 ∨ s.dSTXEW r = 1 := by
  intro r
  rw [hpl.stxew]; unfold stxewAt
  split_ifs <;> simp

/-- The HASNEXT lane is 0 or 1 on every row. -/
theorem hasnext_bit {ss : List Specie.Protocol.ExecLink.OpSpec} {h : Nat} {s : SelData} (hpl : PlaceRec ss h s) : ∀ r, s.dHASNEXT r = 0 ∨ s.dHASNEXT r = 1 := by
  intro r
  rw [hpl.hasnext]
  try beta_reduce
  split_ifs <;> simp

/-- The IDXLO lane is below 2^16. -/
theorem idxlo_lt {ss : List Specie.Protocol.ExecLink.OpSpec} {h : Nat} {s : SelData} (hpl : PlaceRec ss h s) : ∀ r, s.dIDXLO r < 65536 := by
  intro r
  rw [hpl.lo]; unfold placeLo
  have h1 := accBits_lt s.pBIT (r / h * h + 2) (min (r % h - 2) 16)
  have h2 : 2 ^ (min (r % h - 2) 16) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) (Nat.min_le_right _ _)
  have h3 : accBits s.pBIT (r / h * h + 2) (min (r % h - 2) 16) < 65536 := by norm_num at h2; omega
  exact_mod_cast h3

/-- The IDXHI lane is below 2^16 for heights up to 32. -/
theorem idxhi_lt {ss : List Specie.Protocol.ExecLink.OpSpec} {h : Nat} {s : SelData} (hpl : PlaceRec ss h s) (hh32 : h ≤ 32) : ∀ r, s.dIDXHI r < 65536 := by
  intro r
  rw [hpl.hi]; unfold placeHi
  have h19 := hpl.h19
  have h1 := accBits_lt s.pBIT (r / h * h + 18) (r % h - 18)
  have hm : r % h < h := Nat.mod_lt r (by omega)
  have h2 : 2 ^ (r % h - 18) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : accBits s.pBIT (r / h * h + 18) (r % h - 18) < 65536 := by norm_num at h2; omega
  exact_mod_cast h3

end Specie.Machines.SelCanon.Placement



set_option maxHeartbeats 4000000

namespace Specie.Machines.SelCanon.RailLanes

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.SelCanon.CommitRows Specie.Machines.WitnessFold Specie.Protocol.ExecLink

/-- A state map all of whose words are canonical. -/
def SCan (st : State) : Prop := ∀ i, WCanon (st i)

theorem scan_write {st : State} (h : SCan st) {v : Word} (hv : WCanon v) (k : Nat) : SCan (st.write k v) := by
  intro i; unfold State.write; split_ifs
  · exact hv
  · exact h i

theorem scan_clear {st : State} (h : SCan st) (k : Nat) : SCan (st.clear k) := by
  intro i; unfold State.clear; split_ifs
  · exact wcanon_ZERO
  · exact h i

theorem sub_canon (st : Nat → Word) (hs : ∀ i, WCanon (st i)) (hP : ∀ x y, WCanon (Specie.Poseidon2.PZ x y)) :
    ∀ D base, WCanon (Specie.Machines.Merkle.sub Specie.Poseidon2.PZ st D base) := by
  intro D
  induction D with
  | zero => intro base; exact hs base
  | succ D ih => intro base; exact wcanon_PZ _ _

theorem orderL_canon (b : Int) (hb : b = 0 ∨ b = 1) {x y : Word} (hx : WCanon x) (hy : WCanon y) : WCanon (Specie.Machines.StateRail.orderL b x y) := by
  intro i
  unfold Specie.Machines.StateRail.orderL
  rcases hb with h | h <;> subst h <;> simp <;> first | exact hx i | exact hy i

theorem orderR_canon (b : Int) (hb : b = 0 ∨ b = 1) {x y : Word} (hx : WCanon x) (hy : WCanon y) : WCanon (Specie.Machines.StateRail.orderR b x y) := by
  intro i
  unfold Specie.Machines.StateRail.orderR
  rcases hb with h | h <;> subst h <;> simp <;> first | exact hx i | exact hy i

theorem commit_canon {H : Prim} (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y) (c : Coin) : WCanon (commit H c) := by
  unfold commit; rw [hHP]; exact wcanon_PZ _ _

theorem opSpecs_leaf_canon {Sig : Type} {H : Prim} {b : Body Sig} (BC : BodyCanon H b) (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y) :
    ∀ a ∈ opSpecs H b, WCanon a.leaf := by
  intro a ha
  unfold opSpecs at ha
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at ha
  rcases ha with (⟨m, hm, rfl⟩ | ⟨k, hk, hka⟩) | ⟨r, hr, rfl⟩
  · exact BC.mat m hm
  · obtain ⟨tx, htx⟩ : ∃ tx, b.txs[k]? = some tx := ⟨_, List.getElem?_eq_getElem hk⟩
    rw [htx] at hka
    unfold txSpecs at hka
    simp only [List.mem_append, List.mem_map] at hka
    rcases hka with (⟨i, hi, rfl⟩ | ⟨o, ho, rfl⟩) | hka
    · exact commit_canon hHP _
    · exact commit_canon hHP _
    · cases hk' : tx.kind with
      | spend => rw [hk'] at hka; simp at hka
      | lock a' cid mc => rw [hk'] at hka; simp only [List.mem_singleton] at hka; subst hka; exact wcanon_ZERO
      | register cid p => rw [hk'] at hka; simp only [List.mem_singleton] at hka; subst hka; exact wcanon_ZERO
  · exact commit_canon hHP _

theorem liveBefore_scan {Sig : Type} {H : Prim} {b : Body Sig} (BC : BodyCanon H b) (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y)
    {st0 : State} (h0 : SCan st0) (k : Nat) : SCan (liveBefore H b st0 k) := by
  unfold liveBefore
  have hl := opSpecs_leaf_canon BC hHP
  have key : ∀ (l : List OpSpec), (∀ a ∈ l, WCanon a.leaf) → ∀ s : State, SCan s → SCan (l.foldl specStep s) := by
    intro l
    induction l with
    | nil => intro _ s hs; exact hs
    | cons a l ih =>
      intro hl s hs
      simp only [List.foldl_cons]
      apply ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      unfold specStep
      split_ifs
      · exact scan_clear hs _
      · exact scan_write hs (hl a (List.mem_cons_self)) _
      · exact hs
  exact key _ (fun a ha => hl a (List.mem_of_mem_take ha)) st0 h0

theorem sibsOf_canon {P : Word → Word → Word} (hPZ : P = Specie.Poseidon2.PZ) (st : Nat → Word) (hs : ∀ i, WCanon (st i)) (i l : Nat) :
    WCanon (Specie.Machines.MerklePath.sibsOf P st i l) := by
  subst hPZ
  unfold Specie.Machines.MerklePath.sibsOf
  exact sub_canon st hs (fun x y => wcanon_PZ x y) _ _

theorem pathRoot_canon (leaf : Word) (hl : WCanon leaf) (sibs : Nat → Word) (hsb : ∀ k, WCanon (sibs k)) (bits : Nat → Int)
    (hb : ∀ k, bits k = 0 ∨ bits k = 1) : ∀ k, WCanon (Specie.Machines.StateRail.pathRoot Specie.Poseidon2.PZ leaf sibs bits k) := by
  intro k
  cases k with
  | zero => exact hl
  | succ k => exact wcanon_PZ _ _

theorem segSpecs_leaf_canon {Sig : Type} {H : Prim} {b : Body Sig} (BC : BodyCanon H b) (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y) :
    ∀ a ∈ Specie.Machines.WitnessSel.segSpecsOf H b, WCanon a.leaf := by
  intro a ha
  unfold Specie.Machines.WitnessSel.segSpecsOf at ha
  simp only [List.mem_append, List.mem_map] at ha
  rcases ha with ⟨c, -, rfl⟩ | ha
  · exact commit_canon hHP _
  · exact opSpecs_leaf_canon BC hHP a ha

theorem limb_cn {w : Word} (hw : WCanon w) (l : Nat) : Cn (limb w l) := by
  unfold limb
  by_cases hl : l < 12
  · rw [dif_pos hl]; exact hw ⟨l, hl⟩
  · rw [dif_neg hl]; exact ⟨le_refl _, by norm_num⟩

theorem foldWords_canon {Sig : Type} {H : Prim} {b : Body Sig} (BC : BodyCanon H b) (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y)
    {st0 : State} (h0 : SCan st0) (a : OpSpec) (ha : WCanon a.leaf) (k d : Nat) :
    WCanon (foldWords H b st0 a k d).1 ∧ WCanon (foldWords H b st0 a k d).2.1 ∧ WCanon (foldWords H b st0 a k d).2.2 := by
  have hPZ : H.P = Specie.Poseidon2.PZ := funext fun x => funext fun y => hHP x y
  have hl := liveBefore_scan BC hHP h0 k
  unfold foldWords
  simp only []
  rw [hPZ]
  refine ⟨sibsOf_canon rfl _ hl _ _, sibsOf_canon rfl _ h0 _ _, ?_⟩
  apply orderL_canon _ (Specie.Machines.MerklePath.bitsOf_01 _ _) _ (sibsOf_canon rfl _ hl _ _)
  have leafc : WCanon (if a.op = 0 then a.leaf else ZERO) := by split_ifs; exact ha; exact wcanon_ZERO
  exact pathRoot_canon _ leafc _ (fun j => sibsOf_canon rfl _ hl _ _) _ (fun j => Specie.Machines.MerklePath.bitsOf_01 _ _) _

section rail

variable {Sig : Type} {H : Prim} {b : Body Sig} (BC : BodyCanon H b) (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y)
  {st0 : State} (h0 : SCan st0)

include BC hHP in
theorem fold_words_of {ss : List OpSpec} (hss : ss = Specie.Machines.WitnessSel.segSpecsOf H b) (h r : Nat) (a : OpSpec) (d : Nat)
    (hf : foldAt ss h r = some (a, d)) : ∃ _ : WCanon a.leaf, True := by
  unfold foldAt at hf
  by_cases hc : (Specie.Machines.WitnessSel.hasBlockSlot ss h r && decide (2 ≤ r % h)) = true
  · rw [if_pos hc] at hf
    rw [Option.map_eq_some_iff] at hf
    obtain ⟨a', ha', hea⟩ := hf
    simp only [Prod.mk.injEq] at hea
    obtain ⟨rfl, -⟩ := hea
    exact ⟨segSpecs_leaf_canon BC hHP _ (hss ▸ List.mem_of_getElem? ha'), trivial⟩
  · rw [if_neg hc] at hf; exact absurd hf (by simp)

include BC hHP h0 in
theorem sibOf_cn (h : Nat) (rest : Nat → Nat → Int) (hr : ∀ r l, Cn (rest r l)) :
    ∀ r l, Cn (sibOf H b st0 (Specie.Machines.WitnessSel.segSpecsOf H b) h rest r l) := by
  intro r l
  unfold sibOf
  cases hf : foldAt (Specie.Machines.WitnessSel.segSpecsOf H b) h r with
  | none => exact hr r l
  | some x =>
    obtain ⟨a, d⟩ := x
    obtain ⟨ha, -⟩ := fold_words_of BC hHP rfl h r a d hf
    exact limb_cn (foldWords_canon BC hHP h0 a ha _ d).1 l

include BC hHP h0 in
theorem rpsibOf_cn (h : Nat) (rest : Nat → Nat → Int) (hr : ∀ r l, Cn (rest r l)) :
    ∀ r l, Cn (rpsibOf H b st0 (Specie.Machines.WitnessSel.segSpecsOf H b) h rest r l) := by
  intro r l
  unfold rpsibOf
  cases hf : foldAt (Specie.Machines.WitnessSel.segSpecsOf H b) h r with
  | none => exact hr r l
  | some x =>
    obtain ⟨a, d⟩ := x
    obtain ⟨ha, -⟩ := fold_words_of BC hHP rfl h r a d hf
    exact limb_cn (foldWords_canon BC hHP h0 a ha _ d).2.1 l

include BC hHP h0 in
theorem inoFoldOf_cn (h : Nat) (rest : Nat → Nat → Int) (hr : ∀ r l, Cn (rest r l)) :
    ∀ r l, Cn (inoFoldOf H b st0 (Specie.Machines.WitnessSel.segSpecsOf H b) h rest r l) := by
  intro r l
  unfold inoFoldOf
  cases hf : foldAt (Specie.Machines.WitnessSel.segSpecsOf H b) h r with
  | none => exact hr r l
  | some x =>
    obtain ⟨a, d⟩ := x
    obtain ⟨ha, -⟩ := fold_words_of BC hHP rfl h r a d hf
    simp only []
    split_ifs
    · exact limb_cn (foldWords_canon BC hHP h0 a ha _ d).2.2 l
    · exact hr r l

end rail

end Specie.Machines.SelCanon.RailLanes



set_option maxHeartbeats 4000000

namespace Specie.Machines.SelCanon.BlockRecord

open Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.SelCanon.CommitRows Specie.Machines.SelCanon.Placement Specie.Machines.CanonFree

/-- The lanes of the free remainder that survive selDataOfBlock' are field elements. -/
structure RestCn (rest : SelData) : Prop where
  dINO : ∀ r l, Cn (rest.dINO r l)
  dSIB : ∀ r l, Cn (rest.dSIB r l)
  dRPSIB : ∀ r l, Cn (rest.dRPSIB r l)
  dNF : ∀ r l, Cn (rest.dNF r l)
  dMSG : ∀ r l, Cn (rest.dMSG r l)
  dMEXP : ∀ r l, Cn (rest.dMEXP r l)
  dMB_A0 : ∀ r l, Cn (rest.dMB_A0 r l)
  dMB_KPW : ∀ r l, Cn (rest.dMB_KPW r l)
  dXM_SIB : ∀ r l, Cn (rest.dXM_SIB r l)
  dXM_KPX : ∀ r l, Cn (rest.dXM_KPX r l)
  dXM_GIDX : ∀ r, Cn (rest.dXM_GIDX r)
  dXM_PIDX : ∀ r, Cn (rest.dXM_PIDX r)
  dMWINV : ∀ r, Cn (rest.dMWINV r)

/-- The transaction heads' input and output counts and scalars are in range. -/
structure TxCn {Sig : Type} (b : Body Sig) : Prop where
  rng : ∀ tx ∈ b.txs, tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32 ∧ 0 ≤ tx.feeMax ∧ tx.feeMax ≤ 4294967295 ∧ 0 ≤ tx.expiry ∧ tx.expiry ≤ 4294967295

theorem w0fOf_cn {Sig : Type} {b : Body Sig} (TC : TxCn b) (ss : List Specie.Protocol.ExecLink.OpSpec) (h : Nat) : ∀ r k, Cn (w0fOf b ss h r k) := by
  intro r k
  have zero : Cn 0 := ⟨le_refl _, by norm_num⟩
  unfold w0fOf
  split_ifs
  · rcases hs : ss[r / h]? with _ | a
    · simp only [hs]; exact zero
    · simp only [hs]
      rcases ht : b.txs[a.txi - 1]? with _ | tx
      · simp only [ht]; exact zero
      · simp only [ht]
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := TC.rng tx (List.mem_of_getElem? ht)
        unfold w0Lane lo16 hi16 Cn
        split_ifs <;> first | (constructor <;> omega) | (constructor <;> norm_num)
  · exact zero

theorem mwinvOf_cn (S : Int) : Cn (Specie.Machines.LaneInv.mwinvOf S) := by
  unfold Specie.Machines.LaneInv.mwinvOf Cn
  split_ifs
  · constructor <;> norm_num
  · unfold Specie.Machines.LaneInv.invTab; split <;> constructor <;> norm_num

/-- The block's record is canonical given a canonical body and surviving rest lanes. -/
theorem selCanon_of_rest {Sig : Type} {H : Prim} {b : Body Sig} (BC : BodyCanon H b) (TC : TxCn b) (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y)
    (h : Nat) (hh32 : h ≤ 32) (pl ld sel : Nat) (rest : SelData) (R : RestCn rest)
    (hpl : PlaceRec (segSpecsOf H b) h (selDataOfBlock' H b h (segSpecsOf H b) pl ld sel rest))
    (hop : opPreds (otOf (segSpecsOf H b) h) (selDataOfBlock' H b h (segSpecsOf H b) pl ld sel rest)) :
    SelCanon (selDataOfBlock' H b h (segSpecsOf H b) pl ld sel rest) := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := place_cn hpl hop hh32
  exact
    { dINO := fun r i => inoOf_canon BC hHP h rest.dINO R.dINO r i
      dSIB := fun r i => R.dSIB r i
      dRPSIB := fun r i => R.dRPSIB r i
      dMSG := fun r i => R.dMSG r i
      dNF := fun r i => nfOf_canon BC h rest.dNF R.dNF r i
      dW0F := fun r i => w0fOf_cn TC _ h r i
      dCPERM := fun r i => lkwOf_canon h _ (inoOf_canon BC hHP h rest.dINO R.dINO) r i
      dMEXP := fun r i => R.dMEXP r i
      dMB_A0 := fun r i => R.dMB_A0 r i
      dMB_KPW := fun r i => R.dMB_KPW r i
      dXM_SIB := fun r i => R.dXM_SIB r i
      dXM_KPX := fun r i => R.dXM_KPX r i
      dSTXEW := p6
      dHASNEXT := p5
      dSTXEW_bit := stxew_bit hpl
      dHASNEXT_bit := hasnext_bit hpl
      dIDXLO_lt := idxlo_lt hpl
      dIDXHI_lt := idxhi_lt hpl hh32
      dIDXLO_W := p3
      dIDXHI_W := p4
      dIDXLO := p1
      dIDXHI := p2
      dMWINV := R.dMWINV
      dXM_GIDX := R.dXM_GIDX
      dXM_PIDX := R.dXM_PIDX }

end Specie.Machines.SelCanon.BlockRecord



set_option maxHeartbeats 4000000

namespace Specie.Machines.SelCanon.LayeredRest

open Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.SelCanon.CommitRows Specie.Machines.SelCanon.RailLanes Specie.Machines.SelCanon.BlockRecord Specie.Machines.SigLanes Specie.Protocol.SigVerifyInst

/-- The signatures' field data is canonical and each leaf index is below 2^16. -/
def SigCn (sigs : List SigWitness) : Prop :=
  ∀ s ∈ sigs, WellFormed s ∧ 0 ≤ s.leafIndex ∧ s.leafIndex < 65536

theorem dummy_cn : WellFormed dummySig ∧ 0 ≤ dummySig.leafIndex ∧ dummySig.leafIndex < 65536 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals first | (intro i _ j; simp [dummySig, Specie.Machines.FieldCollision.Canon, Specie.Machines.LockAuth.ZERO]; done) | (intro k j; simp [dummySig, Specie.Machines.FieldCollision.Canon, Specie.Machines.LockAuth.ZERO]; done) | (intro j; simp [dummySig, Specie.Machines.FieldCollision.Canon]; done) | (intro w hw; simp [dummySig] at hw; subst hw; simp [Specie.Machines.FieldCollision.Canon]; done) | (simp [dummySig]; done)

theorem lb_cn {w : Specie.Machines.LockAuth.Word} (hw : WCanon w) (i : Nat) : Cn (Specie.Gen.PubOfBlock.lb w i) := by
  unfold Specie.Gen.PubOfBlock.lb
  by_cases h : i < 12
  · rw [dif_pos h]; exact hw ⟨i, h⟩
  · rw [dif_neg h]; exact ⟨le_refl _, by norm_num⟩

theorem sigAt_cn {sigs : List SigWitness} (hS : SigCn sigs) (r : Nat) :
    WellFormed (Specie.Machines.SigLanes.sigAt sigs r) ∧ 0 ≤ (Specie.Machines.SigLanes.sigAt sigs r).leafIndex ∧ (Specie.Machines.SigLanes.sigAt sigs r).leafIndex < 65536 := by
  unfold Specie.Machines.SigLanes.sigAt
  rw [List.getD_eq_getElem?_getD]
  cases hg : sigs[r / GROUP]? with
  | none => exact dummy_cn
  | some x => exact hS x (List.mem_of_getElem? hg)

theorem sigma_wc {s : SigWitness} (hw : WellFormed s) (i : Nat) (hi : i < 133) : WCanon (s.sigma i) := fun j => hw.sigma i hi j

theorem mbA0_cn {sigs : List SigWitness} (hS : SigCn sigs) : ∀ r i, Cn (mbA0 sigs r i) := by
  intro r i
  unfold mbA0
  split_ifs with hc
  · have hlt : r % GROUP < CHAINS := by unfold isChain at hc; simpa using hc
    exact lb_cn (sigma_wc (sigAt_cn hS r).1 _ hlt) i
  · exact ⟨le_refl _, by norm_num⟩

theorem mbKPW_cn {sigs : List SigWitness} (hS : SigCn sigs) : ∀ r i, Cn (mbKPW sigs r i) := by
  intro r i
  unfold mbKPW
  split_ifs
  · exact (sigAt_cn hS r).1.kp _
  · exact ⟨le_refl _, by norm_num⟩
  · exact ⟨le_refl _, by norm_num⟩

theorem xmSib_cn {sigs : List SigWitness} (hS : SigCn sigs) : ∀ r i, Cn (xmSib sigs r i) := by
  intro r i
  unfold xmSib
  split_ifs
  · exact lb_cn (fun j => (sigAt_cn hS r).1.sibs _ j) i
  · exact ⟨le_refl _, by norm_num⟩
  · exact ⟨le_refl _, by norm_num⟩

theorem xmKpx_cn {sigs : List SigWitness} (hS : SigCn sigs) : ∀ r i, Cn (xmKpx sigs r i) := by
  intro r i
  unfold xmKpx
  split_ifs
  · exact (sigAt_cn hS r).1.kpx _
  · exact ⟨le_refl _, by norm_num⟩
  · exact ⟨le_refl _, by norm_num⟩

theorem xmGidx_cn {sigs : List SigWitness} (hS : SigCn sigs) : ∀ r, Cn (xmGidx sigs r) := by
  intro r
  unfold xmGidx
  split_ifs
  · obtain ⟨-, h0, h1⟩ := sigAt_cn hS r
    constructor
    · exact Int.ediv_nonneg h0 (by positivity)
    · have : (Specie.Machines.SigLanes.sigAt sigs r).leafIndex / 2 ^ level r ≤ (Specie.Machines.SigLanes.sigAt sigs r).leafIndex := Int.ediv_le_self _ h0
      omega
  · exact ⟨le_refl _, by norm_num⟩

theorem xmPidx_cn {sigs : List SigWitness} (hS : SigCn sigs) : ∀ r, Cn (xmPidx sigs r) := by
  intro r
  unfold xmPidx
  split_ifs
  · obtain ⟨-, h0, h1⟩ := sigAt_cn hS r
    constructor
    · exact Int.ediv_nonneg h0 (by positivity)
    · have : (Specie.Machines.SigLanes.sigAt sigs r).leafIndex / 2 ^ (level r + 1) ≤ (Specie.Machines.SigLanes.sigAt sigs r).leafIndex := Int.ediv_le_self _ h0
      omega
  · exact ⟨le_refl _, by norm_num⟩


theorem bitsOf_01 (i l : Nat) : Specie.Machines.MerklePath.bitsOf i l = 0 ∨ Specie.Machines.MerklePath.bitsOf i l = 1 := by
  unfold Specie.Machines.MerklePath.bitsOf; split_ifs <;> simp

section rail

variable {Sig : Type} {H : Prim} {b : Body Sig} (BC : BodyCanon H b) (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y)
  {st0 : State} (h0 : SCan st0) (fs : Nat → Nat) (h : Nat)

include BC hHP h0 in
theorem fsib_cn : ∀ r l, Cn (Specie.Machines.RailCells.fsib H b st0 fs h r l) := by
  intro r l
  unfold Specie.Machines.RailCells.fsib
  have hPZ : H.P = Specie.Poseidon2.PZ := funext fun x => funext fun y => hHP x y
  exact limb_cn (by rw [hPZ]; exact sibsOf_canon rfl _ (liveBefore_scan BC hHP h0 _) _ _) l

include BC hHP h0 in
theorem fino_cn : ∀ r l, Cn (Specie.Machines.RailCells.fino H b st0 fs h r l) := by
  intro r l
  unfold Specie.Machines.RailCells.fino
  have hPZ : H.P = Specie.Poseidon2.PZ := funext fun x => funext fun y => hHP x y
  split_ifs
  · have hs : ∀ k, WCanon (Specie.Machines.MerklePath.sibsOf H.P (Specie.Machines.WitnessFold.liveBefore H b st0 (r / h)) (fs (r / h)) k) :=
      fun k => by rw [hPZ]; exact sibsOf_canon rfl _ (liveBefore_scan BC hHP h0 _) _ _
    refine limb_cn (orderL_canon _ (bitsOf_01 _ _) ?_ (hs _)) l
    rw [hPZ] at hs ⊢
    exact pathRoot_canon _ wcanon_ZERO _ hs _ (fun k => bitsOf_01 _ k) _
  · exact ⟨le_refl _, by norm_num⟩

include BC hHP h0 in
theorem railRest_cn (rest : SelData) (R : RestCn rest) : RestCn (Specie.Machines.RailRecord.railRest H b st0 fs h rest) := by
  have hsib : ∀ r l, Cn ((Specie.Machines.RailRecord.railBase H b st0 fs h rest).dSIB r l) := by
    intro r l; unfold Specie.Machines.RailRecord.railBase; simp only []; split_ifs
    · exact fsib_cn BC hHP h0 fs h r l
    · exact R.dSIB r l
  have hino : ∀ r l, Cn ((Specie.Machines.RailRecord.railBase H b st0 fs h rest).dINO r l) := by
    intro r l; unfold Specie.Machines.RailRecord.railBase; simp only []; split_ifs
    · exact fino_cn BC hHP h0 fs h r l
    · exact R.dINO r l
  have hrp : ∀ r l, Cn ((Specie.Machines.RailRecord.railBase H b st0 fs h rest).dRPSIB r l) := by
    intro r l; unfold Specie.Machines.RailRecord.railBase; simp only []; split_ifs
    · have hPZ : H.P = Specie.Poseidon2.PZ := funext fun x => funext fun y => hHP x y
      exact limb_cn (by rw [hPZ]; exact sibsOf_canon rfl _ h0 _ _) l
    · exact R.dRPSIB r l
  have hrp' : ∀ r l, Cn ((Specie.Machines.RailRecord.railBase H b st0 fs h rest).dRPSIB r l) := hrp
  unfold Specie.Machines.RailRecord.railRest
  exact
    { dINO := inoFoldOf_cn BC hHP h0 h _ hino
      dSIB := sibOf_cn BC hHP h0 h _ hsib
      dRPSIB := rpsibOf_cn BC hHP h0 h _ hrp'
      dNF := R.dNF
      dMSG := R.dMSG
      dMEXP := R.dMEXP
      dMB_A0 := R.dMB_A0
      dMB_KPW := R.dMB_KPW
      dXM_SIB := R.dXM_SIB
      dXM_KPX := R.dXM_KPX
      dXM_GIDX := R.dXM_GIDX
      dXM_PIDX := R.dXM_PIDX
      dMWINV := R.dMWINV }

end rail

theorem withSig_cn {Sig : Type} (Q : Params) (height : Int) (H : Prim) (sw : Sig → SigWitness) (b : Body Sig) (h : Nat)
    (rest : SelData) (R : RestCn rest) (hS : SigCn (sigsOf sw b))
    (hmsg : ∀ t, WCanon (txMsgOf Q height H b t)) : RestCn (withSig Q height H sw b h rest) := by
  refine
    { dINO := R.dINO, dSIB := R.dSIB, dRPSIB := R.dRPSIB, dNF := R.dNF, dMEXP := R.dMEXP, dMWINV := R.dMWINV
      dMSG := ?_
      dMB_A0 := fun r l => mbA0_cn hS r l
      dMB_KPW := fun r l => mbKPW_cn hS r l
      dXM_SIB := fun r l => xmSib_cn hS r l
      dXM_KPX := fun r l => xmKpx_cn hS r l
      dXM_GIDX := fun r => xmGidx_cn hS r
      dXM_PIDX := fun r => xmPidx_cn hS r }
  intro r l
  show Cn (msgLaneTx Q height H b (Specie.Machines.WitnessSel.segSpecsOf H b) h r l)
  unfold msgLaneTx
  split_ifs
  · exact lb_cn (hmsg _) l
  · exact ⟨le_refl _, by norm_num⟩

theorem restInv_cn {Sig : Type} (C : Nat) (H : Prim) (parent hdr : Header) (b : Body Sig) (A : Specie.Gen.PubOfBlock.PubAux)
    (pl ld sel : Nat) (s : SelData) (W : Nat → Nat → Specie.Poseidon2.St) (R : RestCn s) :
    RestCn (Specie.Block.ClassComplete.restInv C H parent hdr b A pl ld sel s W) :=
  { dINO := R.dINO, dSIB := R.dSIB, dRPSIB := R.dRPSIB, dNF := R.dNF, dMEXP := R.dMEXP, dMSG := R.dMSG
    dMB_A0 := R.dMB_A0, dMB_KPW := R.dMB_KPW, dXM_SIB := R.dXM_SIB, dXM_KPX := R.dXM_KPX
    dXM_GIDX := R.dXM_GIDX, dXM_PIDX := R.dXM_PIDX
    dMWINV := fun r => mwinvOf_cn _ }

end Specie.Machines.SelCanon.LayeredRest



set_option maxHeartbeats 4000000

namespace Specie.Machines.SelCanon.OwnRecord

open Specie.Machines.CanonFree Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.SelCanon.CommitRows Specie.Machines.SelCanon.RailLanes Specie.Machines.SelCanon.BlockRecord Specie.Machines.SelCanon.LayeredRest Specie.Machines.SigLanes

theorem txMsg_canon {Sig : Type} (Q : Params) (height : Int) (H : Prim) (b : Body Sig)
    (hm : H.txMessage = Specie.Machines.MsgLane.txMessage Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ) (t : Nat) :
    WCanon (txMsgOf Q height H b t) := by
  unfold txMsgOf
  split_ifs
  · exact wcanon_ZERO
  · cases hg : b.txs[t - 1]? with
    | none => exact wcanon_ZERO
    | some tx =>
      show WCanon (Specie.Protocol.message Q height H tx)
      unfold Specie.Protocol.message
      rw [hm]
      unfold Specie.Machines.MsgLane.txMessage Specie.Machines.MsgLane.msgAcc
      exact wcanon_PZ _ _


/-- The block's own record, after the rail and signature layers, is canonical. -/
theorem selCanon_of_layers {Sig : Type} {Q : Params} {height : Int} {H : Prim} {b : Body Sig}
    (BC : BodyCanon H b) (TC : TxCn b) (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y)
    (hm : H.txMessage = Specie.Machines.MsgLane.txMessage Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ)
    (sw : Sig → Specie.Protocol.SigVerifyInst.SigWitness) (hS : SigCn (sigsOf sw b))
    {st : State} (h0 : SCan st) (fs : Nat → Nat) (rest0 : SelData) (R0 : RestCn rest0)
    (C : Nat) (parent hdr : Header) (A : Specie.Gen.PubOfBlock.PubAux) (pl ld sel : Nat)
    (W : Nat → Nat → Specie.Poseidon2.St)
    (hcb : 1 ≤ b.coinbase.length) (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hcb2 : b.coinbase.length ≤ 2) :
    SelCanon (Specie.Machines.CompletenessAtBlock.selB H b Specie.Block.ClassShape.classH pl ld sel
      (Specie.Block.ClassComplete.restInv C H parent hdr b A pl ld sel
        (withSig Q height H sw b Specie.Block.ClassShape.classH
          (Specie.Machines.RailRecord.railRest H b st fs Specie.Block.ClassShape.classH rest0)) W)) := by
  have R1 := railRest_cn BC hHP h0 fs Specie.Block.ClassShape.classH rest0 R0
  have R2 := withSig_cn Q height H sw b Specie.Block.ClassShape.classH _ R1 hS (txMsg_canon Q height H b hm)
  have R3 := restInv_cn C H parent hdr b A pl ld sel _ W R2
  have h32 : Specie.Block.ClassShape.classH ≤ 32 := by unfold Specie.Block.ClassShape.classH; omega
  exact selCanon_of_rest BC TC hHP _ h32 pl ld sel _ R3
    (Specie.Machines.CompletenessAtBlock.placeRec_at_block H b _ pl ld sel _ hcb (by unfold Specie.Block.ClassShape.classH; omega) htx hbr hcb2)
    (Specie.Machines.CompletenessAtBlock.opPreds_at_block H b _ pl ld sel _)

end Specie.Machines.SelCanon.OwnRecord



set_option maxHeartbeats 4000000

namespace Specie.Machines.SelCanon.AmountLanes

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SelCanon.CommitRows Specie.Machines.CoinCorr

variable {Sig : Type} {H : Prim} {b : Body Sig}

/-- A delete, insert or lock segment has an amount-word coin with a 32-bit amount. -/
def AR (oc : Option (Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word)) (a : OpSpec) : Prop :=
  match oc with
  | none => a.op = 2
  | some (aw, _, _) => (a.op = 0 ∨ a.op = 1 ∨ a.op = 3) → ∃ amt : Int, 0 ≤ amt ∧ amt ≤ 4294967295 ∧ aw = amountWord amt

theorem ar_tx (BC : BodyCanon H b) (k : Nat) (tx : Tx Sig) (htx : tx ∈ b.txs) :
    List.Forall₂ AR
      (tx.inputs.map (fun i => some (amountWord i.coin.amount, i.coin.owner, i.coin.salt))
        ++ (tx.outputs.map (fun o => some (amountWord o.coin.amount, o.coin.owner, o.coin.salt))
        ++ (match tx.kind with
            | .spend => []
            | .lock a cid mc => [some (amountWord a, mc, cid.chainId)]
            | .register cid _ => [some (cid, cid, Specie.Machines.LockAuth.ZERO)])))
      (txSpecs H k tx) := by
  unfold txSpecs
  simp only [List.append_assoc]
  refine List.rel_append ?_ (List.rel_append ?_ ?_)
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 (fun i hi => ?_)
    intro _
    exact ⟨i.coin.amount, (BC.tin tx htx i hi).2.2.1, (BC.tin tx htx i hi).2.2.2, rfl⟩
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 (fun o ho => ?_)
    intro _
    exact ⟨o.coin.amount, (BC.tout tx htx o ho).2.2.1, (BC.tout tx htx o ho).2.2.2, rfl⟩
  · cases hk : tx.kind with
    | spend => exact List.Forall₂.nil
    | lock a cid mc =>
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      intro _
      exact ⟨a, (BC.tlock tx htx a cid mc hk).2.2.1, (BC.tlock tx htx a cid mc hk).2.2.2, rfl⟩
    | register cid p =>
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      intro h
      simp at h

theorem ar_all (BC : BodyCanon H b) : List.Forall₂ AR (commitCoins H b) (segSpecsOf H b) := by
  unfold commitCoins segSpecsOf opSpecs
  simp only [List.append_assoc]
  refine List.rel_append ?_ (List.rel_append ?_ (List.rel_append ?_ ?_))
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 (fun c hc => ?_)
    intro _
    exact ⟨c.amount, (BC.cb c hc).2.2.1, (BC.cb c hc).2.2.2, rfl⟩
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 (fun m _ => ?_)
    simp [AR]
  · refine forall₂_flatMap _ _ _ (fun k hk => ?_)
    cases hg : b.txs[k]? with
    | none => exact List.Forall₂.nil
    | some tx => exact ar_tx BC (k + 1) tx (List.mem_of_getElem? hg)
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 (fun r _ => ?_)
    intro h
    simp at h

theorem ino01_of_ops (BC : BodyCanon H b) :
    ∀ (j : Nat) (a : OpSpec), (segSpecsOf H b)[j]? = some a → (a.op = 0 ∨ a.op = 1 ∨ a.op = 3) →
      ∃ (x : Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word) (amt : Int), (commitCoins H b)[j]? = some (some x) ∧ 0 ≤ amt ∧ amt ≤ 4294967295 ∧ x.1 = amountWord amt := by
  intro j a ha hop
  obtain ⟨oc, hoc, hr⟩ := forall₂_getElem (ar_all BC) j a ha
  cases oc with
  | none => simp only [AR] at hr; omega
  | some x =>
    obtain ⟨amt, h0, h1, h2⟩ := hr hop
    exact ⟨x, amt, hoc, h0, h1, h2⟩

/-- INO[0] and INO[1] at the first row of a delete, insert or lock segment are 16-bit. -/
theorem ino01_lt (BC : BodyCanon H b) (h : Nat) (rest : Nat → Nat → Int) (r l : Nat) (hr0 : r % h = 0) (hl : l < 2)
    (hop : otOf (segSpecsOf H b) h r = some 0 ∨ otOf (segSpecsOf H b) h r = some 1 ∨ otOf (segSpecsOf H b) h r = some 3) :
    0 ≤ inoOf H b h rest r l ∧ inoOf H b h rest r l < 65536 := by
  unfold otOf at hop
  cases hs : (segSpecsOf H b)[r / h]? with
  | none => rw [hs] at hop; simp at hop
  | some a =>
    rw [hs] at hop
    simp at hop
    obtain ⟨x, amt, hx, h0, h1, hxa⟩ := ino01_of_ops BC (r / h) a hs hop
    unfold inoOf
    rw [hx]
    dsimp only
    rw [if_pos hr0, if_pos (by omega), hxa]
    unfold wlimb amountWord w lo16 hi16
    rw [dif_pos (by omega)]
    interval_cases l <;> simp <;> omega

end Specie.Machines.SelCanon.AmountLanes

