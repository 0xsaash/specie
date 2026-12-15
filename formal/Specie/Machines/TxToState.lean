import Specie.Gen.AirColumns
import Specie.Machines.CV1HeightBinding
import Specie.Machines.SigStateBridge
import Specie.Machines.AuthPathFold
import Specie.Machines.InsertEmptiness
import Specie.Machines.OpDigest
import Specie.Machines.Placement
import Specie.Gen.ExtractedGrouping
import Specie.Protocol.ValidBlock
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Transaction to state: the first composed result linking a transaction to the state tree.
For every delete segment of a v1 tx, the same leaf C = h2(h2(amount || owner) || salt) is opened
in the block's entering root and in the running root, recorded at the walked slot, executed (its
op-digest leaf is in the folded op list that executionRoot commits), and authorized by a batch
signature under a root equal to C's owner limb. Lock and register deletes and the insert side
(output segments) are handled the same way, and the block roots are identified with the header.
The remaining premises are named in each theorem: modular satisfaction of the lifted regions,
Poseidon2 faithfulness, the batch layouts, no signature-fold collision, and the fold's root welds.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.TxToState

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Layout Specie.Machines.SigState

variable {t : Trace} {P : Word → Word → Word} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {n : Nat}

/-- The TXIDX gates: first row 0, hold within a segment, advance at a segment end. -/
def txidxGates : List Gate := [Specie.Extracted.Grouping.ogc13, Specie.Extracted.Grouping.ogc26, Specie.Extracted.Grouping.ogc29]
/-- The placement region's gates. -/
def placementGates : List Gate :=
  [Specie.Extracted.Placement.ogc0, Specie.Extracted.Placement.ogc1, Specie.Extracted.Placement.ogc2, Specie.Extracted.Placement.ogc3,
   Specie.Extracted.Placement.ogc4, Specie.Extracted.Placement.ogc5, Specie.Extracted.Placement.ogc6, Specie.Extracted.Placement.ogc7,
   Specie.Extracted.Placement.ogc8, Specie.Extracted.Placement.ogc9, Specie.Extracted.Placement.ogc10, Specie.Extracted.Placement.ogc11,
   Specie.Extracted.Placement.ogc12, Specie.Extracted.Placement.ogc13, Specie.Extracted.Placement.ogc14, Specie.Extracted.Placement.ogc15,
   Specie.Extracted.Placement.ogc16]

/-- The protocol op word [op, tx_index, idx_lo, idx_hi, 0^8] over trace values. -/
def opW (op txi lo hi : Int) : Word := fun i =>
  if i.val = 0 then op else if i.val = 1 then txi else if i.val = 2 then lo else if i.val = 3 then hi else 0

/-- The fold's public-input welds to the header: block roots, base fee and height. -/
structure StateWelds (t : Trace) (hdr : Protocol.Header) (parentRoot : Word) : Prop where
  r_weld : parentRoot = fun i : Fin 12 => t.pub_ i
  r'_weld : hdr.stateRoot = fun i : Fin 12 => t.pub_ (12 + i)
  exec_weld : hdr.executionRoot = fun i : Fin 12 => t.pub_ (42 + i)
  base_fee_weld : hdr.baseFee = t.pub_ 90 + 65536 * t.pub_ 91
  height_binding : ∃ b, Specie.CV1.HeightLimbBinding t hdr.height b

theorem StateWelds.height_weld {t : Trace} {hdr : Protocol.Header} {parentRoot : Word}
    (W : StateWelds t hdr parentRoot) : hdr.height = t.pub_ 118 + 65536 * t.pub_ 119 := by
  obtain ⟨b, B⟩ := W.height_binding
  have := Specie.CV1.weld_of_binding B
  omega

theorem StateWelds.height_range {t : Trace} {hdr : Protocol.Header} {parentRoot : Word}
    (W : StateWelds t hdr parentRoot) : 0 ≤ hdr.height ∧ hdr.height < 2130706433 := by
  obtain ⟨b, B⟩ := W.height_binding; exact Specie.CV1.range_of_binding B

theorem StateWelds.limbs_range {t : Trace} {hdr : Protocol.Header} {parentRoot : Word}
    (W : StateWelds t hdr parentRoot) :
    (0 ≤ t.pub_ 118 ∧ t.pub_ 118 < 65536) ∧ (0 ≤ t.pub_ 119 ∧ t.pub_ 119 < 32768) := by
  obtain ⟨b, B⟩ := W.height_binding; exact Specie.CV1.limbs_range B

theorem opList_mem (r : Nat) (hg : Specie.Machines.OpDigest.opGate t r ≠ 0) :
    ∀ r', r < r' → P (Specie.Machines.OpDigest.opWord t r) (word t r 1018) ∈ Specie.Machines.OpDigest.opList t P r' := by
  intro r' hr; induction r' with
  | zero => omega
  | succ r' ih =>
    simp only [Specie.Machines.OpDigest.opList]
    by_cases hq : r = r'
    · subst hq; simp [hg]
    · exact List.mem_append_left _ (ih (by omega))

/-- On any row of a delete segment j >= 1: DEL = 1, ISACT = 1, all other class flags 0. -/
theorem delete_row_class (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hj1 : 1 ≤ j)
    (hdel0 : t.main (j * h) c_DEL = 1) (r : Nat) (hr0 : j * h ≤ r) (hr1 : r < (j + 1) * h) :
    t.main r c_DEL = 1 ∧ t.main r c_ISACT = 1 ∧ t.main r c_INS = 0 ∧ t.main r c_SLOCKW = 0 ∧ t.main r c_SREGW = 0
    ∧ t.main r c_MAT = 0 ∧ t.main r c_SRELW = 0 ∧ t.pp r 6 = 0 ∧ t.main r c_SCB2 = 0 := by
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have S := parseSat M
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hrT : r < t.T := by omega
  have hdel : t.main r c_DEL = 1 := by
    rw [Specie.Machines.Grammar.del_const L (S.carries Specie.Extracted.OpStructure.ogc305 (by simp)) j hj hT r hr0 hr1]; exact hdel0
  obtain ⟨ba, bd, bi, bm, bl, br, bg⟩ := Specie.Machines.Grammar.class_bools S.bools r hrT
  have hoh := Specie.Machines.Grammar.one_hot S.bools S.partition r hrT
  have hia : t.main r c_ISACT = 1 := by
    rcases ba with h0 | h1
    · have := (hoh.1 h0).1; rw [this] at hdel; exact absurd hdel (by norm_num)
    · exact h1
  have hsum := hoh.2.1 hia
  rw [hdel] at hsum
  have hins : t.main r c_INS = 0 := by rcases bi with h | h <;> rcases bl with h' | h' <;> rcases bg with h'' | h'' <;> rcases bm with hm | hm <;> linarith
  have hlk : t.main r c_SLOCKW = 0 := by rcases bi with h | h <;> rcases bl with h' | h' <;> rcases bg with h'' | h'' <;> rcases bm with hm | hm <;> linarith
  have hrg : t.main r c_SREGW = 0 := by rcases bi with h | h <;> rcases bl with h' | h' <;> rcases bg with h'' | h'' <;> rcases bm with hm | hm <;> linarith
  have hmat : t.main r c_MAT = 0 := by rcases bi with h | h <;> rcases bl with h' | h' <;> rcases bg with h'' | h'' <;> rcases bm with hm | hm <;> linarith
  have hrel : t.main r c_SRELW = 0 := by
    have hg := ((sat_op_selectors_direct M) Specie.Extracted.OpSelectors.ogc11 (by simp)).row r hrT
    simp only [Specie.Extracted.OpSelectors.ogc11, hins] at hg; linarith
  have hscb : t.pp r 6 = 0 := by
    rw [L.scb]; rw [if_neg]; have := Nat.mul_le_mul_right h hj1; omega
  have hscb2 : t.main r c_SCB2 = 0 := by
    have hg := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc473
      (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row r hrT
    simp only [Specie.Extracted.OpStructure.ogc473, hrel, hmat, hdel, hlk, hrg] at hg; linarith
  exact ⟨hdel, hia, hins, hlk, hrg, hmat, hrel, hscb, hscb2⟩

theorem txidx_const_gen (M : ModPremises t segs h E P) (Gr : SatAll t txidxGates)
    (j0 j : Nat) (hj : (j + 1) * h ≤ segs * h) (hj0 : j0 ≤ j)
    (hwin : ∀ j', j0 < j' → j' ≤ j → t.main (j' * h) c_STXSW = 0) : t.main (j * h + 1) c_TXIDX = t.main (j0 * h) c_TXIDX := by
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have hold : ∀ j', (j' + 1) * h ≤ segs * h → ∀ r, j' * h ≤ r → r < (j' + 1) * h → t.main r c_TXIDX = t.main (j' * h) c_TXIDX :=
    fun j' hj' => Specie.Machines.Grammar.const_on_segment 4373 Specie.Extracted.Grouping.ogc26 (fun _ _ _ _ _ _ _ _ => rfl) (Gr _ (by simp [txidxGates])) L j' hj' hT
  rw [hold j hj (j * h + 1) (by omega) (by rw [Nat.succ_mul]; omega)]
  have step : ∀ m, j0 + m ≤ j → t.main ((j0 + m) * h) 4373 = t.main (j0 * h) c_TXIDX := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hjm : j0 + m < j := by omega
      have hjm1 : (j0 + m + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j0 + m + 1 ≤ j + 1)) hj
      have hhs : (j0 + m + 1) * h = (j0 + m) * h + h := Nat.succ_mul (j0 + m) h
      have hpad := M.hpad
      have hnext : (j0 + m + 1) * h + h ≤ segs * h := by
        have := Nat.mul_le_mul_right h (show j0 + m + 1 + 1 ≤ j + 1 by omega)
        rw [Nat.succ_mul (j0 + m + 1) h] at this; omega
      have hlast : t.pp ((j0 + m) * h + h - 1) 3 = 1 := by
        rw [L.smlast]; rw [if_pos]; constructor
        · omega
        · rw [show (j0 + m) * h + h - 1 = (j0 + m) * h + (h - 1) by omega, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hadv := (Gr Specie.Extracted.Grouping.ogc29 (by simp [txidxGates])).interior ((j0 + m) * h + h - 1) (by omega)
      simp only [Specie.Extracted.Grouping.ogc29, hlast] at hadv
      have hno := hwin (j0 + m + 1) (by omega) (by omega)
      have hheld := hold (j0 + m) (by omega) ((j0 + m) * h + h - 1) (by omega) (by omega)
      rw [show j0 + (m + 1) = j0 + m + 1 by omega]
      have e1 : (j0 + m) * h + h - 1 + 1 = (j0 + m + 1) * h := by omega
      rw [e1] at hadv
      rw [hno] at hadv
      have := ih (by omega)
      linarith
  have := step (j - j0) (by omega)
  rw [show j0 + (j - j0) = j by omega] at this
  exact this

/-- TXIDX on a segment's op row equals the index of the transaction containing it. -/
theorem txidx_const (M : ModPremises t segs h E P) (Gr : SatAll t txidxGates)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    (j : Nat) (hj0 : j0 ≤ j) (hjd : j ≤ je) : t.main (j * h + 1) c_TXIDX = t.main (j0 * h) c_TXIDX := by
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have S := parseSat M
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ je + 1)) hje
  refine txidx_const_gen M Gr j0 j hj hj0 (fun j' hj' hj'j => ?_)
  have hsc0 : t.pp (j' * h) 0 = 1 := by rw [L.sc0]; rw [if_pos ⟨by have := Nat.mul_le_mul_right h (show j' + 1 ≤ j + 1 by omega); rw [Nat.succ_mul j' h] at this; omega, Nat.mul_mod_left _ _⟩]
  have hno := (V1.v1_no_start_in_window L S Sh hje hT (j' * h)
    (by have := Nat.mul_le_mul_right h (show j0 + 1 ≤ j' by omega); rw [Nat.succ_mul j0 h] at this; omega)
    (by have := Nat.mul_le_mul_right h (show j' + 1 ≤ je + 1 by omega); rw [Nat.succ_mul j' h] at this; omega)).1
  rw [hsc0, mul_one] at hno; exact hno

/-- One delete, one object: the shape-agnostic core (opened, recorded, executed). -/
theorem delete_core (M : ModPremises t segs h E P) (h3 : 3 ≤ h)
    (R : Specie.Machines.RprevRail.RpSat t) (FR : Specie.Machines.RprevRail.RpPermFaithful t P)
    (Od : Specie.Machines.OpDigest.OdSat t) (FO : Specie.Machines.OpDigest.OpPermFaithful t P)
    (Pl : SatAll t placementGates) (Gr : SatAll t txidxGates)
    (j0 j : Nat) (hj : (j + 1) * h ≤ segs * h) (hj1 : 1 ≤ j) (hj0 : j0 ≤ j) (hdel0 : t.main (j * h) c_DEL = 1)
    (hwin : ∀ j', j0 < j' → j' ≤ j → t.main (j' * h) c_STXSW = 0) :
    let C := P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)
    let bits := Specie.Machines.StateRail.bits t j h
    let r1 := j * h + 1
    let txi := t.main (j0 * h) c_TXIDX
    let lo := Specie.Machines.Placement.idxLo t j h (h - 2); let hi := Specie.Machines.Placement.idxHi t j h (h - 2)
    (Specie.Machines.StateRail.pathRoot P C (Specie.Machines.RprevRail.rpSibs t j h) bits (h - 2) = fun i : Fin 12 => t.pub_ i)
    ∧ Specie.Machines.RprevRail.rpLeaf t j h = C
    ∧ Specie.Machines.StateRail.pathRoot P C (Specie.Machines.StateRail.sibs t j h) bits (h - 2) = Specie.Machines.StateRail.roots t P h j
    ∧ t.main r1 c_IDXLO_W = lo ∧ t.main r1 c_IDXHI_W = hi
    ∧ Specie.Machines.OpDigest.opGate t r1 ≠ 0 ∧ r1 < t.T - 1
    ∧ Specie.Machines.OpDigest.opWord t r1 = opW 0 txi lo hi ∧ word t r1 1018 = C
    ∧ P (opW 0 txi lo hi) C ∈ Specie.Machines.OpDigest.opList t P (t.T - 1) := by
  intro C bits r1 txi lo hi
  have L := M.layout
  have hT := hT M
  have hpad := M.hpad
  have h19 := M.h19
  have S := parseSat M
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have cls1 := delete_row_class M j hj hj1 hdel0 (j * h + 1) (by omega) (by omega)
  have clsE := delete_row_class M j hj hj1 hdel0 (j * h + h - 1) (by omega) (by omega)
  obtain ⟨hdel1, hia1, hins1, hlk1, hrg1, hmat1, hrel1, hscb1, hscb2_1⟩ := cls1
  obtain ⟨hdelE, hiaE, hinsE, hlkE, hrgE, hmatE, hrelE, hscbE, hscb2E⟩ := clsE
  have hsc1 : t.pp (j * h + 1) 1 = 1 := by
    rw [L.sc1]; rw [if_pos ⟨by omega, by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩]
  have hsd1 : t.main (j * h + 1) c_DCM1 = 1 := by
    have hg := (InsertEmpty.sat_sdcm1 M).row (j * h + 1) (by omega)
    simp only [Specie.Extracted.OpSelectors.ogc5, hsc1, hdel1] at hg; linarith
  have lc := Specie.Machines.StateRail.leaf_commitments L (AuthModP.perm_rail M) (railSat M) h3 j hj hT
  have hC : word t (j * h + 1) 263 = C := lc.2.2.1
  have hop : t.main (j * h + h - 1) c_DEL + t.main (j * h + h - 1) c_INS + t.main (j * h + h - 1) c_MAT ≠ 0 := by
    rw [hdelE, hinsE, hmatE]; norm_num
  obtain ⟨hpath, hleaf⟩ := Specie.Machines.RprevRail.consistent_read L FR R h3 j hj hT hop
  have hrp : Specie.Machines.RprevRail.rpLeaf t j h = C := by
    rw [hleaf, ← hC]; funext i; simp [word, hsd1, hia1]
  have hpos : 0 < segs := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul] at hj; have := Nat.le_zero.mp hj; rw [Nat.mul_eq_zero] at this; omega)
  have hjs : j < segs := Nat.le_of_mul_le_mul_right hj (by omega)
  have hold : Specie.Machines.StateRail.leafOld t j h = P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) := by
    rw [lc.2.2.2]; funext i; simp only [hsd1, hia1, one_mul]
  have st := (Specie.Machines.StateRail.state_transition L (AuthModP.perm_rail M) (railSat M) h3 hT hpos).1 j hjs
  rw [Specie.Machines.StateRail.oldRoot, hold] at st
  have hsop : t.main (j * h + h - 1) c_SOPW = 1 := by
    have hg := (Pl Specie.Extracted.Placement.ogc12 (by simp [placementGates])).row (j * h + h - 1) (by omega)
    simp only [Specie.Extracted.Placement.ogc12, hiaE, hscbE, hscb2E, hlkE, hrgE] at hg; linarith
  have hrec := Specie.Machines.Placement.recorded_slot L (SatAll.of_sub Pl (by simp [placementGates])) h3 j hj hT hsop
  have hholdLo := Specie.Machines.Grammar.const_on_segment 5389 Specie.Extracted.Placement.ogc6 (fun _ _ _ _ _ _ _ _ => rfl) (Pl _ (by simp [placementGates])) L j hj hT
  have hholdHi := Specie.Machines.Grammar.const_on_segment 5390 Specie.Extracted.Placement.ogc7 (fun _ _ _ _ _ _ _ _ => rfl) (Pl _ (by simp [placementGates])) L j hj hT
  have hlo : t.main r1 c_IDXLO_W = lo := by
    show t.main (j * h + 1) c_IDXLO_W = _
    rw [hholdLo (j * h + 1) (by omega) (by omega), ← hholdLo (j * h + h - 1) (by omega) (by omega)]; exact hrec.1
  have hhi : t.main r1 c_IDXHI_W = hi := by
    show t.main (j * h + 1) c_IDXHI_W = _
    rw [hholdHi (j * h + 1) (by omega) (by omega), ← hholdHi (j * h + h - 1) (by omega) (by omega)]; exact hrec.2
  have htx : t.main r1 c_TXIDX = txi := txidx_const_gen M Gr j0 j hj hj0 hwin
  have e1 : t.main r1 c_INS = 0 := hins1
  have e2 : t.pp r1 6 = 0 := hscb1
  have e3 : t.main r1 c_SCB2 = 0 := hscb2_1
  have e4 : t.main r1 c_MAT = 0 := hmat1
  have e5 : t.main r1 c_SLOCKW = 0 := hlk1
  have e6 : t.main r1 c_SRELW = 0 := hrel1
  have e7 : t.main r1 c_SREGW = 0 := hrg1
  have e8 : t.pp r1 1 = 1 := hsc1
  obtain ⟨grossLo, grossHi⟩ := Specie.Machines.ReleaseFeeSum.gross_limbs_off_release M.canon
    (M.release_gross_gates _ (by simp)) (M.release_gross_gates _ (by simp)) r1 (by omega) e6
  have hopw : Specie.Machines.OpDigest.opWord t r1 = opW 0 txi lo hi := by
    funext i; simp only [Specie.Machines.OpDigest.opWord, Specie.Machines.OpDigest.opType, opW]
    rw [e1, e2, e3, e4, e5, e6, e7, htx, hlo, hhi, grossLo, grossHi]; simp
  have hrb : word t r1 1018 = C := by
    rw [Specie.Machines.OpDigest.rightb_sel Od r1 (by omega)]
    show (fun i : Fin 12 => _) = C
    rw [← hC]; funext i; simp [word, e5, e6, e7]; try rfl
  have hscbc1 : t.pp r1 32 = 0 := by
    show t.pp (j * h + 1) 32 = 0
    rw [L.scbc1]; rw [if_neg]; intro hc; have := Nat.mul_le_mul_right h hj1; omega
  have hscb2c1 : t.main r1 c_SCB2C1 = 0 := by
    have hg := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc477
      (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row r1 (by omega)
    simp only [Specie.Extracted.OpStructure.ogc477, e8, e3] at hg; linarith
  have hgate : Specie.Machines.OpDigest.opGate t r1 ≠ 0 := by
    simp only [Specie.Machines.OpDigest.opGate]; show (t.pp (j * h + 1) 1 - t.pp (j * h + 1) 32 - t.main (j * h + 1) c_SCB2C1) * t.main (j * h + 1) c_ISACT ≠ 0
    rw [hsc1, hscbc1, hscb2c1, hia1]; norm_num
  have hmem : P (opW 0 txi lo hi) C ∈ Specie.Machines.OpDigest.opList t P (t.T - 1) := by
    have := opList_mem (P := P) r1 hgate (t.T - 1) (by omega)
    rw [hopw, hrb] at this; exact this
  exact ⟨by rw [← hrp]; exact hpath, hrp, st, hlo, hhi, hgate, by show j * h + 1 < t.T - 1; omega, hopw, hrb, hmem⟩

theorem v1_win (M : ModPremises t segs h E P) {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    (j : Nat) (hjle : j ≤ je) : ∀ j', j0 < j' → j' ≤ j → t.main (j' * h) c_STXSW = 0 := by
  intro j' hj' hj'j
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have S := parseSat M
  have hsc0 : t.pp (j' * h) 0 = 1 := by rw [L.sc0]; rw [if_pos ⟨by have := Nat.mul_le_mul_right h (show j' + 1 ≤ je + 1 by omega); rw [Nat.succ_mul j' h] at this; omega, Nat.mul_mod_left _ _⟩]
  have hno := (V1.v1_no_start_in_window L S Sh hje hT (j' * h)
    (by have := Nat.mul_le_mul_right h (show j0 + 1 ≤ j' by omega); rw [Nat.succ_mul j0 h] at this; omega)
    (by have := Nat.mul_le_mul_right h (show j' + 1 ≤ je + 1 by omega); rw [Nat.succ_mul j' h] at this; omega)).1
  rw [hsc0, mul_one] at hno; exact hno

/-- One delete, one object for v1: delete_core plus authorization by a batch signature. -/
theorem v1_delete_to_state (M : ModPremises t segs h E P) (h3 : 3 ≤ h)
    (R : Specie.Machines.RprevRail.RpSat t) (FR : Specie.Machines.RprevRail.RpPermFaithful t P)
    (Od : Specie.Machines.OpDigest.OdSat t) (FO : Specie.Machines.OpDigest.OpPermFaithful t P)
    (Pl : SatAll t placementGates) (Gr : SatAll t txidxGates)
    (FB : BlkPermFaithful t P) (hS : SigSat t) (hM : MsdSat t) (hA : ApSat t) (BL : BatchLayout t n) (AL : AuthLayout t n)
    (FRs : RsdPermFaithful t P) (FM : MsdPermFaithful t P) (FA : ApPermFaithful t P)
    (hnc : ¬ SigFoldCollision t P (msgOfGroup t))
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    (j : Nat) (hj0 : j0 ≤ j) (hjd : j ≤ jd) :
    let C := P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)
    let bits := Specie.Machines.StateRail.bits t j h
    let r1 := j * h + 1
    let txi := t.main (j0 * h) c_TXIDX
    let lo := Specie.Machines.Placement.idxLo t j h (h - 2); let hi := Specie.Machines.Placement.idxHi t j h (h - 2)
    let dels := delRows t (t.T - 1); let groups := groupRows t t.T
    (Specie.Machines.StateRail.pathRoot P C (Specie.Machines.RprevRail.rpSibs t j h) bits (h - 2) = fun i : Fin 12 => t.pub_ i)
    ∧ Specie.Machines.RprevRail.rpLeaf t j h = C
    ∧ Specie.Machines.StateRail.pathRoot P C (Specie.Machines.StateRail.sibs t j h) bits (h - 2) = Specie.Machines.StateRail.roots t P h j
    ∧ t.main r1 c_IDXLO_W = lo ∧ t.main r1 c_IDXHI_W = hi
    ∧ Specie.Machines.OpDigest.opGate t r1 ≠ 0 ∧ r1 < t.T - 1
    ∧ Specie.Machines.OpDigest.opWord t r1 = opW 0 txi lo hi ∧ word t r1 1018 = C
    ∧ P (opW 0 txi lo hi) C ∈ Specie.Machines.OpDigest.opList t P (t.T - 1)
    ∧ ∃ i, ∃ h1 : i < dels.length, ∃ h2 : i < groups.length,
        dels[i] = j * h
        ∧ rootAt t groups[i] = word t (j * h) 12
        ∧ msgOfGroup t groups[i] = Specie.Machines.MsgLane.txMessage E P ((V1.segWords t h j0 (je - j0 + 1)).foldl P (V1.seedV1 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))))
        ∧ rootAt t groups[i] = xnode P (apKp t (groups[i] - 15)) (word t (groups[i] - 15 - 1) c_MB_CPK_191)
            (apSibs t (groups[i] - 15)) (apBits t (groups[i] - 15)) (apIdx t (groups[i] - 15)) 16 := by
  intro C bits r1 txi lo hi dels groups
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ je + 1)) hje
  obtain ⟨h1', hrp', h2', hlo, hhi, hgate, hr1, hopw, hrb, hmem⟩ :=
    delete_core M h3 R FR Od FO Pl Gr j0 j hj (by omega) hj0 (Sh.del j hj0 hjd) (v1_win M Sh hje j (by omega))
  obtain ⟨i, h1, h2, hi, hroot, hmsg, _⟩ := v1_input_authenticated_batch M h3 FB hS hM BL FRs FM hnc Sh hje j hj0 hjd
  have hx := (paired_root_is_xmss_root hA AL BL hM FA i h2).1
  exact ⟨h1', hrp', h2', hlo, hhi, hgate, hr1, hopw, hrb, hmem, i, h1, h2, hi, hroot, hmsg, hx⟩

/-- One delete, one object for a v2 bridge-lock transaction's deletes. -/
theorem lock_delete_to_state (M : ModPremises t segs h E P) (h3 : 3 ≤ h)
    (R : Specie.Machines.RprevRail.RpSat t) (FR : Specie.Machines.RprevRail.RpPermFaithful t P)
    (Od : Specie.Machines.OpDigest.OdSat t) (FO : Specie.Machines.OpDigest.OpPermFaithful t P)
    (Pl : SatAll t placementGates) (Gr : SatAll t txidxGates)
    (FB : BlkPermFaithful t P) (hS : SigSat t) (hM : MsdSat t) (hA : ApSat t) (BL : BatchLayout t n) (AL : AuthLayout t n)
    (FRs : RsdPermFaithful t P) (FM : MsdPermFaithful t P) (FA : ApPermFaithful t P)
    (hnc : ¬ SigFoldCollision t P (msgOfGroup t)) (hncl : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hpos : 1 ≤ js) (hlock : t.main (js * h) c_SLOCKW = 1) :
    let dels := delRows t (t.T - 1); let groups := groupRows t t.T
    ∃ j0 jd, Specie.Machines.TxParse.Shape t h j0 jd js ∧ ∀ j, j0 ≤ j → j ≤ jd →
      let C := P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)
      let bits := Specie.Machines.StateRail.bits t j h
      let r1 := j * h + 1
      let txi := t.main (j0 * h) c_TXIDX
      let lo := Specie.Machines.Placement.idxLo t j h (h - 2); let hi := Specie.Machines.Placement.idxHi t j h (h - 2)
      (Specie.Machines.StateRail.pathRoot P C (Specie.Machines.RprevRail.rpSibs t j h) bits (h - 2) = fun i : Fin 12 => t.pub_ i)
      ∧ Specie.Machines.RprevRail.rpLeaf t j h = C
      ∧ Specie.Machines.StateRail.pathRoot P C (Specie.Machines.StateRail.sibs t j h) bits (h - 2) = Specie.Machines.StateRail.roots t P h j
      ∧ t.main r1 c_IDXLO_W = lo ∧ t.main r1 c_IDXHI_W = hi
      ∧ Specie.Machines.OpDigest.opGate t r1 ≠ 0 ∧ r1 < t.T - 1
      ∧ Specie.Machines.OpDigest.opWord t r1 = opW 0 txi lo hi ∧ word t r1 1018 = C
      ∧ P (opW 0 txi lo hi) C ∈ Specie.Machines.OpDigest.opList t P (t.T - 1)
      ∧ ∃ i, ∃ h1 : i < dels.length, ∃ h2 : i < groups.length,
          dels[i] = j * h
          ∧ rootAt t groups[i] = word t (j * h) 12
          ∧ msgOfGroup t groups[i] = Specie.Machines.MsgLane.txMessage E P
              ((V1.segWords t h j0 (js - j0) ++ [word t (js * h) 12, word t (js * h + 1) 12, word t (js * h) 0]).foldl P
                (LockSeq.seedV2 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))))
          ∧ rootAt t groups[i] = xnode P (apKp t (groups[i] - 15)) (word t (groups[i] - 15 - 1) c_MB_CPK_191)
              (apSibs t (groups[i] - 15)) (apBits t (groups[i] - 15)) (apIdx t (groups[i] - 15)) 16 := by
  intro dels groups
  obtain ⟨j0, jd, Sh, hall⟩ := lock_inputs_authenticated_batch M h3 FB hS hM BL FRs FM hnc hncl js hjs hpos hlock
  refine ⟨j0, jd, Sh, fun j hj0 hjd => ?_⟩
  intro C bits r1 txi lo hi
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have S := parseSat M
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ js + 1)) hjs
  have hwin : ∀ j', j0 < j' → j' ≤ j → t.main (j' * h) c_STXSW = 0 := by
    intro j' hj' hj'j
    have hsc0 : t.pp (j' * h) 0 = 1 := by rw [L.sc0]; rw [if_pos ⟨by have := Nat.mul_le_mul_right h (show j' + 1 ≤ js + 1 by omega); rw [Nat.succ_mul j' h] at this; omega, Nat.mul_mod_left _ _⟩]
    have hno := (Specie.Machines.TxParse.no_start_in_window L S Sh hjs hT (j' * h)
      (by have := Nat.mul_le_mul_right h (show j0 + 1 ≤ j' by omega); rw [Nat.succ_mul j0 h] at this; omega)
      (by have := Nat.mul_le_mul_right h (show j' + 1 ≤ js + 1 by omega); rw [Nat.succ_mul j' h] at this; omega)).1
    rw [hsc0, mul_one] at hno; exact hno
  obtain ⟨h1', hrp', h2', hlo, hhi, hgate, hr1, hopw, hrb, hmem⟩ :=
    delete_core M h3 R FR Od FO Pl Gr j0 j hj (by omega) hj0 (Sh.del j hj0 hjd) hwin
  obtain ⟨i, h1, h2, hi, hroot, hmsg, _⟩ := hall j hj0 hjd
  have hx := (paired_root_is_xmss_root hA AL BL hM FA i h2).1
  exact ⟨h1', hrp', h2', hlo, hhi, hgate, hr1, hopw, hrb, hmem, i, h1, h2, hi, hroot, hmsg, hx⟩

/-- One delete, one object for a v3 bridge-register transaction, with the register digest. -/
theorem register_delete_to_state (M : ModPremises t segs h E P) (h3 : 3 ≤ h)
    (R : Specie.Machines.RprevRail.RpSat t) (FR : Specie.Machines.RprevRail.RpPermFaithful t P)
    (Od : Specie.Machines.OpDigest.OdSat t) (FO : Specie.Machines.OpDigest.OpPermFaithful t P)
    (Pl : SatAll t placementGates) (Gr : SatAll t txidxGates)
    (FB : BlkPermFaithful t P) (hS : SigSat t) (hM : MsdSat t) (hA : ApSat t) (BL : BatchLayout t n) (AL : AuthLayout t n)
    (FRs : RsdPermFaithful t P) (FM : MsdPermFaithful t P) (FA : ApPermFaithful t P)
    (hnc : ¬ SigFoldCollision t P (msgOfGroup t)) (hncl : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hpos : 1 ≤ js) (hreg : t.main (js * h) c_SREGW = 1) :
    let dels := delRows t (t.T - 1); let groups := groupRows t t.T
    ∃ j0 jd, V3.ShapeV3 t h j0 jd js ∧ ∀ j, j0 ≤ j → j ≤ jd →
      let C := P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)
      let bits := Specie.Machines.StateRail.bits t j h
      let r1 := j * h + 1
      let txi := t.main (j0 * h) c_TXIDX
      let lo := Specie.Machines.Placement.idxLo t j h (h - 2); let hi := Specie.Machines.Placement.idxHi t j h (h - 2)
      (Specie.Machines.StateRail.pathRoot P C (Specie.Machines.RprevRail.rpSibs t j h) bits (h - 2) = fun i : Fin 12 => t.pub_ i)
      ∧ Specie.Machines.RprevRail.rpLeaf t j h = C
      ∧ Specie.Machines.StateRail.pathRoot P C (Specie.Machines.StateRail.sibs t j h) bits (h - 2) = Specie.Machines.StateRail.roots t P h j
      ∧ t.main r1 c_IDXLO_W = lo ∧ t.main r1 c_IDXHI_W = hi
      ∧ Specie.Machines.OpDigest.opGate t r1 ≠ 0 ∧ r1 < t.T - 1
      ∧ Specie.Machines.OpDigest.opWord t r1 = opW 0 txi lo hi ∧ word t r1 1018 = C
      ∧ P (opW 0 txi lo hi) C ∈ Specie.Machines.OpDigest.opList t P (t.T - 1)
      ∧ ∃ i, ∃ h1 : i < dels.length, ∃ h2 : i < groups.length,
          dels[i] = j * h
          ∧ rootAt t groups[i] = word t (j * h) 12
          ∧ msgOfGroup t groups[i] = Specie.Machines.MsgLane.txMessage E P
              ((V1.segWords t h j0 (js - j0) ++ [word t (js * h) 12]).foldl P (LockSeq.seedV3 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))))
          ∧ rootAt t groups[i] = xnode P (apKp t (groups[i] - 15)) (word t (groups[i] - 15 - 1) c_MB_CPK_191)
              (apSibs t (groups[i] - 15)) (apBits t (groups[i] - 15)) (apIdx t (groups[i] - 15)) 16 := by
  intro dels groups
  obtain ⟨j0, jd, Sh, hall⟩ := register_inputs_authenticated_batch M h3 FB hS hM BL FRs FM hnc hncl js hjs hpos hreg
  refine ⟨j0, jd, Sh, fun j hj0 hjd => ?_⟩
  intro C bits r1 txi lo hi
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have S := parseSat M
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ js + 1)) hjs
  have hwin : ∀ j', j0 < j' → j' ≤ j → t.main (j' * h) c_STXSW = 0 := by
    intro j' hj' hj'j
    have hsc0 : t.pp (j' * h) 0 = 1 := by rw [L.sc0]; rw [if_pos ⟨by have := Nat.mul_le_mul_right h (show j' + 1 ≤ js + 1 by omega); rw [Nat.succ_mul j' h] at this; omega, Nat.mul_mod_left _ _⟩]
    have hno := (V3.v3_no_start_in_window L S Sh hjs hT (j' * h)
      (by have := Nat.mul_le_mul_right h (show j0 + 1 ≤ j' by omega); rw [Nat.succ_mul j0 h] at this; omega)
      (by have := Nat.mul_le_mul_right h (show j' + 1 ≤ js + 1 by omega); rw [Nat.succ_mul j' h] at this; omega)).1
    rw [hsc0, mul_one] at hno; exact hno
  obtain ⟨h1', hrp', h2', hlo, hhi, hgate, hr1, hopw, hrb, hmem⟩ :=
    delete_core M h3 R FR Od FO Pl Gr j0 j hj (by omega) hj0 (Sh.del j hj0 hjd) hwin
  obtain ⟨i, h1, h2, hi, hroot, hmsg, _⟩ := hall j hj0 hjd
  have hx := (paired_root_is_xmss_root hA AL BL hM FA i h2).1
  exact ⟨h1', hrp', h2', hlo, hhi, hgate, hr1, hopw, hrb, hmem, i, h1, h2, hi, hroot, hmsg, hx⟩

/-- Under the fold welds the block's roots are the header's stateRoot and executionRoot. -/
theorem block_roots_to_header (M : ModPremises t segs h E P) (h3 : 3 ≤ h)
    (Od : Specie.Machines.OpDigest.OdSat t) (FO : Specie.Machines.OpDigest.OpPermFaithful t P)
    (hdr : Protocol.Header) (parentRoot : Word) (W : StateWelds t hdr parentRoot) (hpos : 0 < segs) :
    hdr.stateRoot = Specie.Machines.StateRail.roots t P h segs
    ∧ hdr.executionRoot = (Specie.Machines.OpDigest.opList t P (t.T - 1)).foldl P ZERO := by
  refine ⟨?_, ?_⟩
  · rw [W.r'_weld]; exact (Specie.Machines.StateRail.state_transition M.layout (AuthModP.perm_rail M) (railSat M) h3 (hT M) hpos).2
  · rw [W.exec_weld]; exact Specie.Machines.OpDigest.op_digest_is_op_table FO Od (by have := M.hpos; have := M.hpad; omega)

/-- On any row of an ordinary v1 output segment j >= 1: INS = 1, ISACT = 1, other class flags 0. -/
theorem insert_row_class (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hj1 : 1 ≤ j)
    (hins0 : t.main (j * h) c_INS = 1) (hout0 : t.main (j * h) c_OUT = 1) (r : Nat) (hr0 : j * h ≤ r) (hr1 : r < (j + 1) * h) :
    t.main r c_INS = 1 ∧ t.main r c_ISACT = 1 ∧ t.main r c_DEL = 0 ∧ t.main r c_SLOCKW = 0 ∧ t.main r c_SREGW = 0
    ∧ t.main r c_MAT = 0 ∧ t.main r c_SRELW = 0 ∧ t.pp r 6 = 0 ∧ t.main r c_SCB2 = 0 := by
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have S := parseSat M
  have Pn := pinSat M
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hrT : r < t.T := by omega
  have hins : t.main r c_INS = 1 := by rw [Specie.Machines.Grammar.ins_const L Pn.hold_ins j hj hT r hr0 hr1]; exact hins0
  obtain ⟨ba, bd, bi, bm, bl, br, bg⟩ := Specie.Machines.Grammar.class_bools S.bools r hrT
  have hoh := Specie.Machines.Grammar.one_hot S.bools S.partition r hrT
  have hia : t.main r c_ISACT = 1 := by
    rcases ba with h0 | h1
    · have := (hoh.1 h0).2.1; rw [this] at hins; exact absurd hins (by norm_num)
    · exact h1
  have hsum := hoh.2.1 hia
  rw [hins] at hsum
  have hdel : t.main r c_DEL = 0 := by rcases bd with h | h <;> rcases bl with h' | h' <;> rcases bg with h'' | h'' <;> rcases bm with hm | hm <;> linarith
  have hlk : t.main r c_SLOCKW = 0 := by rcases bd with h | h <;> rcases bl with h' | h' <;> rcases bg with h'' | h'' <;> rcases bm with hm | hm <;> linarith
  have hrg : t.main r c_SREGW = 0 := by rcases bd with h | h <;> rcases bl with h' | h' <;> rcases bg with h'' | h'' <;> rcases bm with hm | hm <;> linarith
  have hmat : t.main r c_MAT = 0 := by rcases bd with h | h <;> rcases bl with h' | h' <;> rcases bg with h'' | h'' <;> rcases bm with hm | hm <;> linarith
  have hscb : t.pp r 6 = 0 := by
    rw [L.scb]; rw [if_neg]; have := Nat.mul_le_mul_right h hj1; omega
  have hout : t.main r c_OUT = 1 := by
    rw [Specie.Machines.TxParse.out_const L S Pn j hj hT r hr0 hr1]; exact hout0
  have hodef := Specie.Machines.Grammar.out_def S.out_def r hrT
  rw [hout, hins, hscb] at hodef
  have b2 := Specie.Machines.LemmasCore.bool_of (by have := Pn.scb2_bool.row r hrT; simp only [Specie.Extracted.OpStructure.ogc476] at this; linear_combination this)
  have hscb2 : t.main r c_SCB2 = 0 := by rcases b2 with h2 | h2 <;> rcases br with hr | hr <;> linarith
  have hrel : t.main r c_SRELW = 0 := by rcases b2 with h2 | h2 <;> rcases br with hr | hr <;> linarith
  exact ⟨hins, hia, hdel, hlk, hrg, hmat, hrel, hscb, hscb2⟩

/-- Insert side: an output segment creates leaf C in an empty slot, recorded and executed. -/
theorem out_to_state_core (M : ModPremises t segs h E P) (h3 : 3 ≤ h)
    (R : Specie.Machines.RprevRail.RpSat t) (FR : Specie.Machines.RprevRail.RpPermFaithful t P)
    (Od : Specie.Machines.OpDigest.OdSat t) (FO : Specie.Machines.OpDigest.OpPermFaithful t P)
    (Pl : SatAll t placementGates) (Gr : SatAll t txidxGates)
    (j0 j : Nat) (hj : (j + 1) * h ≤ segs * h) (hj1 : 1 ≤ j) (hout0 : t.main (j * h) c_OUT = 1)
    (htxi : t.main (j * h + 1) c_TXIDX = t.main (j0 * h) c_TXIDX) :
    let C := P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)
    let bits := Specie.Machines.StateRail.bits t j h
    let r1 := j * h + 1
    let txi := t.main (j0 * h) c_TXIDX
    let lo := Specie.Machines.Placement.idxLo t j h (h - 2); let hi := Specie.Machines.Placement.idxHi t j h (h - 2)
    (Specie.Machines.StateRail.pathRoot P ZERO (Specie.Machines.RprevRail.rpSibs t j h) bits (h - 2) = fun i : Fin 12 => t.pub_ i)
    ∧ Specie.Machines.RprevRail.rpLeaf t j h = ZERO
    ∧ Specie.Machines.StateRail.pathRoot P ZERO (Specie.Machines.StateRail.sibs t j h) bits (h - 2) = Specie.Machines.StateRail.roots t P h j
    ∧ Specie.Machines.StateRail.leafNew t j h = C
    ∧ Specie.Machines.StateRail.roots t P h (j + 1) = Specie.Machines.StateRail.pathRoot P C (Specie.Machines.StateRail.sibs t j h) bits (h - 2)
    ∧ t.main r1 c_IDXLO_W = lo ∧ t.main r1 c_IDXHI_W = hi
    ∧ Specie.Machines.OpDigest.opGate t r1 ≠ 0 ∧ r1 < t.T - 1
    ∧ Specie.Machines.OpDigest.opWord t r1 = opW 1 txi lo hi ∧ word t r1 1018 = C
    ∧ P (opW 1 txi lo hi) C ∈ Specie.Machines.OpDigest.opList t P (t.T - 1) := by
  intro C bits r1 txi lo hi
  have L := M.layout
  have hT := hT M
  have hpad := M.hpad
  have h19 := M.h19
  have S := parseSat M
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hins0 : t.main (j * h) c_INS = 1 := by
    have hodef := Specie.Machines.Grammar.out_def S.out_def (j * h) (by omega)
    obtain ⟨_, _, bi, _⟩ := Specie.Machines.Grammar.class_bools S.bools (j * h) (by omega)
    rcases bi with h0 | h1
    · rw [h0] at hodef; simp at hodef; rw [hodef] at hout0; exact absurd hout0 (by norm_num)
    · exact h1
  have cls1 := insert_row_class M j hj hj1 hins0 hout0 (j * h + 1) (by omega) (by omega)
  have clsE := insert_row_class M j hj hj1 hins0 hout0 (j * h + h - 1) (by omega) (by omega)
  obtain ⟨hins1, hia1, hdel1, hlk1, hrg1, hmat1, hrel1, hscb1, hscb2_1⟩ := cls1
  obtain ⟨hinsE, hiaE, hdelE, hlkE, hrgE, hmatE, hrelE, hscbE, hscb2E⟩ := clsE
  have hsc1 : t.pp (j * h + 1) 1 = 1 := by
    rw [L.sc1]; rw [if_pos ⟨by omega, by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩]
  have hsicm1 : t.main (j * h + 1) c_ICM1 = 1 := by
    have hg := ((sat_op_selectors_direct M) Specie.Extracted.OpSelectors.ogc6 (by simp)).row (j * h + 1) (by omega)
    simp only [Specie.Extracted.OpSelectors.ogc6, hsc1, hins1] at hg; linarith
  have hmatc1 : t.main (j * h + 1) c_MATC1 = 0 := by
    have hg := ((sat_op_selectors M) Specie.Extracted.OpSelectors.ogc9 (by simp [Specie.Gen.LiftOpSelectors.gates, Specie.Gen.LiftOpSelectors.gates0])).row (j * h + 1) (by omega)
    simp only [Specie.Extracted.OpSelectors.ogc9, hsc1, hmat1] at hg; linarith
  have e1 : t.main r1 c_INS = _ := hins1
  have e2 : t.pp r1 6 = _ := hscb1
  have e3 : t.main r1 c_SCB2 = _ := hscb2_1
  have e4 : t.main r1 c_MAT = _ := hmat1
  have e5 : t.main r1 c_SLOCKW = _ := hlk1
  have e6 : t.main r1 c_SRELW = _ := hrel1
  have e7 : t.main r1 c_SREGW = _ := hrg1
  have e8 : t.pp r1 1 = _ := hsc1
  have hscbc1 : t.pp r1 32 = 0 := by
    show t.pp (j * h + 1) 32 = 0
    rw [L.scbc1]; rw [if_neg]; intro hc; have := Nat.mul_le_mul_right h hj1; omega
  have hscb2c1 : t.main r1 c_SCB2C1 = 0 := by
    have hg := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc477
      (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row r1 (by omega)
    simp only [Specie.Extracted.OpStructure.ogc477, e8, e3] at hg; linarith
  have lc := Specie.Machines.StateRail.leaf_commitments L (AuthModP.perm_rail M) (railSat M) h3 j hj hT
  have hC : word t (j * h + 1) 263 = C := lc.2.2.1
  have hnew : Specie.Machines.StateRail.leafNew t j h = C := by
    have := Specie.Machines.StateRail.new_leaf_seed (railSat M) (j * h + 1) (by omega) hsc1
    rw [Specie.Machines.StateRail.leafNew, show j * h + 2 = j * h + 1 + 1 by omega, this, ← hC]
    funext i; simp only [word]
    show (t.main (j * h + 1) c_ICM1 - t.pp (j * h + 1) 32 - t.main (j * h + 1) c_SCB2C1 + t.main (j * h + 1) c_MATC1) * t.main (j * h + 1) c_ISACT * t.main (j * h + 1) (263 + i) = t.main (j * h + 1) (263 + i)
    rw [hsicm1, hscbc1, hscb2c1, hmatc1, hia1]; ring
  have empty := InsertEmpty.insert_slot_empty M h3 R FR j hj hins0
  have hnext : Specie.Machines.StateRail.roots t P h (j + 1) = Specie.Machines.StateRail.pathRoot P C (Specie.Machines.StateRail.sibs t j h) bits (h - 2) := by
    show Specie.Machines.StateRail.newRoot t P j h = _; rw [Specie.Machines.StateRail.newRoot, hnew]
  have hsop : t.main (j * h + h - 1) c_SOPW = 1 := by
    have hg := (Pl Specie.Extracted.Placement.ogc12 (by simp [placementGates])).row (j * h + h - 1) (by omega)
    simp only [Specie.Extracted.Placement.ogc12, hiaE, hscbE, hscb2E, hlkE, hrgE] at hg; linarith
  have hrec := Specie.Machines.Placement.recorded_slot L (SatAll.of_sub Pl (by simp [placementGates])) h3 j hj hT hsop
  have hholdLo := Specie.Machines.Grammar.const_on_segment 5389 Specie.Extracted.Placement.ogc6 (fun _ _ _ _ _ _ _ _ => rfl) (Pl _ (by simp [placementGates])) L j hj hT
  have hholdHi := Specie.Machines.Grammar.const_on_segment 5390 Specie.Extracted.Placement.ogc7 (fun _ _ _ _ _ _ _ _ => rfl) (Pl _ (by simp [placementGates])) L j hj hT
  have hlo : t.main r1 c_IDXLO_W = lo := by
    show t.main (j * h + 1) c_IDXLO_W = _
    rw [hholdLo (j * h + 1) (by omega) (by omega), ← hholdLo (j * h + h - 1) (by omega) (by omega)]; exact hrec.1
  have hhi : t.main r1 c_IDXHI_W = hi := by
    show t.main (j * h + 1) c_IDXHI_W = _
    rw [hholdHi (j * h + 1) (by omega) (by omega), ← hholdHi (j * h + h - 1) (by omega) (by omega)]; exact hrec.2
  have htx : t.main r1 c_TXIDX = txi := htxi
  obtain ⟨grossLo, grossHi⟩ := Specie.Machines.ReleaseFeeSum.gross_limbs_off_release M.canon
    (M.release_gross_gates _ (by simp)) (M.release_gross_gates _ (by simp)) r1 (by omega) e6
  have hopw : Specie.Machines.OpDigest.opWord t r1 = opW 1 txi lo hi := by
    funext i; simp only [Specie.Machines.OpDigest.opWord, Specie.Machines.OpDigest.opType, opW]
    rw [e1, e2, e3, e4, e5, e6, e7, htx, hlo, hhi, grossLo, grossHi]; simp
  have hrb : word t r1 1018 = C := by
    rw [Specie.Machines.OpDigest.rightb_sel Od r1 (by omega)]
    show (fun i : Fin 12 => _) = C
    rw [← hC]; funext i; simp [word, e5, e6, e7]; try rfl
  have hgate : Specie.Machines.OpDigest.opGate t r1 ≠ 0 := by
    simp only [Specie.Machines.OpDigest.opGate]; show (t.pp (j * h + 1) 1 - t.pp (j * h + 1) 32 - t.main (j * h + 1) c_SCB2C1) * t.main (j * h + 1) c_ISACT ≠ 0
    rw [hsc1, hscbc1, hscb2c1, hia1]; norm_num
  have hmem : P (opW 1 txi lo hi) C ∈ Specie.Machines.OpDigest.opList t P (t.T - 1) := by
    have := opList_mem (P := P) r1 hgate (t.T - 1) (by omega)
    rw [hopw, hrb] at this; exact this
  exact ⟨empty.2.2.2, empty.2.1, empty.2.2.1, hnew, hnext, hlo, hhi, hgate, by show j * h + 1 < t.T - 1; omega, hopw, hrb, hmem⟩

/-- The insert side for an ordinary v1 output segment. -/
theorem v1_output_to_state (M : ModPremises t segs h E P) (h3 : 3 ≤ h)
    (R : Specie.Machines.RprevRail.RpSat t) (FR : Specie.Machines.RprevRail.RpPermFaithful t P)
    (Od : Specie.Machines.OpDigest.OdSat t) (FO : Specie.Machines.OpDigest.OpPermFaithful t P)
    (Pl : SatAll t placementGates) (Gr : SatAll t txidxGates)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    (j : Nat) (hjd : jd < j) (hje' : j ≤ je) :
    let C := P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)
    let bits := Specie.Machines.StateRail.bits t j h
    let r1 := j * h + 1
    let txi := t.main (j0 * h) c_TXIDX
    let lo := Specie.Machines.Placement.idxLo t j h (h - 2); let hi := Specie.Machines.Placement.idxHi t j h (h - 2)
    (Specie.Machines.StateRail.pathRoot P ZERO (Specie.Machines.RprevRail.rpSibs t j h) bits (h - 2) = fun i : Fin 12 => t.pub_ i)
    ∧ Specie.Machines.RprevRail.rpLeaf t j h = ZERO
    ∧ Specie.Machines.StateRail.pathRoot P ZERO (Specie.Machines.StateRail.sibs t j h) bits (h - 2) = Specie.Machines.StateRail.roots t P h j
    ∧ Specie.Machines.StateRail.leafNew t j h = C
    ∧ Specie.Machines.StateRail.roots t P h (j + 1) = Specie.Machines.StateRail.pathRoot P C (Specie.Machines.StateRail.sibs t j h) bits (h - 2)
    ∧ t.main r1 c_IDXLO_W = lo ∧ t.main r1 c_IDXHI_W = hi
    ∧ Specie.Machines.OpDigest.opGate t r1 ≠ 0 ∧ r1 < t.T - 1
    ∧ Specie.Machines.OpDigest.opWord t r1 = opW 1 txi lo hi ∧ word t r1 1018 = C
    ∧ P (opW 1 txi lo hi) C ∈ Specie.Machines.OpDigest.opList t P (t.T - 1) := by
  intro C bits r1 txi lo hi
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ je + 1)) hje
  exact out_to_state_core M h3 R FR Od FO Pl Gr j0 j hj (by omega) (Sh.out j hjd hje').2 (txidx_const M Gr Sh hje j (by omega) hje')

end Specie.Machines.TxToState
