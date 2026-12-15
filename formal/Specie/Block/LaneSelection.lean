import Specie.Gen.AirColumns
import Specie.Block.TerminalWalk
import Specie.Block.DeleteRows
import Specie.Block.WindowSides
import Specie.Block.A26Attribution
import Specie.Machines.DigestLink
import Specie.Machines.LockSequence
import Specie.Block.NativeSeed
import Specie.Machines.TxEconomics
import Specie.Machines.EconLift
import Specie.Machines.CommitConversion
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Constructs `WindowSides.LaneSel` from the AIR instead of taking it as a premise.
For each verified batch position the delete row is a segment's commit row 0 carrying DEL = 1;
that segment sits in a spend, lock or register shape (the zero-output-spend case is refuted),
which yields a lane segment with a transaction start before it, no reset in between, and
`SLO_SEG` on its fold rows. `laneFn` picks the witness classically from `exists_lane`.
It also relates the chosen lane's digest-accumulator cell to the executed variant's protocol
digest for spend (v1), lock (v2) and register (v3) windows. It does not tie the seed at the
lane to the digest of the transaction the position signs; that is the separate native-seed
obligation. The v2 and v3 theorems take the fold-collision exclusion as an explicit premise.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option autoImplicit false

namespace Specie.Block.LaneSelection

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Machines.LockAuth Specie.Layout Specie.AuthModP Specie.Machines.SigState
open Specie.Poseidon2
open Classical

variable {t : Trace} {P : Word → Word → Word} {E : Word → Specie.Machines.MsgLane.Lanes} {segs h : Nat}

/-- A nonzero delete gate on a row forces the DEL flag of its segment to be 1. -/
theorem del_of_dgate (M : ModPremises t segs h E P) (r : Nat) (hrT : r < t.T)
    (hdg : Specie.Machines.SigState.dgate t r ≠ 0) : t.main r c_DEL = 1 := by
  have hg := (sat_op_selectors M Specie.Extracted.OpSelectors.ogc4
    (by simp [Specie.Gen.LiftOpSelectors.gates, Specie.Gen.LiftOpSelectors.gates0])).row r hrT
  simp only [Specie.Extracted.OpSelectors.ogc4] at hg
  have hb := (bools M).b 2954 (by decide) r hrT
  rcases hb with h0 | h1
  · exfalso
    apply hdg
    simp only [Specie.Machines.SigState.dgate]
    have : t.main r c_DCM0 = 0 := by rw [h0] at hg; linarith
    rw [this]; ring
  · exact h1

/-- The segment-commit flag is 1 at the commit row 0 of a real segment. -/
theorem sc0_of_segment (L : Layout segs h t.pp) (j : Nat) (hj : (j + 1) * h ≤ segs * h) :
    t.pp (j * h) 0 = 1 := by
  have h2 := L.two_le
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  rw [L.sc0, if_pos ⟨by omega, Nat.mul_mod_left j h⟩]

/-- The spend, lock or register shape of the window whose last segment is the lane. -/
def ShapeAtLane (t : Trace) (h j0 jsel Lne : Nat) : Prop :=
  (∃ jd, V1.ShapeV1 t h j0 jd (Lne / h) ∧ j0 ≤ jsel ∧ jsel ≤ jd)
  ∨ (∃ jd, Specie.Machines.TxParse.Shape t h j0 jd (Lne / h) ∧ j0 ≤ jsel ∧ jsel ≤ jd)
  ∨ (∃ jd, V3.ShapeV3 t h j0 jd (Lne / h) ∧ j0 ≤ jsel ∧ jsel ≤ jd)

/-- The conditions a position's lane must meet for `LaneSel.cov`, plus its shape witness. -/
def LaneOk (t : Trace) (segs h i : Nat)
    (hdi : i < (Specie.Machines.SigState.delRows t (t.T - 1)).length) (Lne : Nat) : Prop :=
  ∃ (j0 jsel : Nat), ShapeAtLane t h j0 jsel Lne ∧
    (Specie.Machines.SigState.delRows t (t.T - 1))[i] = jsel * h ∧ Lne % h = 0 ∧ Lne + h ≤ segs * h
    ∧ j0 * h < t.T ∧ j0 * h ≤ jsel * h ∧ j0 * h ≤ Lne + 18 ∧ jsel * h < t.T
    ∧ t.main (j0 * h) c_STXSW = 1 ∧ t.pp (j0 * h) 0 = 1
    ∧ (∀ r, j0 * h < r → r ≤ jsel * h → t.main r c_STXSW * t.pp r 0 = 0)
    ∧ (∀ r, j0 * h < r → r ≤ Lne + 18 → t.main r c_STXSW * t.pp r 0 = 0)
    ∧ (∀ j, j ≤ 16 → t.main (Lne + 2 + j) c_SLO_SEG = 1)

/-- Every batch position's delete row has a lane segment satisfying `LaneSel.cov`. -/
theorem exists_lane (M : ModPremises t segs h E P)
    (i : Nat) (hdi : i < (Specie.Machines.SigState.delRows t (t.T - 1)).length) :
    ∃ Lne, LaneOk t segs h i hdi Lne := by
  have h2 := M.layout.two_le
  have hTm := Specie.Machines.DerivedRanges.terminal_of_padded M.layout M.hpad
  have hmem : (Specie.Machines.SigState.delRows t (t.T - 1))[i] ∈ Specie.Machines.SigState.delRows t (t.T - 1) :=
    List.getElem_mem hdi
  obtain ⟨jsel, hq, hjsb⟩ := Specie.Block.DeleteRows.delRows_form M _ hmem
  obtain ⟨hlt, hdg⟩ := Specie.Machines.SigState.delRows_elem (t.T - 1) _ hmem
  have hjsT : jsel * h < t.T := by
    have := M.hpad
    have : (jsel + 1) * h = jsel * h + h := by ring
    omega
  have hdel : t.main (jsel * h) c_DEL = 1 := by
    rw [← hq]; exact del_of_dgate M _ (by omega) hdg
  have hsel : Specie.Block.TerminalWalk.Selected t h segs jsel := by
    rcases Specie.Block.TerminalWalk.shape_of_delete M jsel hjsb hdel with hs | hz
    · exact hs
    · exact absurd hz (fun hz' => A26Attr.zeroOutputSpend_false M (v1Sat M) (canon M) (bools M)
        M.layout M.deriv hTm M.hT18 M.h19 hz')
  have start_of : ∀ j0 jd : Nat, 1 ≤ j0 → j0 ≤ jd → (j0 + 1) * h ≤ segs * h →
      (∀ j, j0 ≤ j → j ≤ jd → t.main (j * h) c_DEL = 1) →
      t.main ((j0 - 1) * h) 2954 = 0 → t.main (j0 * h) c_STXSW = 1 := by
    intro j0 jd hj0 hjd hjb hdl hprev
    exact (Specie.Machines.TxWindows.start_iff M j0 hjb hj0).2 ⟨hdl j0 le_rfl hjd, hprev⟩
  rcases hsel with ⟨j0, jd, je, Sh, hin, hjeb⟩ | ⟨j0, jd, js, Sh, hin, hjsb'⟩
    | ⟨j0, jd, js, Sh, hin, hjsb'⟩
  ·
    obtain ⟨hmod, hbnd, hslo⟩ := Specie.Block.TerminalWalk.slo_of_spend_selection M (parseSat M) (pinSat M) (v1Sat M) (hostSat M) Sh hjeb
    obtain ⟨hnr1, hnr2⟩ := Specie.Block.TerminalWalk.no_reset_v1 M Sh hjeb jsel hin.1 hin.2
    have hj0b : (j0 + 1) * h ≤ segs * h :=
      le_trans (Nat.mul_le_mul (by have := Sh.j0_le; have := Sh.jd_lt; omega) (le_refl h)) hjeb
    have hdv : (je * h) / h = je := Nat.mul_div_cancel _ (by omega)
    refine ⟨je * h, j0, jsel, Or.inl ⟨jd, by rw [hdv]; exact Sh, hin.1, hin.2⟩,
      hq, hmod, hbnd, ?_, ?_, ?_, hjsT, ?_, ?_, hnr1, hnr2, hslo⟩
    · have := M.hpad
      have : (j0 + 1) * h = j0 * h + h := by ring
      omega
    · exact Nat.mul_le_mul hin.1 (le_refl h)
    · have : j0 ≤ je := by have := Sh.j0_le; have := Sh.jd_lt; omega
      have := Nat.mul_le_mul this (le_refl h); omega
    · exact start_of j0 jd Sh.j0_pos Sh.j0_le hj0b Sh.del Sh.prev_not_del
    · exact sc0_of_segment M.layout j0 hj0b
  ·
    obtain ⟨hmod, hbnd, hslo⟩ := Specie.Block.TerminalWalk.slo_of_lock_selection M Sh hjsb'
    obtain ⟨hnr1, hnr2⟩ := Specie.Block.TerminalWalk.no_reset_v2 M Sh hjsb' jsel hin.1 hin.2
    have hj0b : (j0 + 1) * h ≤ segs * h :=
      le_trans (Nat.mul_le_mul (by have := Sh.j0_le; have := Sh.jd_lt; omega) (le_refl h)) hjsb'
    have hdv : (js * h) / h = js := Nat.mul_div_cancel _ (by omega)
    refine ⟨js * h, j0, jsel, Or.inr (Or.inl ⟨jd, by rw [hdv]; exact Sh, hin.1, hin.2⟩),
      hq, hmod, hbnd, ?_, ?_, ?_, hjsT, ?_, ?_, hnr1, hnr2, hslo⟩
    · have := M.hpad
      have : (j0 + 1) * h = j0 * h + h := by ring
      omega
    · exact Nat.mul_le_mul hin.1 (le_refl h)
    · have : j0 ≤ js := by have := Sh.j0_le; have := Sh.jd_lt; omega
      have := Nat.mul_le_mul this (le_refl h); omega
    · exact start_of j0 jd Sh.j0_pos Sh.j0_le hj0b Sh.del Sh.prev_not_del
    · exact sc0_of_segment M.layout j0 hj0b
  ·
    obtain ⟨hmod, hbnd, hslo⟩ := Specie.Block.TerminalWalk.slo_of_register_selection M Sh hjsb'
    obtain ⟨hnr1, hnr2⟩ := Specie.Block.TerminalWalk.no_reset_v3 M Sh hjsb' jsel hin.1 hin.2
    have hj0b : (j0 + 1) * h ≤ segs * h :=
      le_trans (Nat.mul_le_mul (by have := Sh.j0_le; have := Sh.jd_lt; omega) (le_refl h)) hjsb'
    have hdv : (js * h) / h = js := Nat.mul_div_cancel _ (by omega)
    refine ⟨js * h, j0, jsel, Or.inr (Or.inr ⟨jd, by rw [hdv]; exact Sh, hin.1, hin.2⟩),
      hq, hmod, hbnd, ?_, ?_, ?_, hjsT, ?_, ?_, hnr1, hnr2, hslo⟩
    · have := M.hpad
      have : (j0 + 1) * h = j0 * h + h := by ring
      omega
    · exact Nat.mul_le_mul hin.1 (le_refl h)
    · have : j0 ≤ js := by have := Sh.j0_le; have := Sh.jd_lt; omega
      have := Nat.mul_le_mul this (le_refl h); omega
    · exact start_of j0 jd Sh.j0_pos Sh.j0_le hj0b Sh.del Sh.prev_not_del
    · exact sc0_of_segment M.layout j0 hj0b

/-- The lane function, choosing the witness given by `exists_lane`. -/
noncomputable def laneFn (M : ModPremises t segs h E P) : Nat → Nat := fun i =>
  if hb : i < (Specie.Machines.SigState.delRows t (t.T - 1)).length
  then Classical.choose (exists_lane M i hb) else 0

/-- A `LaneSel` constructed from the AIR. -/
noncomputable def laneSelOfAir (M : ModPremises t segs h E P) : Specie.Block.WindowSides.LaneSel t segs h where
  lane := laneFn M
  cov := by
    intro i h2 hdi
    simp only [laneFn, dif_pos hdi]
    obtain ⟨j0, jsel, -, rest⟩ := Classical.choose_spec (exists_lane M i hdi)
    exact ⟨j0, jsel, rest⟩

/-- The constructed selector's lane at position i is `laneFn M i`. -/
theorem laneSelOfAir_lane (M : ModPremises t segs h E P) (i : Nat) :
    (laneSelOfAir M).lane i = laneFn M i := rfl

/-- The chosen lane carries its window shape, so no second selection is needed. -/
theorem shapeAtLane_of_chosen (M : ModPremises t segs h E P)
    (i : Nat) (hdi : i < (Specie.Machines.SigState.delRows t (t.T - 1)).length) :
    ∃ j0 jsel, ShapeAtLane t h j0 jsel (laneFn M i)
      ∧ (Specie.Machines.SigState.delRows t (t.T - 1))[i] = jsel * h
      ∧ laneFn M i % h = 0 ∧ laneFn M i + h ≤ segs * h := by
  simp only [laneFn, dif_pos hdi]
  obtain ⟨j0, jsel, hsh, hq, hmod, hbnd, -⟩ := Classical.choose_spec (exists_lane M i hdi)
  exact ⟨j0, jsel, hsh, hq, hmod, hbnd⟩



/-- The digest accumulator at a spend window's last segment is the fold of its digest list. -/
theorem digacc_at_lane_v1 {segs : Nat} (M : ModPremises t segs h E P)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    word t (je * h + 2) 2989
      = (Specie.Machines.DigFold.digList t (j0 * h + 1) (je * h + 2)).foldl P (word t (j0 * h + 1) 2977) := by
  have h2 := M.layout.two_le
  have h19 := M.h19
  have hT := hT M
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  have hj0le : j0 ≤ je := by have := Sh.j0_le; have := Sh.jd_lt; omega
  have hj0m : j0 * h ≤ je * h := Nat.mul_le_mul hj0le (le_refl h)
  obtain ⟨hrst, hfa⟩ := V1.v1_reset_row M.layout (parseSat M) (premises M).slf_bool Sh hje hT
  have hnorst : ∀ q, j0 * h + 1 < q → q < je * h + 2 → t.main q c_SDIGRST = 0 := by
    intro q hq1 hq2
    exact (V1.v1_no_start_in_window M.layout (parseSat M) Sh hje hT q hq1 (by omega)).2
  exact Specie.Machines.DigFold.digacc_model (perm_dig M)
    (SatAll.of_sub (sat_dig_fold M) (by simp [Specie.Machines.DigFold.digGates, Specie.Gen.LiftDigFold.gates,
      Specie.Gen.LiftDigFold.gates0, Specie.Gen.LiftDigFold.gates1, Specie.Gen.LiftDigFold.gates2]))
    (j0 * h + 1) hfa (je * h + 2) (by omega) (by have := M.hpad; omega) hnorst


/-- A spend window's last fold cell is the executed variant's protocol digest. -/
theorem digest_at_window_v1 {segs : Nat} {Sig : Type} (M : ModPremises t segs h E P)
    (Q : Protocol.Params) (hgt : Int) (H : Protocol.Prim) (hP : H.P = P)
    (hdom : Q.DOM_DIGEST = 1397773400)
    (tx : Protocol.Tx Sig) (hk : tx.kind = .spend)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    (hwords : V1.segWords t h j0 (je - j0 + 1) = Protocol.signedWords Q H tx)
    (h0 : t.main (j0 * h + 1) c_W0F = tx.inputs.length)
    (h1 : t.main (j0 * h + 1) c_W0F_1 = tx.outputs.length)

    (hda : Specie.Protocol.DomainAgrees t Q hgt)
    :
    word t (je * h + 2) 2989
      = Protocol.dig Q hgt H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
          (Specie.Machines.DigestStructural.traceExp t h j0)) := by
  have h2 := M.layout.two_le
  have h19 := M.h19
  have hT := hT M
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  have hj0le : j0 ≤ je := by have := Sh.j0_le; have := Sh.jd_lt; omega
  have hj0m : j0 * h ≤ je * h := Nat.mul_le_mul hj0le (le_refl h)
  have haT : j0 * h + 1 < t.T := by have := M.hpad; omega
  have hjeT : (je + 1) * h < t.T := by have := M.hpad; omega
  have hver := (V1.v1_version M.layout (parseSat M) (pinSat M) (v1Sat M)
    (SatAll.of_sub (sat_tx_version M) (by simp [Specie.Gen.LiftTxVersion.gates,
      Specie.Gen.LiftTxVersion.gates0])) Sh hje hT hjeT).2
  obtain ⟨hlk, hrg⟩ := hver (j0 * h + 1) (le_refl _) (by omega)
  have hlimbs := Specie.Machines.TxEconomics.v1_head_limbs_canonical M Sh hje
  have c2 := hlimbs.1
  have c4 := hlimbs.2.2.1
  exact Specie.Block.NativeSeed.v1_executed_digest_is_variant_dig Q H hP hdom tx hk M.layout (parseSat M)
    (pinSat M) (hostSat M) (sat_w0 M) (premises M).slf_bool Sh hje hT haT hlk hrg
    (digacc_at_lane_v1 M Sh hje) hwords h0 h1 c2 c4 hda


/-- The v1 digest identity with the positional word identity proved, not assumed. -/
theorem digest_from_positional_v1 {segs : Nat} {Sig : Type} (M : ModPremises t segs h E P)
    (Q : Protocol.Params) (H : Protocol.Prim) (hP : H.P = P) (hPZ : P = Specie.Poseidon2.PZ)
    (hdom : Q.DOM_DIGEST = 1397773400) (hgt : Int) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees t Q hgt)
    (b : Protocol.Body Sig) (W : Specie.Machines.CommitConversion.WireRanges b)
    (no_out_commit_field : Specie.Machines.CommitConversion.NoOutCommitFieldCollision t H h segs b)
    (k : Nat) (tx : Protocol.Tx Sig) (htx : b.txs[k]? = some tx) (hk : tx.kind = .spend)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    (hnin : jd + 1 - j0 = tx.inputs.length) (hnout : je - jd = tx.outputs.length)
    (hrin : ∀ p (hp : p < tx.inputs.length),
      word t ((j0 + p) * h + 1) 1018 = Protocol.commit H tx.inputs[p].coin)
    (hrout : ∀ q (hq : q < tx.outputs.length),
      word t ((jd + 1 + q) * h + 1) 1018 = Protocol.commit H tx.outputs[q].coin)
    (hrb : ∀ j, j0 ≤ j → j ≤ je →
      word t (j * h + 1) 1018 = P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12))
    (h0 : t.main (j0 * h + 1) c_W0F = tx.inputs.length)
    (h1 : t.main (j0 * h + 1) c_W0F_1 = tx.outputs.length) :
    word t (je * h + 2) 2989
      = Protocol.dig Q hgt H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
          (Specie.Machines.DigestStructural.traceExp t h j0)) := by
  have hh2 : 2 ≤ h := by have := M.h19; omega
  have hTh : segs * h ≤ t.T := hT M
  have hncout : ¬ Specie.Protocol.ExecLink.OutCommitCollision t P H h segs b :=
    Specie.Machines.CommitConversion.no_out_commit_collision_of_wire_ranges M.canon hPZ hP W hh2 hTh
      no_out_commit_field
  have hwords := Specie.Machines.DigestStructural.spend_words (hlasttag := hlast) M H hP b hncout k tx htx hk Sh hje hnin hnout
    hrin hrout hrb
  exact digest_at_window_v1 (hgt := hgt) (hda := hda) M Q H hP hdom tx hk Sh hje hwords h0 h1


/-- From a batch position to its executed content's protocol digest, spend case. -/
theorem digest_chain_at_chosen_v1 {segs : Nat} {Sig : Type} (M : ModPremises t segs h E P)
    (Q : Protocol.Params) (H : Protocol.Prim) (hP : H.P = P) (hPZ : P = Specie.Poseidon2.PZ)
    (hdom : Q.DOM_DIGEST = 1397773400) (hgt : Int) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees t Q hgt)
    (b : Protocol.Body Sig) (W : Specie.Machines.CommitConversion.WireRanges b)
    (no_out_commit_field : Specie.Machines.CommitConversion.NoOutCommitFieldCollision t H h segs b)
    (k : Nat) (tx : Protocol.Tx Sig) (htx : b.txs[k]? = some tx) (hk : tx.kind = .spend)
    (i : Nat) (hdi : i < (Specie.Machines.SigState.delRows t (t.T - 1)).length)
    {j0 jd : Nat} (hbr : V1.ShapeV1 t h j0 jd (laneFn M i / h))
    (hnin : jd + 1 - j0 = tx.inputs.length)
    (hnout : laneFn M i / h - jd = tx.outputs.length)
    (h0 : t.main (j0 * h + 1) c_W0F = tx.inputs.length)
    (h1 : t.main (j0 * h + 1) c_W0F_1 = tx.outputs.length)
    (hrin : ∀ p (hp : p < tx.inputs.length),
      word t ((j0 + p) * h + 1) 1018 = Protocol.commit H tx.inputs[p].coin)
    (hrout : ∀ q (hq : q < tx.outputs.length),
      word t ((jd + 1 + q) * h + 1) 1018 = Protocol.commit H tx.outputs[q].coin)
    (hrb : ∀ j, j0 ≤ j → j ≤ laneFn M i / h →
      word t (j * h + 1) 1018 = P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)) :
    word t (laneFn M i + 2) 2989
      = Protocol.dig Q hgt H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
          (Specie.Machines.DigestStructural.traceExp t h j0)) := by
  have h2 := M.layout.two_le
  obtain ⟨j0', jsel, hsh, hq, hmod, hbnd⟩ := shapeAtLane_of_chosen M i hdi
  have hdc : laneFn M i / h * h = laneFn M i :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
  have hje : (laneFn M i / h + 1) * h ≤ segs * h := by
    have : (laneFn M i / h + 1) * h = laneFn M i / h * h + h := by ring
    omega
  have hchain := digest_from_positional_v1 (hgt := hgt) (hlast := hlast) (hda := hda) M Q H hP hPZ hdom b W no_out_commit_field k tx htx hk
    hbr hje hnin hnout hrin hrout hrb h0 h1
  rw [hdc] at hchain
  exact hchain


/-- The chosen cell is the fold of the lock seed over segment words and the lock fields. -/
theorem fold_at_lane_v2 {segs : Nat} (M : ModPremises t segs h E P)
    (hnc : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hpos : 1 ≤ js)
    (hlock : t.main (js * h) c_SLOCKW = 1) :
    ∃ j0 jd, Specie.Machines.TxParse.Shape t h j0 jd js ∧
      word t (js * h + 2) 2989
        = (V1.segWords t h j0 (js - j0)
            ++ [word t (js * h) 12, word t (js * h + 1) 12, word t (js * h) 0]).foldl P
            (LockSeq.seedV2 (Specie.Machines.DigestLink.w0f t h j0) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))) := by
  have Pm := premises M
  have L := M.layout; have hTs := hT M; have h19 := M.h19; have h2 := M.layout.two_le
  obtain ⟨j0, jd, Sh, -, hii, -, hslk, -, -, -, -, hmint, hchain, hamt, -, -⟩ :=
    SlfOwn.lock_authorized_of_lock' Pm hnc (parseSat M) (pinSat M) (hostSat M) (v1Sat M).bridgeVersion js hjs hpos hlock
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have htx : SatAll t [Specie.Extracted.TxVersion.ogc104] :=
    fun g hg => Pm.sat_tx_version g (by simp at hg; simp [hg])
  have hver : ∀ r, j0 * h + 1 ≤ r → r ≤ js * h - 1 → t.main r c_SLKTX = 1 := hslk
  obtain ⟨p2, p3, p4⟩ :=
    LockSeq.lock_words_positional Pm hnc (parseSat M) (pinSat M) (hostSat M) (v1Sat M) Sh hjs
  have hord := LockSeq.lock_digList_ordered (hostSat M) L (parseSat M) (pinSat M) hTs (by omega)
    Pm.slf_bool htx Sh hjs hver
  obtain ⟨hrst, -⟩ := Specie.Machines.TxParse.reset_row L (parseSat M) Pm.slf_bool Sh hjs hTs
  have hj0s : j0 * h + 1 < js * h := by
    have := Nat.mul_le_mul_right h (show j0 + 1 ≤ js by omega)
    have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h
    omega
  have hlk_a : t.main (j0 * h + 1) c_SLKTX = 1 := hver _ le_rfl (by omega)
  have hrg_a : t.main (j0 * h + 1) c_SRGTX = 0 := by
    have hex := Specie.Machines.TxVersion.exclusive _ _ _ _ _ _ _ _
      ((htx Specie.Extracted.TxVersion.ogc104 (by simp)).row (j0 * h + 1) (by omega))
    rw [hlk_a] at hex; linarith
  have hseed := LockSeq.v2_seed_row (sat_w0 M) (j0 * h + 1) (by omega) hrst hlk_a hrg_a
  have wm : word t (js * h) 5396 = word t (js * h) 12 := by
    funext i; simp only [word]; exact hmint i.val i.isLt
  have wc : word t (js * h + 1) 5396 = word t (js * h + 1) 12 := by
    funext i; simp only [word]; exact hchain i.val i.isLt
  have wa : word t (js * h + h - 2) 5396 = word t (js * h) 0 := by
    funext i; simp only [word, Nat.zero_add]; exact hamt i.val i.isLt
  refine ⟨j0, jd, Sh, ?_⟩
  rw [hii, hord, hseed, p2, p3, p4, wm, wc, wa]
  rfl

/-- The chosen cell is the fold of the register seed over segment words and the chain id. -/
theorem fold_at_lane_v3 {segs : Nat} (M : ModPremises t segs h E P)
    (hnc : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hpos : 1 ≤ js)
    (hreg : t.main (js * h) c_SREGW = 1) :
    ∃ j0 jd, V3.ShapeV3 t h j0 jd js ∧
      word t (js * h + 2) 2989
        = (V1.segWords t h j0 (js - j0) ++ [word t (js * h) 12]).foldl P
            (LockSeq.seedV3 (Specie.Machines.DigestLink.w0f t h j0) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))) := by
  have Pm := premises M
  have L := M.layout; have hTs := hT M; have h19 := M.h19; have h2 := M.layout.two_le
  obtain ⟨j0, jd, Sh, -, hii, -, hver, -, -, hchain⟩ :=
    V3.register_authorized_of_segment Pm hnc (parseSat M) (pinSat M) (v1Sat M) (hostSat M) js hjs
      hpos hreg
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hrg : ∀ r, j0 * h + 1 ≤ r → r ≤ js * h - 1 → t.main r c_SRGTX = 1 := fun r h1 h3 => (hver r h1 h3).1
  have hp := LockSeq.reg_word_positional Pm hnc (parseSat M) (pinSat M) (hostSat M) (v1Sat M) Sh hjs
  have hord := LockSeq.reg_digList_ordered (hostSat M) L (parseSat M) (pinSat M) hTs (by omega)
    Pm.slf_bool Sh hjs hrg
  obtain ⟨hrst, -⟩ := V3.v3_reset_row L (parseSat M) Pm.slf_bool Sh hjs hTs
  have hj0s : j0 * h + 1 < js * h := by
    have := Nat.mul_le_mul_right h (show j0 + 1 ≤ js by omega)
    have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h
    omega
  obtain ⟨hrg_a, hlk_a⟩ := hver (j0 * h + 1) le_rfl (by omega)
  have hseed := LockSeq.v3_seed_row (sat_w0 M) (j0 * h + 1) (by omega) hrst hlk_a hrg_a
  have wc : word t (js * h) 5396 = word t (js * h) 12 := by
    funext i; simp only [word]; exact hchain i.val i.isLt
  refine ⟨j0, jd, Sh, ?_⟩
  rw [hii, hord, hseed, hp, wc]
  rfl


/-- The v2 digest identity at a lock segment's fold cell. -/
theorem digest_at_window_v2 {segs : Nat} {Sig : Type} (M : ModPremises t segs h E P)
    (hnc : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (Q : Protocol.Params) (hgt : Int) (H : Protocol.Prim) (hP : H.P = P)
    (hdom : Q.DOM_DIGEST = 1397773400)
    (tx : Protocol.Tx Sig) (a : Int) (cid : Protocol.MintOpening) (mc : Word)
    (hk : tx.kind = .lock a cid mc)
    (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hpos : 1 ≤ js)
    (hlock : t.main (js * h) c_SLOCKW = 1)
    (hda : Specie.Protocol.DomainAgrees t Q hgt)
    :
    ∃ j0 jd, Specie.Machines.TxParse.Shape t h j0 jd js ∧
      (V1.segWords t h j0 (js - j0) = Specie.Machines.DigestStructural.bodyWords Q H tx →
        word t (js * h) 12 = mc → word t (js * h) 0 = Protocol.amountWord a →
        jd + 1 - j0 = tx.inputs.length → js - 1 - jd = tx.outputs.length →
        word t (js * h + 2) 2989
          = Protocol.dig Q hgt H (Specie.Machines.DigestStructural.withHead
              (Specie.Machines.DigestStructural.withCid tx (word t (js * h + 1) 12))
              (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0))) := by
  have h19 := M.h19; have h2 := M.layout.two_le; have hTs := hT M
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  obtain ⟨j0, jd, Sh, hfold⟩ := fold_at_lane_v2 M hnc js hjs hpos hlock
  refine ⟨j0, jd, Sh, fun hwords hmc ha hnin hnout => ?_⟩
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hwin : (js - 1 + 1) * h ≤ segs * h := by rw [show js - 1 + 1 = js by omega]; omega
  have W := Specie.Machines.TxEconomics.lock_win M Sh hjs
  have hjs1 : js - 1 + 1 = js := by omega
  have he : (js - 1 + 1) * h - 1 = js * h - 1 := by rw [hjs1]
  have hj0e : j0 * h + h ≤ js * h := by
    have := Nat.mul_le_mul_right h (show j0 + 1 ≤ js by omega)
    have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h
    omega
  have hnorst : ∀ q, j0 * h + 1 < q → q ≤ js * h - 1 → t.main q c_SDIGRST = 0 := by
    intro q hq1 hq2; exact (W.nostart q hq1 (by rw [hjs1]; omega)).2
  have hcnt := Head.signed_counts (sat_hc M) (j0 * h + 1) (js * h - 1) (by omega) (by omega)
    W.rst hnorst (by rw [← he]; exact W.stxe)
  obtain ⟨n1, n2⟩ := Specie.Machines.TxEconomics.win_counts_segments M (Specie.Machines.EconLift.econ_of_M M) W hwin
  rw [he] at n1 n2
  have h0 : t.main (j0 * h + 1) c_W0F = tx.inputs.length := by rw [← hcnt.1, n1, hnin]
  have h1 : t.main (j0 * h + 1) c_W0F_1 = tx.outputs.length := by rw [← hcnt.2, n2, hnout]
  have hlimbs := Specie.Machines.TxEconomics.win_head_limbs_canonical M W hwin
  rw [hfold]
  exact (Specie.Block.NativeSeed.lock_dig Q H hP hdom tx a cid mc hk hwords hmc ha h0 h1
    hlimbs.1 hlimbs.2.2.1 hda).symm

/-- The v3 digest identity at a register segment's fold cell. -/
theorem digest_at_window_v3 {segs : Nat} {Sig : Type} (M : ModPremises t segs h E P)
    (hnc : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (Q : Protocol.Params) (hgt : Int) (H : Protocol.Prim) (hP : H.P = P)
    (hdom : Q.DOM_DIGEST = 1397773400)
    (tx : Protocol.Tx Sig) (cid : Word) (p : Protocol.RegParams) (hk : tx.kind = .register cid p)
    (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hpos : 1 ≤ js)
    (hreg : t.main (js * h) c_SREGW = 1)
    (hda : Specie.Protocol.DomainAgrees t Q hgt)
    :
    ∃ j0 jd, V3.ShapeV3 t h j0 jd js ∧
      (V1.segWords t h j0 (js - j0) = Specie.Machines.DigestStructural.bodyWords Q H tx →
        word t (js * h) 12 = cid →
        jd + 1 - j0 = tx.inputs.length → js - 1 - jd = tx.outputs.length →
        word t (js * h + 2) 2989
          = Protocol.dig Q hgt H (Specie.Machines.DigestStructural.withHead tx
              (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0))) := by
  have h19 := M.h19; have h2 := M.layout.two_le; have hTs := hT M
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  obtain ⟨j0, jd, Sh, hfold⟩ := fold_at_lane_v3 M hnc js hjs hpos hreg
  refine ⟨j0, jd, Sh, fun hwords hcid hnin hnout => ?_⟩
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hwin : (js - 1 + 1) * h ≤ segs * h := by rw [show js - 1 + 1 = js by omega]; omega
  have W := Specie.Machines.TxEconomics.register_win M hnc Sh hjs
  have hjs1 : js - 1 + 1 = js := by omega
  have he : (js - 1 + 1) * h - 1 = js * h - 1 := by rw [hjs1]
  have hj0e : j0 * h + h ≤ js * h := by
    have := Nat.mul_le_mul_right h (show j0 + 1 ≤ js by omega)
    have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h
    omega
  have hnorst : ∀ q, j0 * h + 1 < q → q ≤ js * h - 1 → t.main q c_SDIGRST = 0 := by
    intro q hq1 hq2; exact (W.nostart q hq1 (by rw [hjs1]; omega)).2
  have hcnt := Head.signed_counts (sat_hc M) (j0 * h + 1) (js * h - 1) (by omega) (by omega)
    W.rst hnorst (by rw [← he]; exact W.stxe)
  obtain ⟨n1, n2⟩ := Specie.Machines.TxEconomics.win_counts_segments M (Specie.Machines.EconLift.econ_of_M M) W hwin
  rw [he] at n1 n2
  have h0 : t.main (j0 * h + 1) c_W0F = tx.inputs.length := by rw [← hcnt.1, n1, hnin]
  have h1 : t.main (j0 * h + 1) c_W0F_1 = tx.outputs.length := by rw [← hcnt.2, n2, hnout]
  have hlimbs := Specie.Machines.TxEconomics.win_head_limbs_canonical M W hwin
  rw [hfold]
  exact (Specie.Block.NativeSeed.register_dig Q H hP hdom tx cid p hk hwords hcid h0 h1
    hlimbs.1 hlimbs.2.2.1 hda).symm

/-- The v2 digest identity at the constructed lane. -/
theorem digest_at_chosen_v2 {segs : Nat} {Sig : Type} (M : ModPremises t segs h E P)
    (hnc : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (Q : Protocol.Params) (H : Protocol.Prim) (hP : H.P = P)
    (hdom : Q.DOM_DIGEST = 1397773400) (hgt : Int) (hda : Specie.Protocol.DomainAgrees t Q hgt)
    (tx : Protocol.Tx Sig) (a : Int) (cid : Protocol.MintOpening) (mc : Word)
    (hk : tx.kind = .lock a cid mc)
    (i : Nat) (hdi : i < (Specie.Machines.SigState.delRows t (t.T - 1)).length)
    {j0 jd jsel : Nat} (hbr : Specie.Machines.TxParse.Shape t h j0 jd (laneFn M i / h))
    (hq : (Specie.Machines.SigState.delRows t (t.T - 1))[i] = jsel * h) (hj0s : j0 ≤ jsel) (hjsd : jsel ≤ jd) :
    V1.segWords t h j0 (laneFn M i / h - j0) = Specie.Machines.DigestStructural.bodyWords Q H tx →
      word t (laneFn M i) 12 = mc → word t (laneFn M i) 0 = Protocol.amountWord a →
      jd + 1 - j0 = tx.inputs.length → laneFn M i / h - 1 - jd = tx.outputs.length →
      word t (laneFn M i + 2) 2989
        = Protocol.dig Q hgt H (Specie.Machines.DigestStructural.withHead
            (Specie.Machines.DigestStructural.withCid tx (word t (laneFn M i + 1) 12))
            (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0)) := by
  have h2 := M.layout.two_le
  obtain ⟨j0'', jsel', hsh, hq', hmod, hbnd⟩ := shapeAtLane_of_chosen M i hdi
  have hdc : laneFn M i / h * h = laneFn M i :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
  have hjs : (laneFn M i / h + 1) * h ≤ segs * h := by
    have : (laneFn M i / h + 1) * h = laneFn M i / h * h + h := by ring
    omega
  have hpos : 1 ≤ laneFn M i / h := by
    have := hbr.j0_pos; have := hbr.j0_le; have := hbr.jd_lt; omega
  have hlock : t.main (laneFn M i / h * h) c_SLOCKW = 1 := hbr.lock
  obtain ⟨j0₂, jd₂, Sh₂, himp⟩ :=
    digest_at_window_v2 (hgt := hgt) (hda := hda) M hnc Q H hP hdom tx a cid mc hk (laneFn M i / h) hjs hpos hlock
  obtain ⟨e0, ed⟩ := Specie.Machines.TxWindows.shape_unique hbr Sh₂
  subst e0; subst ed
  rw [hdc] at himp
  exact himp

/-- The v3 digest identity at the constructed lane. -/
theorem digest_at_chosen_v3 {segs : Nat} {Sig : Type} (M : ModPremises t segs h E P)
    (hnc : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (Q : Protocol.Params) (H : Protocol.Prim) (hP : H.P = P)
    (hdom : Q.DOM_DIGEST = 1397773400) (hgt : Int) (hda : Specie.Protocol.DomainAgrees t Q hgt)
    (tx : Protocol.Tx Sig) (cid : Word) (p : Protocol.RegParams) (hk : tx.kind = .register cid p)
    (i : Nat) (hdi : i < (Specie.Machines.SigState.delRows t (t.T - 1)).length)
    {j0 jd jsel : Nat} (hbr : V3.ShapeV3 t h j0 jd (laneFn M i / h))
    (hq : (Specie.Machines.SigState.delRows t (t.T - 1))[i] = jsel * h) (hj0s : j0 ≤ jsel) (hjsd : jsel ≤ jd) :
    V1.segWords t h j0 (laneFn M i / h - j0) = Specie.Machines.DigestStructural.bodyWords Q H tx →
      word t (laneFn M i) 12 = cid →
      jd + 1 - j0 = tx.inputs.length → laneFn M i / h - 1 - jd = tx.outputs.length →
      word t (laneFn M i + 2) 2989
        = Protocol.dig Q hgt H (Specie.Machines.DigestStructural.withHead tx
            (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0)) := by
  have h2 := M.layout.two_le
  obtain ⟨j0'', jsel', hsh, hq', hmod, hbnd⟩ := shapeAtLane_of_chosen M i hdi
  have hdc : laneFn M i / h * h = laneFn M i :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
  have hjs : (laneFn M i / h + 1) * h ≤ segs * h := by
    have : (laneFn M i / h + 1) * h = laneFn M i / h * h + h := by ring
    omega
  have hpos : 1 ≤ laneFn M i / h := by
    have := hbr.j0_pos; have := hbr.j0_le; have := hbr.jd_lt; omega
  have hreg : t.main (laneFn M i / h * h) c_SREGW = 1 := hbr.reg
  obtain ⟨j0₂, jd₂, Sh₂, himp⟩ :=
    digest_at_window_v3 (hgt := hgt) (hda := hda) M hnc Q H hP hdom tx cid p hk (laneFn M i / h) hjs hpos hreg
  obtain ⟨e0, ed⟩ := Specie.Machines.TxWindows.shape_unique_v3 hbr Sh₂
  subst e0; subst ed
  rw [hdc] at himp
  exact himp

end Specie.Block.LaneSelection
