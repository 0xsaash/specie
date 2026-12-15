import Specie.Machines.BdWeld
import Specie.Machines.DigestMR
import Specie.Machines.DigestTail

/-!
The owner-digest weld (AuthSeam.ogc60..71: LAST * (OWD - pub_54..)) on the constructed trace.
OWD (c1293..c1304) takes the owner fold perm's output P (OWD) (INO+12) on row 0 of every active
delete (ISACT * pp0 * DEL) and holds otherwise, so it is the fold of the deleted coins' owner
words in segment order. The gated-list lemmas of BdWeld are stated for a gate on row 1 of a
segment; here the gate sits on row 0, so they are generalised to any in-segment offset.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.OwnWeld

open Specie.Machines.LockAuth Specie.Machines.BdWeld

theorem gl_block_o (g : Nat → Int) (lf : Nat → Word) (h m o : Nat) (ho : o < h)
    (hz : ∀ i, i < h → i ≠ o → g (m * h + i) = 0) :
    gl g lf (m * h + h) = gl g lf (m * h) ++ (if g (m * h + o) = 0 then [] else [lf (m * h + o)]) := by
  have e0 : gl g lf (m * h + o) = gl g lf (m * h) := by
    have := gl_flat g lf (m * h) o (fun r h1 h2 => by
      have := hz (r - m * h) (by omega) (by omega)
      rwa [show m * h + (r - m * h) = r by omega] at this)
    simpa using this
  have e1 : gl g lf (m * h + o + 1) = gl g lf (m * h) ++ (if g (m * h + o) = 0 then [] else [lf (m * h + o)]) := by
    rw [gl, e0]
  have e2 := gl_flat g lf (m * h + o + 1) (h - o - 1) (fun r h1 h2 => by
    have := hz (r - m * h) (by omega) (by omega)
    rwa [show m * h + (r - m * h) = r by omega] at this)
  rw [show m * h + h = m * h + o + 1 + (h - o - 1) by omega, e2]
  exact e1

theorem gl_segments_o (g : Nat → Int) (lf : Nat → Word) (h L R o : Nat) (ho : o < h) (hR : L * h ≤ R)
    (hz : ∀ r, (¬ ∃ j, j < L ∧ r = j * h + o) → g r = 0) :
    gl g lf R = (List.range L).flatMap (fun j => if g (j * h + o) = 0 then [] else [lf (j * h + o)]) := by
  have step : ∀ m, m ≤ L → gl g lf (m * h) = (List.range m).flatMap (fun j => if g (j * h + o) = 0 then [] else [lf (j * h + o)]) := by
    intro m; induction m with
    | zero => intro _; simp [gl]
    | succ m ih =>
      intro hm
      rw [Nat.succ_mul, gl_block_o g lf h m o ho (fun i hi hne => by
        apply hz
        rintro ⟨j, hj, hjr⟩
        have a := Specie.Machines.DigestList.div_seg h m i hi
        have b := Specie.Machines.DigestList.div_seg h j o ho
        have hjm : j = m := by rw [hjr] at a; rw [b] at a; exact a
        subst hjm
        exact hne (Nat.add_left_cancel hjr)), ih (by omega), List.range_succ, List.flatMap_append]
      simp
  have hfl := gl_flat g lf (L * h) (R - L * h) (fun r h1 h2 => by
    apply hz
    rintro ⟨j, hj2, hj⟩
    have : j * h + o < L * h := by
      have : (j + 1) * h ≤ L * h := Nat.mul_le_mul_right h hj2
      rw [Nat.add_mul] at this; omega
    omega)
  rw [show R = L * h + (R - L * h) by omega, hfl]
  exact step L (le_refl L)

open Specie.Trace Specie.Machines.OpDigest Specie.Machines.ConstructProbe
open Specie.Machines.ColBuilder (col)

/-- The owner word a (segment, coin) pair contributes: the input coin's owner on a delete. -/
def ownerStep (p : Specie.Protocol.ExecLink.OpSpec × Option (Word × Word × Word)) : List Word :=
  if p.1.op = 0 then (match p.2 with | some (_, ow, _) => [ow] | none => []) else []

/-- The owner words of the deleted coins, in segment order: what OWD folds. -/
def ownerLeaves {Sig : Type} (H : Specie.Protocol.Prim) (b : Specie.Protocol.Body Sig) : List Word :=
  ((Specie.Machines.WitnessSel.segSpecsOf H b).zip (Specie.Machines.WitnessSel.commitCoins H b)).flatMap ownerStep

/-- The owner gate as the builder writes it: ISACT * (pp0 * DEL). -/
def owG (fr pp : Nat → Specie.Machines.ColBuilder.Row) (r : Nat) : Int := fr r 2953 * (pp r 0 * fr r 2954)

theorem ow_rec (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12) :
    col (1293 + i) fr pp pub (r + 1) = owG fr pp r * fr r (1496 + i) + (1 - owG fr pp r) * col (1293 + i) fr pp pub r := by
  interval_cases i <;> simp [owG, Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c1293, Specie.Machines.ColBuilder.c1294, Specie.Machines.ColBuilder.c1295, Specie.Machines.ColBuilder.c1296, Specie.Machines.ColBuilder.c1297, Specie.Machines.ColBuilder.c1298, Specie.Machines.ColBuilder.c1299, Specie.Machines.ColBuilder.c1300, Specie.Machines.ColBuilder.c1301, Specie.Machines.ColBuilder.c1302, Specie.Machines.ColBuilder.c1303, Specie.Machines.ColBuilder.c1304, Specie.Machines.ColBuilder.c2956]

theorem ow_zero (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (i : Nat) (hi : i < 12) :
    col (1293 + i) fr pp pub 0 = 0 := by
  interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c1293, Specie.Machines.ColBuilder.c1294, Specie.Machines.ColBuilder.c1295, Specie.Machines.ColBuilder.c1296, Specie.Machines.ColBuilder.c1297, Specie.Machines.ColBuilder.c1298, Specie.Machines.ColBuilder.c1299, Specie.Machines.ColBuilder.c1300, Specie.Machines.ColBuilder.c1301, Specie.Machines.ColBuilder.c1302, Specie.Machines.ColBuilder.c1303, Specie.Machines.ColBuilder.c1304]

theorem col_unb_ow (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r c : Nat)
    (hc : 1496 ≤ c ∧ c < 1508) : col c fr pp pub r = fr r c := by
  obtain ⟨h1, h2⟩ := hc
  refine Specie.Machines.HbOf.col_unbuilt fr pp pub r c (by omega) ?_
  interval_cases c <;> decide +kernel

/-- OWD of the constructed trace is the fold of its gated owner words. -/
theorem ow_foldl (T : Nat) (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (FOw : ∀ r, r < T → word (traceOfFree T fr pp pub) r 1496
      = Specie.Poseidon2.PZ (word (traceOfFree T fr pp pub) r 1293) (word (traceOfFree T fr pp pub) r 12))
    (hG : ∀ r, owG fr pp r = 0 ∨ owG fr pp r = 1) :
    ∀ r, r < T → word (traceOfFree T fr pp pub) r 1293
      = (gl (owG fr pp) (fun r => word (traceOfFree T fr pp pub) r 12) r).foldl Specie.Poseidon2.PZ ZERO := by
  intro r
  induction r with
  | zero =>
    intro _
    funext i
    simp only [gl, List.foldl_nil, ZERO]
    show (traceOfFree T fr pp pub).main 0 (1293 + i.val) = 0
    rw [Specie.Machines.DigestSpend.main_col]; exact ow_zero fr pp pub i.val i.isLt
  | succ r ih =>
    intro hT
    have ihr := ih (by omega)
    have hrT : r < T := by omega
    have hstep : ∀ i : Fin 12, (traceOfFree T fr pp pub).main (r + 1) (1293 + i.val) =
        owG fr pp r * (traceOfFree T fr pp pub).main r (1496 + i.val)
          + (1 - owG fr pp r) * (traceOfFree T fr pp pub).main r (1293 + i.val) := by
      intro i
      rw [Specie.Machines.DigestSpend.main_col, Specie.Machines.DigestSpend.main_col, Specie.Machines.DigestSpend.main_col, ow_rec fr pp pub r i.val i.isLt,
        col_unb_ow fr pp pub r (1496 + i.val) ⟨by omega, by omega⟩]
    simp only [gl]
    rcases hG r with h0 | h1
    · simp only [h0, if_true, List.append_nil]
      rw [← ihr]
      funext i
      show (traceOfFree T fr pp pub).main (r + 1) (1293 + i.val) = (traceOfFree T fr pp pub).main r (1293 + i.val)
      rw [hstep i, h0]; simp
    · have hne : owG fr pp r ≠ 0 := by rw [h1]; exact one_ne_zero
      simp only [hne, if_false, Specie.Machines.LockAuth.foldl_append_single]
      rw [← ihr, ← FOw r hrT]
      funext i
      show (traceOfFree T fr pp pub).main (r + 1) (1293 + i.val) = (traceOfFree T fr pp pub).main r (1496 + i.val)
      rw [hstep i, h1]; simp

open Specie.Machines.DigestSpend Specie.Machines.WitnessInput Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Gen.PubOfBlock

section constructed

variable {Sig : Type} {H : Specie.Protocol.Prim} {b : Specie.Protocol.Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- A segment spec is a delete. -/
def isDel : Option Specie.Protocol.ExecLink.OpSpec → Bool
  | some a => decide (a.op = 0)
  | none => false

theorem isDel_some (a : Specie.Protocol.ExecLink.OpSpec) : isDel (some a) = true ↔ a.op = 0 := by simp [isDel]

/-- The owner gate is 1 on row 0 of a delete segment and 0 elsewhere. -/
theorem owG_val (F : RecFacts H b T segs h n s wired pub rest) (r : Nat) :
    owG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) r =
      if (r < segs * h ∧ r % h = 0 ∧ isDel (segSpecsOf H b)[r / h]? = true) then 1 else 0 := by
  obtain ⟨hD, -, -, -, -, -, hA⟩ := F.hp
  have key : ∀ x : Option Specie.Protocol.ExecLink.OpSpec, (∀ a, x = some a → a.op ≤ 5) →
      (if (x.map (fun x => x.op) = some 0 ∨ x.map (fun x => x.op) = some 1 ∨ x.map (fun x => x.op) = some 2 ∨
        x.map (fun x => x.op) = some 3 ∨ x.map (fun x => x.op) = some 4 ∨ x.map (fun x => x.op) = some 5) then (1 : Int) else 0)
      * (1 * (if x.map (fun x => x.op) = some 0 then (1 : Int) else 0)) = if isDel x = true then 1 else 0 := by
    intro x hx; cases x with
    | none => simp [isDel]
    | some a =>
      have := hx a rfl
      simp only [Option.map_some, Option.some.injEq, isDel_some]
      by_cases h0 : a.op = 0
      · simp [h0]
      · have : ¬ (a.op = 0 ∨ a.op = 1 ∨ a.op = 2 ∨ a.op = 3 ∨ a.op = 4 ∨ a.op = 5) ∨ True := Or.inr trivial
        simp [h0]
  have fa : frOf (witOf s) wired r 2953 = if otOf (segSpecsOf H b) h r = some 0 ∨ otOf (segSpecsOf H b) h r = some 1 ∨
      otOf (segSpecsOf H b) h r = some 2 ∨ otOf (segSpecsOf H b) h r = some 3 ∨ otOf (segSpecsOf H b) h r = some 4 ∨
      otOf (segSpecsOf H b) h r = some 5 then 1 else 0 := by
    rw [Specie.Machines.DigestRows.frOf_isact]; rw [hA]; simp
  have fd : frOf (witOf s) wired r 2954 = if otOf (segSpecsOf H b) h r = some 0 then 1 else 0 := by
    rw [Specie.Machines.DigestRows.frOf_free _ _ _ _ (by unfold Specie.Machines.BitsAtWitness.permGuards; omega)]
    show (if s.pDEL r = true then (1 : Int) else 0) = _
    rw [hD]; simp
  unfold owG
  rw [fa, fd, Specie.Machines.EnvOf.pp_0]
  simp only [otOf]
  by_cases hc : r < segs * h ∧ r % h = 0
  · have hops : ∀ a, (segSpecsOf H b)[r / h]? = some a → a.op ≤ 5 := fun a ha => Specie.Machines.RecFactsOf.hops_of H b (r / h) a ha
    have := key _ hops
    simp only [hc, and_self, if_true]
    first | rw [this] | simp only [this] | erw [this]
    simp [hc]
  · have : ¬ (r < segs * h ∧ r % h = 0 ∧ isDel (segSpecsOf H b)[r / h]? = true) := fun hh => hc ⟨hh.1, hh.2.1⟩
    simp [hc, this]

/-- The owner word on row 0 of a delete segment: c12..c23 hold the input coin's owner. -/
theorem owner_cell (F : RecFacts H b T segs h n s wired pub rest) (j : Nat) (hjs : j < segs) (a : Specie.Protocol.ExecLink.OpSpec)
    (ha : (segSpecsOf H b)[j]? = some a) (hop : a.op = 0) (aw ow sl : Specie.Machines.LockAuth.Word)
    (hc : (commitCoins H b)[j]? = some (some (aw, ow, sl))) (hamt : ∃ amt, aw = Specie.Protocol.amountWord amt) :
    ∀ i, i < 12 → col (12 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h) = lb ow i := by
  have hh := F.hh
  obtain ⟨l0, g0, -⟩ := Specie.Machines.DigestTail.tail_flags F j 0 (by omega) a ha
  have cell := fun l hl hn => Specie.Machines.DigestTail.row0_cells F j aw ow sl hc l hl hn
  have hi0 : frOf (witOf s) wired (j * h) 0 = lb aw 0 := by rw [cell 0 (by omega) (by omega)]; simp [wlimb, lb]
  have hi1 : frOf (witOf s) wired (j * h) 1 = lb aw 1 := by rw [cell 1 (by omega) (by omega)]; simp [wlimb, lb]
  have hown : ∀ i, i < 12 → frOf (witOf s) wired (j * h) (12 + i) = lb ow i := by
    intro i hi
    rw [cell (12 + i) (by omega) (by omega)]
    simp [wlimb, lb, show ¬ (12 + i < 12) by omega, hi]
  have f76 : frOf (witOf s) wired (j * h) 4376 = 0 := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag76]; have := g0; simp [hop] at this; exact this
  obtain ⟨amt, rfl⟩ := hamt
  exact (Specie.Machines.DigestTail.row0_lock segs h n j (frOf (witOf s) wired) pub (by omega) hjs f76 _ ow
    (Specie.Machines.DigestMR.amountWord_hz amt) hi0 hi1 hown).2

/-- The owner-digest weld: on the last row OWD is the fold of the deleted coins' owners. -/
theorem weld_owner (F : RecFacts H b T segs h n s wired pub rest) (hT : segs * h < T) (hL : (segSpecsOf H b).length ≤ segs)
    (FOw : ∀ r, r < T → word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r 1496
      = Specie.Poseidon2.PZ (word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r 1293)
          (word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r 12))
    (hpub : ∀ i : Fin 12, pub (54 + i.val) = lb ((ownerLeaves H b).foldl Specie.Poseidon2.PZ ZERO) i.val)
    (i : Nat) (hi : i < 12) :
    Specie.Lift.SatModP (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      (fun l n lp np pub_ FIRST LAST TRANS => LAST * ((l (1293 + i)) - (pub_ (54 + i)))) := by
  intro r hr
  show (Specie.Trace.last T r * ((traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (1293 + i)
    - pub (54 + i))) % 2130706433 = 0
  by_cases hlast : r + 1 = T
  · have hh := F.hh
    have hrT : r < T := by omega
    have hG : ∀ r, owG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) r = 0 ∨
        owG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) r = 1 := by
      intro r; rw [owG_val F r]; split_ifs <;> simp
    have hD := ow_foldl T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub FOw hG r hrT
    have hz : ∀ r', (¬ ∃ j, j < (segSpecsOf H b).length ∧ r' = j * h + 0) →
        owG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) r' = 0 := by
      intro r' hn
      rw [owG_val F r']
      have : ¬ (r' < segs * h ∧ r' % h = 0 ∧ isDel (segSpecsOf H b)[r' / h]? = true) := by
        rintro ⟨h1, h2, h3⟩
        apply hn
        cases hq : (segSpecsOf H b)[r' / h]? with
        | none => rw [hq] at h3; simp [isDel] at h3
        | some a =>
          refine ⟨r' / h, (List.getElem?_eq_some_iff.1 hq).1, ?_⟩
          have := Nat.div_add_mod r' h
          rw [h2] at this; rw [Nat.mul_comm]; omega
      simp [this]
    have hgl := gl_segments_o (owG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n))
      (fun r => word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r 12) h
      (segSpecsOf H b).length r 0 (by omega) (by have := Nat.mul_le_mul_right h hL; omega) hz
    have hlen := (Specie.Machines.CoinCorr.corr_all H b).length_eq
    have hzl : ((segSpecsOf H b).zip (commitCoins H b)).length = (segSpecsOf H b).length := by
      rw [List.length_zip]; omega
    have hfm := range_flatMap_eq ((segSpecsOf H b).zip (commitCoins H b))
      (fun j => if owG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (j * h + 0) = 0 then []
        else [word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (j * h + 0) 12])
      ownerStep
      (fun j hj => by
        beta_reduce
        have hjL : j < (segSpecsOf H b).length := by omega
        have hjs : j < segs := by omega
        have ha : (segSpecsOf H b)[j]? = some (segSpecsOf H b)[j] := List.getElem?_eq_getElem hjL
        have hzj : ((segSpecsOf H b).zip (commitCoins H b))[j] = ((segSpecsOf H b)[j], (commitCoins H b)[j]'(by omega)) :=
          List.getElem_zip ..
        rw [hzj]
        have hv := owG_val F (j * h + 0)
        have hlt : j * h + 0 < segs * h := by
          have : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hjs
          rw [Nat.add_mul] at this; omega
        have hd : (j * h + 0) / h = j := Specie.Machines.SlotBits.seg_div h j 0 (by omega)
        have hm : (j * h + 0) % h = 0 := by rw [Nat.mul_comm, Nat.add_zero]; exact Nat.mul_mod_right h j
        rw [hd] at hv
        by_cases hop : (segSpecsOf H b)[j].op = 0
        · have hib : isDel (segSpecsOf H b)[j]? = true := by rw [ha]; exact (isDel_some _).2 hop
          have hb1 : owG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (j * h + 0) = 1 := by
            rw [hv, if_pos ⟨hlt, hm, hib⟩]
          obtain ⟨oc, hcc, hcr⟩ := Specie.Machines.CoinCorr.corr_at H b j _ ha
          cases oc with
          | none => simp only [Specie.Machines.CoinCorr.CR] at hcr; omega
          | some t3 =>
            obtain ⟨aw, ow, sl⟩ := t3
            simp only [Specie.Machines.CoinCorr.CR] at hcr
            rcases hcr with ⟨-, hamt, -⟩ | ⟨h3, -⟩ | ⟨h5, -⟩ | ⟨h4, -⟩
            · have hcj : (commitCoins H b)[j]'(by omega) = some (aw, ow, sl) := by
                have := hcc; rw [List.getElem?_eq_getElem (by omega)] at this; simpa using this
              have hcell := owner_cell F j hjs _ ha hop aw ow sl (by simpa using hcc) hamt
              rw [hb1, if_neg one_ne_zero]
              simp only [ownerStep, if_pos hop, hcj, Nat.add_zero]
              congr 1
              funext i
              rcases i with ⟨i, hi⟩
              show (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main (j * h) (12 + i) = ow ⟨i, hi⟩
              rw [Specie.Machines.DigestSpend.main_col, hcell i hi]
              simp [lb, hi]
            · omega
            · omega
            · omega
        · have hib : ¬ isDel (segSpecsOf H b)[j]? = true := by rw [ha]; intro hh'; exact hop ((isDel_some _).1 hh')
          have hb0 : owG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (j * h + 0) = 0 := by
            rw [hv, if_neg (fun hh' => hib hh'.2.2)]
          simp only [Nat.add_zero] at hb0
          simp [hb0, ownerStep, hop])
    rw [hzl] at hfm
    beta_reduce at hgl hfm
    rw [hfm] at hgl
    have hOL : ((segSpecsOf H b).zip (commitCoins H b)).flatMap ownerStep = ownerLeaves H b := rfl
    rw [hOL] at hgl
    have hv : (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (1293 + i) = pub (54 + i) := by
      show word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r 1293 ⟨i, hi⟩ = _
      rw [hD, hgl, hpub ⟨i, hi⟩]
      simp [lb, hi]
    have hl : Specie.Trace.last T r = 1 := by simp [Specie.Trace.last, hlast]
    rw [hv, hl]; simp
  · have hl : Specie.Trace.last T r = 0 := by simp [Specie.Trace.last, hlast]
    rw [hl]; simp

end constructed

end Specie.Block.OwnWeld
