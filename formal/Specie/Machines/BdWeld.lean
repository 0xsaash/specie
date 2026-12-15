import Specie.Machines.OpWeld
import Specie.Machines.DigestMR
import Specie.Machines.BridgeOpFold

/-!
The bridge-op-digest weld on the constructed trace.
Proves the weld BridgeOpDigest.ogc12..23 (LAST * (BDACC - pub_120..)) for the constructed trace.
BDACC (c4381..c4392) takes the bridge fold permutation output P (BDACC) (leaf) on row 1 of a lock,
release or register segment and holds otherwise. The leaf is the op-digest leaf, which
DigestMR.leaf_all identifies with the segment's specLeaf; so the last row's BDACC is the fold of
the body's bridge-op leaves, in order.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.BdWeld

open Specie.Trace Specie.Machines.LockAuth Specie.Machines.OpDigest Specie.Machines.ConstructProbe
open Specie.Machines.ColBuilder (col)

/-- The body's bridge-op leaves (lock, release, register), in op-table order. -/
def bdLeaves {Sig : Type} (H : Specie.Protocol.Prim) (b : Specie.Protocol.Body Sig) : List Word :=
  (Specie.Protocol.ExecLink.opSpecs H b).flatMap (fun a => if a.op = 3 ∨ a.op = 4 ∨ a.op = 5 then [Specie.Protocol.ExecLink.specLeaf H a] else [])

/-- The gated leaves before row r. -/
def gl (g : Nat → Int) (lf : Nat → Word) : Nat → List Word
  | 0 => []
  | r + 1 => gl g lf r ++ (if g r = 0 then [] else [lf r])

theorem gl_flat (g : Nat → Int) (lf : Nat → Word) (r0 : Nat) : ∀ n, (∀ r, r0 ≤ r → r < r0 + n → g r = 0) →
    gl g lf (r0 + n) = gl g lf r0 := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hz
    have h1 : gl g lf (r0 + n + 1) = gl g lf (r0 + n) := by
      simp [gl, hz (r0 + n) (by omega) (by omega)]
    rw [← Nat.add_assoc, h1]; exact ih (fun r h1 h2 => hz r h1 (by omega))

theorem gl_block (g : Nat → Int) (lf : Nat → Word) (h m : Nat) (hh : 2 ≤ h) (hz : ∀ i, i < h → i ≠ 1 → g (m * h + i) = 0) :
    gl g lf (m * h + h) = gl g lf (m * h) ++ (if g (m * h + 1) = 0 then [] else [lf (m * h + 1)]) := by
  have e0 : gl g lf (m * h + 1) = gl g lf (m * h) := by
    simp [gl, show g (m * h) = 0 by simpa using hz 0 (by omega) (by omega)]
  have e1 : gl g lf (m * h + 1 + 1) = gl g lf (m * h) ++ (if g (m * h + 1) = 0 then [] else [lf (m * h + 1)]) := by
    rw [gl, e0]
  have e2 := gl_flat g lf (m * h + 2) (h - 2) (fun r h1 h2 => by
    have := hz (r - m * h) (by omega) (by omega)
    rwa [show m * h + (r - m * h) = r by omega] at this)
  rw [show m * h + h = m * h + 2 + (h - 2) by omega, e2]
  exact e1

/-- The gated list of a segmented trace has one entry per segment whose row-1 gate fires. -/
theorem gl_segments (g : Nat → Int) (lf : Nat → Word) (h L R : Nat) (hh : 2 ≤ h) (hR : L * h ≤ R)
    (hz : ∀ r, (¬ ∃ j, j < L ∧ r = j * h + 1) → g r = 0) :
    gl g lf R = (List.range L).flatMap (fun j => if g (j * h + 1) = 0 then [] else [lf (j * h + 1)]) := by
  have step : ∀ m, m ≤ L → gl g lf (m * h) = (List.range m).flatMap (fun j => if g (j * h + 1) = 0 then [] else [lf (j * h + 1)]) := by
    intro m; induction m with
    | zero => intro _; simp [gl]
    | succ m ih =>
      intro hm
      rw [Nat.succ_mul, gl_block g lf h m hh (fun i hi hne => by
        apply hz
        rintro ⟨j, hj, hjr⟩
        have a := Specie.Machines.DigestList.div_seg h m i hi
        have b := Specie.Machines.DigestList.div_seg h j 1 (by omega)
        rw [hjr, b] at a; subst a; omega), ih (by omega), List.range_succ, List.flatMap_append]
      simp
  have hfl := gl_flat g lf (L * h) (R - L * h) (fun r h1 h2 => by
    apply hz
    rintro ⟨j, hj2, hj⟩
    have : j * h + 1 < L * h := by
      have : (j + 1) * h ≤ L * h := Nat.mul_le_mul_right h hj2
      rw [Nat.add_mul] at this; omega
    omega)
  rw [show R = L * h + (R - L * h) by omega, hfl]
  exact step L (le_refl L)

theorem range_flatMap_eq {α β : Type} (ss : List α) (F : Nat → List β) (g : α → List β)
    (hfg : ∀ j (hj : j < ss.length), F j = g ss[j]) : (List.range ss.length).flatMap F = ss.flatMap g := by
  induction ss generalizing F with
  | nil => rfl
  | cons a ss ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_cons]
    congr 1
    · exact hfg 0 (by simp)
    · exact ih (fun j => F (j + 1)) (fun j hj => hfg (j + 1) (by simpa using hj))

/-- The bridge gate as the trace builder writes it. -/
def bdG (fr pp : Nat → Specie.Machines.ColBuilder.Row) (r : Nat) : Int := ((fr r 4374 + fr r 4375) + fr r 4376) * pp r 1

theorem bd_rec (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12) :
    col (4381 + i) fr pp pub (r + 1) = bdG fr pp r * fr r (4584 + i) + (1 - bdG fr pp r) * col (4381 + i) fr pp pub r := by
  interval_cases i <;> simp [bdG, Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c4381, Specie.Machines.ColBuilder.c4382, Specie.Machines.ColBuilder.c4383, Specie.Machines.ColBuilder.c4384, Specie.Machines.ColBuilder.c4385, Specie.Machines.ColBuilder.c4386, Specie.Machines.ColBuilder.c4387, Specie.Machines.ColBuilder.c4388, Specie.Machines.ColBuilder.c4389, Specie.Machines.ColBuilder.c4390, Specie.Machines.ColBuilder.c4391, Specie.Machines.ColBuilder.c4392]

theorem bd_zero (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (i : Nat) (hi : i < 12) :
    col (4381 + i) fr pp pub 0 = 0 := by
  interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c4381, Specie.Machines.ColBuilder.c4382, Specie.Machines.ColBuilder.c4383, Specie.Machines.ColBuilder.c4384, Specie.Machines.ColBuilder.c4385, Specie.Machines.ColBuilder.c4386, Specie.Machines.ColBuilder.c4387, Specie.Machines.ColBuilder.c4388, Specie.Machines.ColBuilder.c4389, Specie.Machines.ColBuilder.c4390, Specie.Machines.ColBuilder.c4391, Specie.Machines.ColBuilder.c4392]

theorem col_unb_bd (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r c : Nat)
    (hc : (4584 ≤ c ∧ c < 4596) ∨ (767 ≤ c ∧ c < 779)) : col c fr pp pub r = fr r c := by
  refine Specie.Machines.HbOf.col_unbuilt fr pp pub r c (by omega) ?_
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (interval_cases c <;> decide +kernel)

/-- BDACC of the constructed trace is the fold of its gated leaves. -/
theorem bd_foldl (T : Nat) (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (FB : Specie.Machines.BridgeOpFold.BdPermFaithful (traceOfFree T fr pp pub) Specie.Poseidon2.PZ)
    (hG : ∀ r, bdG fr pp r = 0 ∨ bdG fr pp r = 1) :
    ∀ r, r < T → word (traceOfFree T fr pp pub) r 4381
      = (gl (bdG fr pp) (fun r => word (traceOfFree T fr pp pub) r 767) r).foldl Specie.Poseidon2.PZ ZERO := by
  intro r
  induction r with
  | zero =>
    intro _
    funext i
    simp only [gl, List.foldl_nil, ZERO]
    show (traceOfFree T fr pp pub).main 0 (4381 + i.val) = 0
    rw [Specie.Machines.DigestSpend.main_col]; exact bd_zero fr pp pub i.val i.isLt
  | succ r ih =>
    intro hT
    have ihr := ih (by omega)
    have hrT : r < (traceOfFree T fr pp pub).T := by show r < T; omega
    have hstep : ∀ i : Fin 12, (traceOfFree T fr pp pub).main (r + 1) (4381 + i.val) =
        bdG fr pp r * (traceOfFree T fr pp pub).main r (4584 + i.val)
          + (1 - bdG fr pp r) * (traceOfFree T fr pp pub).main r (4381 + i.val) := by
      intro i
      rw [Specie.Machines.DigestSpend.main_col, Specie.Machines.DigestSpend.main_col, Specie.Machines.DigestSpend.main_col, bd_rec fr pp pub r i.val i.isLt,
        col_unb_bd fr pp pub r (4584 + i.val) (Or.inl ⟨by omega, by omega⟩)]
    simp only [gl]
    rcases hG r with h0 | h1
    · simp only [h0, if_true, List.append_nil]
      rw [← ihr]
      funext i
      show (traceOfFree T fr pp pub).main (r + 1) (4381 + i.val) = (traceOfFree T fr pp pub).main r (4381 + i.val)
      rw [hstep i, h0]; simp
    · have hne : bdG fr pp r ≠ 0 := by rw [h1]; exact one_ne_zero
      simp only [hne, if_false, Specie.Machines.LockAuth.foldl_append_single]
      rw [← ihr, ← FB.fold r hrT]
      funext i
      show (traceOfFree T fr pp pub).main (r + 1) (4381 + i.val) = (traceOfFree T fr pp pub).main r (4584 + i.val)
      rw [hstep i, h1]; simp

open Specie.Machines.DigestSpend Specie.Machines.WitnessInput Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Gen.PubOfBlock

section constructed

variable {Sig : Type} {H : Specie.Protocol.Prim} {b : Specie.Protocol.Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- A segment is a bridge op: lock, release or register. -/
def isBr : Option Specie.Protocol.ExecLink.OpSpec → Bool
  | some a => decide (a.op = 3 ∨ a.op = 4 ∨ a.op = 5)
  | none => false

theorem isBr_some (a : Specie.Protocol.ExecLink.OpSpec) : isBr (some a) = true ↔ (a.op = 3 ∨ a.op = 4 ∨ a.op = 5) := by
  simp [isBr]

/-- The bridge gate is 1 on row 1 of a lock, release or register segment and 0 elsewhere. -/
theorem bdG_val (F : RecFacts H b T segs h n s wired pub rest) (r : Nat) :
    bdG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) r =
      if (r < segs * h ∧ r % h = 1 ∧ isBr (segSpecsOf H b)[r / h]? = true) then 1 else 0 := by
  obtain ⟨-, -, -, hL, hG, hR, -⟩ := F.hp
  have key : ∀ x : Option Specie.Protocol.ExecLink.OpSpec,
      (((if x.map (fun x => x.op) = some 3 then (1 : Int) else 0) + (if x.map (fun x => x.op) = some 4 then 1 else 0))
        + (if x.map (fun x => x.op) = some 5 then 1 else 0)) = if isBr x = true then 1 else 0 := by
    intro x; cases x with
    | none => simp [isBr]
    | some a =>
      simp only [Option.map_some, Option.some.injEq, isBr_some]
      by_cases h3 : a.op = 3
      · simp [h3]
      · by_cases h4 : a.op = 4
        · simp [h4]
        · by_cases h5 : a.op = 5
          · simp [h5]
          · simp [h3, h4, h5]
  have f4 : frOf (witOf s) wired r 4374 = if otOf (segSpecsOf H b) h r = some 3 then 1 else 0 := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag74]
    show (if s.pSLOCKW r = true then (1 : Int) else 0) = _
    rw [hL]; simp
  have f6 : frOf (witOf s) wired r 4376 = if otOf (segSpecsOf H b) h r = some 5 then 1 else 0 := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag76]
    show (if s.pSREGW r = true then (1 : Int) else 0) = _
    rw [hG]; simp
  have f5 : frOf (witOf s) wired r 4375 = if otOf (segSpecsOf H b) h r = some 4 then 1 else 0 := by
    rw [Specie.Machines.DigestRows.frOf_free _ _ _ _ (by unfold Specie.Machines.BitsAtWitness.permGuards; omega)]
    show (if s.pSRELW r = true then (1 : Int) else 0) = _
    rw [hR]; simp
  unfold bdG
  rw [f4, f5, f6, Specie.Machines.EnvOf.pp_1]
  unfold otOf
  rw [key]
  by_cases hc : r < segs * h ∧ r % h = 1
  · by_cases hb : isBr (segSpecsOf H b)[r / h]? = true
    · simp [hc, hb]
    · simp [hc, hb]
  · have : ¬ (r < segs * h ∧ r % h = 1 ∧ isBr (segSpecsOf H b)[r / h]? = true) := fun hh => hc ⟨hh.1, hh.2.1⟩
    simp [hc, this]

theorem coinbase_not_br (H : Specie.Protocol.Prim) (b : Specie.Protocol.Body Sig) (j : Nat) (a : Specie.Protocol.ExecLink.OpSpec)
    (ha : (segSpecsOf H b)[j]? = some a) (hbr : a.op = 3 ∨ a.op = 4 ∨ a.op = 5) : b.coinbase.length ≤ j := by
  by_contra hj
  have hj' : j < (b.coinbase.map (fun c => (⟨1, 0, 0, Specie.Protocol.commit H c, Specie.Protocol.commit H c, 0⟩ : Specie.Protocol.ExecLink.OpSpec))).length := by
    simpa using hj
  unfold segSpecsOf at ha
  rw [List.getElem?_append_left hj'] at ha
  simp at ha
  obtain ⟨c, -, rfl⟩ := ha
  simp at hbr

theorem bdLeaves_eq (H : Specie.Protocol.Prim) (b : Specie.Protocol.Body Sig) :
    (segSpecsOf H b).flatMap (fun a => if a.op = 3 ∨ a.op = 4 ∨ a.op = 5 then [Specie.Protocol.ExecLink.specLeaf H a] else []) = bdLeaves H b := by
  unfold segSpecsOf bdLeaves
  rw [List.flatMap_append]
  have : (b.coinbase.map (fun c => (⟨1, 0, 0, Specie.Protocol.commit H c, Specie.Protocol.commit H c, 0⟩ : Specie.Protocol.ExecLink.OpSpec))).flatMap
      (fun a => if a.op = 3 ∨ a.op = 4 ∨ a.op = 5 then [Specie.Protocol.ExecLink.specLeaf H a] else []) = [] := by
    simp [List.flatMap_map]
  rw [this]; rfl

open Specie.Machines.DigestMR in
/-- On the last row BDACC is the fold of the body's bridge-op leaves. -/
theorem weld_bridge (F : RecFacts H b T segs h n s wired pub rest) (hT : segs * h < T) (hL : (segSpecsOf H b).length ≤ segs)
    (FO : Specie.Machines.OpDigest.OpPermFaithful (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Poseidon2.PZ)
    (FB : Specie.Machines.BridgeOpFold.BdPermFaithful (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Poseidon2.PZ)
    (hpub : ∀ i : Fin 12, pub (120 + i.val) = lb ((bdLeaves H b).foldl Specie.Poseidon2.PZ ZERO) i.val)
    (i : Nat) (hi : i < 12) :
    Specie.Lift.SatModP (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      (fun l n lp np pub_ FIRST LAST TRANS => LAST * ((l (4381 + i)) - (pub_ (120 + i)))) := by
  intro r hr
  show (Specie.Trace.last T r * ((traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (4381 + i)
    - pub (120 + i))) % 2130706433 = 0
  by_cases hlast : r + 1 = T
  · have hh := F.hh
    have hrT : r < T := by omega
    have hG : ∀ r, bdG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) r = 0 ∨
        bdG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) r = 1 := by
      intro r; rw [bdG_val F r]; split_ifs <;> simp
    have hD := bd_foldl T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub FB hG r hrT
    have hz : ∀ r', (¬ ∃ j, j < (segSpecsOf H b).length ∧ r' = j * h + 1) →
        bdG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) r' = 0 := by
      intro r' hn
      rw [bdG_val F r']
      have : ¬ (r' < segs * h ∧ r' % h = 1 ∧ isBr (segSpecsOf H b)[r' / h]? = true) := by
        rintro ⟨h1, h2, h3⟩
        apply hn
        cases hq : (segSpecsOf H b)[r' / h]? with
        | none => rw [hq] at h3; simp [isBr] at h3
        | some a =>
          refine ⟨r' / h, (List.getElem?_eq_some_iff.1 hq).1, ?_⟩
          have := Nat.div_add_mod r' h
          rw [h2] at this; rw [Nat.mul_comm]; omega
      simp [this]
    have hgl := gl_segments (bdG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n))
      (fun r => word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r 767) h
      (segSpecsOf H b).length r (by omega) (by have := Nat.mul_le_mul_right h hL; omega) hz
    have hfm := range_flatMap_eq (segSpecsOf H b)
      (fun j => if bdG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (j * h + 1) = 0 then []
        else [word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (j * h + 1) 767])
      (fun a => if a.op = 3 ∨ a.op = 4 ∨ a.op = 5 then [Specie.Protocol.ExecLink.specLeaf H a] else [])
      (fun j hj => by
        beta_reduce
        have hjs : j < segs := by omega
        have ha : (segSpecsOf H b)[j]? = some (segSpecsOf H b)[j] := List.getElem?_eq_getElem hj
        have hv := bdG_val F (j * h + 1)
        have hlt : j * h + 1 < segs * h := by
          have : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hjs
          rw [Nat.add_mul] at this; omega
        have hd : (j * h + 1) / h = j := Specie.Machines.SlotBits.seg_div h j 1 (by omega)
        have hm : (j * h + 1) % h = 1 := by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
        rw [hd] at hv
        by_cases hbr : (segSpecsOf H b)[j].op = 3 ∨ (segSpecsOf H b)[j].op = 4 ∨ (segSpecsOf H b)[j].op = 5
        · have hib : isBr (segSpecsOf H b)[j]? = true := by rw [ha]; exact (isBr_some _).2 hbr
          rw [if_pos hbr]
          have hn := coinbase_not_br H b j _ ha hbr
          have hrow : j * h + 1 < (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).T := by
            show j * h + 1 < T; omega
          have hlf := FO.leaf (j * h + 1) hrow
          have hle := leaf_all F j hjs hn _ ha
          have hb1 : bdG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (j * h + 1) = 1 := by
            rw [hv, if_pos ⟨hlt, hm, hib⟩]
          rw [hb1, if_neg one_ne_zero, hlf, ← hle]
        · have hib : ¬ isBr (segSpecsOf H b)[j]? = true := by rw [ha]; intro hh'; exact hbr ((isBr_some _).1 hh')
          have hb0 : bdG (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (j * h + 1) = 0 := by
            rw [hv, if_neg (fun hh' => hib hh'.2.2)]
          rw [if_neg hbr, hb0]; simp)
    rw [hfm, bdLeaves_eq] at hgl
    have hv : (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (4381 + i) = pub (120 + i) := by
      show word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r 4381 ⟨i, hi⟩ = _
      rw [hD, hgl, hpub ⟨i, hi⟩]
      simp [lb, hi]
    have hl : Specie.Trace.last T r = 1 := by simp [Specie.Trace.last, hlast]
    rw [hv, hl]; simp
  · have hl : Specie.Trace.last T r = 0 := by simp [Specie.Trace.last, hlast]
    rw [hl]; simp

end constructed

end Specie.Machines.BdWeld
