import Specie.Machines.WitnessSel
import Specie.Machines.EnvOf
import Specie.Machines.LayoutJoint

/-!
Input and output counters `c4827` / `c4828` at a segment's last row, as list-level machines.
At a segment's first row `c4827` counts one more delete (restarting at 1 on a run's first delete)
and `c4828` one more ordinary output (restarting at 0 on a run's first delete); other rows hold.
So at the last row of segment q they equal `cinSeq q` / `coutSeq q`, recurrences over the segments'
delete and output bits. The file proves this, and that the machine run over a transaction's specs
yields the transaction's (inputs, outputs) at its end window.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.TxCounts

open Specie.Machines.ColBuilder (col)

/-- The delete-run counter at the end of segment q. -/
def cinSeq (d : Nat → Int) : Nat → Int
  | 0 => d 0
  | q + 1 => cinSeq d q + d (q + 1) - d (q + 1) * (1 - d q) * cinSeq d q

/-- The output counter at the end of segment q. -/
def coutSeq (d ov : Nat → Int) : Nat → Int
  | 0 => 0
  | q + 1 => coutSeq d ov q * (1 - d (q + 1) * (1 - d q)) + ov (q + 1)

theorem rec4827 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.c4827 fr pp pub (r + 1) = Specie.Machines.ColBuilder.c4827 fr pp pub r + pp (r + 1) 0 * fr (r + 1) 2954
      - (pp (r + 1) 0 * Specie.Machines.ColBuilder.c2962 fr pp pub (r + 1)) * Specie.Machines.ColBuilder.c4827 fr pp pub r := rfl

theorem rec4828 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.c4828 fr pp pub (r + 1) = Specie.Machines.ColBuilder.c4828 fr pp pub r * (1 - pp (r + 1) 0 * Specie.Machines.ColBuilder.c2962 fr pp pub (r + 1))
      + pp (r + 1) 0 * (fr (r + 1) 2955 - pp (r + 1) 6 - fr (r + 1) 4608 - fr (r + 1) 4375) := rfl

theorem rec2960 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.c2960 fr pp pub (r + 1) = pp r 3 * fr r 2954 + (1 - pp r 3) * Specie.Machines.ColBuilder.c2960 fr pp pub r := rfl

/-- Segment-level run accumulator: restarts on a run's first delete and adds w at each segment start. -/
def accSeq (d w : Nat → Int) : Nat → Int
  | 0 => w 0
  | q + 1 => accSeq d w q * (1 - d (q + 1) * (1 - d q)) + w (q + 1)

section rows

variable (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (segs h n : Nat)

theorem pp3_last (hh : 2 ≤ h) (q : Nat) (hq : q < segs) : Specie.Machines.LayoutJoint.ppAll segs h n (q * h + (h - 1)) 3 = 1 := by
  have hm : (q * h + (h - 1)) % h = h - 1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hlt : q * h + (h - 1) < segs * h := by
    have : (q + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hq
    rw [Nat.add_mul] at this; omega
  rw [Specie.Machines.EnvOf.pp_3]; simp [hm, hlt]

theorem pp0_first (hh : 2 ≤ h) (q : Nat) (hq : q < segs) : Specie.Machines.LayoutJoint.ppAll segs h n (q * h) 0 = 1 := by
  have hlt : q * h < segs * h := Nat.mul_lt_mul_of_pos_right hq (by omega)
  rw [Specie.Machines.EnvOf.pp_0]; simp [Nat.mul_mod_left, hlt]

theorem pp0_inner (hh : 2 ≤ h) (q x : Nat) (hx1 : 1 ≤ x) (hx : x < h) : Specie.Machines.LayoutJoint.ppAll segs h n (q * h + x) 0 = 0 := by
  have hm : (q * h + x) % h = x := by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hx
  rw [Specie.Machines.EnvOf.pp_0]; simp [hm]; omega

theorem pp3_inner (hh : 2 ≤ h) (q x : Nat) (hx : x < h - 1) : Specie.Machines.LayoutJoint.ppAll segs h n (q * h + x) 3 = 0 := by
  have hm : (q * h + x) % h = x := by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  rw [Specie.Machines.EnvOf.pp_3]; simp [hm]; omega

/-- A run accumulator at a segment's last row equals the segment-level accumulator. -/
theorem acc_seg (hh : 2 ≤ h) (A W d : Nat → Int)
    (hA0 : A 0 = W 0)
    (hA : ∀ r, A (r + 1) = A r * (1 - Specie.Machines.LayoutJoint.ppAll segs h n (r + 1) 0 * Specie.Machines.ColBuilder.c2962 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (r + 1))
      + Specie.Machines.LayoutJoint.ppAll segs h n (r + 1) 0 * W (r + 1))
    (hd : ∀ r, r < segs * h → fr r 2954 = d (r / h)) :
    ∀ q, q < segs →
      A (q * h + (h - 1)) = accSeq d (fun q => W (q * h)) q
      ∧ Specie.Machines.ColBuilder.c2960 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + h) = d q := by
  have hdiv : ∀ q x, x < h → (q * h + x) / h = q := fun q x hx => by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx]; rfl
  have hlt : ∀ q x, q < segs → x < h → q * h + x < segs * h := fun q x hq hx => by
    have : (q + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hq
    rw [Nat.add_mul] at this; omega
  have hseg : ∀ q x, q < segs → x < h → fr (q * h + x) 2954 = d q := fun q x hq hx => by
    rw [hd _ (hlt q x hq hx), hdiv q x hx]
  have hold : ∀ q, q < segs → ∀ x, x < h →
      A (q * h + x) = A (q * h) ∧ Specie.Machines.ColBuilder.c2960 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + x)
        = Specie.Machines.ColBuilder.c2960 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h) := by
    intro q hq x
    induction x with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ x ih =>
      intro hx
      obtain ⟨i1, i2⟩ := ih (by omega)
      have p0 := pp0_inner segs h n hh q (x + 1) (by omega) hx
      have p3 := pp3_inner segs h n hh q x (by omega)
      refine ⟨?_, ?_⟩
      · rw [show q * h + (x + 1) = q * h + x + 1 by omega, hA, show q * h + x + 1 = q * h + (x + 1) by omega, p0, i1]; ring
      · rw [show q * h + (x + 1) = q * h + x + 1 by omega, rec2960, p3, i2]; ring
  intro q
  induction q with
  | zero =>
    intro hq
    obtain ⟨i1, i2⟩ := hold 0 hq (h - 1) (by omega)
    have z : 0 * h = 0 := Nat.zero_mul h
    rw [z, Nat.zero_add] at i1 i2
    refine ⟨?_, ?_⟩
    · simp only [z, Nat.zero_add]; rw [i1, hA0]; simp [accSeq, z]
    · have e : Specie.Machines.ColBuilder.c2960 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (h - 1) = 0 := by rw [i2]; rfl
      have := rec2960 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (h - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at this
      have h3 := pp3_last segs h n hh 0 hq
      simp only [z, Nat.zero_add] at h3
      have h4 := hseg 0 (h - 1) hq (by omega)
      simp only [z, Nat.zero_add] at h4
      simp only [z, Nat.zero_add]
      rw [this, e, h3, h4]; ring
  | succ q ih =>
    intro hq
    obtain ⟨c1, c3⟩ := ih (by omega)
    have hst : (q + 1) * h = q * h + (h - 1) + 1 := by rw [Nat.succ_mul]; omega
    have hq0' : Specie.Machines.LayoutJoint.ppAll segs h n (q * h + (h - 1) + 1) 0 = 1 := by rw [← hst]; exact pp0_first segs h n hh (q + 1) hq
    have fd : fr (q * h + (h - 1) + 1) 2954 = d (q + 1) := by
      rw [← hst]; simpa using hseg (q + 1) 0 hq (by omega)
    have c2960s : Specie.Machines.ColBuilder.c2960 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1) + 1) = d q := by
      rw [← c3]; congr 1; omega
    have c2962s : Specie.Machines.ColBuilder.c2962 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1) + 1) = d (q + 1) * (1 - d q) := by
      show fr (q * h + (h - 1) + 1) 2954 * (1 - Specie.Machines.ColBuilder.c2960 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + (h - 1) + 1)) = _
      rw [fd, c2960s]
    have s1 : A ((q + 1) * h) = accSeq d (fun q => W (q * h)) (q + 1) := by
      rw [hst, hA, hq0', c2962s, c1]; simp only [accSeq]; rw [← hst]; ring
    obtain ⟨i1, i2⟩ := hold (q + 1) hq (h - 1) (by omega)
    refine ⟨?_, ?_⟩
    · rw [i1, s1]
    · have := rec2960 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((q + 1) * h + (h - 1))
      rw [show (q + 1) * h + h = (q + 1) * h + (h - 1) + 1 by omega, this, pp3_last segs h n hh (q + 1) hq]
      have := hseg (q + 1) (h - 1) hq (by omega)
      rw [this]; ring

end rows

section listlevel

open Specie.Protocol.ExecLink Specie.Protocol

/-- One segment of the counter machine: (inputs, outputs, previous segment was a delete). -/
def stepL (st : Int × Int × Int) (a : OpSpec) : Int × Int × Int :=
  let dq : Int := if a.op = 0 then 1 else 0
  let ovq : Int := if a.op = 1 ∧ 1 ≤ a.txi then 1 else 0
  (st.1 + dq - dq * (1 - st.2.2) * st.1, st.2.1 * (1 - dq * (1 - st.2.2)) + ovq, dq)

def runL (l : List OpSpec) : Int × Int × Int := l.foldl stepL (0, 0, 0)

theorem fold_dels (rest : List OpSpec) (hI : ∀ a ∈ rest, a.op = 0) :
    ∀ c : Int, rest.foldl stepL (c, 0, 1) = (c + rest.length, 0, 1) := by
  induction rest with
  | nil => intro c; simp
  | cons a rest ih =>
    intro c
    have ha : a.op = 0 := hI a (List.mem_cons_self)
    simp only [List.foldl_cons, stepL, ha]
    simp
    rw [ih (fun x hx => hI x (List.mem_cons_of_mem a hx))]
    simp; ring

theorem fold_outs (outs : List OpSpec) (hO : ∀ a ∈ outs, a.op = 1 ∧ 1 ≤ a.txi) :
    ∀ (c o p : Int), outs ≠ [] → outs.foldl stepL (c, o, p) = (c, o + outs.length, 0) := by
  induction outs with
  | nil => intro c o p h; exact absurd rfl h
  | cons a rest ih =>
    intro c o p _
    obtain ⟨h1, h2⟩ := hO a (List.mem_cons_self)
    have hstep : stepL (c, o, p) a = (c, o + 1, 0) := by simp [stepL, h1, h2]
    rw [List.foldl_cons, hstep]
    cases rest with
    | nil => simp
    | cons b rest' =>
      rw [ih (fun x hx => hO x (List.mem_cons_of_mem a hx)) c (o + 1) 0 (by simp)]
      simp; ring

theorem fold_tail (tl : List OpSpec) (hT : ∀ a ∈ tl, a.op ≠ 0 ∧ ¬ (a.op = 1 ∧ 1 ≤ a.txi)) :
    ∀ (c o : Int), tl.foldl stepL (c, o, 0) = (c, o, 0) := by
  induction tl with
  | nil => intro c o; simp
  | cons a rest ih =>
    intro c o
    obtain ⟨h0, h1⟩ := hT a (List.mem_cons_self)
    simp only [List.foldl_cons, stepL, h0, h1, if_false]
    simp
    exact ih (fun x hx => hT x (List.mem_cons_of_mem a hx)) c o

/-- The machine over inputs, outputs, tail, entered with no previous delete, gives (|ins|, |outs|, 0). -/
theorem block_state (s0 : Int × Int × Int) (h0 : s0.2.2 = 0) (ins outs tail : List OpSpec)
    (hI : ∀ a ∈ ins, a.op = 0) (hO : ∀ a ∈ outs, a.op = 1 ∧ 1 ≤ a.txi) (hT : ∀ a ∈ tail, a.op ≠ 0 ∧ ¬ (a.op = 1 ∧ 1 ≤ a.txi))
    (hne : ins ≠ []) (hne2 : outs ≠ []) :
    (ins ++ outs ++ tail).foldl stepL s0 = ((ins.length : Int), (outs.length : Int), 0) := by
  rw [List.foldl_append, List.foldl_append]
  cases ins with
  | nil => exact absurd rfl hne
  | cons a rest =>
    have ha : a.op = 0 := hI a (List.mem_cons_self)
    have h1 : stepL s0 a = (1, 0, 1) := by
      obtain ⟨c, o, p⟩ := s0
      simp only at h0
      simp [stepL, ha, h0]
    simp only [List.foldl_cons, h1]
    rw [fold_dels rest (fun x hx => hI x (List.mem_cons_of_mem a hx)) 1]
    rw [fold_outs outs hO _ _ _ hne2, fold_tail tail hT]
    simp; ring

end listlevel

section shape

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel

variable {Sig : Type} (H : Prim) (b : Body Sig)

/-- The specs of transaction k (empty past the last). -/
def blk (k : Nat) : List OpSpec :=
  match b.txs[k]? with
  | some tx => txSpecs H (k + 1) tx
  | none => []

/-- The specs before the first transaction. -/
def cbmat : List OpSpec :=
  b.coinbase.map (fun c => (⟨1, 0, 0, commit H c, commit H c, 0⟩ : OpSpec)) ++ b.matured.map (fun m => (⟨2, 0, m.2, m.1, m.1, 0⟩ : OpSpec))

theorem segSpecs_eq : segSpecsOf H b =
    cbmat H b ++ (List.range b.txs.length).flatMap (blk H b)
      ++ b.releases.map (fun r => (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : OpSpec)) := by
  unfold segSpecsOf opSpecs cbmat blk
  simp only [List.append_assoc]
  rfl

theorem fold_nodel (l : List OpSpec) (hl : ∀ a ∈ l, a.op ≠ 0 ∧ ¬ (a.op = 1 ∧ 1 ≤ a.txi)) :
    ∀ (c o : Int), l.foldl stepL (c, o, 0) = (c, o, 0) := fold_tail l hl

theorem fold_dprev0 (l : List OpSpec) (hl : ∀ a ∈ l, a.op ≠ 0) : ∀ s : Int × Int × Int, s.2.2 = 0 → (l.foldl stepL s).2.2 = 0 := by
  induction l with
  | nil => intro s h; simpa using h
  | cons a rest ih =>
    intro s h
    have ha : a.op ≠ 0 := hl a (List.mem_cons_self)
    simp only [List.foldl_cons]
    refine ih (fun x hx => hl x (List.mem_cons_of_mem a hx)) _ ?_
    simp [stepL, ha]

theorem cbmat_nodel : ∀ a ∈ cbmat H b, a.op ≠ 0 := by
  intro a ha
  simp only [cbmat, List.mem_append, List.mem_map] at ha
  rcases ha with ⟨c, -, rfl⟩ | ⟨m, -, rfl⟩ <;> simp

/-- A transaction's specs split as inputs, outputs, tail. -/
theorem blk_parts (k : Nat) (tx : Tx Sig) (hk : b.txs[k]? = some tx) :
    blk H b k = tx.inputs.map (fun i => (⟨0, k + 1, i.slot, commit H i.coin, commit H i.coin, 0⟩ : OpSpec))
      ++ tx.outputs.map (fun o => (⟨1, k + 1, o.slot, commit H o.coin, commit H o.coin, 0⟩ : OpSpec))
      ++ (match tx.kind with
          | .spend => []
          | .lock a _ mc => [(⟨3, k + 1, 0, H.P (amountWord a) mc, Specie.Machines.LockAuth.ZERO, 0⟩ : OpSpec)]
          | .register cid _ => [(⟨5, k + 1, 0, H.P cid cid, Specie.Machines.LockAuth.ZERO, 0⟩ : OpSpec)]) := by
  unfold blk; rw [hk]; simp only []; unfold txSpecs; rfl

/-- After the first i transactions the machine is entered with the previous segment not a delete. -/
theorem prefix_good (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length) :
    ∀ i, i ≤ b.txs.length → ((cbmat H b ++ (List.range i).flatMap (blk H b)).foldl stepL (0, 0, 0)).2.2 = 0 := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [List.range_zero, List.flatMap_nil, List.append_nil]
    exact fold_dprev0 _ (cbmat_nodel H b) _ rfl
  | succ i ih =>
    intro hi
    have hg := ih (by omega)
    rw [List.range_succ, List.flatMap_append, ← List.append_assoc, List.foldl_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    obtain ⟨tx, htx⟩ : ∃ tx, b.txs[i]? = some tx := ⟨b.txs[i], List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨hI1, hO1⟩ := hsh tx (List.mem_of_getElem? htx)
    rw [blk_parts H b i tx htx]
    have hst := block_state _ hg (tx.inputs.map (fun i' => (⟨0, i + 1, i'.slot, commit H i'.coin, commit H i'.coin, 0⟩ : OpSpec)))
      (tx.outputs.map (fun o => (⟨1, i + 1, o.slot, commit H o.coin, commit H o.coin, 0⟩ : OpSpec)))
      (match tx.kind with
          | .spend => []
          | .lock a _ mc => [(⟨3, i + 1, 0, H.P (amountWord a) mc, Specie.Machines.LockAuth.ZERO, 0⟩ : OpSpec)]
          | .register cid _ => [(⟨5, i + 1, 0, H.P cid cid, Specie.Machines.LockAuth.ZERO, 0⟩ : OpSpec)])
      (by intro a ha; simp only [List.mem_map] at ha; obtain ⟨x, -, rfl⟩ := ha; rfl)
      (by intro a ha; simp only [List.mem_map] at ha; obtain ⟨x, -, rfl⟩ := ha; exact ⟨rfl, by simp⟩)
      (by
        intro a ha
        cases hk : tx.kind <;> simp [hk] at ha <;> (rcases ha with rfl; simp))
      (by intro h; have := List.map_eq_nil_iff.mp h; simp [this] at hI1) (by intro h; have := List.map_eq_nil_iff.mp h; simp [this] at hO1)
    rw [hst]

theorem blk_txi (j : Nat) (x : OpSpec) (hx : x ∈ blk H b j) : x.txi = j + 1 := by
  cases hk : b.txs[j]? with
  | none =>
    have e : blk H b j = [] := by unfold blk; rw [hk]
    rw [e] at hx; simp at hx
  | some tx =>
    have e : blk H b j = txSpecs H (j + 1) tx := by unfold blk; rw [hk]
    rw [e] at hx
    simp only [txSpecs, List.mem_append, List.mem_map] at hx
    rcases hx with (⟨i, -, rfl⟩ | ⟨o, -, rfl⟩) | hx
    · rfl
    · rfl
    · cases hkd : tx.kind with
      | spend => simp [hkd] at hx
      | lock a' x' mc => simp [hkd] at hx; subst hx; rfl
      | register cid x' => simp [hkd] at hx; subst hx; rfl

theorem flat_split {β : Type} (f : Nat → List β) (n : Nat) :
    ∀ i, i < n → ∃ post : List β, (List.range n).flatMap f = (List.range i).flatMap f ++ f i ++ post
      ∧ ∀ x ∈ post, ∃ j, i < j ∧ j < n ∧ x ∈ f j := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    by_cases hin : i < n
    · obtain ⟨post, hp, hq⟩ := ih i hin
      refine ⟨post ++ f n, ?_, ?_⟩
      · rw [List.range_succ, List.flatMap_append, hp]; simp [List.append_assoc]
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨j, h1, h2, h3⟩ := hq x hx; exact ⟨j, h1, by omega, h3⟩
        · exact ⟨n, hin, by omega, by simpa using hx⟩
    · have : i = n := by omega
      subst this
      refine ⟨[], ?_, by simp⟩
      rw [List.range_succ, List.flatMap_append]; simp

theorem slice_locate {α : Type} (L1 B R : List α) (p : α → Prop) (q : Nat) (a : α) (hq : (L1 ++ B ++ R)[q]? = some a) (hp : p a)
    (h1 : ∀ x ∈ L1, ¬ p x) (hR : ∀ x ∈ R, ¬ p x) :
    L1.length ≤ q ∧ q < L1.length + B.length ∧ B[q - L1.length]? = some a := by
  by_cases c1 : q < L1.length
  · exfalso
    rw [List.append_assoc, List.getElem?_append_left c1] at hq
    exact h1 a (List.mem_of_getElem? hq) hp
  · have c1' : L1.length ≤ q := by omega
    by_cases c2 : q < L1.length + B.length
    · refine ⟨c1', c2, ?_⟩
      rw [List.append_assoc, List.getElem?_append_right c1', List.getElem?_append_left (by omega)] at hq
      exact hq
    · exfalso
      have : (L1 ++ B).length ≤ q := by simp; omega
      rw [List.getElem?_append_right this] at hq
      exact hR a (List.mem_of_getElem? hq) hp

theorem get_in_slice {α : Type} (L1 B R : List α) (q : Nat) (h1 : L1.length ≤ q) (h2 : q < L1.length + B.length) :
    (L1 ++ B ++ R)[q]? = B[q - L1.length]? := by
  rw [List.append_assoc, List.getElem?_append_right h1, List.getElem?_append_left (by omega)]

theorem cbmat_txi (x : OpSpec) (hx : x ∈ cbmat H b) : x.txi = 0 := by
  simp only [cbmat, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨c, -, rfl⟩ | ⟨m, -, rfl⟩ <;> rfl

/-- At a transaction's end window the machine state is the transaction's (n_in, n_out). -/
theorem lnt_state (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length) (q : Nat)
    (hq : lastNonTail (segSpecsOf H b) q = true) :
    ∃ (i : Nat) (tx : Tx Sig), b.txs[i]? = some tx ∧
      ((segSpecsOf H b).take (q + 1)).foldl stepL (0, 0, 0) = ((tx.inputs.length : Int), (tx.outputs.length : Int), 0)
      ∧ (segSpecsOf H b).take (q + 1) = (cbmat H b ++ (List.range i).flatMap (blk H b))
        ++ (tx.inputs.map (fun i' => (⟨0, i + 1, i'.slot, commit H i'.coin, commit H i'.coin, 0⟩ : OpSpec))
          ++ tx.outputs.map (fun o => (⟨1, i + 1, o.slot, commit H o.coin, commit H o.coin, 0⟩ : OpSpec))) := by
  unfold lastNonTail at hq
  cases ha : (segSpecsOf H b)[q]? with
  | none => rw [ha] at hq; simp at hq
  | some a =>
    rw [ha] at hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    obtain ⟨⟨ht1, hop⟩, hnext⟩ := hq
    have hmem : a ∈ segSpecsOf H b := List.mem_of_getElem? ha
    rw [segSpecs_eq] at hmem
    simp only [List.mem_append] at hmem
    obtain ⟨i, hi, hai⟩ : ∃ i, i < b.txs.length ∧ a ∈ blk H b i := by
      rcases hmem with (hc | hf) | hr
      · have := cbmat_txi H b a hc; omega
      · simp only [List.mem_flatMap, List.mem_range] at hf
        obtain ⟨j, hj, hj2⟩ := hf
        exact ⟨j, hj, hj2⟩
      · simp only [List.mem_map] at hr
        obtain ⟨r, -, rfl⟩ := hr
        simp at hop
    have hti : a.txi = i + 1 := blk_txi H b i a hai
    obtain ⟨tx, htx⟩ : ∃ tx : Tx Sig, b.txs[i]? = some tx := ⟨b.txs[i], List.getElem?_eq_getElem hi⟩
    obtain ⟨post, hF, hpost⟩ := flat_split (blk H b) b.txs.length i hi
    have hss : segSpecsOf H b = (cbmat H b ++ (List.range i).flatMap (blk H b)) ++ blk H b i
        ++ (post ++ b.releases.map (fun r => (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : OpSpec))) := by
      rw [segSpecs_eq, hF]; simp [List.append_assoc]
    rw [hss] at ha
    obtain ⟨c1, c2, c3⟩ := slice_locate _ _ _ (fun x : OpSpec => x.txi = i + 1 ∧ (x.op = 0 ∨ x.op = 1)) q a ha ⟨hti, hop⟩
      (by
        intro x hx hp
        simp only [List.mem_append] at hx
        rcases hx with hx | hx
        · have := cbmat_txi H b x hx; omega
        · simp only [List.mem_flatMap, List.mem_range] at hx
          obtain ⟨j, hj, hj2⟩ := hx
          have := blk_txi H b j x hj2; omega)
      (by
        intro x hx hp
        simp only [List.mem_append, List.mem_map] at hx
        rcases hx with hx | ⟨r, -, rfl⟩
        · obtain ⟨j, hj1, hj2, hj3⟩ := hpost x hx
          have := blk_txi H b j x hj3; omega
        · simp at hp)
    obtain ⟨hI1, hO1⟩ := hsh tx (List.mem_of_getElem? htx)
    have hparts := blk_parts H b i tx htx
    set L1 := cbmat H b ++ (List.range i).flatMap (blk H b) with hL1
    set ins := tx.inputs.map (fun i' => (⟨0, i + 1, i'.slot, commit H i'.coin, commit H i'.coin, 0⟩ : OpSpec)) with hins
    set outs := tx.outputs.map (fun o => (⟨1, i + 1, o.slot, commit H o.coin, commit H o.coin, 0⟩ : OpSpec)) with houts
    set tl := (match tx.kind with
          | .spend => []
          | .lock a _ mc => [(⟨3, i + 1, 0, H.P (amountWord a) mc, Specie.Machines.LockAuth.ZERO, 0⟩ : OpSpec)]
          | .register cid _ => [(⟨5, i + 1, 0, H.P cid cid, Specie.Machines.LockAuth.ZERO, 0⟩ : OpSpec)]) with htl
    have hlenI : ins.length = tx.inputs.length := by simp [hins]
    have hlenO : outs.length = tx.outputs.length := by simp [houts]
    set R := post ++ b.releases.map (fun r => (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : OpSpec)) with hR
    have hu : q - L1.length < ins.length + outs.length := by
      by_contra hge
      have hge' : (ins ++ outs).length ≤ q - L1.length := by simp; omega
      rw [hparts, List.getElem?_append_right hge'] at c3
      have hmt : a ∈ tl := List.mem_of_getElem? c3
      cases hkd : tx.kind with
      | spend => simp [htl, hkd] at hmt
      | lock a' x' mc => simp [htl, hkd] at hmt; subst hmt; simp at hop
      | register cid x' => simp [htl, hkd] at hmt; subst hmt; simp at hop
    have hu2 : ins.length + outs.length ≤ q - L1.length + 1 := by
      by_contra hlt
      have hlt' : q - L1.length + 1 < (ins ++ outs).length := by simp; omega
      have hq1 : (segSpecsOf H b)[q + 1]? = (ins ++ outs)[q - L1.length + 1]? := by
        rw [hss, get_in_slice L1 (blk H b i) R (q + 1) (by omega) (by rw [hparts]; simp; omega), hparts,
          show q + 1 - L1.length = q - L1.length + 1 by omega, List.getElem?_append_left hlt']
      obtain ⟨b', hb'⟩ : ∃ b', (ins ++ outs)[q - L1.length + 1]? = some b' := ⟨_, List.getElem?_eq_getElem hlt'⟩
      have hb'mem := List.mem_of_getElem? hb'
      have hb'p : b'.txi = i + 1 ∧ (b'.op = 0 ∨ b'.op = 1) := by
        simp only [List.mem_append, hins, houts, List.mem_map] at hb'mem
        rcases hb'mem with ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩ <;> simp
      rw [hq1, hb'] at hnext
      simp only [hti, hb'p.1, hb'p.2, and_self, decide_true] at hnext
      simp at hnext
    have hq1eq : q + 1 = L1.length + (ins ++ outs).length := by simp; omega
    have htake : (segSpecsOf H b).take (q + 1) = L1 ++ (ins ++ outs) := by
      have : segSpecsOf H b = L1 ++ ((ins ++ outs) ++ (tl ++ R)) := by
        rw [hss, hparts]; simp [List.append_assoc]
      rw [this, hq1eq, List.take_append]; simp [List.take_append, List.take_of_length_le]
    refine ⟨i, tx, htx, ?_, htake⟩
    rw [htake, List.foldl_append]
    have hg := prefix_good H b hsh i (by omega)
    have hst := block_state _ hg ins outs [] (by intro a ha; simp only [hins, List.mem_map] at ha; obtain ⟨x, -, rfl⟩ := ha; rfl)
      (by intro a ha; simp only [houts, List.mem_map] at ha; obtain ⟨x, -, rfl⟩ := ha; exact ⟨rfl, by simp⟩) (by simp)
      (by intro h; have := List.map_eq_nil_iff.mp h; simp [this] at hI1) (by intro h; have := List.map_eq_nil_iff.mp h; simp [this] at hO1)
    simp only [List.append_nil] at hst
    rw [hst, hlenI, hlenO]

end shape

section link

open Specie.Protocol.ExecLink Specie.Protocol

/-- The segment-level delete bit of a segment list. -/
def dS (ss : List OpSpec) (q : Nat) : Int :=
  match ss[q]? with
  | some a => if a.op = 0 then 1 else 0
  | none => 0

/-- The segment-level output bit of a segment list. -/
def ovS (ss : List OpSpec) (q : Nat) : Int :=
  match ss[q]? with
  | some a => if a.op = 1 ∧ 1 ≤ a.txi then 1 else 0
  | none => 0

/-- The row-level recurrence equals the list-level machine. -/
theorem accSeq_runL (ss : List OpSpec) :
    ∀ q, q < ss.length →
      accSeq (dS ss) (dS ss) q = ((ss.take (q + 1)).foldl stepL (0, 0, 0)).1
      ∧ accSeq (dS ss) (ovS ss) q = ((ss.take (q + 1)).foldl stepL (0, 0, 0)).2.1
      ∧ dS ss q = ((ss.take (q + 1)).foldl stepL (0, 0, 0)).2.2 := by
  intro q
  induction q with
  | zero =>
    intro hq
    obtain ⟨a, ha⟩ : ∃ a, ss[0]? = some a := ⟨ss[0], List.getElem?_eq_getElem hq⟩
    have : ss.take 1 = [a] := by
      cases ss with
      | nil => simp at hq
      | cons x rest => simp at ha; subst ha; simp
    rw [this]
    simp [accSeq, dS, ovS, ha, stepL]
  | succ q ih =>
    intro hq
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    obtain ⟨a, ha⟩ : ∃ a, ss[q + 1]? = some a := ⟨ss[q + 1], List.getElem?_eq_getElem hq⟩
    have htake : ss.take (q + 1 + 1) = ss.take (q + 1) ++ [a] := by
      rw [List.take_succ, ha]; rfl
    rw [htake, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set st := (ss.take (q + 1)).foldl stepL (0, 0, 0) with hst
    obtain ⟨c, o, p⟩ := st
    simp only at i1 i2 i3
    simp only [stepL, accSeq, dS, ovS, ha]
    rw [i1, i2, ← i3]
    refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl | (simp only [dS, ovS]; ring)

end link

end Specie.Block.TxCounts
