import Specie.Block.TxCountsRows

/-!
Transaction head latches: the registers that carry a transaction's input and output counts.

Each latch loads its value on row 1 of the first delete of a run and holds it afterwards. At a
transaction's end window the latch equals the head lane of that transaction, so the head-count
constraints (STXEW * (n_in - latch)) hold once W0F carries the transaction's n_in and n_out.
The file shows the row-level recurrence equals a list-level latch machine over the op specs.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.TxLatch

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts

section rows

variable (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (segs h n : Nat)

/-- The previous-delete latch is constant within a segment and equals the prior segment's delete bit. -/
theorem c2960_facts (hh : 2 ≤ h) (d : Nat → Int) (hd : ∀ r, r < segs * h → fr r 2954 = d (r / h)) :
    (∀ q, q < segs → ∀ x, x < h → Specie.Machines.ColBuilder.c2960 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + x)
        = Specie.Machines.ColBuilder.c2960 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h))
    ∧ (∀ q, q < segs → Specie.Machines.ColBuilder.c2960 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + h) = d q)
    ∧ Specie.Machines.ColBuilder.c2960 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub 0 = 0 := by
  have dummy := acc_seg fr pub segs h n hh (fun _ => 0) (fun _ => 0) d rfl (by intro r; ring) hd
  refine ⟨?_, fun q hq => (dummy q hq).2, rfl⟩
  intro q hq x
  induction x with
  | zero => intro _; rfl
  | succ x ih =>
    intro hx
    have p3 := pp3_inner segs h n hh q x (by omega)
    rw [show q * h + (x + 1) = q * h + x + 1 by omega, rec2960, p3]
    have := ih (by omega)
    rw [this]; try ring

theorem pp1_row (hh : 2 ≤ h) (q : Nat) (hq : q < segs) : Specie.Machines.LayoutJoint.ppAll segs h n (q * h + 1) 1 = 1 := by
  have hm : (q * h + 1) % h = 1 := by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hlt : q * h + 1 < segs * h := by
    have : (q + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hq
    rw [Nat.add_mul] at this; omega
  rw [Specie.Machines.EnvOf.pp_1]; simp [hm, hlt]

theorem pp1_other (hh : 2 ≤ h) (q x : Nat) (hx : x ≠ 1) (hxh : x < h) : Specie.Machines.LayoutJoint.ppAll segs h n (q * h + x) 1 = 0 := by
  have hm : (q * h + x) % h = x := by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hxh
  rw [Specie.Machines.EnvOf.pp_1]; simp [hm, hx]

/-- A latch loaded on a run's first delete holds that load at a segment's last row. -/
theorem latch_seg (hh : 2 ≤ h) (A V d : Nat → Int)
    (hA0 : A 0 = 0)
    (hA : ∀ r, A (r + 1) = A r * (1 - Specie.Machines.ColBuilder.c3444 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (r + 1))
      + Specie.Machines.ColBuilder.c3444 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (r + 1) * V (r + 1))
    (hd : ∀ r, r < segs * h → fr r 2954 = d (r / h)) :
    ∀ q, q < segs →
      A (q * h + (h - 1)) = accSeq d (fun q => (d q * (1 - (if q = 0 then 0 else d (q - 1)))) * V (q * h + 1)) q := by
  obtain ⟨hold, hnext, hz⟩ := c2960_facts fr pub segs h n hh d hd
  have hdiv : ∀ q x, x < h → (q * h + x) / h = q := fun q x hx => by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx]; rfl
  have hlt : ∀ q x, q < segs → x < h → q * h + x < segs * h := fun q x hq hx => by
    have : (q + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hq
    rw [Nat.add_mul] at this; omega
  have hseg : ∀ q x, q < segs → x < h → fr (q * h + x) 2954 = d q := fun q x hq hx => by
    rw [hd _ (hlt q x hq hx), hdiv q x hx]
  have c3444_other : ∀ q x, q < segs → x < h → x ≠ 1 →
      Specie.Machines.ColBuilder.c3444 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + x) = 0 := by
    intro q x hq hx hx1
    show Specie.Machines.LayoutJoint.ppAll segs h n (q * h + x) 1 * _ = 0
    rw [pp1_other segs h n hh q x hx1 hx]; ring
  have c3444_one : ∀ q, q < segs →
      Specie.Machines.ColBuilder.c3444 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 1)
        = d q * (1 - (if q = 0 then 0 else d (q - 1))) := by
    intro q hq
    show Specie.Machines.LayoutJoint.ppAll segs h n (q * h + 1) 1 * (fr (q * h + 1) 2954 * (1 - Specie.Machines.ColBuilder.c2960 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 1))) = _
    rw [pp1_row segs h n hh q hq, hseg q 1 hq (by omega), hold q hq 1 (by omega)]
    cases q with
    | zero => simp [Nat.zero_mul, hz]
    | succ q' =>
      have := hnext q' (by omega)
      rw [Nat.succ_mul]
      simp [this]
  intro q
  induction q with
  | zero =>
    intro hq
    have a1 : A 1 = d 0 * (1 - 0) * V 1 := by
      have := hA 0
      rw [show 0 + 1 = 0 * h + 1 by simp, c3444_one 0 hq] at this
      simpa [hA0] using this
    have hh1 : A (0 * h + (h - 1)) = A 1 := by
      have : ∀ x, 1 ≤ x → x < h → A (0 * h + x) = A 1 := by
        intro x
        induction x with
        | zero => intro h0; omega
        | succ x ih =>
          intro _ hx
          by_cases hx1 : x = 0
          · subst hx1; simp
          · have := ih (by omega) (by omega)
            rw [show 0 * h + (x + 1) = 0 * h + x + 1 by omega, hA, show 0 * h + x + 1 = 0 * h + (x + 1) by omega, c3444_other 0 (x + 1) hq hx (by omega)]
            rw [this]; try ring
      exact this (h - 1) (by omega) (by omega)
    rw [hh1, a1]; simp [accSeq]
  | succ q ih =>
    intro hq
    have hst : (q + 1) * h = q * h + (h - 1) + 1 := by rw [Nat.succ_mul]; omega
    have s0 : A ((q + 1) * h) = A (q * h + (h - 1)) := by
      rw [hst, hA, show q * h + (h - 1) + 1 = (q + 1) * h by omega]
      rw [show (q + 1) * h = (q + 1) * h + 0 by simp, c3444_other (q + 1) 0 hq (by omega) (by omega)]; ring
    have s1 : A ((q + 1) * h + 1) = A ((q + 1) * h) * (1 - d (q + 1) * (1 - d q)) + d (q + 1) * (1 - d q) * V ((q + 1) * h + 1) := by
      rw [hA, c3444_one (q + 1) hq]; simp
    have hh1 : A ((q + 1) * h + (h - 1)) = A ((q + 1) * h + 1) := by
      have : ∀ x, 1 ≤ x → x < h → A ((q + 1) * h + x) = A ((q + 1) * h + 1) := by
        intro x
        induction x with
        | zero => intro h0; omega
        | succ x ih2 =>
          intro _ hx
          by_cases hx1 : x = 0
          · subst hx1; simp
          · have := ih2 (by omega) (by omega)
            rw [show (q + 1) * h + (x + 1) = (q + 1) * h + x + 1 by omega, hA, show (q + 1) * h + x + 1 = (q + 1) * h + (x + 1) by omega, c3444_other (q + 1) (x + 1) hq hx (by omega)]
            rw [this]; try ring
      exact this (h - 1) (by omega) (by omega)
    rw [hh1, s1, s0, ih (by omega)]
    simp only [accSeq]
    have e : (if q + 1 = 0 then (0 : Int) else d (q + 1 - 1)) = d q := by simp
    rw [e]
    try ring

/-- The first-delete event c3444 is set on row 1 of a segment and zero on other rows. -/
theorem c3444_val (hh : 2 ≤ h) (d : Nat → Int) (hd : ∀ r, r < segs * h → fr r 2954 = d (r / h)) (r : Nat) :
    Specie.Machines.ColBuilder.c3444 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
      = if r % h = 1 ∧ r < segs * h then d (r / h) * (1 - (if r / h = 0 then 0 else d (r / h - 1))) else 0 := by
  obtain ⟨hold, hnext, hz⟩ := c2960_facts fr pub segs h n hh d hd
  show Specie.Machines.LayoutJoint.ppAll segs h n r 1 * _ = _
  rw [Specie.Machines.EnvOf.pp_1]
  by_cases hc : r < segs * h ∧ r % h = 1
  · obtain ⟨hlt, hm⟩ := hc
    obtain ⟨q, rfl⟩ : ∃ q, r = q * h + 1 := ⟨r / h, by have := Nat.div_add_mod r h; rw [hm] at this; rw [Nat.mul_comm]; omega⟩
    have hdv : (q * h + 1) / h = q := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
    have hqs : q < segs := by
      by_contra hn
      have : segs * h ≤ q * h := Nat.mul_le_mul_right h (by omega)
      omega
    have c2 : Specie.Machines.ColBuilder.c2962 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 1)
        = d q * (1 - (if q = 0 then 0 else d (q - 1))) := by
      show fr (q * h + 1) 2954 * (1 - Specie.Machines.ColBuilder.c2960 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h + 1)) = _
      rw [hd _ hlt, hdv, hold q hqs 1 (by omega)]
      cases q with
      | zero => simp [Nat.zero_mul, hz]
      | succ q' =>
        have := hnext q' (by omega)
        rw [Nat.succ_mul]; simp [this]
    simp only [hdv, hm, hlt, and_self, if_true, one_mul]
    exact c2
  · have hc' : ¬ (r % h = 1 ∧ r < segs * h) := fun ⟨a, b⟩ => hc ⟨b, a⟩
    rw [if_neg hc, if_neg hc']; ring

end rows

section shape2

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel

variable {Sig : Type} (H : Prim) (b : Body Sig)

/-- One step of the latch machine: load lv a on a run's first delete, else hold. -/
def stepLat (lv : OpSpec → Int) (st : Int × Int) (a : OpSpec) : Int × Int :=
  let dq : Int := if a.op = 0 then 1 else 0
  (st.1 * (1 - dq * (1 - st.2)) + dq * (1 - st.2) * lv a, dq)

theorem lat_dels (lv : OpSpec → Int) (rest : List OpSpec) (hI : ∀ a ∈ rest, a.op = 0) :
    ∀ c : Int, rest.foldl (stepLat lv) (c, 1) = (c, 1) := by
  induction rest with
  | nil => intro c; simp
  | cons a rest ih =>
    intro c
    have ha : a.op = 0 := hI a (List.mem_cons_self)
    simp only [List.foldl_cons, stepLat, ha]
    simp
    exact ih (fun x hx => hI x (List.mem_cons_of_mem a hx)) c

theorem lat_nodel (lv : OpSpec → Int) (l : List OpSpec) (hl : ∀ a ∈ l, a.op ≠ 0) :
    ∀ (c p : Int), l ≠ [] → l.foldl (stepLat lv) (c, p) = (c, 0) := by
  induction l with
  | nil => intro c p h; exact absurd rfl h
  | cons a rest ih =>
    intro c p _
    have ha : a.op ≠ 0 := hl a (List.mem_cons_self)
    have hstep : stepLat lv (c, p) a = (c, 0) := by simp [stepLat, ha]
    rw [List.foldl_cons, hstep]
    cases rest with
    | nil => simp
    | cons b rest' => exact ih (fun x hx => hl x (List.mem_cons_of_mem a hx)) c 0 (by simp)

theorem lat_tail (lv : OpSpec → Int) (l : List OpSpec) (hl : ∀ a ∈ l, a.op ≠ 0) :
    ∀ (c : Int), l.foldl (stepLat lv) (c, 0) = (c, 0) := by
  induction l with
  | nil => intro c; simp
  | cons a rest ih =>
    intro c
    have ha : a.op ≠ 0 := hl a (List.mem_cons_self)
    have hstep : stepLat lv (c, 0) a = (c, 0) := by simp [stepLat, ha]
    rw [List.foldl_cons, hstep]
    exact ih (fun x hx => hl x (List.mem_cons_of_mem a hx)) c

/-- After inputs, outputs and a tail, the latch holds the first input's value. -/
theorem lat_block (lv : OpSpec → Int) (s0 : Int × Int) (h0 : s0.2 = 0) (a : OpSpec) (rest outs tl : List OpSpec)
    (ha : a.op = 0) (hI : ∀ x ∈ rest, x.op = 0) (hO : ∀ x ∈ outs, x.op ≠ 0) (hT : ∀ x ∈ tl, x.op ≠ 0) (hne : outs ≠ []) :
    ((a :: rest) ++ outs ++ tl).foldl (stepLat lv) s0 = (lv a, 0) := by
  rw [List.foldl_append, List.foldl_append]
  have h1 : stepLat lv s0 a = (lv a, 1) := by
    obtain ⟨c, p⟩ := s0
    simp only at h0
    simp [stepLat, ha, h0]
  simp only [List.cons_append, List.foldl_cons, h1]
  rw [lat_dels lv rest hI, lat_nodel lv outs hO _ _ hne, lat_tail lv tl hT]

/-- The previous-delete component of the two latch machines agrees. -/
theorem lat_p (lv : OpSpec → Int) (l : List OpSpec) :
    ∀ (s : Int × Int) (s' : Int × Int × Int), s.2 = s'.2.2 → (l.foldl (stepLat lv) s).2 = (l.foldl stepL s').2.2 := by
  induction l with
  | nil => intro s s' h; simpa using h
  | cons a rest ih =>
    intro s s' h
    simp only [List.foldl_cons]
    exact ih _ _ (by simp [stepLat, stepL])

end shape2

section link2

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel

def dprevS (ss : List OpSpec) (q : Nat) : Int := if q = 0 then 0 else dS ss (q - 1)

def Rseg (ss : List OpSpec) (q : Nat) : Int := dS ss q * (1 - dprevS ss q)

def lvS (lv : OpSpec → Int) (ss : List OpSpec) (q : Nat) : Int :=
  match ss[q]? with
  | some a => lv a
  | none => 0

/-- The first-delete bit as an integer. -/
theorem Rseg_firstDel (ss : List OpSpec) (q : Nat) : Rseg ss q = if firstDelAt ss q = true then 1 else 0 := by
  unfold Rseg dprevS dS firstDelAt
  cases hq : ss[q]? with
  | none => simp
  | some a =>
    cases q with
    | zero => by_cases ha : a.op = 0 <;> simp [ha, hq]
    | succ q' =>
      cases hp : ss[q']? with
      | none => by_cases ha : a.op = 0 <;> simp [ha, hq, hp]
      | some p => by_cases ha : a.op = 0 <;> by_cases hpp : p.op = 0 <;> simp [ha, hpp, hq, hp]

/-- The row-level recurrence equals the list-level latch machine. -/
theorem accSeq_lat (lv : OpSpec → Int) (ss : List OpSpec) :
    ∀ q, q < ss.length →
      accSeq (dS ss) (fun q => Rseg ss q * lvS lv ss q) q = ((ss.take (q + 1)).foldl (stepLat lv) (0, 0)).1
      ∧ dS ss q = ((ss.take (q + 1)).foldl (stepLat lv) (0, 0)).2 := by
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
    simp [accSeq, Rseg, dprevS, dS, lvS, ha, stepLat]
  | succ q ih =>
    intro hq
    obtain ⟨i1, i2⟩ := ih (by omega)
    obtain ⟨a, ha⟩ : ∃ a, ss[q + 1]? = some a := ⟨ss[q + 1], List.getElem?_eq_getElem hq⟩
    have htake : ss.take (q + 1 + 1) = ss.take (q + 1) ++ [a] := by
      rw [List.take_succ, ha]; rfl
    rw [htake, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set st := (ss.take (q + 1)).foldl (stepLat lv) (0, 0) with hst
    obtain ⟨c, p⟩ := st
    simp only at i1 i2
    have hd1 : dS ss (q + 1) = if a.op = 0 then 1 else 0 := by simp [dS, ha]
    have hR : Rseg ss (q + 1) = (if a.op = 0 then 1 else 0) * (1 - p) := by
      simp only [Rseg, dprevS, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, hd1, i2]
    have hl : lvS lv ss (q + 1) = lv a := by simp [lvS, ha]
    have e1 : accSeq (dS ss) (fun q => Rseg ss q * lvS lv ss q) (q + 1)
        = accSeq (dS ss) (fun q => Rseg ss q * lvS lv ss q) q * (1 - dS ss (q + 1) * (1 - dS ss q)) + Rseg ss (q + 1) * lvS lv ss (q + 1) := rfl
    refine ⟨?_, ?_⟩
    · rw [e1, i1, hR, hl, hd1, i2]
      simp only [stepLat]
    · simp only [stepLat, hd1]

end link2

section windows

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Block.TxCountsRows Specie.Machines.DigestSpend

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

theorem frOf_w0f (w : Specie.Machines.WitnessInput.Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r k : Nat) (hk : k < 6) :
    frOf w wired r (2971 + k) = w.W0F r k := by
  interval_cases k <;> rfl

/-- The head latch at the last row of segment q, given the block decomposition of the prefix. -/
theorem latch_core (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hw0 : s.dW0F = w0fOf b (segSpecsOf H b) h)
    (k : Nat) (hk : k < 6) (A : Nat → Int) (hA0 : A 0 = 0)
    (hA : ∀ r, A (r + 1) = A r * (1 - Specie.Machines.ColBuilder.c3444 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (r + 1))
      + Specie.Machines.ColBuilder.c3444 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (r + 1) * frOf (witOf s) wired (r + 1) (2971 + k))
    (q : Nat) (hqs : q < segs) (hqlen : q < (segSpecsOf H b).length) (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx)
    (hdec : (segSpecsOf H b).take (q + 1) = (cbmat H b ++ (List.range i).flatMap (blk H b))
        ++ (tx.inputs.map (fun i' => (⟨0, i + 1, i'.slot, commit H i'.coin, commit H i'.coin, 0⟩ : OpSpec))
          ++ tx.outputs.map (fun o => (⟨1, i + 1, o.slot, commit H o.coin, commit H o.coin, 0⟩ : OpSpec)))) :
    A (q * h + (h - 1)) = w0Lane tx k := by
  have hh := F.hh
  have h2 : 2 ≤ h := by omega
  have hseq : ∀ rr, rr < segs * h → frOf (witOf s) wired rr 2954 = dS (segSpecsOf H b) (rr / h) := fun rr _ => d_row F rr
  have hdiv : ∀ j, j * h / h = j := fun j => Nat.mul_div_cancel j (by omega)
  have hlat := latch_seg (frOf (witOf s) wired) pub segs h n h2 A (fun rr => frOf (witOf s) wired rr (2971 + k)) (dS (segSpecsOf H b)) hA0 hA hseq q hqs
  set lv : OpSpec → Int := fun a => (match b.txs[a.txi - 1]? with | some tx => w0Lane tx k | none => 0) with hlv
  have hcongr : accSeq (dS (segSpecsOf H b)) (fun j => (dS (segSpecsOf H b) j * (1 - (if j = 0 then 0 else dS (segSpecsOf H b) (j - 1))))
        * frOf (witOf s) wired (j * h + 1) (2971 + k)) q
      = accSeq (dS (segSpecsOf H b)) (fun j => Rseg (segSpecsOf H b) j * lvS lv (segSpecsOf H b) j) q := by
    refine accSeq_congr _ _ _ q (fun j hj => ?_)
    have hv : frOf (witOf s) wired (j * h + 1) (2971 + k) = if firstDelAt (segSpecsOf H b) j = true then lvS lv (segSpecsOf H b) j else 0 := by
      rw [frOf_w0f _ _ _ _ hk]
      show s.dW0F (j * h + 1) k = _
      rw [hw0]
      have hmod : (j * h + 1) % h = 1 := by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
      have hdv : (j * h + 1) / h = j := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
      unfold w0fOf lvS
      simp only [hmod, hdv, true_and]
      cases hss : (segSpecsOf H b)[j]? <;> simp [hlv] <;> rfl
    have hR := Rseg_firstDel (segSpecsOf H b) j
    show (dS (segSpecsOf H b) j * (1 - (if j = 0 then 0 else dS (segSpecsOf H b) (j - 1)))) * _ = _
    rw [hv]
    have : dS (segSpecsOf H b) j * (1 - (if j = 0 then 0 else dS (segSpecsOf H b) (j - 1))) = Rseg (segSpecsOf H b) j := rfl
    rw [this, hR]
    by_cases hf : firstDelAt (segSpecsOf H b) j = true <;> simp [hf]
  have hlink := accSeq_lat lv (segSpecsOf H b) q hqlen
  obtain ⟨hI1, hO1⟩ := hsh tx (List.mem_of_getElem? htx)
  obtain ⟨x, xs, hxs⟩ : ∃ x xs, tx.inputs = x :: xs := by
    cases hin : tx.inputs with
    | nil => rw [hin] at hI1; simp at hI1
    | cons x xs => exact ⟨x, xs, rfl⟩
  have hg := prefix_good H b hsh i (by have := (List.getElem?_eq_some_iff.1 htx).1; omega)
  have hp0 : ((cbmat H b ++ (List.range i).flatMap (blk H b)).foldl (stepLat lv) (0, 0)).2 = 0 := by
    rw [lat_p lv _ (0, 0) (0, 0, 0) rfl]; exact hg
  have hmain : ((segSpecsOf H b).take (q + 1)).foldl (stepLat lv) (0, 0) = (w0Lane tx k, 0) := by
    rw [hdec, List.foldl_append]
    have hb := lat_block lv _ hp0
      (⟨0, i + 1, x.slot, commit H x.coin, commit H x.coin, 0⟩ : OpSpec)
      (xs.map (fun i' => (⟨0, i + 1, i'.slot, commit H i'.coin, commit H i'.coin, 0⟩ : OpSpec)))
      (tx.outputs.map (fun o => (⟨1, i + 1, o.slot, commit H o.coin, commit H o.coin, 0⟩ : OpSpec))) []
      rfl (by intro a ha; simp only [List.mem_map] at ha; obtain ⟨y, -, rfl⟩ := ha; rfl)
      (by intro a ha; simp only [List.mem_map] at ha; obtain ⟨y, -, rfl⟩ := ha; simp)
      (by simp)
      (by intro h; have := List.map_eq_nil_iff.mp h; simp [this] at hO1)
    simp only [hxs, List.map_cons, List.append_nil] at hb ⊢
    rw [hb]
    simp [hlv, htx]
  exact hlat.trans (hcongr.trans (hlink.1.trans (by rw [hmain])))

/-- The head latch at a transaction's end window is that transaction's head lane. -/
theorem latch_at_window (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h) (hw0 : s.dW0F = w0fOf b (segSpecsOf H b) h)
    (k : Nat) (hk : k < 6) (A : Nat → Int) (hA0 : A 0 = 0)
    (hA : ∀ r, A (r + 1) = A r * (1 - Specie.Machines.ColBuilder.c3444 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (r + 1))
      + Specie.Machines.ColBuilder.c3444 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (r + 1) * frOf (witOf s) wired (r + 1) (2971 + k))
    (r : Nat) (hr : frOf (witOf s) wired r 2963 = 1) :
    ∃ (i : Nat) (tx : Tx Sig), b.txs[i]? = some tx ∧ A r = w0Lane tx k := by
  obtain ⟨q, hqr, hqlen, hqs, hlnt⟩ := window_seg F hstx r hr
  obtain ⟨i, tx, htx, -, hdec⟩ := lnt_state H b hsh q hlnt
  exact ⟨i, tx, htx, by rw [hqr]; exact latch_core F hsh hw0 k hk A hA0 hA q hqs hqlen i tx htx hdec⟩

end windows

end Specie.Block.TxLatch
