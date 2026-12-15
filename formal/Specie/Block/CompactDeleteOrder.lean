import Specie.Block.CompactDigestBinding

/-!
Deletion order in the compact block witness. Proves that the deletion rows of the constructed
witness are the first rows of the input segments in wire order, for any permitted class padding,
and that looking up each real deletion yields the wire inputs in transaction and input order, even
when slots or commitments repeat. Packing then only needs the XMSS root and message per input.
-/

namespace Specie.Block.CompactDeleteOrder

open Specie.Poseidon2 Specie.Protocol Specie.Protocol.ExecLink
open Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Gen.WitnessBool
open Specie.Machines.SigState CompactSoundness CompactDigestBinding
open CompactLane3Witness CompactLane3 CompactBlockWitness CompactSignature

/-- Segment indices of wire inputs, in body execution order. -/
def deletionSegments (ops : List OpSpec) : List Nat :=
  (List.range ops.length).filter fun j => (ops[j]?.map (·.op)) == some 0

private theorem selected_specs (ops : List OpSpec) :
    (deletionSegments ops).map (fun j => ops[j]?) = ((ops.filter fun s => s.op == 0).map some) := by
  induction ops using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    unfold deletionSegments
    rw [List.length_append,List.length_singleton,List.range_succ,List.filter_append,List.map_append,
      List.filter_append,List.map_append]
    congr 1
    · have eq := List.filter_congr (l := List.range xs.length)
          (p := fun j => ((xs ++ [x])[j]?.map (·.op)) == some 0)
          (q := fun j => (xs[j]?.map (·.op)) == some 0) (by
            intro j hj; rw [List.getElem?_append_left (List.mem_range.mp hj)])
      rw [eq,←ih]
      apply List.map_congr_left
      intro j hj
      exact List.getElem?_append_left (List.mem_range.mp (List.mem_filter.mp hj).1)
    · by_cases hit : x.op = 0 <;> simp [hit]

/-- Each input's deletion op: one-based transaction index, input slot, committed coin. -/
def wireInputSpecs (H : Prim) (b : Body Sig) : List OpSpec :=
  (List.range b.txs.length).flatMap fun k => match b.txs[k]? with
    | none => []
    | some tx => tx.inputs.map fun i => ⟨0,k+1,i.slot,commit H i.coin,commit H i.coin,0⟩

theorem wireInputSpecs_length (H : Prim) (b : Body Sig) : (wireInputSpecs H b).length = totalInputs b := by
  unfold wireInputSpecs totalInputs
  rw [List.length_flatMap]
  apply congrArg List.sum
  apply List.ext_getElem (by simp)
  intro k hk _
  have bound : k < b.txs.length := by simpa using hk
  simp [List.getElem?_eq_getElem bound]

private theorem selected_body (H : Prim) (b : Body Sig) :
    ((segSpecsOf H b).filter fun s => s.op == 0) = wireInputSpecs H b := by
  simp [segSpecsOf,opSpecs,List.filter_map,Function.comp_def,List.filter_flatMap,wireInputSpecs]
  apply List.flatMap_congr
  intro k _
  cases ht : b.txs[k]? with
  | none => rfl
  | some tx =>
    cases hk : tx.kind <;> simp [txSpecs,hk,List.filter_map,Function.comp_def]

private theorem segment_del (k c : Nat) (op : Option Nat) :
    segment k c op = .deletion ↔ op = some 0 := by
  cases op with
  | none => simp [CompactLane3Witness.segment]
  | some n =>
    match n with
    | 0 | 2 | 3 | 4 | 5 | n+6 => simp [CompactLane3Witness.segment]
    | 1 => by_cases a : k = 0 <;> by_cases b : k = 1 ∧ 2 ≤ c <;> simp [CompactLane3Witness.segment,a,b]

private theorem skip_rows (t : Specie.Trace.Trace) (lo hi : Nat) (bound : lo ≤ hi)
    (empty : ∀ r, lo ≤ r → r < hi → dgate t r = 0) : delRows t hi = delRows t lo := by
  induction hi with
  | zero => simp [show lo = 0 by omega]
  | succ hi ih =>
    rcases Nat.eq_or_lt_of_le bound with eq | lt
    · rw [eq]
    · simp [delRows,empty hi (by omega) (by omega),ih (by omega) (fun r a b => empty r a (by omega))]

private theorem enumerate (t : Specie.Trace.Trace) (ops : List OpSpec) (h T : Nat)
    (height : 2 ≤ h) (room : ops.length*h ≤ T)
    (atRow : ∀ r, r < T → (dgate t r ≠ 0 ↔ (ops[r/h]?.map (·.op)) = some 0 ∧ r%h = 0)) :
    delRows t (T-1) = (deletionSegments ops).map (· * h) := by
  have heads (k : Nat) (hk : k ≤ ops.length) :
      delRows t (k*h) =
        ((List.range k).filter (fun j => (ops[j]?.map (·.op)) == some 0)).map (· * h) := by
    induction k with
    | zero => simp [delRows]
    | succ k ih =>
      have endLe := (Nat.mul_le_mul_right h hk).trans room
      have step : (k+1)*h = k*h+h := Nat.succ_mul _ _
      have atHead := atRow (k*h) (by omega)
      simp only [Nat.mul_div_cancel _ (by omega : 0 < h), Nat.mul_mod_left, and_true] at atHead
      rw [skip_rows t (k*h+1) ((k+1)*h) (by omega) (by
        intro r lo hi
        by_contra active
        have m := ((atRow r (by omega)).mp active).2
        have diff : r = k*h + (r-k*h) := by omega
        have lt : r-k*h < h := by omega
        rw [diff,Nat.mul_comm k h,Nat.mul_add_mod,←Nat.mul_comm k h,Nat.mod_eq_of_lt lt] at m
        omega)]
      rw [delRows,ih (by omega),List.range_succ,List.filter_append,List.map_append]
      by_cases yes : (ops[k]?.map (·.op)) = some 0
      · simp [yes,atHead.mpr yes]
      · simp [yes,not_ne_iff.mp (fun h => yes (atHead.mp h))]
  have after (r : Nat) (hr : r < T) (active : dgate t r ≠ 0) : r+2 ≤ ops.length*h := by
    obtain ⟨hit,m⟩ := (atRow r hr).mp active
    have idx : r/h < ops.length := by
      by_contra! hge
      rw [List.getElem?_eq_none hge] at hit
      contradiction
    have lim := Nat.mul_le_mul_right h (Nat.succ_le_of_lt idx)
    rw [Nat.succ_mul,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero m)] at lim
    omega
  have endEq : delRows t T = delRows t (T-1) := skip_rows t _ _ (by omega) (by
    intro r lo hi; by_contra active; have := after r hi active; omega)
  rw [←endEq,skip_rows t (ops.length*h) T room (by
    intro r lo hi; by_contra active; have := after r hi active; omega)]
  exact heads ops.length le_rfl

section
variable {T : Nat} (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (segs groups : Nat) (extra : Matrix T)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs)

local notation "ops" => segSpecsOf H b
local notation "w" => wideWitness H b h pl ld sel rest wired pub gross segs groups extra
local notation "t" => CompactLedger.trace w (classFixed segs h groups) (fun j => (pub j : K))

include hs hcb hh fits

private theorem delete_at (r : Fin T) :
    dgate t r.val ≠ 0 ↔ (ops[r.val/h]?.map (·.op)) = some 0 ∧ r.val%h = 0 := by
  let x := bodyRow b ops segs h r.val
  have selRows := selectors_of_block H b h pl ld sel rest wired pub hs hcb hh fits groups r.val T
  have hc (j : Nat) (hj : j < 1753) := scalar_from_builder H b h pl ld sel rest wired pub gross segs groups extra r j hj
  have act : w r 2953 = bit (x.segment ≠ .inactive) := (hc 373 (by decide)).trans selRows.active
  have del : w r 2956 = bit (x.segment = .deletion ∧ x.pos = 0) := (hc 376 (by decide)).trans selRows.deleteAt0
  have iffDel : x.segment = .deletion ↔ (ops[r.val/h]?.map (·.op)) = some 0 := segment_del _ _ _
  have small (d : x.segment = .deletion) : r.val < segs*h := by
    have e := iffDel.mp d
    have bound : r.val/h < (ops).length := by
      by_contra! hge
      rw [List.getElem?_eq_none hge] at e
      contradiction
    exact (Nat.div_lt_iff_lt_mul (by omega)).mp (lt_of_lt_of_le bound fits)
  unfold dgate
  simp only [CompactLedger.trace,CompactLedger.extend,dite_eq_left r.isLt]
  change ((w r 2956).val : Int) * ((w r 2953).val : Int) ≠ 0 ↔ _
  rw [act,del,←iffDel]
  by_cases d : x.segment = .deletion
  · have pos : x.pos = r.val%h := ite_eq_left (small d)
    by_cases at0 : r.val%h = 0 <;> simp (config := {decide := true}) [bit,d,pos,at0]
  · simp [bit,d]
/-- Deletion rows are exactly the first rows of the input segments, in wire order. -/
theorem deletion_rows (room : segs*h ≤ T) :
    delRows t (T-1) = (deletionSegments ops).map (· * h) := by
  apply enumerate _ _ _ _ (by omega) ((Nat.mul_le_mul_right h fits).trans room)
  intro r hr
  exact delete_at H b h pl ld sel rest wired pub gross segs groups extra hs hcb hh fits ⟨r,hr⟩

/-- Looking up each real deletion's segment yields the wire inputs in body order. -/
theorem deletion_input_order (room : segs*h ≤ T) :
    (delRows t (T-1)).map (fun r => ops[r/h]?) = (wireInputSpecs H b).map some := by
  rw [deletion_rows H b h pl ld sel rest wired pub gross segs groups extra hs hcb hh fits room,
    List.map_map,←selected_body,←selected_specs]
  apply List.map_congr_left
  intro j _
  simp [Nat.mul_div_cancel _ (by omega : 0 < h)]

end

open CompactWordWitness (Groups)
open CompactSpongeWitness (SignatureData inputRow)
open CompactSignaturePreservation (BlockAssertions)

/-- One real signature group per wire input, then padding up to the class capacity. -/
def groupsForBody (b : Body Sig) (g : Groups) : Groups :=
  { g with active := fun i => decide (i < totalInputs b) }

private theorem active_indices (n count : Nat) (capacity : n ≤ count) :
    (List.range count).filter (fun i => decide (i < n)) = List.range n := by
  induction count, capacity using Nat.le_induction with
  | base => exact List.filter_eq_self.mpr fun i hi => decide_eq_true (List.mem_range.mp hi)
  | succ k bound ih => simp [List.range_succ,List.filter_append,ih,Nat.not_lt.mpr bound]

def groupWord (a : Matrix T) (s : Side) (i : Nat) : Specie.Machines.LockAuth.Word :=
  fun limb => ((CompactLedger.extend a (i*256+offset s) (6203+(itemCol s+limb.val))).val : Int)

def deletionWord (t : Specie.Trace.Trace) (s : Side) (r : Nat) : Specie.Machines.LockAuth.Word :=
  match s with
  | .owner => ownerAt t r
  | .message => Specie.Machines.LockAuth.word t r 3948

/-- With the body's real/padding mask, checking root and message per deletion suffices. -/
theorem pack_from_wire_inputs (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (segs : Nat) (settings : Groups) (data : SignatureData) (blockSeed : Matrix T)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (room : segs*h ≤ T)
    (positive : 0 < settings.count) (groupRoom : settings.count*256 ≤ T)
    (capacity : totalInputs b ≤ settings.count) :
    let g := groupsForBody b settings
    let fixed := classFixed (T:=T) segs h g.count
    let seed : Matrix T := fun r => inputRow (blockSeed r) g.count data r.val
    let pi := fun j => (pub j : K)
    let extra := CompactSpongeWitness.completed seed fixed g
    let w := wideWitness H b h pl ld sel rest wired pub gross segs g.count extra
    let t := CompactLedger.trace w fixed pi
    (∀ n, BlockAssertions (rowInputs true w fixed pi n)) →
    (∀ s i j, (deletionSegments (segSpecsOf H b))[i]? = some j →
      groupWord extra s i = deletionWord t s (j*h)) →
    ∃ compact : Matrix T,
      (∀ n, CompactSchedule.FullGates (compact n) (fixed n) (fixed (CompactWide.nextRow n)) pi) ∧
      CompactSat compact fixed pi ∧ CompactWide.matrix compact fixed pi = w := by
  intro g fixed seed pi extra w t block matching
  apply pack_from_ordered_inputs H b h pl ld sel rest wired pub gross segs g data blockSeed
    hs hcb hh fits room positive groupRoom block
  intro s
  let js := deletionSegments (segSpecsOf H b)
  have size : js.length = (totalInputs b) := by
    simpa [selected_body,js,wireInputSpecs_length] using congrArg List.length (selected_specs (segSpecsOf H b))
  have rows : delRows t (T-1) = js.map (· * h) :=
    deletion_rows H b h pl ld sel rest wired pub gross segs g.count extra hs hcb hh fits room
  have batch : groupItems extra s g.active g.count =
      (List.range (totalInputs b)).map (groupWord extra s) := by
    change (((List.range settings.count).filter (fun i => decide (i < totalInputs b))).map (groupWord extra s)) = _
    rw [active_indices _ _ capacity]
  have ledger : deleteItems w fixed pi s = js.map (fun j => deletionWord t s (j*h)) := by
    cases s <;> change (delRows t (T-1)).map _ = _ <;> rw [rows,List.map_map] <;> rfl
  rw [batch,ledger]
  apply List.ext_getElem (by simp [size])
  intro i hi hj
  simp only [List.getElem_map,List.getElem_range]
  exact matching s i _ (List.getElem?_eq_getElem (by simpa using hj))

end Specie.Block.CompactDeleteOrder
