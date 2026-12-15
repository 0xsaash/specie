import Specie.Block.CompactLane4

/-!
Scheduling and completeness for physical permutation lane 5 of the compact trace, which the
bridge fold and the transaction digest share. The digest request depends on whether an earlier
segment deleted a coin. It proves the two requests are exclusive, that a bridge request reuses
lane 3's operation leaf, that the digest request matches the actual wide witness, and that a
joint row holding lanes 3, 4 and 5 can be constructed from any block witness.
-/

namespace Specie.Block.CompactLane5

open Specie.Poseidon2 Specie.Gen.GenPermRaw Specie.Machines.PermComplete
open CompactLane3 (Row Selectors bit)
open Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Machines.LayoutJoint
open Specie.Gen.WitnessBool CompactLane3Witness
open Specie.Machines.ColBuilder (c2961 c3443 c2959 c4379)
open Specie.Machines.WitnessOf Specie.Machines.ConstructProbe

inductive Site where
  | bridge | digest
  deriving DecidableEq

def wideBase : Site → Nat
  | .bridge => 4393
  | .digest => 3001

def flag : Site → Nat
  | .bridge => 3748
  | .digest => 3754

def wanted (x : Row) (seen : Bool) : Site → Prop
  | .bridge => x.pos = 1 ∧ (x.segment = .lock ∨ x.segment = .release ∨ x.segment = .register)
  | .digest => (x.pos = 1 ∧ (x.segment = .deletion ∨ (x.segment = .output ∧ seen = true))) ∨
      CompactLane3.wanted x .extra

private theorem exclusive (x : Row) (seen : Bool) {i j : Site}
    (hi : wanted x seen i) (hj : wanted x seen j) : i = j := by
  cases i <;> cases j <;> first | rfl | (simp only [wanted, CompactLane3.wanted] at hi hj; grind)

theorem bridge_leaf (hi : wanted x seen .bridge) : CompactLane3.wanted x .leaf := by
  simp only [wanted,CompactLane3.wanted] at *; grind

structure RequestGates (r pp : Nat → K) : Prop where
  bridge : (r 3748 - (pp 1 * ((r 719 + r 720) + r 721))) = 0
  digest : (r 3754 - r 433) = 0

def operand (r : Nat → K) : Site → St
  | .bridge, 0 => r 726
  | .bridge, 1 => r 727
  | .bridge, 2 => r 728
  | .bridge, 3 => r 729
  | .bridge, 4 => r 730
  | .bridge, 5 => r 731
  | .bridge, 6 => r 732
  | .bridge, 7 => r 733
  | .bridge, 8 => r 734
  | .bridge, 9 => r 735
  | .bridge, 10 => r 736
  | .bridge, 11 => r 737
  | .bridge, 12 => r 2739
  | .bridge, 13 => r 2740
  | .bridge, 14 => r 2741
  | .bridge, 15 => r 2742
  | .bridge, 16 => r 2743
  | .bridge, 17 => r 2744
  | .bridge, 18 => r 2745
  | .bridge, 19 => r 2746
  | .bridge, 20 => r 2747
  | .bridge, 21 => r 2748
  | .bridge, 22 => r 2749
  | .bridge, 23 => r 2750
  | .digest, 0 => r 397
  | .digest, 1 => r 398
  | .digest, 2 => r 399
  | .digest, 3 => r 400
  | .digest, 4 => r 401
  | .digest, 5 => r 402
  | .digest, 6 => r 403
  | .digest, 7 => r 404
  | .digest, 8 => r 405
  | .digest, 9 => r 406
  | .digest, 10 => r 407
  | .digest, 11 => r 408
  | .digest, 12 => r 421
  | .digest, 13 => r 422
  | .digest, 14 => r 423
  | .digest, 15 => r 424
  | .digest, 16 => r 425
  | .digest, 17 => r 426
  | .digest, 18 => r 427
  | .digest, 19 => r 428
  | .digest, 20 => r 429
  | .digest, 21 => r 430
  | .digest, 22 => r 431
  | .digest, 23 => r 432
  | _, _ => 0

def Routes (r : Nat → K) : Prop :=
  ∀ i j, j < 24 → r (flag i) * (r (3671 + j) - operand r i j) = 0

theorem flag_eq (g : RequestGates r pp) (s : Selectors r pp x)
    (dig : r 433 = bit (wanted x seen .digest)) (i : Site) : r (flag i) = bit (wanted x seen i) := by
  cases i with
  | bridge =>
    rw [flag,sub_eq_zero.mp g.bridge,s.secondRow,s.lock,s.release,s.register]
    cases he : x.segment <;> by_cases hp : x.pos = 1 <;> simp [wanted,bit,he,hp]
  | digest => exact (sub_eq_zero.mp g.digest).trans dig

theorem count_boolean (g : RequestGates r pp) (s : Selectors r pp x)
    (dig : r 433 = bit (wanted x seen .digest)) :
    (r 3748 + r 3754) * ((r 3748 + r 3754) - 1) = 0 := by
  change (r (flag .bridge) + r (flag .digest)) * ((r (flag .bridge) + r (flag .digest)) - 1) = 0
  simp only [flag_eq g s dig]
  by_cases a : wanted x seen .bridge <;> by_cases b : wanted x seen .digest <;> simp [bit,a,b]
  cases exclusive x seen a b

/-- Whether a deletion is visible on a row; a deletion becomes visible when its segment ends. -/
def earlierDelete (ops : List ExecLink.OpSpec) (h : Nat) (pp : Nat → Nat → Int) : Nat → Bool
  | 0 => false
  | n+1 => earlierDelete ops h pp n || (decide (pp n 3 = 1) && decide (otOf ops h n = some 0))

private theorem history_eq (ops : List ExecLink.OpSpec) (L : Specie.Layout.Layout segs h pp)
    (pub : Nat → Int) (del : ∀ n, free n 2954 = if otOf ops h n = some 0 then (1:Int) else 0)
    (n : Nat) : c2961 free pp pub n = if earlierDelete ops h pp n then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have sm : pp n 3 = 0 ∨ pp n 3 = 1 := by rw [L.smlast]; split <;> simp
    rw [c2961, ih, del, earlierDelete]
    rcases sm with a|a <;> cases earlierDelete ops h pp n <;>
      by_cases d : otOf ops h n = some 0 <;> simp [a,d]

def inserted (x : CompactLane3.Segment) : Prop :=
  x = .firstCoinbase ∨ x = .secondCoinbase ∨ x = .output ∨ x = .release

theorem op_codes (k l : Nat) (o : Option Nat) :
    (segment k l o = .deletion ↔ o = some 0) ∧
    (inserted (segment k l o) ↔ o = some 1 ∨ o = some 4) := by
  unfold CompactLane3Witness.segment
  split <;> simp_all [inserted]
  split <;> simp_all
  split <;> simp_all
  omega

private theorem digest_formula (x : Row) (seen : Bool) (free fixed : Nat → Nat → Int) (pub : Nat → Int)
    (n : Nat) (first : (fixed n 6 : K) = bit (x.segment = .firstCoinbase))
    (at1 : (fixed n 1 : K) = bit (x.pos = 1))
    (second : (fixed n 1 : K) * (free n 4608 : K) = bit (x.segment = .secondCoinbase ∧ x.pos = 1))
    (rel : (free n 4375 : K) = bit (x.segment = .release))
    (extra : (c4379 free fixed pub n : K) = bit (CompactLane3.wanted x .extra))
    (d : (free n 2954 : K) = bit (x.segment = .deletion))
    (ix : (free n 2955 : K) = bit (inserted x.segment))
    (hist : (c2961 free fixed pub n : K) = bit (seen = true)) :
    (c3443 free fixed pub n : K) = bit (wanted x seen .digest) := by
  rw [c3443,c2959]
  push_cast
  have rearrange (p d i a b c v e : K) :
      p * (d + i * (1-a-b-c) * v) + e = p*d + i*(p*(1-a-c)-p*b)*v + e := by ring
  rw [rearrange,second,first,at1,rel,extra,d,ix,hist]
  by_cases hp : x.pos = 1
  · have off : ¬CompactLane3.wanted x .extra := by simp only [CompactLane3.wanted]; omega
    cases seg : x.segment <;> cases seen <;> simp [wanted,bit,hp,seg,inserted,off]
  · have eq : wanted x seen .digest ↔ CompactLane3.wanted x .extra := by simp [wanted,hp]
    rw [propext eq]; simp [bit,hp]

set_option maxRecDepth 8192 in
private theorem readbacks (free fixed : Nat → Nat → Int) (pub : Nat → Int) (T n : Nat) :
    let r := scalarRow (traceOfFree T free fixed pub) n
    r 433 = (c3443 free fixed pub n : K) ∧ r 739 = ((fixed n 1 * free n 4608 : Int) : K) ∧
    r 720 = (free n 4375 : K) ∧ r 724 = (c4379 free fixed pub n : K) :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem cast_bit (p : Prop) [Decidable p] :
    ((if p then 1 else 0 : Int) : K) = bit p := by
  by_cases hp : p <;> simp [bit,hp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The wide witness's digest request, including the carried deletion flag. -/
theorem digest_of_block (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (groups n T : Nat) :
    let fixed := ppAll segs h groups
    let ops := segSpecsOf H b
    scalarRow (wideTrace H b h pl ld sel rest wired fixed pub T) n 433 =
      bit (wanted (bodyRow b ops segs h n) (earlierDelete ops h fixed n) .digest) := by
  classical
  let ops := segSpecsOf H b
  let fixed := ppAll segs h groups
  let free := frOf (witOf (selDataOfBlock' H b h ops pl ld sel rest)) wired
  let x := bodyRow b ops segs h n
  let seen := earlierDelete ops h fixed n
  have s := selectors_of_block H b h pl ld sel rest wired pub hs hcb hh fits groups n T
  obtain ⟨rd,rs,rr,re⟩ := readbacks free fixed pub T n
  have first : (fixed n 6 : K) = bit (x.segment = .firstCoinbase) := s.first
  have at1 : (fixed n 1 : K) = bit (x.pos = 1) := s.secondRow
  have second : (fixed n 1 : K) * (free n 4608 : K) = bit (x.segment = .secondCoinbase ∧ x.pos = 1) := by
    rw [← Int.cast_mul, ← rs]; exact s.secondAt1
  have rel : (free n 4375 : K) = bit (x.segment = .release) := rr.symm.trans s.release
  have extra : (c4379 free fixed pub n : K) = bit (CompactLane3.wanted x .extra) := re.symm.trans s.extra
  obtain ⟨de,ins⟩ := op_codes (n/h) b.coinbase.length (otOf ops h n)
  change (x.segment = .deletion ↔ _) at de
  change (inserted x.segment ↔ _) at ins
  have del (i) : free i 2954 = if otOf ops h i = some 0 then (1:Int) else 0 := by
    change (if decide _ = true then (1:Int) else 0) = _; simp
  have d : (free n 2954 : K) = bit (x.segment = .deletion) := by
    rw [del,cast_bit,propext de]
  have ix : (free n 2955 : K) = bit (inserted x.segment) := by
    change ((if decide (otOf ops h n = some 1 ∨ otOf ops h n = some 4) = true then (1:Int) else 0 : Int) : K) = _
    rw [cast_bit,decide_eq_true_eq,propext ins]
  have hist : (c2961 free fixed pub n : K) = bit (seen = true) := by
    rw [history_eq ops (layout_ppAll segs h groups (by omega)) pub del]
    change ((if seen then 1 else 0 : Int) : K) = bit (seen = true)
    exact cast_bit _
  apply rd.trans
  exact digest_formula x seen free fixed pub n first at1 second rel extra d ix hist

theorem operand_congr {r t : Nat → K} (i : Site)
    (scalar : ∀ j, j < 1903 → r j = t j)
    (leaf : i = .bridge → ∀ j, 2739 ≤ j → j < 2751 → r j = t j) :
    operand r i = operand t i := by
  funext j
  unfold operand
  split <;> first | rfl | simp (disch := decide) only [scalar,leaf]

def written (j : Nat) : Prop :=
  (2978 ≤ j ∧ j < 3193) ∨ (3671 ≤ j ∧ j < 3695) ∨ j = 3754

private def flagged (src : Nat → K) (j : Nat) : K :=
  if j = 3754 then src 433 else src j

private def install (f : Nat → K) (input : St) (j : Nat) : K :=
  if 2978 ≤ j ∧ j < 3193 then cellsOf input 2978 j else
  if 3671 ≤ j ∧ j < 3695 then input (j-3671) else f j

private theorem install_input (f : Nat → K) (input : St) (j : Nat) (hj : j < 24) :
    install f input (3671+j) = input j := by
  simp [install, show ¬(2978 ≤ 3671+j ∧ 3671+j < 3193) by omega,
    show 3671 ≤ 3671+j ∧ 3671+j < 3695 by omega]

private theorem install_frame (src : Nat → K) (input : St) (j : Nat) (hj : ¬written j) :
    install (flagged src) input j = src j := by
  simp only [written, not_or] at hj
  simp [install,flagged,hj.1,hj.2.1,hj.2.2]

private theorem install_block (f : Nat → K) (input : St) :
    RawPermBlock (install f input) 2978 (fun j => install f input (3671+j)) := by
  have cells (j : Nat) (lo : 2978 ≤ j) (hi : j < 2978+215) :
      install f input j = cellsOf input 2978 j :=
    ite_eq_left (show 2978 ≤ j ∧ j < 3193 from ⟨lo,hi⟩)
  have built := permBlock_congr cells (permBlock_cellsOf input 2978)
  exact PermRawComplete.perm_to_raw (CompactChangeWord.withInput built
    (y := fun j => install f input (3671+j)) (fun j hj => (install_input f input j hj).symm))

private theorem install_requests (g : CompactLane3.RequestGates src pp) (input : St) :
    RequestGates (install (flagged src) input) pp := by
  have keep (j : Nat) (hj : ¬written j) := install_frame src input j hj
  constructor
  · simp (disch := (unfold written; decide)) only [keep]
    exact g.bridgeFold
  · have setFlag : install (flagged src) input 3754 = src 433 := rfl
    rw [setFlag,keep 433 (by unfold written; decide),sub_self]

private theorem transport_selectors (s : Selectors src pp x) (eq : ∀ j, j < 1903 → r j = src j) :
    Selectors r pp x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := s
  constructor <;> first | assumption | rwa [eq _ (by decide)]

private noncomputable def chosen (x : Row) (seen : Bool) (src : Nat → K) : St := by
  classical
  exact if h : ∃ i, wanted x seen i then operand src h.choose else fun _ => 0

private theorem chosen_on (hi : wanted x seen i) (src : Nat → K) : chosen x seen src = operand src i := by
  classical
  have hex : ∃ t, wanted x seen t := ⟨i,hi⟩
  simp [chosen,hex,exclusive x seen hex.choose_spec hi]

private theorem chosen_idle (off : ∀ i, ¬wanted x seen i) (src : Nat → K) : chosen x seen src = fun _ => 0 := by
  classical
  unfold chosen
  exact dite_eq_right (show ¬∃ i, wanted x seen i from fun ⟨i,hi⟩ => off i hi)

/-- Installs the bridge or digest fold while preserving the shared leaf request. -/
theorem extendRow (g : CompactLane3.RequestGates src pp) (s : Selectors src pp x)
    (dig : src 433 = bit (wanted x seen .digest)) :
    ∃ r : Nat → K, RequestGates r pp ∧ RawPermBlock r 2978 (fun j => r (3671+j)) ∧ Routes r ∧
      ((∀ i, ¬wanted x seen i) → ∀ j, j < 24 → r (3671+j) = 0) ∧
      (∀ j, ¬written j → r j = src j) := by
  classical
  let input := chosen x seen src
  let r := install (flagged src) input
  have keep := install_frame src input
  have gr : RequestGates r pp := install_requests g input
  have sr : Selectors r pp x := transport_selectors s (fun j hj => keep j (by unfold written; omega))
  refine ⟨r,gr,install_block _ input,?_,?_,keep⟩
  · intro i j hj
    have inputs : operand r i = operand src i := by
      apply operand_congr <;> intros <;> apply keep <;> unfold written <;> omega
    have ir : r (3671+j) = input j := install_input _ input j hj
    rw [flag_eq gr sr ((keep 433 (by unfold written; decide)).trans dig), ir, inputs]
    by_cases h : wanted x seen i
    · rw [show input = operand src i from chosen_on h src, sub_self, mul_zero]
    · simp [bit,h]
  · exact fun off j hj => (install_input _ input j hj).trans (congrFun (chosen_idle off src) j)

/-- All three physical lanes 3, 4 and 5 hold on the same row. -/
structure JointRow (r pp pi : Nat → K) (x : Row) (seen : Bool) : Prop extends CompactLane4.JointRow r pp pi x where
  digest : r 433 = bit (wanted x seen .digest)
  requests5 : RequestGates r pp
  block5 : RawPermBlock r 2978 (fun j => r (3671+j))
  routes5 : Routes r

theorem preserve_block {src r : Nat → K} {base input : Nat}
    (b : RawPermBlock src base (fun j => src (input+j)))
    (cells : ∀ j, base ≤ j → j < base+215 → r j = src j)
    (inputs : ∀ j, j < 24 → r (input+j) = src (input+j)) :
    RawPermBlock r base (fun j => r (input+j)) := by
  apply PermRawComplete.perm_to_raw
  exact CompactChangeWord.withInput (permBlock_congr cells (Specie.Gen.GenPermConnect.raw_to_perm b))
    (fun j hj => (inputs j hj).symm)

/-- The lane 3 and 4 joint equations survive changes outside the columns they read. -/
theorem preserve_joint34 (g : CompactLane4.JointRow src pp pi x)
    (eq : ∀ j, j < 1903 ∨ (2548 ≤ j ∧ j < 2978) ∨ (3623 ≤ j ∧ j < 3671) ∨
      (3743 ≤ j ∧ j ≤ 3758 ∧ j ≠ 3745 ∧ j ≠ 3750 ∧ j ≠ 3754 ∧ j ≠ 3755 ∧ j ≠ 3756) → r j = src j) : CompactLane4.JointRow r pp pi x := by
  have scalar (j : Nat) (hj : j < 1903) := eq j (Or.inl (by omega))
  refine ⟨transport_selectors g.selectors scalar,g.window,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_⟩ := g.requests3
    constructor <;> simp (disch := decide) only [eq] <;> assumption
  · apply preserve_block g.block3 <;> intros <;> apply eq <;> omega
  · intro i j hj
    have hf : r (CompactLane3.flag i) = src (CompactLane3.flag i) := by cases i <;> apply eq <;> decide
    rw [hf,eq (3623+j) (by omega),CompactLane3Operands.operand_congr pp pi scalar i]
    exact g.routes3 i j hj
  · obtain ⟨_,_,_⟩ := g.requests4
    constructor <;> simp (disch := decide) only [eq] <;> assumption
  · apply preserve_block g.block4 <;> intros <;> apply eq <;> omega
  · intro i j hj
    have hf : r (CompactLane4.flag i) = src (CompactLane4.flag i) := by cases i <;> apply eq <;> decide
    rw [hf,eq (3647+j) (by omega),CompactLane4.operand_congr i scalar (fun _ k _ _ => eq k (by omega))]
    exact g.routes4 i j hj

/-- Builds a joint row on the block witness, including segment and matrix padding. -/
theorem jointRow_of_block (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (groups n T : Nat) :
    let fixed := ppAll segs h groups
    let x := bodyRow b (segSpecsOf H b) segs h n
    let seen := earlierDelete (segSpecsOf H b) h fixed n
    let src := CompactLane3Operands.laneScalars
      (scalarRow (wideTrace H b h pl ld sel rest wired fixed pub T) n)
      (CompactLane3Operands.grossAt (CompactLane3Operands.releaseStart H b) gross (n / h))
    ∃ r : Nat → K, JointRow r (fun j => (fixed n j : K)) (fun j => (pub j : K)) x seen ∧
      ((∀ i, ¬CompactLane3.wanted x i) → ∀ j, j < 24 → r (3623+j) = 0) ∧
      ((∀ i, ¬CompactLane4.wanted x i) → ∀ j, j < 24 → r (3647+j) = 0) ∧
      ((∀ i, ¬wanted x seen i) → ∀ j, j < 24 → r (3671+j) = 0) ∧
      (∀ j, ¬written j → ¬CompactLane4.written j → ¬CompactLane3.writtenColumns j → r j = src j) := by
  obtain ⟨mid,g,i3,i4,frame⟩ := CompactLane4.jointRow_of_block H b h pl ld sel rest wired pub gross
    hs hcb hh fits groups n T
  have d := digest_of_block H b h pl ld sel rest wired pub hs hcb hh fits groups n T
  have dm := (frame 433 (by unfold CompactLane4.written; decide)
    (by unfold CompactLane3.writtenColumns; decide)).trans d
  obtain ⟨r,g5,b5,r5,i5,keep⟩ := extendRow g.requests3 g.selectors dm
  exact ⟨r,⟨preserve_joint34 g (fun j hj => keep j (by unfold written; omega)),(keep 433 (by unfold written; decide)).trans dm,g5,b5,r5⟩,
    fun off j hj => (keep _ (by unfold written; omega)).trans (i3 off j hj),
    fun off j hj => (keep _ (by unfold written; omega)).trans (i4 off j hj),
    i5,fun j a b c => (keep j a).trans (frame j b c)⟩

/-- An active lane-5 site computes the wide site's permutation; a bridge reuses lane 3's leaf. -/
theorem active_agrees_with_wide (g : JointRow r pp pi x seen)
    (hi : wanted x seen i) (wide : Nat → K)
    (scalar : ∀ j, j < 1903 → r j = wide (wideColumn j))
    (leaf : i = .bridge → RawPermBlock wide 576
      (CompactLane3Operands.operand (fun j => wide (wideColumn j)) pp pi .leaf))
    (wb : RawPermBlock wide (wideBase i) (operand (CompactLane4.wideReads wide) i))
    (d : Nat) (hd : d < 215) : r (2978+d) = wide (wideBase i+d) := by
  have same := operand_congr (t := CompactLane4.wideReads wide) i
    (fun j hj => by simpa [CompactLane4.wideReads,hj] using scalar j hj) (by
      rintro rfl j lo up
      have hw := CompactLane3Operands.active_agrees_with_wide g.requests3 g.selectors g.block3
        g.routes3 (show CompactLane3.wanted x .leaf from bridge_leaf hi) wide scalar (leaf rfl)
        (j-2548) (by omega)
      simpa [CompactLane4.wideReads, show ¬j < 1903 by omega, show 2548+(j-2548)=j by omega,
        CompactLane3Operands.wideBase] using hw)
  have bp := Specie.Block.CompactChangeWord.withInput (Specie.Gen.GenPermConnect.raw_to_perm g.block5)
    (y := operand r i) (by
      intro j hj
      have eq := g.routes5 i j hj
      simpa [flag_eq g.requests5 g.selectors g.digest, bit, hi, sub_eq_zero] using eq)
  have h1 := permBlock_eq_cellsOf bp (2978+d) (by omega) (by omega)
  have h2 := permBlock_eq_cellsOf (Specie.Gen.GenPermConnect.raw_to_perm wb) (wideBase i+d) (by omega) (by omega)
  rw [h1,h2]
  simp [cellsOf,same]

end Specie.Block.CompactLane5
