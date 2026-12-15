import Specie.Block.CompactDedicated

/-!
Scheduling and routing of the release pair, bridge key and change tag in shared lane 6 of the
compact layout. The bridge key reads the next fixed row cyclically, so the final physical row
wraps to row zero. Proves that a block's rows satisfy the lane-6 schedule and request gates,
that adding lane 6 preserves the first six lanes, that each block-witness row carries seven
physical lanes at once, and that an active site agrees with the corresponding wide-AIR site.
-/

namespace Specie.Block.CompactLane6

open Specie.Poseidon2 Specie.Gen.GenPermRaw Specie.Machines.PermComplete
open CompactLane3 (Row Selectors bit)
open Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Machines.LayoutJoint
open Specie.Gen.WitnessBool CompactLane3Witness
open Specie.Machines.ColBuilder (c2959 c3445 c3443 c4379)
open Specie.Machines.WitnessOf Specie.Machines.ConstructProbe

inductive Site where
  | release | key | tag
  deriving DecidableEq

def wideBase : Site → Nat
  | .release => 2443
  | .key => 2001
  | .tag => 5551

def flag : Site → Nat
  | .release => 3745
  | .key => 3750
  | .tag => 3755

def wanted (x : Row) (live : Prop) (seen more : Bool) : Site → Prop
  | .release => x.segment = .release
  | .key => (x.segment = .lock ∧ ((live ∧ x.pos = 0) ∨ x.pos = 1 ∨ (live ∧ x.pos+2 = x.height))) ∨
      (x.segment = .register ∧ live ∧ x.pos = 0)
  | .tag => x.pos = 1 ∧ x.segment = .output ∧ seen = true ∧ more = false

private theorem exclusive (x : Row) (live : Prop) (seen more : Bool) {i j : Site}
    (hi : wanted x live seen more i) (hj : wanted x live seen more j) : i = j := by
  cases i <;> cases j <;> first | rfl | (simp only [wanted] at hi hj; grind)

private theorem cast_bit (p : Prop) [Decidable p] :
    ((if p then 1 else 0 : Int) : K) = bit p := by by_cases hp : p <;> simp [bit,hp]

/-- The cyclic successor of the final row is row zero, whose last-row selector is zero. -/
theorem next_last (L : Specie.Layout.Layout segs h pp) (hh : 6 ≤ h)
    (room : segs*h ≤ T) (hn : n < T) :
    (pp ((n+1)%T) 3 : K) = bit (n < segs*h ∧ n%h+2 = h) := by
  rw [L.smlast,cast_bit]
  congr 1; apply propext
  have hr := Nat.mod_lt n (by omega : 0 < h)
  have succmod : (n+1)%h = if n%h+1 < h then n%h+1 else 0 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < h)]
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [show n%h+1 = h by omega, Nat.mod_self]
  have endmod : (segs*h)%h = 0 := Nat.mul_mod_left _ _
  by_cases wrap : n+1 = T
  · rw [wrap,Nat.mod_self,Nat.zero_mod]
    constructor
    · omega
    · rintro ⟨hl,hm⟩
      have e : n+1 = segs*h := by omega
      rw [← e,succmod,ite_eq_left (by omega)] at endmod
      omega
  · rw [Nat.mod_eq_of_lt (by omega : n+1 < T),succmod]
    split <;> constructor <;> intro a <;> try omega
    have e : n+1 ≠ segs*h := by
      intro eq; rw [← eq,succmod,ite_eq_left (by omega)] at endmod; omega
    omega

structure Schedule (r pp pn : Nat → K) (x : Row) (live : Prop) (seen more : Bool) : Prop where
  first : pp 0 = bit (live ∧ x.pos = 0)
  penultimate : pn 3 = bit (live ∧ x.pos+2 = x.height)
  tag : (r 433-r 724)*r 435 = bit (wanted x live seen more .tag)

private theorem tag_formula (x : Row) (live : Prop) (seen more : Bool)
    (free fixed : Nat → Nat → Int) (pub : Nat → Int) (n : Nat)
    (dig : (c3443 free fixed pub n : K) = bit (CompactLane5.wanted x seen .digest))
    (extra : (c4379 free fixed pub n : K) = bit (CompactLane3.wanted x .extra))
    (out : x.pos = 1 → (c2959 free fixed pub n : K) = bit (x.segment = .output))
    (next : (free n 2966 : K) = bit (more = true)) :
    ((c3443 free fixed pub n : K) - (c4379 free fixed pub n : K)) * (c3445 free fixed pub n : K) =
      bit (wanted x live seen more .tag) := by
  rw [c3445]; push_cast
  rw [dig,extra,next]
  by_cases hp : x.pos = 1
  · have off : ¬CompactLane3.wanted x .extra := by simp only [CompactLane3.wanted]; omega
    rw [out hp]
    cases he : x.segment <;> cases seen <;> cases more <;> simp [wanted,CompactLane5.wanted,bit,hp,he,off]
  · have e : CompactLane5.wanted x seen .digest ↔ CompactLane3.wanted x .extra := by simp [CompactLane5.wanted,hp]
    rw [propext e,sub_self,zero_mul]; simp [wanted,bit,hp]

private theorem out_at_one (x : Row) (free fixed : Nat → Nat → Int) (pub : Nat → Int) (n : Nat)
    (first : (fixed n 6 : K) = bit (x.segment = .firstCoinbase))
    (second : (fixed n 1 : K)*(free n 4608 : K) = bit (x.segment = .secondCoinbase ∧ x.pos = 1))
    (at1 : (fixed n 1 : K) = bit (x.pos = 1))
    (rel : (free n 4375 : K) = bit (x.segment = .release))
    (ins : (free n 2955 : K) = bit (CompactLane5.inserted x.segment))
    (hp : x.pos = 1) : (c2959 free fixed pub n : K) = bit (x.segment = .output) := by
  rw [at1] at second
  simp [bit,hp] at second
  rw [c2959]; push_cast
  rw [ins,first,second,rel]
  cases x.segment <;> simp [bit,CompactLane5.inserted]

set_option maxRecDepth 8192 in
private theorem readbacks (free fixed : Nat → Nat → Int) (pub : Nat → Int) (T n : Nat) :
    let r := scalarRow (traceOfFree T free fixed pub) n
    r 433 = (c3443 free fixed pub n : K) ∧ r 724 = (c4379 free fixed pub n : K) ∧
    r 435 = (c3445 free fixed pub n : K) ∧ r 739 = ((fixed n 1 * free n 4608 : Int) : K) ∧
    r 720 = (free n 4375 : K) := ⟨rfl,rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 8192 in
theorem schedule_of_block (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (groups n T : Nat)
    (room : segs*h ≤ T) (hn : n < T) :
    let fixed := ppAll segs h groups
    let ops := segSpecsOf H b
    Schedule (scalarRow (wideTrace H b h pl ld sel rest wired fixed pub T) n)
      (fun j => (fixed n j : K)) (fun j => (fixed ((n+1)%T) j : K))
      (bodyRow b ops segs h n) (n < segs*h) (CompactLane5.earlierDelete ops h fixed n) (hasNextAt ops h n) := by
  let ops := segSpecsOf H b
  let fixed := ppAll segs h groups
  let free := frOf (witOf (selDataOfBlock' H b h ops pl ld sel rest)) wired
  let x := bodyRow b ops segs h n
  have L := layout_ppAll segs h groups (by omega : 2 ≤ h)
  have s := selectors_of_block H b h pl ld sel rest wired pub hs hcb hh fits groups n T
  have d := CompactLane5.digest_of_block H b h pl ld sel rest wired pub hs hcb hh fits groups n T
  obtain ⟨rd,re,rt,rs,rr⟩ := readbacks free fixed pub T n
  constructor
  · rw [L.sc0,cast_bit]
    by_cases hl : n < segs*h <;> simp [bodyRow,hl]
  · rw [next_last L hh room hn]
    by_cases hl : n < segs*h <;> simp [bodyRow,hl]
  · rw [rd,re,rt]
    apply tag_formula _ _ _ _ _ _ _ _ (rd.symm.trans d) (re.symm.trans s.extra)
    · apply out_at_one _ _ _ _ _ s.first _ s.secondRow (rr.symm.trans s.release)
      · change ((if decide (otOf ops h n = some 1 ∨ otOf ops h n = some 4) = true then (1:Int) else 0 : Int) : K) = _
        rw [cast_bit,decide_eq_true_eq]
        exact congrArg bit (propext (CompactLane5.op_codes (n/h) b.coinbase.length (otOf ops h n)).2.symm)
      · rw [← Int.cast_mul]; exact rs.symm.trans s.secondAt1
    · change ((if hasNextAt ops h n = true then (1:Int) else 0 : Int) : K) = _
      exact cast_bit _

structure RequestGates (r pp pn : Nat → K) : Prop where
  release : (r 3745 - r 720) = 0
  key : (r 3750 - ((r 719 * ((pp 0 + pp 1) + pn 3)) + (r 721 * pp 0))) = 0
  tag : (r 3755 - ((r 433 - r 724) * r 435)) = 0

def operand (r : Nat → K) : Site → St
  | .release, 0 => r 2094
  | .release, 1 => r 2095
  | .release, 2 => r 2096
  | .release, 3 => r 2097
  | .release, 4 => r 2098
  | .release, 5 => r 2099
  | .release, 6 => r 2100
  | .release, 7 => r 2101
  | .release, 8 => r 2102
  | .release, 9 => r 2103
  | .release, 10 => r 2104
  | .release, 11 => r 2105
  | .release, 12 => r 281
  | .release, 13 => r 282
  | .release, 14 => r 283
  | .release, 15 => r 284
  | .release, 16 => r 285
  | .release, 17 => r 286
  | .release, 18 => r 287
  | .release, 19 => r 288
  | .release, 20 => r 289
  | .release, 21 => r 290
  | .release, 22 => r 291
  | .release, 23 => r 292
  | .key, 0 => r 269
  | .key, 1 => r 270
  | .key, 2 => r 271
  | .key, 3 => r 272
  | .key, 4 => r 273
  | .key, 5 => r 274
  | .key, 6 => r 275
  | .key, 7 => r 276
  | .key, 8 => r 277
  | .key, 9 => r 278
  | .key, 10 => r 279
  | .key, 11 => r 280
  | .key, 12 => r 1311
  | .key, 13 => r 1312
  | .key, 14 => r 1313
  | .key, 15 => r 1314
  | .key, 16 => r 1315
  | .key, 17 => r 1316
  | .key, 18 => r 1317
  | .key, 19 => r 1318
  | .key, 20 => r 1319
  | .key, 21 => r 1320
  | .key, 22 => r 1321
  | .key, 23 => r 1322
  | .tag, 0 => 1279349588
  | .tag, 12 => r 436
  | .tag, 13 => r 437
  | .tag, 14 => r 438
  | .tag, 15 => r 439
  | .tag, 16 => r 440
  | .tag, 17 => r 441
  | .tag, 18 => r 442
  | .tag, 19 => r 443
  | .tag, 20 => r 444
  | .tag, 21 => r 445
  | .tag, 22 => r 446
  | .tag, 23 => r 447
  | _, _ => 0

def Routes (r : Nat → K) : Prop :=
  ∀ i j, j < 24 → r (flag i) * (r (3695+j)-operand r i j) = 0

theorem flag_eq (g : RequestGates r pp pn) (sel : Selectors r pp x) (hh : 6 ≤ x.height)
    (s : Schedule r pp pn x live seen more) (i : Site) : r (flag i) = bit (wanted x live seen more i) := by
  classical
  cases i with
  | release => exact (sub_eq_zero.mp g.release).trans sel.release
  | tag => exact (sub_eq_zero.mp g.tag).trans s.tag
  | key =>
    rw [flag,sub_eq_zero.mp g.key,sel.lock,sel.register,s.first,sel.secondRow,s.penultimate]
    by_cases lk : x.segment = .lock
    · by_cases a : live ∧ x.pos = 0 <;> by_cases b : x.pos = 1 <;> by_cases c : live ∧ x.pos+2 = x.height <;>
        first | (exfalso; omega) | (simp [wanted,bit,lk,a,b,c]; all_goals omega)
    · by_cases reg : x.segment = .register <;> by_cases a : live ∧ x.pos = 0 <;>
        simp [wanted,bit,lk,reg,a]

theorem count_boolean (g : RequestGates r pp pn) (sel : Selectors r pp x) (hh : 6 ≤ x.height)
    (s : Schedule r pp pn x live seen more) :
    (r 3745 + r 3750 + r 3755) * ((r 3745 + r 3750 + r 3755)-1) = 0 := by
  change (r (flag .release)+r (flag .key)+r (flag .tag)) * ((r (flag .release)+r (flag .key)+r (flag .tag))-1) = 0
  simp only [flag_eq g sel hh s]
  by_cases a : wanted x live seen more .release <;> by_cases b : wanted x live seen more .key <;>
    by_cases c : wanted x live seen more .tag <;> simp [bit,a,b,c]
  all_goals first | cases exclusive x live seen more a b | cases exclusive x live seen more a c |
    cases exclusive x live seen more b c

theorem operand_congr {r t : Nat → K} (i : Site)
    (scalar : ∀ j, j < 1903 → r j = t j)
    (po : i = .release → ∀ j, 2094 ≤ j → j < 2106 → r j = t j) :
    operand r i = operand t i := by
  funext j
  unfold operand
  split <;> first | rfl | simp (disch := decide) only [scalar,po]

theorem release_routes (h : Routes r) : CompactDedicated.ReleaseRoutes r := by
  intro j hj
  have eq := h .release j hj
  interval_cases j <;> exact eq

def written (j : Nat) : Prop :=
  (3193 ≤ j ∧ j < 3408) ∨ (3695 ≤ j ∧ j < 3719) ∨ j = 3745 ∨ j = 3750 ∨ j = 3755

private def flagged (src pp pn : Nat → K) (j : Nat) : K :=
  if j = 3745 then src 720 else
  if j = 3750 then src 719 * ((pp 0 + pp 1) + pn 3) + src 721 * pp 0 else
  if j = 3755 then (src 433 - src 724) * src 435 else src j

private def install (f : Nat → K) (input : St) (j : Nat) : K :=
  if 3193 ≤ j ∧ j < 3408 then cellsOf input 3193 j else
  if 3695 ≤ j ∧ j < 3719 then input (j-3695) else f j

private theorem install_input (f : Nat → K) (input : St) (j : Nat) (hj : j < 24) :
    install f input (3695+j) = input j := by
  simp [install, show ¬(3193 ≤ 3695+j ∧ 3695+j < 3408) by omega,
    show 3695 ≤ 3695+j ∧ 3695+j < 3719 by omega]

private theorem install_frame (src pp pn : Nat → K) (input : St) (j : Nat) (hj : ¬written j) :
    install (flagged src pp pn) input j = src j := by
  simp only [written, not_or] at hj
  simp [install,flagged,hj.1,hj.2.1,hj.2.2.1,hj.2.2.2.1,hj.2.2.2.2]

private theorem install_block (f : Nat → K) (input : St) :
    RawPermBlock (install f input) 3193 (fun j => install f input (3695+j)) := by
  have cells (j : Nat) (lo : 3193 ≤ j) (hi : j < 3193+215) :
      install f input j = cellsOf input 3193 j :=
    ite_eq_left (show 3193 ≤ j ∧ j < 3408 from ⟨lo,hi⟩)
  have built := permBlock_congr cells (permBlock_cellsOf input 3193)
  exact PermRawComplete.perm_to_raw (CompactChangeWord.withInput built
    (y := fun j => install f input (3695+j)) (fun j hj => (install_input f input j hj).symm))

private theorem install_requests (src pp pn : Nat → K) (input : St) :
    RequestGates (install (flagged src pp pn) input) pp pn := by
  have keep := install_frame src pp pn input
  constructor <;> simp (disch := (unfold written; decide)) only [keep] <;> apply sub_self

private noncomputable def chosen (x : Row) (live : Prop) (seen more : Bool) (src : Nat → K) : St := by
  classical
  exact if h : ∃ i, wanted x live seen more i then operand src h.choose else fun _ => 0

private theorem chosen_on (hi : wanted x live seen more i) (src : Nat → K) : chosen x live seen more src = operand src i := by
  classical
  have hex : ∃ t, wanted x live seen more t := ⟨i,hi⟩
  simp [chosen,hex,exclusive x live seen more hex.choose_spec hi]

private theorem chosen_idle (off : ∀ i, ¬wanted x live seen more i) (src : Nat → K) : chosen x live seen more src = fun _ => 0 := by
  classical
  unfold chosen
  exact dite_eq_right (show ¬∃ i, wanted x live seen more i from fun ⟨i,hi⟩ => off i hi)

/-- A change confined to lane 6 or lane 7 preserves the first six lanes. -/
theorem preserve_prefix (g : CompactLane5.JointRow src pp pi x seen) (blocks : CompactDedicated.Blocks src)
    (eq : ∀ j, j < 3193 ∨ (3623 ≤ j ∧ j < 3695) ∨
      (3743 ≤ j ∧ j ≤ 3758 ∧ j ≠ 3745 ∧ j ≠ 3750 ∧ j ≠ 3755 ∧ j ≠ 3756) → r j = src j) :
    CompactLane5.JointRow r pp pi x seen ∧ CompactDedicated.Blocks r := by
  have scalar (j : Nat) (hj : j < 1903) := eq j (by omega)
  have g34 := CompactLane5.preserve_joint34 g.toJointRow (fun j hj => eq j (by omega))
  have g5 : CompactLane5.JointRow r pp pi x seen := by
    refine ⟨g34,(scalar _ (by decide)).trans g.digest,?_,?_,?_⟩
    · obtain ⟨_,_⟩ := g.requests5
      constructor <;> simp (disch := decide) only [eq] <;> assumption
    · apply CompactLane5.preserve_block g.block5 <;> intros <;> apply eq <;> omega
    · intro i j hj
      have hf : r (CompactLane5.flag i) = src (CompactLane5.flag i) := by cases i <;> apply eq <;> decide
      rw [hf,eq (3671+j) (by omega),CompactLane5.operand_congr i scalar (fun _ k _ _ => eq k (by omega))]
      exact g.routes5 i j hj
  have rb : CompactDedicated.Blocks r := by
    intro i
    apply CompactLane5.preserve_block (blocks i) <;> intro j <;> intros <;>
      cases i <;> apply eq <;> simp_all only [CompactDedicated.placement] <;> omega
  exact ⟨g5,rb⟩

/-- Extend a six-lane row to lane 6 using the preprocessed successor of that row. -/
theorem extendRow (g : CompactLane5.JointRow src pp pi x seen) (blocks : CompactDedicated.Blocks src)
    (s : Schedule src pp pn x live seen more) (hh : 6 ≤ x.height) :
    ∃ r : Nat → K, CompactLane5.JointRow r pp pi x seen ∧ CompactDedicated.Blocks r ∧
      Schedule r pp pn x live seen more ∧ RequestGates r pp pn ∧
      RawPermBlock r 3193 (fun j => r (3695+j)) ∧ Routes r ∧
      ((∀ i, ¬wanted x live seen more i) → ∀ j, j < 24 → r (3695+j) = 0) ∧
      (∀ j, ¬written j → r j = src j) := by
  classical
  let input := chosen x live seen more src
  let r := install (flagged src pp pn) input
  have keep := install_frame src pp pn input
  have eq (j : Nat) (hj : j < 3193 ∨ (3623 ≤ j ∧ j < 3695) ∨ (3743 ≤ j ∧ j ≠ 3745 ∧ j ≠ 3750 ∧ j ≠ 3755)) :
      r j = src j := keep j (by unfold written; omega)
  obtain ⟨g5,rb⟩ := preserve_prefix g blocks (fun j hj => eq j (by omega))
  have scalar (j : Nat) (hj : j < 1903) := eq j (by omega)
  have sr : Schedule r pp pn x live seen more := by
    refine ⟨s.first,s.penultimate,?_⟩
    simp (disch := decide) only [scalar]; exact s.tag
  have gr : RequestGates r pp pn := install_requests src pp pn input
  refine ⟨r,g5,rb,sr,gr,install_block _ input,?_,?_,keep⟩
  · intro i j hj
    have same := operand_congr i scalar (fun _ k _ _ => eq k (by omega))
    have ir : r (3695+j) = input j := install_input _ input j hj
    rw [flag_eq gr g5.selectors hh sr,ir,same]
    by_cases on : wanted x live seen more i
    · rw [show input = operand src i from chosen_on on src,sub_self,mul_zero]
    · simp [bit,on]
  · exact fun off j hj => (install_input _ input j hj).trans (congrFun (chosen_idle off src) j)

/-- Seven physical lanes hold on the same row of the block witness. -/
theorem jointRow_of_block (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (groups n T : Nat)
    (room : segs*h ≤ T) (hn : n < T) :
    let fixed := ppAll segs h groups
    let x := bodyRow b (segSpecsOf H b) segs h n
    let seen := CompactLane5.earlierDelete (segSpecsOf H b) h fixed n
    let more := hasNextAt (segSpecsOf H b) h n
    let pp := fun j => (fixed n j : K)
    let pn := fun j => (fixed ((n+1)%T) j : K)
    let src := CompactLane3Operands.laneScalars
      (scalarRow (wideTrace H b h pl ld sel rest wired fixed pub T) n)
      (CompactLane3Operands.grossAt (CompactLane3Operands.releaseStart H b) gross (n / h))
    ∃ r : Nat → K, CompactDedicated.Blocks r ∧ CompactLane5.JointRow r pp (fun j => (pub j : K)) x seen ∧
      Schedule r pp pn x (n < segs*h) seen more ∧ RequestGates r pp pn ∧
      RawPermBlock r 3193 (fun j => r (3695+j)) ∧ Routes r ∧
      ((∀ i, ¬wanted x (n < segs*h) seen more i) → ∀ j, j < 24 → r (3695+j) = 0) ∧
      ((∀ i, ¬CompactLane3.wanted x i) → ∀ j, j < 24 → r (3623+j) = 0) ∧
      ((∀ i, ¬CompactLane4.wanted x i) → ∀ j, j < 24 → r (3647+j) = 0) ∧
      ((∀ i, ¬CompactLane5.wanted x seen i) → ∀ j, j < 24 → r (3671+j) = 0) ∧
      (∀ j, ¬written j → (j < 1903 ∨ 2548 ≤ j) → ¬CompactLane5.written j → ¬CompactLane4.written j →
        ¬CompactLane3.writtenColumns j → r j = src j) := by
  obtain ⟨mid,b5,g5,i3,i4,i5,unchanged⟩ := CompactDedicated.jointRow_of_block H b h pl ld sel rest wired pub
    gross hs hcb hh fits groups n T
  have s := schedule_of_block H b h pl ld sel rest wired pub hs hcb hh fits groups n T room hn
  have scalar (j : Nat) (hj : j < 1753) := unchanged j (Or.inl (by omega))
    (by unfold CompactLane5.written; omega) (by unfold CompactLane4.written; omega)
    (by simp only [CompactLane3.writtenColumns,List.mem_cons,List.not_mem_nil,or_false]; omega)
  obtain ⟨r,g,b,sr,gr,br,route,idle,keep⟩ := extendRow g5 b5 (more := hasNextAt (segSpecsOf H b) h n)
    (live := n < segs*h) (pn := fun j => (ppAll segs h groups ((n+1)%T) j : K))
    ⟨s.first,s.penultimate,by simp (disch := decide) only [scalar]; exact s.tag⟩ hh
  exact ⟨r,b,g,sr,gr,br,route,idle,
    fun off j hj => (keep _ (by unfold written; omega)).trans (i3 off j hj),
    fun off j hj => (keep _ (by unfold written; omega)).trans (i4 off j hj),
    fun off j hj => (keep _ (by unfold written; omega)).trans (i5 off j hj),
    fun j a b c d e => (keep j a).trans (unchanged j b c d e)⟩

/-- Wide-AIR inputs of lane 6: the scalar inputs plus PO's final word for the release pair. -/
def wideReads (wide : Nat → K) (j : Nat) : K :=
  if j < 1903 then wide (wideColumn j) else wide (72+(j-1903))

theorem active_agrees_with_wide (g : RequestGates r pp pn) (sel : Selectors r pp x) (hh : 6 ≤ x.height)
    (s : Schedule r pp pn x live seen more) (b : RawPermBlock r 3193 (fun j => r (3695+j)))
    (route : Routes r) (dedicated : CompactDedicated.Blocks r) (on : wanted x live seen more i)
    (wide : Nat → K) (scalar : ∀ j, j < 1903 → r j = wide (wideColumn j))
    (po : i = .release → RawPermBlock wide 72 (fun j => wide (0+j)))
    (wb : RawPermBlock wide (wideBase i) (operand (wideReads wide) i))
    (d : Nat) (hd : d < 215) : r (3193+d) = wide (wideBase i+d) := by
  have same := operand_congr (t := wideReads wide) i
    (fun j hj => by simpa [wideReads,hj] using scalar j hj) (by
      rintro rfl j lo up
      have hw := CompactDedicated.agrees_with_wide dedicated .oldNode wide (fun k hk =>
        (scalar _ (by simp [CompactDedicated.placement]; omega)).trans
          (congrArg wide (CompactDedicated.input_column .oldNode k hk))) (po rfl) (j-1903) (by omega)
      simpa [wideReads,show ¬j < 1903 by omega,CompactDedicated.placement,
        show 1903+(j-1903)=j by omega] using hw)
  have bp := CompactChangeWord.withInput (Specie.Gen.GenPermConnect.raw_to_perm b) (y := operand r i) (by
    intro j hj
    have e := route i j hj
    simpa [flag_eq g sel hh s,bit,on,sub_eq_zero] using e)
  rw [permBlock_eq_cellsOf bp _ (by omega) (by omega),
    permBlock_eq_cellsOf (Specie.Gen.GenPermConnect.raw_to_perm wb) _ (by omega) (by omega)]
  simp [cellsOf,same]

end Specie.Block.CompactLane6
