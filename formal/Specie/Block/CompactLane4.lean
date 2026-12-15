import Specie.Block.CompactLane3Operands

/-!
Compact block AIR, lane 4: a second permutation lane sharing rows with lane 3.
Lane 4 consumes one of three operands: the operation leaf produced by lane 3 (the digest site),
the owner/message input, or one word of the transaction-message fold. Proves that at most one
site is requested per row, that lane 4 can be added to a row on which lane 3 already set the
shared digest request, and that both lanes' equations hold together on every block and padding
row of the constructed trace, with each operand agreeing with the wide witness.
-/

namespace Specie.Block.CompactLane4

open Specie.Poseidon2 Specie.Gen.GenPermRaw Specie.Machines.PermComplete
open Specie.Block.CompactLane3 (Row Selectors bit seedSegment)

inductive Site where
  | digest | message | wordFold
  deriving DecidableEq

def wideBase : Site → Nat
  | .digest => 791
  | .message => 1544
  | .wordFold => 3733

def flag : Site → Nat
  | .digest => 3747
  | .message => 3753
  | .wordFold => 3758

def foldWindow (x : Row) : Prop := 19 ≤ x.height ∧ 2 ≤ x.pos ∧ x.pos < 18

def wanted (x : Row) : Site → Prop
  | .digest => CompactLane3.wanted x .leaf
  | .message => CompactLane3.wanted x .owner
  | .wordFold => seedSegment x ∧ foldWindow x

private theorem exclusive (x : Row) {i j : Site} (hi : wanted x i) (hj : wanted x j) : i = j := by
  cases i <;> cases j <;> first | rfl | (simp only [wanted, CompactLane3.wanted, foldWindow] at hi hj; omega)

structure RequestGates (r pp : Nat → K) : Prop where
  digest : (r 3747 - (((pp 1 - pp 32) - r 739) * r 373)) = 0
  message : (r 3753 - (r 376 * r 373)) = 0
  wordFold : (r 3758 - (r 448 * pp 34)) = 0

def operand (r : Nat → K) : Site → St
  | .digest, 0 => r 146
  | .digest, 1 => r 147
  | .digest, 2 => r 148
  | .digest, 3 => r 149
  | .digest, 4 => r 150
  | .digest, 5 => r 151
  | .digest, 6 => r 152
  | .digest, 7 => r 153
  | .digest, 8 => r 154
  | .digest, 9 => r 155
  | .digest, 10 => r 156
  | .digest, 11 => r 157
  | .digest, 12 => r 2739
  | .digest, 13 => r 2740
  | .digest, 14 => r 2741
  | .digest, 15 => r 2742
  | .digest, 16 => r 2743
  | .digest, 17 => r 2744
  | .digest, 18 => r 2745
  | .digest, 19 => r 2746
  | .digest, 20 => r 2747
  | .digest, 21 => r 2748
  | .digest, 22 => r 2749
  | .digest, 23 => r 2750
  | .message, 0 => r 242
  | .message, 1 => r 243
  | .message, 2 => r 244
  | .message, 3 => r 245
  | .message, 4 => r 246
  | .message, 5 => r 247
  | .message, 6 => r 248
  | .message, 7 => r 249
  | .message, 8 => r 250
  | .message, 9 => r 251
  | .message, 10 => r 252
  | .message, 11 => r 253
  | .message, 12 => r 230
  | .message, 13 => r 231
  | .message, 14 => r 232
  | .message, 15 => r 233
  | .message, 16 => r 234
  | .message, 17 => r 235
  | .message, 18 => r 236
  | .message, 19 => r 237
  | .message, 20 => r 238
  | .message, 21 => r 239
  | .message, 22 => r 240
  | .message, 23 => r 241
  | .wordFold, 0 => r 496
  | .wordFold, 1 => r 497
  | .wordFold, 2 => r 498
  | .wordFold, 3 => r 499
  | .wordFold, 4 => r 500
  | .wordFold, 5 => r 501
  | .wordFold, 6 => r 502
  | .wordFold, 7 => r 503
  | .wordFold, 8 => r 504
  | .wordFold, 9 => r 505
  | .wordFold, 10 => r 506
  | .wordFold, 11 => r 507
  | .wordFold, 12 => r 465 + 2 * r 466 + 4 * r 467 + 8 * r 468 + 16 * r 469 + 32 * r 470 + 64 * r 471 + 128 * r 472 + 256 * r 473 + 512 * r 474 + 1024 * r 475 + 2048 * r 476 + 4096 * r 477 + 8192 * r 478 + 16384 * r 479 + 32768 * r 480
  | _, _ => 0

def Routes (r : Nat → K) : Prop :=
  ∀ i j, j < 24 → r (flag i) * (r (3647 + j) - operand r i j) = 0

theorem flag_eq (g : RequestGates r pp) (s : Selectors r pp x)
    (win : pp 34 = bit (foldWindow x)) (i : Site) : r (flag i) = bit (wanted x i) := by
  classical
  cases i with
  | digest =>
    rw [flag, sub_eq_zero.mp g.digest, s.secondRow, s.firstAt1, s.secondAt1, s.active]
    cases he : x.segment <;> by_cases hp : x.pos = 1 <;> simp [wanted, CompactLane3.wanted, bit, he, hp]
  | message =>
    rw [flag, sub_eq_zero.mp g.message, s.deleteAt0, s.active]
    cases he : x.segment <;> simp [wanted, CompactLane3.wanted, bit, he]
  | wordFold =>
    rw [flag, sub_eq_zero.mp g.wordFold, s.seed, win]
    by_cases h : seedSegment x <;> simp [wanted, bit, h]

def count (r : Nat → K) : K := r 3747 + r 3753 + r 3758

theorem count_boolean (g : RequestGates r pp) (s : Selectors r pp x)
    (win : pp 34 = bit (foldWindow x)) : count r * (count r - 1) = 0 := by
  classical
  change (r (flag .digest) + r (flag .message) + r (flag .wordFold)) * _ = 0
  unfold count
  change _ * ((r (flag .digest) + r (flag .message) + r (flag .wordFold)) - 1) = 0
  simp only [flag_eq g s win]
  by_cases a : wanted x .digest <;> by_cases b : wanted x .message <;> by_cases c : wanted x .wordFold <;>
    simp [bit,a,b,c]
  all_goals first | cases exclusive x a b | cases exclusive x a c | cases exclusive x b c

/-- Operands agree when scalars agree; only the digest also reads lane 3's twelve leaf output cells. -/
theorem operand_congr {r t : Nat → K} (i : Site)
    (scalar : ∀ j, j < 1903 → r j = t j)
    (leaf : i = .digest → ∀ j, 2739 ≤ j → j < 2751 → r j = t j) :
    operand r i = operand t i := by
  funext j
  unfold operand
  split <;> first | rfl | simp (disch := decide) only [scalar,leaf]

def written (j : Nat) : Prop :=
  (2763 ≤ j ∧ j < 2978) ∨ (3647 ≤ j ∧ j < 3671) ∨ j = 3753 ∨ j = 3758

private def flagged (src pp : Nat → K) (j : Nat) : K :=
  if j = 3753 then src 376 * src 373 else if j = 3758 then src 448 * pp 34 else src j

private def install (f : Nat → K) (input : St) (j : Nat) : K :=
  if 2763 ≤ j ∧ j < 2978 then cellsOf input 2763 j else
  if 3647 ≤ j ∧ j < 3671 then input (j-3647) else f j

private theorem install_input (f : Nat → K) (input : St) (j : Nat) (hj : j < 24) :
    install f input (3647+j) = input j := by
  simp [install, show ¬(2763 ≤ 3647+j ∧ 3647+j < 2978) by omega,
    show 3647 ≤ 3647+j ∧ 3647+j < 3671 by omega]

private theorem install_frame (src pp : Nat → K) (input : St) (j : Nat) (hj : ¬written j) :
    install (flagged src pp) input j = src j := by
  simp only [written, not_or] at hj
  simp [install,flagged,hj.1,hj.2.1,hj.2.2.1,hj.2.2.2]

private theorem install_block (f : Nat → K) (input : St) :
    RawPermBlock (install f input) 2763 (fun j => install f input (3647+j)) := by
  apply Specie.Block.PermRawComplete.perm_to_raw
  apply Specie.Block.CompactChangeWord.withInput (x := input)
  · apply permBlock_congr _ (permBlock_cellsOf input 2763)
    intro j lo hi; simp [install,lo,hi]
  · intro j hj; exact (install_input f input j hj).symm

private theorem install_requests (g : CompactLane3.RequestGates src pp) (input : St) :
    RequestGates (install (flagged src pp) input) pp := ⟨g.normalFold,sub_self _,sub_self _⟩

private theorem transport_selectors (s : Selectors src pp x) (eq : ∀ j, j < 1903 → r j = src j) :
    Selectors r pp x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := s
  constructor <;> first | assumption | rwa [eq _ (by decide)]

private noncomputable def chosen (x : Row) (src : Nat → K) : St := by
  classical
  exact if h : ∃ i, wanted x i then operand src h.choose else fun _ => 0

private theorem chosen_on (hi : wanted x i) (src : Nat → K) : chosen x src = operand src i := by
  classical
  have hex : ∃ t, wanted x t := ⟨i,hi⟩
  simp [chosen,hex,exclusive x hex.choose_spec hi]

private theorem chosen_idle (off : ∀ i, ¬wanted x i) (src : Nat → K) : chosen x src = fun _ => 0 := by
  classical
  unfold chosen
  exact dite_eq_right (show ¬∃ i, wanted x i from fun ⟨i,hi⟩ => off i hi)

/-- Adds lane 4 to a row on which lane 3 has already set the shared digest request. -/
theorem extendRow (g : CompactLane3.RequestGates src pp) (s : Selectors src pp x)
    (win : pp 34 = bit (foldWindow x)) :
    ∃ r : Nat → K, RequestGates r pp ∧ RawPermBlock r 2763 (fun j => r (3647+j)) ∧ Routes r ∧
      ((∀ i, ¬wanted x i) → ∀ j, j < 24 → r (3647+j) = 0) ∧
      (∀ j, ¬written j → r j = src j) := by
  classical
  let input := chosen x src
  let r := install (flagged src pp) input
  have keep := install_frame src pp input
  have gr : RequestGates r pp := install_requests g input
  have sr : Selectors r pp x := transport_selectors s (fun j hj => keep j (by unfold written; omega))
  refine ⟨r,gr,install_block _ input,?_,?_,keep⟩
  · intro i j hj
    have inputs : operand r i = operand src i := by
      apply operand_congr <;> intros <;> apply keep <;> unfold written <;> omega
    have ir : r (3647+j) = input j := install_input _ input j hj
    rw [flag_eq gr sr win, ir, inputs]
    by_cases h : wanted x i
    · rw [show input = operand src i from chosen_on h src, sub_self, mul_zero]
    · simp [bit,h]
  · exact fun off j hj => (install_input _ input j hj).trans (congrFun (chosen_idle off src) j)

/-- Both lanes' equations on one compact row. -/
structure JointRow (r pp pi : Nat → K) (x : Row) : Prop where
  selectors : Selectors r pp x
  window : pp 34 = bit (foldWindow x)
  requests3 : CompactLane3.RequestGates r pp
  block3 : RawPermBlock r 2548 (fun j => r (3623+j))
  routes3 : CompactLane3Operands.Routes r pp pi
  requests4 : RequestGates r pp
  block4 : RawPermBlock r 2763 (fun j => r (3647+j))
  routes4 : Routes r

theorem jointRow_of_selectors (s : Selectors src pp x) (hh : 6 ≤ x.height)
    (win : pp 34 = bit (foldWindow x)) (pi : Nat → K) :
    ∃ r : Nat → K, JointRow r pp pi x ∧
      ((∀ i, ¬CompactLane3.wanted x i) → ∀ j, j < 24 → r (3623+j) = 0) ∧
      ((∀ i, ¬wanted x i) → ∀ j, j < 24 → r (3647+j) = 0) ∧
      (∀ j, ¬written j → ¬CompactLane3.writtenColumns j → r j = src j) := by
  obtain ⟨mid,g,b,route,_,idle,keep⟩ := CompactLane3Operands.row_of_selectors s hh pi
  have sm : Selectors mid pp x := transport_selectors s (fun j hj => keep j (by
    simp only [CompactLane3.writtenColumns,List.mem_cons,List.not_mem_nil,or_false]; omega))
  obtain ⟨r,g4,b4,route4,idle4,frame⟩ := extendRow g sm win
  have unchanged (j : Nat) (hj : j < 2763 ∨ (3623 ≤ j ∧ j < 3647) ∨
      (3743 ≤ j ∧ j < 3753) ∨ (3754 ≤ j ∧ j < 3758)) : r j = mid j := by
    apply frame; unfold written; omega
  have sr : Selectors r pp x := transport_selectors sm (fun j hj => unchanged j (by omega))
  have gr : CompactLane3.RequestGates r pp := by
    obtain ⟨_,_,_,_,_,_,_,_,_⟩ := g
    constructor <;> simp (disch := decide) only [unchanged] <;> assumption
  have ir (j : Nat) (hj : j < 24) : r (3623+j) = mid (3623+j) := unchanged _ (by omega)
  have br := permBlock_congr (fun j lo hi => unchanged j (by omega)) (Specie.Gen.GenPermConnect.raw_to_perm b)
  refine ⟨r, ⟨sr, win, gr, Specie.Block.PermRawComplete.perm_to_raw
    (Specie.Block.CompactChangeWord.withInput br (fun j hj => (ir j hj).symm)), ?_, g4, b4, route4⟩,
    fun off j hj => (ir j hj).trans (idle off j hj), idle4, fun j a c => (frame j a).trans (keep j c)⟩
  intro i j hj
  have hf : r (CompactLane3.flag i) = mid (CompactLane3.flag i) := by cases i <;> apply unchanged <;> decide
  rw [hf, ir j hj, CompactLane3Operands.operand_congr pp pi (fun k hk => unchanged k (by omega)) i]
  exact route i j hj

open Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Machines.LayoutJoint
open Specie.Gen.WitnessBool CompactLane3Witness

/-- Two-lane rows on every block and padding row, keeping all lane-3 K=32 witness scalars. -/
theorem jointRow_of_block (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (groups n T : Nat) :
    let fixed := ppAll segs h groups
    let x := bodyRow b (segSpecsOf H b) segs h n
    let src := CompactLane3Operands.laneScalars
      (scalarRow (wideTrace H b h pl ld sel rest wired fixed pub T) n)
      (CompactLane3Operands.grossAt (CompactLane3Operands.releaseStart H b) gross (n / h))
    ∃ r : Nat → K, JointRow r (fun j => (fixed n j : K)) (fun j => (pub j : K)) x ∧
      ((∀ i, ¬CompactLane3.wanted x i) → ∀ j, j < 24 → r (3623+j) = 0) ∧
      ((∀ i, ¬wanted x i) → ∀ j, j < 24 → r (3647+j) = 0) ∧
      (∀ j, ¬written j → ¬CompactLane3.writtenColumns j → r j = src j) := by
  have s := selectors_of_block H b h pl ld sel rest wired pub hs hcb hh fits groups n T
  refine jointRow_of_selectors ?_ hh ?_ _
  · exact ⟨s.first,s.secondRow,s.firstAt1,s.secondAt1,s.active,s.lock,s.release,s.register,
      s.extra,s.fee,s.deleteAt0,s.seed,s.expandAt2⟩
  · rw [(layout_ppAll segs h groups (by omega)).lfold]
    classical
    by_cases hn : n < segs*h <;> simp [foldWindow,bodyRow,bit,hn]

/-- Compact operands read on wide coordinates; only the digest reads the operation-leaf window. -/
def wideReads (wide : Nat → K) (j : Nat) : K :=
  if j < 1903 then wide (wideColumn j) else wide (576 + (j-2548))

/-- The digest operand agrees via lane 3's leaf proof; other sites need only shared scalars. -/
theorem active_agrees_with_wide (g : JointRow r pp pi x)
    (hi : wanted x i) (wide : Nat → K)
    (scalar : ∀ j, j < 1903 → r j = wide (wideColumn j))
    (leaf : i = .digest → RawPermBlock wide 576
      (CompactLane3Operands.operand (fun j => wide (wideColumn j)) pp pi .leaf))
    (wb : RawPermBlock wide (wideBase i) (operand (wideReads wide) i))
    (d : Nat) (hd : d < 215) : r (2763+d) = wide (wideBase i+d) := by
  have same := operand_congr (t := wideReads wide) i
    (fun j hj => by simpa [wideReads,hj] using scalar j hj) (by
      rintro rfl j lo up
      have hw := CompactLane3Operands.active_agrees_with_wide g.requests3 g.selectors g.block3
        g.routes3 (show CompactLane3.wanted x .leaf from hi) wide scalar (leaf rfl)
        (j-2548) (by omega)
      simpa [wideReads, show ¬j < 1903 by omega, show 2548+(j-2548)=j by omega,
        CompactLane3Operands.wideBase] using hw)
  have bp := Specie.Block.CompactChangeWord.withInput (Specie.Gen.GenPermConnect.raw_to_perm g.block4)
    (y := operand r i) (by
      intro j hj
      have eq := g.routes4 i j hj
      simpa [flag_eq g.requests4 g.selectors g.window, bit, hi, sub_eq_zero] using eq)
  have h1 := permBlock_eq_cellsOf bp (2763+d) (by omega) (by omega)
  have h2 := permBlock_eq_cellsOf (Specie.Gen.GenPermConnect.raw_to_perm wb) (wideBase i+d) (by omega) (by omega)
  rw [h1,h2]
  simp [cellsOf,same]

end Specie.Block.CompactLane4
