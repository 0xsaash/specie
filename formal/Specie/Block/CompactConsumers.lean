import Specie.Block.CompactLane7

/-!
Transports the retained equations that read shared permutation cells in the compact trace.
In the compact layout several logical permutation sites share physical permutation blocks; each
consumer (salt, release, fee, owner/message digests, key and lock folds, and so on) reads one
output limb from its producer's block. These proofs show every such consumer evaluates exactly
as if it read the permutation of its own site's logical operands, and, on aligned inputs, the
output of the original wide-trace site. The Rust comparison checks each evaluation clause
against the emitted equation for every limb, after identifying its producer in the wide AIR.
-/

namespace Specie.Block.CompactConsumers

open Specie.Poseidon2 Specie.Machines.PermComplete Specie.Gen.GenPermRaw

inductive Family where
  | salt0 | salt1 | release | executionFold | bridgeFold | lockFold | keyFold
  | feeAdvance | feeFinal | owner | message | spendDigest | change | expand | messageFold
  deriving DecidableEq

inductive Producer where
  | lane3 (i : CompactLane3.Site)
  | lane4 (i : CompactLane4.Site)
  | lane5 (i : CompactLane5.Site)
  | lane6 (i : CompactLane6.Site)
  | change

def producer : Family → Producer
  | .salt0 => .lane3 .salt0
  | .salt1 => .lane3 .salt1
  | .release => .lane6 .release
  | .executionFold => .lane4 .digest
  | .bridgeFold => .lane5 .bridge
  | .lockFold => .lane3 .extra
  | .keyFold => .lane6 .key
  | .feeAdvance => .lane3 .fee
  | .feeFinal => .lane3 .fee
  | .owner => .lane3 .owner
  | .message => .lane4 .message
  | .spendDigest => .lane5 .digest
  | .change => .change
  | .expand => .lane3 .expand
  | .messageFold => .lane4 .wordFold

def base : Producer → Nat
  | .lane3 _ => 2548
  | .lane4 _ => 2763
  | .lane5 _ => 2978
  | .lane6 _ => 3193
  | .change => 3408

def flag : Producer → Nat
  | .lane3 i => CompactLane3.flag i
  | .lane4 i => CompactLane4.flag i
  | .lane5 i => CompactLane5.flag i
  | .lane6 i => CompactLane6.flag i
  | .change => 3756

def operand (r pp pi : Nat → K) : Producer → St
  | .lane3 i => CompactLane3Operands.operand r pp pi i
  | .lane4 i => CompactLane4.operand r i
  | .lane5 i => CompactLane5.operand r i
  | .lane6 i => CompactLane6.operand r i
  | .change => CompactLane7.operand r

def guard (r pp pn : Nat → K) : Family → K
  | .salt0 => pp 6 * pp 1
  | .salt1 => r 739
  | .release => r 720
  | .executionFold => ((pp 1 - pp 32) - r 739) * r 373
  | .bridgeFold => pp 1 * ((r 719 + r 720) + r 721)
  | .lockFold => r 724
  | .keyFold => (r 719 * ((pp 0 + pp 1) + pn 3)) + (r 721 * pp 0)
  | .feeAdvance => r 383
  | .feeFinal => r 383
  | .owner => r 376 * r 373
  | .message => r 376 * r 373
  | .spendDigest => r 433
  | .change => (r 433 - r 724) * r 435
  | .expand => r 448 * pp 33
  | .messageFold => r 448 * pp 34

theorem request_of_gates (g3 : CompactLane3.RequestGates r pp) (g4 : CompactLane4.RequestGates r pp)
    (g5 : CompactLane5.RequestGates r pp) (g6 : CompactLane6.RequestGates r pp pn)
    (change : r 3756 = (r 433 - r 724) * r 435) (f : Family) :
    r (flag (producer f)) = guard r pp pn f := by
  cases f
  · exact sub_eq_zero.mp g3.salt0
  · exact sub_eq_zero.mp g3.salt1
  · exact sub_eq_zero.mp g6.release
  · exact sub_eq_zero.mp g4.digest
  · exact sub_eq_zero.mp g5.bridge
  · exact sub_eq_zero.mp g3.extra
  · exact sub_eq_zero.mp g6.key
  · exact sub_eq_zero.mp g3.fee
  · exact sub_eq_zero.mp g3.fee
  · exact sub_eq_zero.mp g3.owner
  · exact sub_eq_zero.mp g4.message
  · exact sub_eq_zero.mp g5.digest
  · exact change
  · exact sub_eq_zero.mp g3.expand
  · exact sub_eq_zero.mp g4.wordFold

/-- A retained assertion with one output limb substituted; all other cells keep their values. -/
def eval (r n pp pn pi : Nat → K) (transition last word : K) (i : Nat) : Family → K
  | .salt0 => ((pp 6 * pp 1) * (r (12 + i) - word))
  | .salt1 => (r 739 * (r (12 + i) - word))
  | .release => (r (158 + i) - (((r 720 * word) + ((r 719 + r 721) * r (48 + i))) + (((1 - r 720) - (r 719 + r 721)) * r (2094 + i))))
  | .executionFold => (transition * ((((pp 1 - pp 32) - r 739) * r 373) * (n (146 + i) - word)))
  | .bridgeFold => (transition * ((pp 1 * ((r 719 + r 720) + r 721)) * (n (726 + i) - word)))
  | .lockFold => (transition * (r 724 * (n (257 + i) - word)))
  | .keyFold => (transition * (((r 719 * ((pp 0 + pp 1) + pn 3)) + (r 721 * pp 0)) * (n (269 + i) - word)))
  | .feeAdvance => (transition * ((r 383 * r 373) * (n (295 + i) - word)))
  | .feeFinal => (last * (((r 383 * word) + ((1 - r 383) * r (295 + i))) - pi (94 + i)))
  | .owner => (transition * ((r 376 * r 373) * (n (218 + i) - word)))
  | .message => (transition * ((r 376 * r 373) * (n (242 + i) - word)))
  | .spendDigest => (transition * (r 433 * (n (409 + i) - word)))
  | .change => (((r 433 - r 724) * r 435) * (r (421 + i) - word))
  | .expand => ((r 448 * pp 33) * (r (449 + i) - word))
  | .messageFold => (transition * ((r 448 * pp 34) * (n (496 + i) - word)))

/-- An idle site's output may be anything; an enabled site needs only that one limb identified. -/
theorem eval_congr_of_request
    (f : Family) (n : Nat → K) (transition last a b : K) (i : Nat)
    (req : r (flag (producer f)) = guard r pp pn f)
    (same : r (flag (producer f)) ≠ 0 → a = b) :
    eval r n pp pn pi transition last a i f = eval r n pp pn pi transition last b i f := by
  by_cases off : r (flag (producer f)) = 0
  · have h := req.symm.trans off
    cases f <;> simp only [guard] at h <;> simp [eval,h]
  · rw [same off]

theorem eval_congr (g : CompactLane7.JointRow r pp pn pi x live seen more)
    (f : Family) (n : Nat → K) (transition last a b : K) (i : Nat)
    (same : r (flag (producer f)) ≠ 0 → a = b) :
    eval r n pp pn pi transition last a i f = eval r n pp pn pi transition last b i f :=
  eval_congr_of_request f n transition last a b i (request_of_gates g.lanes345.requests3 g.lanes345.requests4
    g.lanes345.requests5 g.requests6 (g.sharedRequest.trans (sub_eq_zero.mp g.requests6.tag)) f) same

theorem selected_cell (raw : RawPermBlock r off (fun j => r (start+j)))
    (route : ∀ j, j < 24 → q * (r (start+j) - u j) = 0) (on : q ≠ 0)
    (k : Nat) (hk : k < 215) : r (off+k) = cellAt u k := by
  let _ : Fact (Nat.Prime Specie.Poseidon2.p) := ⟨Specie.Machines.MsgLane.koala_prime⟩
  have b := CompactChangeWord.withInput (Specie.Gen.GenPermConnect.raw_to_perm raw) (y := u)
    (fun j hj => sub_eq_zero.mp ((mul_eq_zero.mp (route j hj)).resolve_left on))
  simpa only [cellsOf,Nat.add_sub_cancel_left] using permBlock_eq_cellsOf b (off+k) (by omega) (by omega)

private theorem active_cell (g : CompactLane7.JointRow r pp pn pi x live seen more)
    (s : Producer) (on : r (flag s) ≠ 0) (k : Nat) (hk : k < 215) :
    r (base s+k) = cellAt (operand r pp pi s) k := by
  cases s with
  | lane3 s => exact selected_cell g.lanes345.block3 (g.lanes345.routes3 s) on k hk
  | lane4 s => exact selected_cell g.lanes345.block4 (g.lanes345.routes4 s) on k hk
  | lane5 s => exact selected_cell g.lanes345.block5 (g.lanes345.routes5 s) on k hk
  | lane6 s => exact selected_cell g.block6 (g.routes6 s) on k hk
  | change => exact selected_cell g.block7 g.routes7 on k hk

/-- Each consumer evaluates as if it read the permutation of its site's logical operands. -/
theorem transport (g : CompactLane7.JointRow r pp pn pi x live seen more)
    (f : Family) (n : Nat → K) (transition last : K) (i : Nat) (hi : i < 24) :
    let s := producer f
    eval r n pp pn pi transition last (r (base s + (191+i))) i f =
      eval r n pp pn pi transition last (cellAt (operand r pp pi s) (191+i)) i f := by
  exact eval_congr g f n transition last _ _ i (fun on => active_cell g _ on _ (by omega))


def wideBase : Producer → Nat
  | .lane3 s => CompactLane3Operands.wideBase s
  | .lane4 s => CompactLane4.wideBase s
  | .lane5 s => CompactLane5.wideBase s
  | .lane6 s => CompactLane6.wideBase s
  | .change => 3216

def wideOperand (wide pp pi : Nat → K) : Producer → St
  | .lane3 s => CompactLane3Operands.operand (fun j => wide (CompactLane3Witness.wideColumn j)) pp pi s
  | .lane4 s => CompactLane4.operand (CompactLane4.wideReads wide) s
  | .lane5 s => CompactLane5.operand (CompactLane4.wideReads wide) s
  | .lane6 s => CompactLane6.operand (CompactLane6.wideReads wide) s
  | .change => fun j => if j < 12 then wide (5742+j) else wide j

private theorem enabled_of_bit {q : K} {h : Prop} (hq : q = CompactLane3.bit h) (on : q ≠ 0) : h := by
  by_contra off
  exact on (by simp [hq,CompactLane3.bit,off])

private theorem active_wide (g : CompactLane7.JointRow r pp pn pi x live seen more) (hh : 6 ≤ x.height)
    (wide : Nat → K) (scalar : ∀ j, j < 1903 → r j = wide (CompactLane3Witness.wideColumn j))
    (po : RawPermBlock wide 72 (fun j => wide (0+j)))
    (blocks : ∀ s, RawPermBlock wide (wideBase s) (wideOperand wide pp pi s))
    (s : Producer) (on : r (flag s) ≠ 0) (k : Nat) (hk : k < 215) :
    r (base s + k) = wide (wideBase s + k) := by
  have g5 := g.lanes345
  cases s with
  | lane3 s =>
    have active := enabled_of_bit (CompactLane3.request_eq g5.requests3 g5.selectors s) on
    exact CompactLane3Operands.active_agrees_with_wide g5.requests3 g5.selectors g5.block3 g5.routes3
      active wide scalar (blocks (.lane3 s)) k hk
  | lane4 s =>
    have active := enabled_of_bit (CompactLane4.flag_eq g5.requests4 g5.selectors g5.window s) on
    exact CompactLane4.active_agrees_with_wide g5.toJointRow active wide scalar
      (fun _ => blocks (.lane3 .leaf)) (blocks (.lane4 s)) k hk
  | lane5 s =>
    have active := enabled_of_bit (CompactLane5.flag_eq g5.requests5 g5.selectors g5.digest s) on
    exact CompactLane5.active_agrees_with_wide g5 active wide scalar
      (fun _ => blocks (.lane3 .leaf)) (blocks (.lane5 s)) k hk
  | lane6 s =>
    have active := enabled_of_bit (CompactLane6.flag_eq g.requests6 g5.selectors hh g.schedule6 s) on
    exact CompactLane6.active_agrees_with_wide g.requests6 g5.selectors hh g.schedule6 g.block6
      g.routes6 g.dedicated active wide scalar (fun _ => po) (blocks (.lane6 s)) k hk
  | change =>
    exact CompactLane7.active_agrees_with_wide g (enabled_of_bit (CompactLane7.flag_eq g) on)
      wide (fun j hj => scalar j (by omega)) (blocks (.lane6 .tag)) (blocks .change) k hk

/-- On aligned scalar inputs, a compact consumer reads the original wide site's output. -/
theorem transport_wide (g : CompactLane7.JointRow r pp pn pi x live seen more) (hh : 6 ≤ x.height)
    (wide : Nat → K) (scalar : ∀ j, j < 1903 → r j = wide (CompactLane3Witness.wideColumn j))
    (po : RawPermBlock wide 72 (fun j => wide (0+j)))
    (blocks : ∀ s, RawPermBlock wide (wideBase s) (wideOperand wide pp pi s))
    (f : Family) (n : Nat → K) (transition last : K) (i : Nat) (hi : i < 24) :
    let s := producer f
    eval r n pp pn pi transition last (r (base s + (191+i))) i f =
      eval r n pp pn pi transition last (wide (wideBase s + (191+i))) i f :=
  eval_congr g f n transition last _ _ i (fun on =>
    active_wide g hh wide scalar po blocks _ on _ (by omega))

end Specie.Block.CompactConsumers
