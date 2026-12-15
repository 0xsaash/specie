import Specie.Block.CompactLane3Witness
import Specie.Machines.PermAgree

/-!
The seven logical inputs to shared permutation lane 3 of the compact layout, as expressions over
compact scalar, preprocessed and public columns. Proves that on an active site the routing
equations fix all 215 permutation cells from that row's inputs and agree with the corresponding
wide-AIR site, and that a block's rows, with per-release gross values indexed in release order,
satisfy the lane. A Rust wiring test recovers each expression independently from both AIRs and
checks this evaluator against the compact form.
-/

namespace Specie.Block.CompactLane3Operands

open Specie.Poseidon2 Specie.Gen.GenPermRaw Specie.Protocol
open Specie.Block.CompactLane3 Specie.Block.CompactLane3Witness
open Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Machines.LayoutJoint
open Specie.Machines.PermComplete Specie.Gen.WitnessBool

/-- Input element of a logical permutation; unlisted site and element pairs are zero. -/
def operand (r pp pi : Nat → K) : Site → St
  | .salt0, 0 => pi 118 + 65536 * pi 119
  | .salt1, 0 => pi 118 + 65536 * pi 119
  | .salt1, 12 => 1
  | .leaf, 0 => r 375 + 2 * r 389 + 3 * r 719 + 3 * r 720 + 5 * r 721 + r 738 + pp 6
  | .leaf, 1 => r 718
  | .leaf, 2 => r 1304
  | .leaf, 3 => r 1305
  | .leaf, 4 => r 1756
  | .leaf, 5 => r 1757
  | .leaf, 12 => r 158
  | .leaf, 13 => r 159
  | .leaf, 14 => r 160
  | .leaf, 15 => r 161
  | .leaf, 16 => r 162
  | .leaf, 17 => r 163
  | .leaf, 18 => r 164
  | .leaf, 19 => r 165
  | .leaf, 20 => r 166
  | .leaf, 21 => r 167
  | .leaf, 22 => r 168
  | .leaf, 23 => r 169
  | .extra, 0 => r 257
  | .extra, 1 => r 258
  | .extra, 2 => r 259
  | .extra, 3 => r 260
  | .extra, 4 => r 261
  | .extra, 5 => r 262
  | .extra, 6 => r 263
  | .extra, 7 => r 264
  | .extra, 8 => r 265
  | .extra, 9 => r 266
  | .extra, 10 => r 267
  | .extra, 11 => r 268
  | .extra, 12 => r 421
  | .extra, 13 => r 422
  | .extra, 14 => r 423
  | .extra, 15 => r 424
  | .extra, 16 => r 425
  | .extra, 17 => r 426
  | .extra, 18 => r 427
  | .extra, 19 => r 428
  | .extra, 20 => r 429
  | .extra, 21 => r 430
  | .extra, 22 => r 431
  | .extra, 23 => r 432
  | .fee, 0 => r 295
  | .fee, 1 => r 296
  | .fee, 2 => r 297
  | .fee, 3 => r 298
  | .fee, 4 => r 299
  | .fee, 5 => r 300
  | .fee, 6 => r 301
  | .fee, 7 => r 302
  | .fee, 8 => r 303
  | .fee, 9 => r 304
  | .fee, 10 => r 305
  | .fee, 11 => r 306
  | .fee, 12 => r 293
  | .fee, 13 => r 294
  | .owner, 0 => r 218
  | .owner, 1 => r 219
  | .owner, 2 => r 220
  | .owner, 3 => r 221
  | .owner, 4 => r 222
  | .owner, 5 => r 223
  | .owner, 6 => r 224
  | .owner, 7 => r 225
  | .owner, 8 => r 226
  | .owner, 9 => r 227
  | .owner, 10 => r 228
  | .owner, 11 => r 229
  | .owner, 12 => r 12
  | .owner, 13 => r 13
  | .owner, 14 => r 14
  | .owner, 15 => r 15
  | .owner, 16 => r 16
  | .owner, 17 => r 17
  | .owner, 18 => r 18
  | .owner, 19 => r 19
  | .owner, 20 => r 20
  | .owner, 21 => r 21
  | .owner, 22 => r 22
  | .owner, 23 => r 23
  | .expand, 0 => r 409
  | .expand, 1 => r 410
  | .expand, 2 => r 411
  | .expand, 3 => r 412
  | .expand, 4 => r 413
  | .expand, 5 => r 414
  | .expand, 6 => r 415
  | .expand, 7 => r 416
  | .expand, 8 => r 417
  | .expand, 9 => r 418
  | .expand, 10 => r 419
  | .expand, 11 => r 420
  | .expand, 12 => 1397773400
  | _, _ => 0

/-- The gate on each of the 24 inputs of a requested logical site. -/
def Routes (r pp pi : Nat → K) : Prop :=
  ∀ i j, j < 24 → r (flag i) * (r (3623 + j) - operand r pp pi i j) = 0

/-- Operands depend only on the scalars they read, so installing the lane leaves them unchanged. -/
theorem operand_congr {r s : Nat → K} (pp pi : Nat → K)
    (same : ∀ j, j < 1903 → r j = s j) (i : Site) :
    operand r pp pi i = operand s pp pi i := by
  funext j
  unfold operand
  split <;> simp (disch := decide) only [same]

/-- On an active site the routing equations determine all 215 cells from the row's inputs. -/
theorem active_cells (g : RequestGates r pp) (s : Selectors r pp x)
    (block : RawPermBlock r 2548 (fun j => r (3623 + j)))
    (route : Routes r pp pi) (hi : wanted x i) {d : Nat} (hd : d < 215) :
    r (2548 + d) = cellAt (operand r pp pi i) d := by
  have B := active_perm g s hi block (operand r pp pi) route
  simpa [cellsOf] using permBlock_eq_cellsOf B (2548 + d) (by omega) (by omega)

/-- Physical locations of the seven permutations in the wide block AIR. -/
def wideBase : Site → Nat
  | .salt0 => 4158
  | .salt1 => 4609
  | .leaf => 576
  | .extra => 1774
  | .fee => 2672
  | .owner => 1305
  | .expand => 3459

/-- Rows with equal scalar inputs have equal 215 cells at the wide site and the compact site. -/
theorem active_agrees_with_wide (g : RequestGates r pp) (s : Selectors r pp x)
    (block : RawPermBlock r 2548 (fun j => r (3623 + j))) (route : Routes r pp pi)
    (hi : wanted x i) (wide : Nat → K)
    (scalars : ∀ j, j < 1903 → r j = wide (wideColumn j))
    (wideBlock : RawPermBlock wide (wideBase i)
      (operand (fun j => wide (wideColumn j)) pp pi i)) (d : Nat) (hd : d < 215) :
    r (2548 + d) = wide (wideBase i + d) := by
  rw [active_cells g s block route hi hd, operand_congr pp pi scalars i]
  have hw := permBlock_eq_cellsOf (Specie.Gen.GenPermConnect.raw_to_perm wideBlock)
    (wideBase i + d) (by omega) (by omega)
  simpa [cellsOf] using hw.symm

/-- All input equations hold on the finished row, including sites reading a release-gross limb. -/
theorem row_of_selectors (s : Selectors src pp x) (hh : 6 ≤ x.height) (pi : Nat → K) :
    ∃ row : Nat → K, RequestGates row pp ∧
      RawPermBlock row 2548 (fun j => row (3623 + j)) ∧ Routes row pp pi ∧
      (∀ i, row (flag i) = bit (wanted x i)) ∧
      ((∀ i, ¬wanted x i) → ∀ j, j < 24 → row (3623 + j) = 0) ∧
      (∀ j, ¬writtenColumns j → row j = src j) := by
  obtain ⟨row, gates, block, flags, routed, idle, preserve⟩ :=
    constructRow s hh (operand src pp pi)
  refine ⟨row, gates, block, ?_, flags, idle, preserve⟩
  have scalar (j : Nat) (hj : j < 1903) : row j = src j := by
    apply preserve
    simp only [writtenColumns, List.mem_cons, List.not_mem_nil, or_false]
    omega
  intro i j hj
  rw [operand_congr pp pi scalar i]
  exact routed i j hj

/-- First release segment: after the coinbase, maturation and transaction segments. -/
def releaseStart (H : Prim) (b : Body Sig) : Nat :=
  (segSpecsOf H b).length - b.releases.length

theorem releaseStart_eq (H : Prim) (b : Body Sig) :
    releaseStart H b = b.coinbase.length + b.matured.length + (Tpart H b.txs).length := by
  simp only [releaseStart, segSpecsOf, Specie.Protocol.ExecLink.opSpecs, List.length_append,
    List.length_map, ← Nat.add_assoc, Nat.add_sub_cancel]
  rfl

/-- A release segment reads the slot and nullifier commitment of the release whose gross it uses. -/
theorem release_segment (H : Prim) (b : Body Sig) (i : Fin b.releases.length) :
    (segSpecsOf H b)[releaseStart H b + i.val]? =
      some ⟨4, b.txs.length, b.releases[i].slot,
        H.P (commit H (releaseCoin H b.releases[i])) b.releases[i].nf,
        commit H (releaseCoin H b.releases[i]), b.releases[i].gross.toNat⟩ := by
  rw [releaseStart_eq]
  unfold segSpecsOf Specie.Protocol.ExecLink.opSpecs
  simp only [← List.append_assoc]
  rw [List.getElem?_append_right (by simp only [List.length_append, List.length_map]; change
    b.coinbase.length + b.matured.length + (Tpart H b.txs).length ≤ _; omega)]
  simp only [List.length_append, List.length_map]
  change ((b.releases.map _)[(_ + i.val) - (b.coinbase.length + b.matured.length +
    (Tpart H b.txs).length)]?) = _
  rw [Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem i.isLt]
  rfl

/-- Per-release gross by segment, in release order; zero before the releases and on padding. -/
def grossAt (start : Nat) (gross : Fin count → UInt64) (k : Nat) : UInt64 :=
  if start ≤ k then
    if hi : k - start < count then gross ⟨k - start, hi⟩ else 0
  else 0

theorem grossAt_release (start : Nat) (gross : Fin count → UInt64) (i : Fin count) :
    grossAt start gross (start + i.val) = gross i := by simp [grossAt, i.isLt]

theorem grossAt_outside (start : Nat) (gross : Fin count → UInt64) (k : Nat)
    (off : k < start ∨ start + count ≤ k) : grossAt start gross k = 0 := by
  unfold grossAt
  split <;> first | rfl | (split <;> first | rfl | omega)

/-- Base scalars plus the two added columns this lane reads; other added columns are zero. -/
def laneScalars (legacy : Nat → K) (gross : UInt64) (c : Nat) : K :=
  if c < 1753 then legacy c else
  if c = 1756 then (gross.toNat % 65536 : Nat) else
  if c = 1757 then (gross.toNat / 65536 % 65536 : Nat) else 0

theorem leaf_gross (legacy pp pi : Nat → K) (gross : UInt64) :
    operand (laneScalars legacy gross) pp pi .leaf 4 = ((gross.toNat % 65536 : Nat) : K) ∧
    operand (laneScalars legacy gross) pp pi .leaf 5 = ((gross.toNat / 65536 % 65536 : Nat) : K) := by
  constructor <;> rfl

/-- Row-local completeness of lane 3 for the block schedule, with gross values in release order. -/
theorem row_of_block (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (groups n T : Nat) :
    let fixed := ppAll segs h groups
    let pp := fun j => (fixed n j : K)
    let pi := fun j => (pub j : K)
    let x := bodyRow b (segSpecsOf H b) segs h n
    let legacy := scalarRow (wideTrace H b h pl ld sel rest wired fixed pub T) n
    let src := laneScalars legacy (grossAt (releaseStart H b) gross (n / h))
    ∃ row : Nat → K, RequestGates row pp ∧
      RawPermBlock row 2548 (fun j => row (3623 + j)) ∧ Routes row pp pi ∧
      (∀ i, row (flag i) = bit (wanted x i)) ∧
      ((∀ i, ¬wanted x i) → ∀ j, j < 24 → row (3623 + j) = 0) ∧
      (∀ j, ¬writtenColumns j → row j = src j) := by
  have s := selectors_of_block H b h pl ld sel rest wired pub hs hcb hh fits groups n T
  apply row_of_selectors (x := bodyRow b (segSpecsOf H b) segs h n) _ hh
  exact ⟨s.first, s.secondRow, s.firstAt1, s.secondAt1, s.active, s.lock, s.release,
    s.register, s.extra, s.fee, s.deleteAt0, s.seed, s.expandAt2⟩

end Specie.Block.CompactLane3Operands
