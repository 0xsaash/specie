import Specie.Block.CompactEndsSetWitness
import Specie.Machines.DigitExtraction

/-!
Witness for the message words of the compact signature lanes. Proves that the protocol's integer
decoder and the compact builder extract the same 133 base-4 digits, including the five checksum
digits, that the last digit of each group of eight recovers its 16-bit word, and that the physical
sponge input on an absorb row is the supplied word. Packing then follows from the word witness.
-/

namespace Specie.Block.CompactWordWitness

open Specie.Poseidon2 CompactSoundness CompactRetainedProgram CompactSignature
open CompactDigestWitness CompactPathWitness CompactSignatureConstruction CompactSignatureWiring
open CompactWotsWitness (digitAt isEndpointSlot)
open CompactNodeWitness (isNodeSlot)
open CompactEndsWitness (isEndsSlot)
open CompactEndsSetWitness (isEndsSetSlot)
open Specie.Machines.LayoutJoint

abbrev Words := Fin 16 → Fin 65536

private def wordAt (w : Words) (k : Nat) := (w ⟨k/8%16,by omega⟩).val
private def msgDigit (w : Words) (k : Nat) := wordAt w k / 4^(k%8) % 4
private def sumDigits (w : Words) : Nat → Nat
  | 0 => 0
  | n+1 => sumDigits w n + msgDigit w n

private theorem sum_bound (w : Words) (n : Nat) : sumDigits w n ≤ 3*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : msgDigit w n < 4 := Nat.mod_lt _ (by decide)
    simp only [sumDigits]; omega

def checksum (w : Words) := 384 - sumDigits w 128

private def digit (w : Words) (k : Nat) :=
  if k < 128 then msgDigit w k else checksum w / 4^(k-128) % 4

def digits (w : Words) (i : Fin 133) : Fin 4 :=
  ⟨digit w i,by unfold digit; split <;> exact Nat.mod_lt _ (by decide)⟩

/-- Decoder and compact builder extract the same 133 digits, including five checksum digits. -/
theorem digits_spec (w : Words) (i : Fin 133) :
    let ws := (List.range 16).map (fun j => ((w ⟨j%16,by omega⟩).val : Int))
    ((digits w i).val : Int) = Specie.Machines.DigitExtraction.digitsOf ws i.val := by
  intro ws
  have messageDigit (j : Nat) (hj : j < 128) :
      ((msgDigit w j : Nat) : Int) = Specie.Machines.DigitExtraction.msgDigitOf ws j := by
    unfold Specie.Machines.DigitExtraction.msgDigitOf
    rw [show ws.getD (j/8) 0 = _ from Specie.Machines.DigitExtraction.getD_range_map _ _ (by omega)]
    simp [msgDigit,wordAt]
  have sum (n : Nat) (hn : n ≤ 128) : ((sumDigits w n : Nat) : Int) =
      Specie.Machines.DigitExtraction.msgSum (Specie.Machines.DigitExtraction.msgDigitOf ws) n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [sumDigits,Specie.Machines.DigitExtraction.msgSum,Nat.cast_add,ih (by omega),messageDigit n (by omega)]
  by_cases msg : i.val < 128
  · simpa only [digits,digit,Specie.Machines.DigitExtraction.digitsOf,ite_eq_left msg] using messageDigit i.val msg
  · have bound := sum_bound w 128
    have cs : ((checksum w : Nat) : Int) = Specie.Machines.DigitExtraction.csOf ws := by
      simp only [checksum,Specie.Machines.DigitExtraction.csOf,Nat.cast_sub (show sumDigits w 128 ≤ 384 by omega),sum 128 (by decide)]
      rfl
    simp only [digits,digit,Specie.Machines.DigitExtraction.digitsOf,ite_eq_right msg,
      Int.natCast_emod,Int.natCast_ediv,Nat.cast_pow,Nat.cast_ofNat,cs]

private def wacc (w : Words) (k : Nat) :=
  if k < 128 then wordAt w k % 4^(k%8) else 0
private def wcoef (k : Nat) := if k < 128 then 4^(k%8) else 0
private def packed (w : Words) (k : Nat) := wacc w k + digit w k * wcoef k
private def tcoef (k : Nat) := if k < 128 then 1 else 4^(k-128)
private def tacc (w : Words) (k : Nat) :=
  if k ≤ 128 then sumDigits w k else sumDigits w 128 + checksum w % 4^(min (k-128) 5)

/-- The last digit of each group of eight recovers its original 16-bit word. -/
theorem packed_at_end (w : Words) (k : Nat) (msg : k < 128) (last : k%8 = 7) :
    packed w k = wordAt w k := by
  have bound : wordAt w k < 65536 := (w _).isLt
  simp only [packed,wacc,wcoef,digit,msgDigit,ite_eq_left msg,last]
  omega

private theorem wacc_next (w : Words) (k : Nat) (msg : k < 128) (mid : k%8 ≠ 7) :
    wacc w (k+1) = packed w k := by
  have next : k+1 < 128 := by omega
  have same : wordAt w (k+1) = wordAt w k := by simp [wordAt,show (k+1)/8=k/8 by omega]
  simp only [wacc,packed,wcoef,digit,msgDigit,ite_eq_left msg,ite_eq_left next,same,
    show (k+1)%8 = k%8+1 by omega,pow_succ,Nat.mod_mul]
  ac_rfl

private theorem tacc_next (w : Words) (k : Nat) (chain : k < 133) :
    tacc w (k+1) = tacc w k + digit w k * tcoef k := by
  by_cases msg : k < 128
  · simp [tacc,digit,tcoef,msg,show k≤128 by omega,show k+1≤128 by omega,sumDigits]
  · have range : 128 ≤ k := by omega
    interval_cases k <;> norm_num [tacc,digit,tcoef] <;> omega

theorem checksum_total (w : Words) : tacc w 132 + digit w 132 * tcoef 132 = 384 := by
  rw [←tacc_next w 132 (by decide)]
  have sum := sum_bound w 128
  have small : checksum w < 1024 := by unfold checksum; omega
  simp only [tacc,show ¬133≤128 by decide,ite_false]
  change sumDigits w 128 + checksum w % 1024 = 384
  rw [Nat.mod_eq_of_lt small]; unfold checksum; omega

/-- Sixteen words per group; WOTS and packing witnesses share the digits and checksum digits. -/
structure Groups where
  count : Nat
  active : Nat → Bool
  address : Nat → Address
  words : Nat → Words
  wotsKey : Nat → Fin 5 → K

def Groups.toEnds (g : Groups) : CompactEndsWitness.Groups :=
  ⟨g.count,g.active,g.address,fun i => digits (g.words i),g.wotsKey⟩

inductive Cell where | acc | word | total
private def index : Cell → Nat | .acc => 1130 | .word => 1131 | .total => 1132
private def scalar (c : Cell) (w : Words) (k : Nat) := match c with
  | .acc => wacc w k | .word => packed w k | .total => tacc w k

def setupWords (seed : Nat → K) (g : Groups) (r j : Nat) : K :=
  let v (c : Cell) : K := if r/256 < g.count then (scalar c (g.words (r/256)) (r%256) : Nat) else 0
  if j = 7333 then v .acc else if j = 7334 then v .word else if j = 7335 then v .total else seed j

def seedOf (seed : Matrix T) (g : Groups) : Matrix T := fun r => setupWords (seed r) g r.val

theorem seed_independent {a b : Matrix T} (g : Groups)
    (same : ∀ r j, (j < 7333 ∨ 7335 < j) → a r j = b r j) : seedOf a g = seedOf b g := by
  funext r j
  by_cases outside : j < 7333 ∨ 7335 < j
  · simp only [seedOf,setupWords,same r j outside]
  · have : j = 7333 ∨ j = 7334 ∨ j = 7335 := by omega
    rcases this with h|h|h <;> subst j <;> rfl

abbrev completed (seed fixed : Matrix T) (g : Groups) :=
  CompactEndsSetWitness.completed (seedOf seed g) fixed g.toEnds

private theorem read_cell (seed fixed : Matrix T) (g : Groups) (r : Fin T) (c : Cell)
    (inside : r.val/256 < g.count) :
    completed seed fixed g r (6203+index c) = (scalar c (g.words (r.val/256)) (r.val%256) : Nat) := by
  let src := CompactEndsSetWitness.seedOf (seedOf seed g) fixed g.toEnds
  have keep : slotFor (3759+index c) = none := by cases c <;> decide +kernel
  rw [show completed seed fixed g r _ = _ from CompactEndsWitness.scalar_after_key src fixed g.toEnds r
    (index c) (by cases c <;> decide) (by cases c <;> decide) keep]
  cases c <;> simp [src,CompactEndsSetWitness.seedOf,CompactEndsSetWitness.setupSet,seedOf,setupWords,index,inside]

/-- The physical sponge input on an absorb row is the supplied 16-bit word. -/
theorem packed_word_end (seed fixed : Matrix T) (g : Groups) (r : Fin T)
    (inside : r.val/256 < g.count) (msg : r.val%256 < 128) (last : r.val%256%8 = 7) :
    completed seed fixed g r (6203+1131) =
      ((g.words (r.val/256) ⟨r.val%256/8,by omega⟩).val : K) := by
  have h := read_cell seed fixed g r .word inside
  change _ = (packed _ _ : K) at h
  simpa only [index,packed_at_end _ _ msg last,wordAt,Nat.mod_eq_of_lt (show r.val%256/8 < 16 by omega)] using h

private def m (o : Bool) (j : Nat) := Pattern.op (.main o (3759+j))
private def p (j : Nat) := Pattern.op (.fixed false j)
private def dig := (m false 657).add ((m false 658).mul (.op (.lit 2)))

private inductive Rule where | word | start | advance | seed | sum | last
private def slot : Rule → Nat
  | .word => 4011 | .start => 4442 | .advance => 4443 | .seed => 4444 | .sum => 4445 | .last => 4446
private def pat : Rule → Pattern
  | .word => (p 52).mul (((m false 1131).sub (m false 1130)).sub (dig.mul (p 50)))
  | .start => (p 48).mul (m false 1130)
  | .advance => (Pattern.op .transition).mul ((p 49).mul (((m true 1130).sub (m false 1130)).sub (dig.mul (p 50))))
  | .seed => (p 44).mul (m false 1132)
  | .sum => (Pattern.op .transition).mul (((p 44).add (p 45)).mul (((m true 1132).sub (m false 1132)).sub (dig.mul (p 51))))
  | .last => (p 46).mul (((m false 1132).add (dig.mul (p 51))).sub (.op (.lit 384)))

set_option maxRecDepth 8192 in
private theorem positions (s : Rule) : (pat s).atRoot (slot s) = true := by cases s <;> decide +kernel

private theorem equation (seed : Matrix T) (g : Groups) (segs h : Nat) (fits : g.count*256 ≤ T)
    (pi : Nat → K) (r : Fin T) (s : Rule) :
    let fixed := classFixed (T:=T) segs h g.count
    let a := completed seed fixed g
    nodeValue (rowInputs true a fixed pi r) (root (slot s)) = 0 := by
  intro fixed a
  let e := rowInputs true a fixed pi r
  change nodeValue e _ = 0
  rw [Pattern.value (Bool.and_eq_true_iff.mp (positions s)).2 e]
  let k := r.val%256
  let w := g.words (r.val/256)
  let live := r.val < g.count*256
  let cur := fun j => (m false j).eval e
  let nxt := fun j => (m true j).eval e
  let d := cur 657 + cur 658 * 2
  let tr := (Pattern.op .transition).eval e
  have here (c : Cell) (on : live) : cur (index c) = (scalar c w k : Nat) :=
    (CompactNodeWitness.signature_main a fixed pi r _).trans (read_cell seed fixed g r c (by dsimp [live] at on; omega))
  have succ (c : Cell) (on : live) (chain : k < 132) : nxt (index c) = (scalar c w (k+1) : Nat) := by
    have same : (CompactWide.nextRow r).val = r.val+1 := Nat.mod_eq_of_lt (by dsimp [k,live] at *; omega)
    rw [show nxt (index c) = _ from CompactEndsWitness.signature_next a fixed pi r (index c),
      show a (CompactWide.nextRow r) _ = _ from read_cell seed fixed g _ c (by rw [same]; dsimp [k,live] at *; omega)]
    simp only [same,show (r.val+1)/256 = r.val/256 by dsimp [k] at chain; omega,
      show (r.val+1)%256 = k+1 by dsimp [k] at *; omega,w]
  have val (on : live) (chain : k < 133) : d = (digit w k : Nat) := by
    have eq := CompactEndsWitness.digit_value
      (CompactEndsSetWitness.seedOf (seedOf seed g) fixed g.toEnds) fixed g.toEnds r
    rw [show d = _ from congrArg₂ (fun x y : K => x+y*2)
      (CompactNodeWitness.signature_main a fixed pi r 657) (CompactNodeWitness.signature_main a fixed pi r 658)]
    refine eq.trans ?_
    have guard : r.val/256 < g.toEnds.count ∧ r.val%256 < 133 :=
      ⟨by change r.val/256 < g.count; dsimp [live] at on; omega,chain⟩
    rw [digitAt,dite_eq_left guard]
    rfl
  have f44 : fixed r 44 = if live ∧ k=0 then 1 else 0 := by simp (config := {decide := true}) [fixed,classFixed,ppAll,k,live]
  have f45 : fixed r 45 = if live ∧ 1≤k ∧ k≤131 then 1 else 0 := by simp (config := {decide := true}) [fixed,classFixed,ppAll,k,live]
  have f46 : fixed r 46 = if live ∧ k=132 then 1 else 0 := by simp (config := {decide := true}) [fixed,classFixed,ppAll,k,live]
  have f48 : fixed r 48 = if live ∧ k<128 ∧ k%8=0 then 1 else 0 := by simp (config := {decide := true}) [fixed,classFixed,ppAll,k,live]
  have f49 : fixed r 49 = if live ∧ k<128 ∧ k%8≠7 then 1 else 0 := by simp (config := {decide := true}) [fixed,classFixed,ppAll,k,live]
  have f52 : fixed r 52 = if live ∧ k<128 ∧ k%8=7 then 1 else 0 := by simp (config := {decide := true}) [fixed,classFixed,ppAll,k,live]
  have f50 (on : live) : fixed r 50 = (wcoef k : Nat) := by
    change ((if live ∧ k<128 then ((4^(k%8) : Nat) : Int) else 0 : Int) : K) = _
    by_cases msg : k<128 <;> simp [on,msg,wcoef]
  have f51 (on : live) (hk : k<133) : fixed r 51 = (tcoef k : Nat) := by
    change ((if live ∧ k<128 then 1 else if live ∧ 128≤k ∧ k<133 then ((4^(k-128) : Nat) : Int) else 0 : Int) : K) = _
    by_cases msg : k<128
    · simp [on,msg,tcoef]
    · rw [ite_eq_right (by tauto : ¬(live ∧ k<128)),ite_eq_left (show live ∧ 128≤k ∧ k<133 from ⟨on,by omega,hk⟩),
        tcoef,ite_eq_right msg,Int.cast_natCast]
  cases s with
  | word =>
    change fixed r 52 * (cur (index .word) - cur (index .acc) - d*fixed r 50) = 0
    rw [f52]; split
    · rename_i on
      rw [here .word on.1,here .acc on.1,val on.1 (by omega),f50 on.1]
      simp [scalar,packed]
    · simp
  | start =>
    change fixed r 48 * cur (index .acc) = 0
    rw [f48]; split
    · rename_i on; rw [here .acc on.1]; simp [scalar,wacc,on.2.1,on.2.2,Nat.mod_one]
    · simp
  | advance =>
    change tr * (fixed r 49 * (nxt (index .acc) - cur (index .acc) - d*fixed r 50)) = 0
    rw [f49]; split
    · rename_i on
      rw [succ .acc on.1 (by omega),here .acc on.1,val on.1 (by omega),f50 on.1]
      simp [scalar,wacc_next w k on.2.1 on.2.2,packed]
    · simp
  | seed =>
    change fixed r 44 * cur (index .total) = 0
    rw [f44]; split
    · rename_i on; rw [here .total on.1]; simp [scalar,tacc,on.2,sumDigits]
    · simp
  | sum =>
    change tr * ((fixed r 44+fixed r 45) * (nxt (index .total) - cur (index .total) - d*fixed r 51)) = 0
    by_cases on : live ∧ k<132
    · rw [succ .total on.1 on.2,here .total on.1,val on.1 (by omega),f51 on.1 (by omega)]
      simp [scalar,tacc_next w k (by omega)]
    · simp [f44,f45,show ¬(live ∧ k=0) by omega,show ¬(live ∧ 1≤k ∧ k≤131) by omega]
  | last =>
    change fixed r 46 * (cur (index .total) + d*fixed r 51 - 384) = 0
    rw [f46]; split
    · rename_i on
      rw [here .total on.1,val on.1 (by omega),f51 on.1 (by omega),on.2]
      simp only [scalar,←Nat.cast_mul,←Nat.cast_add,checksum_total]
      norm_num
    · simp

def isWordSlot (k : Nat) := k == 4011 || (4442 ≤ k && k ≤ 4446)

def Remaining (e : Inputs) : Prop := ∀ j : Fin 2640,
  isPermutation (2640+j.val) = false → isDigestSlot (2640+j.val) = false →
  isPathSlot (2640+j.val) = false → isNodeSlot (2640+j.val) = false →
  isEndpointSlot (2640+j.val) = false → isEndsSlot (2640+j.val) = false → isEndsSetSlot (2640+j.val) = false →
  isWordSlot (2640+j.val) = false →
  nodeValue e (root (2640+j.val)) = 0

set_option maxRecDepth 8192 in
theorem remaining_count : ((List.range 2640).filter fun j =>
    !isPermutation (2640+j) && !isDigestSlot (2640+j) && !isPathSlot (2640+j) &&
    !isNodeSlot (2640+j) && !isEndpointSlot (2640+j) && !isEndsSlot (2640+j) && !isEndsSetSlot (2640+j) && !isWordSlot (2640+j)).length = 36 := by decide +kernel

theorem word_slots_zero (seed : Matrix T) (g : Groups) (segs h : Nat) (fits : g.count*256 ≤ T)
    (pi : Nat → K) (r : Fin T) (k : Nat) (covered : isWordSlot k = true) :
    let fixed := classFixed (T:=T) segs h g.count
    nodeValue (rowInputs true (completed seed fixed g) fixed pi r) (root k) = 0 := by
  have cases' : k = 4011 ∨ (4442 ≤ k ∧ k ≤ 4446) := by simpa [isWordSlot] using covered
  rcases cases' with eq|⟨lo,hi⟩
  · subst k; exact equation seed g segs h fits pi r .word
  · interval_cases k
    · exact equation seed g segs h fits pi r .start
    · exact equation seed g segs h fits pi r .advance
    · exact equation seed g segs h fits pi r .seed
    · exact equation seed g segs h fits pi r .sum
    · exact equation seed g segs h fits pi r .last

open Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Gen.WitnessBool
open CompactBlockWitness CompactSignaturePreservation

theorem pack_from_word_witness (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (segs : Nat) (g : Groups) (seed : Matrix T)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (room : segs*h ≤ T)
    (positive : 0 < g.count) (groupRoom : g.count*256 ≤ T) :
    let fixed := classFixed (T:=T) segs h g.count
    let pi := fun j => (pub j : K)
    let extra := completed seed fixed g
    let w := wideWitness H b h pl ld sel rest wired pub gross segs g.count extra
    (∀ n, BlockAssertions (rowInputs true w fixed pi n)) →
    (∀ s (i : Fin 12), updated extra (finalRow s g.count positive groupRoom) s i = pi (digest s+i)) →
    (∀ n, Remaining (rowInputs true extra fixed pi n)) →
    ∃ compact : Matrix T,
      (∀ n, CompactSchedule.FullGates (compact n) (fixed n) (fixed (CompactWide.nextRow n)) pi) ∧
      CompactSat compact fixed pi ∧ CompactWide.matrix compact fixed pi = w := by
  intro fixed pi extra w block dig other
  apply CompactEndsSetWitness.pack_from_ends_set_witness H b h pl ld sel rest wired pub gross segs g.toEnds
    (seedOf seed g) hs hcb hh fits room positive groupRoom block dig
  intro r j nonperm nondigest nonpath nonnode nonendpoint nonends nonset
  cases flag : isWordSlot (2640+j.val) with
  | false => exact other r j nonperm nondigest nonpath nonnode nonendpoint nonends nonset flag
  | true => exact word_slots_zero seed g segs h groupRoom pi r _ flag

end Specie.Block.CompactWordWitness
