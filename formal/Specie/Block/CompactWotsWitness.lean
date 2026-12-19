import Specie.Block.CompactNodeWitness

/-!
Compact block AIR: witness construction for the WOTS chain endpoints.
Each of the 133 chain rows of a signature group selects, by its base-four digit, one of three
candidate chain outputs or the original signature limb before the ends fold. This module
builds that endpoint and its digit bits into the seed, proves the selected endpoint in the
finished matrix is the output at the step the digit chooses, proves the endpoint equations
vanish, and packs the full compact witness with it.
-/

namespace Specie.Block.CompactWotsWitness

open Specie.Poseidon2 CompactSoundness CompactRetainedProgram CompactSignature
open CompactDigestWitness CompactPathWitness CompactSignatureConstruction CompactSignatureWiring
open CompactNodeWitness (nodeSeed signature_main source_prefix isNodeSlot)

def digitAt (groups : Nat) (digits : Nat → Fin 133 → Fin 4) (r : Nat) : Fin 4 :=
  if h : r / 256 < groups ∧ r % 256 < 133 then digits (r / 256) ⟨r % 256,h.2⟩ else 0

def bits (seed : Nat → K) (d : Fin 4) (j : Nat) : K :=
  if j = 6860 then (d.val%2 : Nat) else if j = 6861 then (d.val/2 : Nat) else seed j

private def toWide (c : Nat) := 6203+(c-3759)

/-- Selects one of the three chain outputs, or the signature limb, before building the ends fold. -/
def buildEndpoint (seed fixed : Nat → K) (d : Fin 4) : (Nat → K) × Vector K 12 :=
  let raw := bits seed d
  (raw,chainWord (fun c => raw (toWide c)) fixed d)

def endpointRow (built : (Nat → K) × Vector K 12) (j : Nat) : K :=
  if h : 6862 ≤ j ∧ j < 6874 then built.2[j-6862]'(by omega) else built.1 j

def prepare (seed fixed : Nat → K) (d : Fin 4) := endpointRow (buildEndpoint seed fixed d)

theorem prepare_independent {a b : Nat → K} (fixed : Nat → K) (d : Fin 4)
    (same : ∀ j, (j < 6860 ∨ 6874 ≤ j) → a j = b j) : prepare a fixed d = prepare b fixed d := by
  have bit_eq (j : Nat) (away : j < 6862 ∨ 6874 ≤ j) : bits a d j = bits b d j := by
    unfold bits
    split <;> first | rfl | (split <;> first | rfl | exact same j (by omega))
  have inputs (j : Nat) (h : chainInput j) :
      bits a d (toWide j) = bits b d (toWide j) := by
    apply bit_eq
    unfold chainInput at h
    unfold toWide
    omega
  have word (i : Fin 12) := (chainWord_eq inputs fixed d i).trans
    (chainWord_eq (a := fun j => bits b d (toWide j)) (fun _ _ => rfl) fixed d i).symm
  funext j
  unfold prepare endpointRow buildEndpoint
  split
  · rename_i h
    simpa only [Fin.getElem_fin] using word ⟨j-6862,by omega⟩
  · exact bit_eq _ (by omega)

def wotsSeed (seed fixed : Matrix T) (groups : Nat) (digits : Nat → Fin 133 → Fin 4) : Matrix T :=
  fun r => prepare (seed r) (fixed r) (digitAt groups digits r.val)

private def m (c : Nat) := Pattern.op (.main false c)
private def bitPat (c : Nat) := (m c).mul ((m c).sub (.op (.lit 1)))

private def endpointPat (i : Nat) : Pattern :=
  let l := m 4416
  let h := m 4417
  let nl := (Pattern.op (.lit 1)).sub l
  let nh := (Pattern.op (.lit 1)).sub h
  let term (a b : Pattern) (base : Nat) := (a.mul b).mul (m (base+i))
  (m (4418+i)).sub ((((term nl nh 4392).add (term l nh 4177)).add (term nl h 3962)).add (term l h 3759))

set_option maxRecDepth 8192 in
private theorem positions :
    (bitPat 4416).atRoot 3285 = true ∧ (bitPat 4417).atRoot 3286 = true ∧
    ∀ i : Fin 12, (endpointPat i.val).atRoot (3287+i.val) = true := by decide +kernel

private theorem local_data (seed fixed tail : Nat → K) (d : Fin 4)
    (early : ∀ j, j < 7563 → tail j = prepare seed fixed d j) :
    let v := fillRow (fun j => tail (toWide j)) fixed
    v 4416 = (d.val%2 : Nat) ∧ v 4417 = (d.val/2 : Nat) ∧
    ∀ i : Fin 12, v (4418+i.val) = v (chainBase d+i.val) := by
  intro v
  constructor
  · rw [show v 4416 = tail 6860 from fillRow_other _ _ _ (by decide +kernel),
        early _ (by decide)]
    rfl
  constructor
  · rw [show v 4417 = tail 6861 from fillRow_other _ _ _ (by decide +kernel),
        early _ (by decide)]
    rfl
  intro i
  have free : ∀ j : Fin 12, slotFor (4418+j.val) = none := by decide +kernel
  have hi := i.isLt
  have coord : toWide (4418+i.val) = 6862+i.val := by unfold toWide; omega
  have same (j : Nat) (inp : chainInput j) :
      bits seed d (toWide j) = tail (toWide j) := by
    unfold chainInput at inp
    rw [early _ (by unfold toWide; omega)]
    unfold prepare endpointRow buildEndpoint
    rw [dite_eq_right (by unfold toWide; omega)]
  change fillRow _ _ _ = _
  rw [fillRow_other _ _ _ (free i),coord,early _ (by omega)]
  unfold prepare endpointRow buildEndpoint
  rw [dite_eq_left (by omega : 6862 ≤ 6862+i.val ∧ 6862+i.val < 6874)]
  simpa only [Nat.add_sub_cancel_left,Fin.getElem_fin,v] using chainWord_eq same fixed d i

private theorem relocate (w filled : Nat → K) (j : Nat) (lo : 3759 ≤ j) :
    (if 6203+(j-3759) < 6203 then w (6203+(j-3759)) else filled (3759+(6203+(j-3759)-6203))) = filled j := by
  rw [ite_eq_right (by omega),show 3759+(6203+(j-3759)-6203) = j by omega]

private theorem final_value (src fixed : Matrix T) (r : Fin T) (j : Nat) (lo : 3759 ≤ j) :
    fillWide src fixed r (6203+(j-3759)) = fillRow (fun c => src r (toWide c)) (fixed r) j :=
  relocate (src r) (fillRow (fun c => src r (toWide c)) (fixed r)) j lo

private theorem read_cell (raw fixed : Matrix T) (active : Nat → Bool) (pi : Nat → K)
    (r : Fin T) (j : Nat) (lo : 3759 ≤ j) :
    let tail := source raw fixed active r
    let a := witness raw fixed active
    (m j).eval (rowInputs true a fixed pi r) = fillRow (fun c => tail (toWide c)) (fixed r) j := by
  intro tail a
  have eq := signature_main a fixed pi r (j-3759)
  simp only [Nat.add_sub_of_le lo] at eq
  exact eq.trans (final_value _ _ _ _ lo)

private theorem emitted {e : Inputs} (d : Fin 4)
    (lo : (m 4416).eval e = (d.val%2 : Nat)) (hi : (m 4417).eval e = (d.val/2 : Nat))
    (limbs : ∀ i : Fin 12, (m (4418+i.val)).eval e = (m (chainBase d+i.val)).eval e) :
    nodeValue e (root 3285) = 0 ∧ nodeValue e (root 3286) = 0 ∧
    ∀ i : Fin 12, nodeValue e (root (3287+i.val)) = 0 := by
  have bit (c : Nat) (k : Nat) (ok : (bitPat c).atRoot k = true) :
      nodeValue e (root k) = (m c).eval e * ((m c).eval e-1) :=
    Pattern.value (Bool.and_eq_true_iff.mp ok).2 e
  rw [bit _ _ positions.1,bit _ _ positions.2.1,lo,hi]
  have zero (i : Fin 12) := Pattern.value (Bool.and_eq_true_iff.mp (positions.2.2 i)).2 e
  have form (i : Fin 12) :
      nodeValue e (root (3287+i.val)) = (m (4418+i.val)).eval e -
        (((1-(m 4416).eval e)*(1-(m 4417).eval e)*(m (4392+i.val)).eval e +
           (m 4416).eval e*(1-(m 4417).eval e)*(m (4177+i.val)).eval e) +
           (1-(m 4416).eval e)*(m 4417).eval e*(m (3962+i.val)).eval e +
           (m 4416).eval e*(m 4417).eval e*(m (3759+i.val)).eval e) := zero i
  fin_cases d <;> refine ⟨by decide +kernel,by decide +kernel,?_⟩ <;> intro i <;>
    rw [form,lo,hi,limbs] <;> norm_num [chainBase]

def isEndpointSlot (k : Nat) := 3285 ≤ k && k < 3299

private theorem endpoint_values (seed fixed : Matrix T) (groups : Nat) (digits : Nat → Fin 133 → Fin 4)
    (active : Nat → Bool) (address : Nat → Address) (pi : Nat → K) (r : Fin T) :
    let wots := wotsSeed seed fixed groups digits
    let raw := pathSeed (nodeSeed wots fixed groups active address) groups address
    let e := rowInputs true (witness raw fixed active) fixed pi r
    let d := digitAt groups digits r.val
    (m 4416).eval e = (d.val%2 : Nat) ∧ (m 4417).eval e = (d.val/2 : Nat) ∧
      ∀ i : Fin 12, (m (4418+i.val)).eval e = (m (chainBase d+i.val)).eval e := by
  intro wots raw
  let d := digitAt groups digits r.val
  let tail := source raw fixed active r
  let e := rowInputs true (witness raw fixed active) fixed pi r
  have facts := local_data (seed r) (fixed r) tail d (source_prefix wots fixed groups active address r)
  have read := read_cell raw fixed active pi r
  have ends (i : Fin 12) : (m (4418+i.val)).eval e = (m (chainBase d+i.val)).eval e := by
    have all : ∀ q : Fin 4, 3759 ≤ chainBase q := by decide +kernel
    have low := all d
    exact (read _ (by omega)).trans ((facts.2.2 i).trans (read _ (by omega)).symm)
  exact ⟨(read _ (by decide)).trans facts.1,(read _ (by decide)).trans facts.2.1,ends⟩

/-- The finished endpoint equals the output at the digit's step; digit three selects the limb. -/
theorem endpoint_choice (seed fixed : Matrix T) (groups : Nat) (digits : Nat → Fin 133 → Fin 4)
    (active : Nat → Bool) (address : Nat → Address) (r : Fin T) (i : Fin 12) :
    let wots := wotsSeed seed fixed groups digits
    let raw := pathSeed (nodeSeed wots fixed groups active address) groups address
    let a := witness raw fixed active
    let d := digitAt groups digits r.val
    a r (6203+(659+i.val)) = a r (6203+((chainBase d - 3759)+i.val)) := by
  intro wots raw a d
  have eq := (endpoint_values seed fixed groups digits active address (fun _ => 0) r).2.2 i
  have low : 3759 ≤ chainBase d := (by decide +kernel : ∀ q : Fin 4, 3759 ≤ chainBase q) d
  have lhs := signature_main a fixed (fun _ => 0) r (659+i.val)
  have rhs := signature_main a fixed (fun _ => 0) r ((chainBase d-3759)+i.val)
  rw [show 3759+((chainBase d-3759)+i.val) = chainBase d+i.val by omega] at rhs
  rw [show 3759+(659+i.val) = 4418+i.val by omega] at lhs
  exact lhs.symm.trans (eq.trans rhs)

theorem endpoint_slots_zero (seed fixed : Matrix T) (groups : Nat) (digits : Nat → Fin 133 → Fin 4)
    (active : Nat → Bool) (address : Nat → Address) (pi : Nat → K) (r : Fin T) (k : Nat)
    (covered : isEndpointSlot k = true) :
    let wots := wotsSeed seed fixed groups digits
    let raw := pathSeed (nodeSeed wots fixed groups active address) groups address
    nodeValue (rowInputs true (witness raw fixed active) fixed pi r) (root k) = 0 := by
  intro wots raw
  let d := digitAt groups digits r.val
  let e := rowInputs true (witness raw fixed active) fixed pi r
  have facts := endpoint_values seed fixed groups digits active address pi r
  obtain ⟨b0,b1,eqs⟩ := emitted d facts.1 facts.2.1 facts.2.2
  have bound : 3285 ≤ k ∧ k < 3299 := by simpa [isEndpointSlot] using covered
  by_cases a : k = 3285
  · subst k; exact b0
  by_cases b : k = 3286
  · subst k; exact b1
  simpa only [show 3287+(k-3287) = k by omega] using eqs ⟨k-3287,by omega⟩

def Remaining (e : Inputs) : Prop := ∀ j : Fin 2640,
  isPermutation (2640+j.val) = false → isDigestSlot (2640+j.val) = false →
  isPathSlot (2640+j.val) = false → isNodeSlot (2640+j.val) = false →
  isEndpointSlot (2640+j.val) = false → nodeValue e (root (2640+j.val)) = 0

set_option maxRecDepth 8192 in
theorem remaining_count : ((List.range 2640).filter fun j =>
    !isPermutation (2640+j) && !isDigestSlot (2640+j) && !isPathSlot (2640+j) &&
    !isNodeSlot (2640+j) && !isEndpointSlot (2640+j)).length = 107 := by decide +kernel

open Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Gen.WitnessBool
open CompactBlockWitness CompactSignaturePreservation

theorem pack_from_wots_witness (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (segs groups : Nat) (seed : Matrix T) (active : Nat → Bool) (address : Nat → Address)
    (digits : Nat → Fin 133 → Fin 4)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (room : segs*h ≤ T)
    (positive : 0 < groups) (groupRoom : groups*256 ≤ T) :
    let fixed := classFixed (T:=T) segs h groups
    let pi := fun j => (pub j : K)
    let wots := wotsSeed seed fixed groups digits
    let extra := witness (pathSeed (nodeSeed wots fixed groups active address) groups address) fixed active
    let w := wideWitness H b h pl ld sel rest wired pub gross segs groups extra
    (∀ n, BlockAssertions (rowInputs true w fixed pi n)) →
    (∀ s (i : Fin 12), updated extra (finalRow s groups positive groupRoom) s i = pi (digest s+i)) →
    (∀ n, Remaining (rowInputs true extra fixed pi n)) →
    ∃ compact : Matrix T,
      (∀ n, CompactSchedule.FullGates (compact n) (fixed n) (fixed (CompactWide.nextRow n)) pi) ∧
      CompactSat compact fixed pi ∧ CompactWide.matrix compact fixed pi = w := by
  intro fixed pi wots extra w block dig other
  apply CompactNodeWitness.pack_from_node_witness H b h pl ld sel rest wired pub gross segs groups
    wots active address hs hcb hh fits room positive groupRoom block dig
  intro r j nonperm nondigest nonpath nonnode
  cases flag : isEndpointSlot (2640+j.val) with
  | false => exact other r j nonperm nondigest nonpath nonnode flag
  | true => exact endpoint_slots_zero seed fixed groups digits active address pi r _ flag

end Specie.Block.CompactWotsWitness
