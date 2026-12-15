import Specie.Machines.ReleaseAmountsAtBlock
import Specie.Machines.ReleasePricingWitness
import Specie.Machines.ReleaseFeeAtBlock
import Specie.Block.EraBps

namespace Specie.Block.ReleasePricingAtBlock

open Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.ConstructProbe
open Specie.Machines Specie.Machines.WitnessOf Specie.Lift Specie.Machines.ColBuilder Specie.Trace
open Specie.Extracted Specie.Protocol ReleaseAmountsAtBlock

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def Priced {Sig : Type} (b : Body Sig) (height : Int) : Prop :=
  ∀ r ∈ b.releases, 0 ≤ r.gross ∧ r.gross < 4294967296 ∧ 0 ≤ r.net ∧
    r.gross - r.net = 2 * SecFee.bpsAtHeight height * r.gross / 10000

private theorem join32 (v : Nat) (hv : v < 4294967296) :
    ((v%65536 : Nat):Int) + 65536*((v/65536%65536 : Nat):Int) = (v:Int) := by
  omega

private theorem remaining (T segs h : Nat) (fr pp : Nat → ColBuilder.Row) (pub : ColBuilder.Row)
    (L : Specie.Layout.Layout segs h pp)
    (bits : ∀ r c, pp r 0 = 0 → 6062 ≤ c → c < 6094 → fr r c = 0)
    (relBit : ∀ r, fr r 4375 = 0 ∨ fr r 4375 = 1)
    (inactive : ∀ r, fr r 4375 = 0 → c6058 fr pp pub r = 0 ∧ c6059 fr pp pub r = 0)
    (division : SatAllModP (traceOfFree T fr pp pub) [ReleaseFeeAccum.ogc4, ReleaseFeeAccum.ogc9, ReleaseFeeRemainder.ogc0]) :
    SatAllModP (traceOfFree T fr pp pub) ReleaseFeeDivision.pricingGates := by
  have load01 (r : Nat) : pp r 0 = 0 ∨ pp r 0 = 1 := by rw [L.sc0]; split_ifs <;> simp
  have end01 (r : Nat) : pp r 3 = 0 ∨ pp r 3 = 1 := by rw [L.smlast]; split_ifs <;> simp
  intro g hg r hr
  simp only [ReleaseFeeDivision.pricingGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact division _ (by simp) _ hr
  · exact division _ (by simp) _ hr
  · exact division _ (by simp) _ hr
  · change (pp r 0 * c6056 fr pp pub r - (0 + fr r 6062 * 1 + fr r 6063 * 2 + fr r 6064 * 4 + fr r 6065 * 8 + fr r 6066 * 16 + fr r 6067 * 32 + fr r 6068 * 64 + fr r 6069 * 128 + fr r 6070 * 256 + fr r 6071 * 512 + fr r 6072 * 1024 + fr r 6073 * 2048 + fr r 6074 * 4096 + fr r 6075 * 8192 + fr r 6076 * 16384 + fr r 6077 * 32768)) % _ = 0
    rcases load01 r with off | on
    · have zero (k : Nat) (hk : 6062 ≤ k) (hk' : k < 6094) := bits r k off hk hk'
      simp only [off, zero_mul]
      simp (disch := decide) [zero]
    · cases r with
      | zero => simp [c6056, on]
      | succ r => simp [c6056, on]
  · change (pp r 0 * c6057 fr pp pub r - (0 + fr r 6078 * 1 + fr r 6079 * 2 + fr r 6080 * 4 + fr r 6081 * 8 + fr r 6082 * 16 + fr r 6083 * 32 + fr r 6084 * 64 + fr r 6085 * 128 + fr r 6086 * 256 + fr r 6087 * 512 + fr r 6088 * 1024 + fr r 6089 * 2048 + fr r 6090 * 4096 + fr r 6091 * 8192 + fr r 6092 * 16384 + fr r 6093 * 32768)) % _ = 0
    rcases load01 r with off | on
    · have zero (k : Nat) (hk : 6062 ≤ k) (hk' : k < 6094) := bits r k off hk hk'
      simp only [off, zero_mul]
      simp (disch := decide) [zero]
    · cases r with
      | zero => simp [c6057, on]
      | succ r => simp [c6057, on]
  · change ((1-fr r 4375)*c6058 fr pp pub r)%_ = 0
    rcases relBit r with off | on
    · simp [off,(inactive r off).1]
    · simp [on]
  · change ((1-fr r 4375)*c6059 fr pp pub r)%_ = 0
    rcases relBit r with off | on
    · simp [off,(inactive r off).2]
    · simp [on]
  · change (trans T r * ((1 - pp r 3) * (c6056 fr pp pub (nextRow T r) - c6056 fr pp pub r))) % _ = 0
    by_cases inside : r+1 < T
    · rw [trans_of_lt inside, nextRow_of_lt inside]
      rcases end01 r with off | on
      · rcases load01 (r+1) with empty | next
        · simp [c6056, off, empty]
        · exact absurd (L.end_of_next_start r next) (by rw [off]; decide)
      · simp [on]
    · simp [Specie.Trace.trans, inside]
  · change (trans T r * ((1 - pp r 3) * (c6057 fr pp pub (nextRow T r) - c6057 fr pp pub r))) % _ = 0
    by_cases inside : r+1 < T
    · rw [trans_of_lt inside, nextRow_of_lt inside]
      rcases end01 r with off | on
      · rcases load01 (r+1) with empty | next
        · simp [c6057, off, empty]
        · exact absurd (L.end_of_next_start r next) (by rw [off]; decide)
      · simp [on]
    · simp [Specie.Trace.trans, inside]

theorem gates {Sig : Type} (H : Prim) (b : Body Sig)
    (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (pub : ColBuilder.Row) (height : Int) (nonneg : 0 ≤ height) (heightPI : pub 118 + 65536*pub 119 = height)
    (hh : 2 ≤ h) (positive : 0 < segs*h) (fit : (segSpecsOf H b).length ≤ segs) (prices : Priced b height) :
    SatAllModP (traceOfFree T (frOf (witOf (selDataOfBlock' H b h (segSpecsOf H b) pl ld sel rest)) wired)
      (LayoutJoint.ppAll segs h n) pub) ReleaseFeeDivision.pricingGates := by
  let ss := segSpecsOf H b
  let s := selDataOfBlock' H b h ss pl ld sel rest
  let fr := frOf (witOf s) wired
  let pp := LayoutJoint.ppAll segs h n
  have L := LayoutJoint.layout_ppAll segs h n hh
  have tag (r : Nat) : fr r 4375 = if ss[r/h]?.map (·.op) = some 4 then 1 else 0 := by
    change (if decide (otOf ss h r = some 4) then (1:Int) else 0) = _
    simp [otOf]
  have relBit (r : Nat) : fr r 4375 = 0 ∨ fr r 4375 = 1 := by rw [tag]; split_ifs <;> simp
  have startBit (r : Nat) : pp r 0 = 0 ∨ pp r 0 = 1 := by
    change LayoutJoint.ppAll segs h n r 0 = 0 ∨ _
    rw [show pp = LayoutJoint.ppAll segs h n by rfl, L.sc0]; split_ifs <;> simp
  have cells := row_limbs b ss s wired pp pub segs h L positive fit rfl rfl
  have inactive (r : Nat) (off : fr r 4375 = 0) :
      c6056 fr pp pub r = 0 ∧ c6057 fr pp pub r = 0 ∧ c6058 fr pp pub r = 0 ∧ c6059 fr pp pub r = 0 := by
    obtain ⟨gl,gh,fl,fh⟩ := cells r
    rcases amounts H b (r/h) with ⟨_,gz,fz⟩ | ⟨a,_,yes,_,_⟩
    · change grossNat ss (r/h) = 0 at gz
      change feeNat b ss (r/h) = 0 at fz
      simpa [gz,fz] using And.intro gl (And.intro gh (And.intro fl fh))
    · change ss[r/h]?.map (·.op) = some 4 at yes
      simp [tag,yes] at off
  have rate (r : Nat) : SecFee.rateOf (fun c => col c fr pp pub r) = SecFee.bpsAtHeight height := by
    have e := (Specie.Block.EraBps.era_bps_val fr pp pub height nonneg heightPI r).1
    simp only [zero_add] at e
    exact e
  have division := ReleasePricingWitness.division_rows T fr pp pub startBit relBit inactive (by
    intro r _ on
    dsimp only
    rw [rate]
    have rates := SecFee.rate_cases height
    obtain ⟨gl,gh,fl,fh⟩ := cells r
    rcases amounts H b (r/h) with ⟨off,_,_⟩ | ⟨a,mem,yes,gval,fval⟩
    · change ss[r/h]?.map (·.op) ≠ some 4 at off
      simp [tag,off] at on
    · obtain ⟨g0,g1,n0,price⟩ := prices a mem
      change grossNat ss (r/h) = a.gross.toNat at gval
      change feeNat b ss (r/h) = (a.gross-a.net).toNat at fval
      rw [gl,gh,fl,fh,gval,fval]
      have r0 : 0 ≤ 2*SecFee.bpsAtHeight height := by omega
      have fee0 : 0 ≤ a.gross-a.net := price ▸ Int.ediv_nonneg (mul_nonneg r0 g0) (by decide)
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [join32 _ (by omega),join32 _ (by omega), Int.toNat_of_nonneg fee0,Int.toNat_of_nonneg g0]
      exact price)
  apply remaining T segs h fr pp pub L _ relBit (fun r off => (inactive r off).2.2) division
  intro r c off lo hi
  let i := c-6062
  have eq : c = 6062+i := by dsimp [i]; omega
  change frOf (witOf s) wired r c = 0
  rw [eq, ReleaseLimbWitness.gross_bit s wired r i (by dsimp [i]; omega)]
  change (if releaseGrossBits ss h r i then (1:Int) else 0) = 0
  unfold releaseGrossBits
  by_cases first : r%h=0
  · have beyond : segs*h ≤ r := by
      by_contra! before
      change LayoutJoint.ppAll segs h n r 0 = 0 at off
      simp [L.sc0,before,first] at off
    have miss : ss[r/h]? = none := List.getElem?_eq_none_iff.mpr (le_trans fit ((Nat.le_div_iff_mul_le (by omega)).2 beyond))
    simp [first,miss]
  · simp [first]

end Specie.Block.ReleasePricingAtBlock
