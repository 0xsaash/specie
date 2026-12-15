import Specie.Machines.ReleaseFeeRanges
import Specie.Machines.ReleaseGrossAtBlock

namespace Specie.Machines.ReleaseFeeAtBlock

open Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.ConstructProbe
open Specie.Machines.WitnessOf Specie.Lift Specie.Machines.ColBuilder Specie.Trace
open Specie.Extracted.ReleaseFeeAccum

set_option maxRecDepth 60000
set_option maxHeartbeats 2000000

private theorem gates_of (T segs h : Nat) (fr pp : Nat → ColBuilder.Row) (pub : ColBuilder.Row)
    (L : Specie.Layout.Layout segs h pp)
    (bits : ∀ r c, pp r 0 = 0 → 6127 ≤ c → c < 6159 → fr r c = 0) :
    SatAllModP (traceOfFree T fr pp pub) ReleaseFeeRanges.rangeGates := by
  have load01 (r : Nat) : pp r 0 = 0 ∨ pp r 0 = 1 := by
    rw [L.sc0]; split_ifs <;> simp
  have end01 (r : Nat) : pp r 3 = 0 ∨ pp r 3 = 1 := by
    rw [L.smlast]; split_ifs <;> simp
  intro g hg r hr
  simp only [ReleaseFeeRanges.rangeGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (pp r 0 * c6058 fr pp pub r - (0 + fr r 6127 * 1 + fr r 6128 * 2 + fr r 6129 * 4 + fr r 6130 * 8 + fr r 6131 * 16 + fr r 6132 * 32 + fr r 6133 * 64 + fr r 6134 * 128 + fr r 6135 * 256 + fr r 6136 * 512 + fr r 6137 * 1024 + fr r 6138 * 2048 + fr r 6139 * 4096 + fr r 6140 * 8192 + fr r 6141 * 16384 + fr r 6142 * 32768)) % _ = 0
    rcases load01 r with off | on
    · have zero (k : Nat) (hk : 6127 ≤ k) (hk' : k < 6159) := bits r k off hk hk'
      simp only [off, zero_mul]
      simp (disch := decide) [zero]
    · cases r with
      | zero => simp [c6058, on]
      | succ r => simp [c6058, on]
  · change (pp r 0 * c6059 fr pp pub r - (0 + fr r 6143 * 1 + fr r 6144 * 2 + fr r 6145 * 4 + fr r 6146 * 8 + fr r 6147 * 16 + fr r 6148 * 32 + fr r 6149 * 64 + fr r 6150 * 128 + fr r 6151 * 256 + fr r 6152 * 512 + fr r 6153 * 1024 + fr r 6154 * 2048 + fr r 6155 * 4096 + fr r 6156 * 8192 + fr r 6157 * 16384 + fr r 6158 * 32768)) % _ = 0
    rcases load01 r with off | on
    · have zero (k : Nat) (hk : 6127 ≤ k) (hk' : k < 6159) := bits r k off hk hk'
      simp only [off, zero_mul]
      simp (disch := decide) [zero]
    · cases r with
      | zero => simp [c6059, on]
      | succ r => simp [c6059, on]
  · change (first r * c6060 fr pp pub r) % _ = 0
    cases r with
    | zero => simp [c6060]
    | succ r => simp [first]
  · change (first r * c6061 fr pp pub r) % _ = 0
    cases r with
    | zero => simp [c6061]
    | succ r => simp [first]
  · change (trans T r * ((1 - pp r 3) * (c6058 fr pp pub (nextRow T r) - c6058 fr pp pub r))) % _ = 0
    by_cases inside : r+1 < T
    · rw [trans_of_lt inside, nextRow_of_lt inside]
      rcases end01 r with off | on
      · rcases load01 (r+1) with empty | next
        · simp [c6058, off, empty]
        · exact absurd (L.end_of_next_start r next) (by rw [off]; decide)
      · simp [on]
    · simp [Specie.Trace.trans, inside]
  · change (trans T r * ((1 - pp r 3) * (c6059 fr pp pub (nextRow T r) - c6059 fr pp pub r))) % _ = 0
    by_cases inside : r+1 < T
    · rw [trans_of_lt inside, nextRow_of_lt inside]
      rcases end01 r with off | on
      · rcases load01 (r+1) with empty | next
        · simp [c6059, off, empty]
        · exact absurd (L.end_of_next_start r next) (by rw [off]; decide)
      · simp [on]
    · simp [Specie.Trace.trans, inside]
  · change (trans T r * ((1 - pp r 3) * (c6060 fr pp pub (nextRow T r) - c6060 fr pp pub r))) % _ = 0
    by_cases inside : r+1 < T
    · rw [trans_of_lt inside, nextRow_of_lt inside]
      rcases end01 r with off | on <;> simp [c6060, *]
    · simp [Specie.Trace.trans, inside]
  · change (trans T r * ((1 - pp r 3) * (c6061 fr pp pub (nextRow T r) - c6061 fr pp pub r))) % _ = 0
    by_cases inside : r+1 < T
    · rw [trans_of_lt inside, nextRow_of_lt inside]
      rcases end01 r with off | on <;> simp [c6061, *]
    · simp [Specie.Trace.trans, inside]
  · change (trans T r * (pp r 3 * (c6060 fr pp pub (nextRow T r) - c6060 fr pp pub r - c6058 fr pp pub r))) % _ = 0
    by_cases inside : r+1 < T
    · rw [trans_of_lt inside, nextRow_of_lt inside]
      rcases end01 r with off | on <;> simp [c6060, *]
    · simp [Specie.Trace.trans, inside]
  · change (trans T r * (pp r 3 * (c6061 fr pp pub (nextRow T r) - c6061 fr pp pub r - c6059 fr pp pub r))) % _ = 0
    by_cases inside : r+1 < T
    · rw [trans_of_lt inside, nextRow_of_lt inside]
      rcases end01 r with off | on <;> simp [c6061, *]
    · simp [Specie.Trace.trans, inside]

theorem gates {Sig : Type} (H : Specie.Protocol.Prim) (b : Specie.Protocol.Body Sig)
    (ss : List Specie.Protocol.ExecLink.OpSpec) (T segs h n pl ld sel : Nat)
    (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St) (pub : ColBuilder.Row)
    (hh : 2 ≤ h) (fit : ss.length ≤ segs) :
    SatAllModP (traceOfFree T (frOf (witOf (selDataOfBlock' H b h ss pl ld sel rest)) wired)
      (LayoutJoint.ppAll segs h n) pub) ReleaseFeeRanges.rangeGates := by
  let fr := frOf (witOf (selDataOfBlock' H b h ss pl ld sel rest)) wired
  let pp := LayoutJoint.ppAll segs h n
  have L := LayoutJoint.layout_ppAll segs h n hh
  have clear (r i : Nat) (off : pp r 0 = 0) : releaseFeeBits b ss h r i = false := by
    change LayoutJoint.ppAll segs h n r 0 = 0 at off
    rw [L.sc0] at off
    dsimp only [releaseFeeBits]
    split_ifs with enabled
    · have small : r / h < segs := lt_of_lt_of_le enabled.2.2 fit
      have inside := (Nat.div_lt_iff_lt_mul (by omega : 0 < h)).mp small
      simp [inside, enabled.1] at off
    · rfl
  have bits (r c : Nat) (off : pp r 0 = 0) (lo : 6127 ≤ c) (hi : c < 6159) : fr r c = 0 := by
    interval_cases c <;> change (if releaseFeeBits b ss h r _ then (1 : Int) else 0) = 0 <;> simp [clear r _ off]
  exact gates_of T segs h fr pp pub L bits

end Specie.Machines.ReleaseFeeAtBlock
