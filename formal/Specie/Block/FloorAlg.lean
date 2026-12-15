import Specie.Machines.ConstructProbe
import Specie.Gen.ExtractedFloor

/-!
Arithmetic of the output-floor gates Floor.ogc4, ogc5 and ogc6 on a constructed trace.
Each gate checks `amount >= FLOOR = 21000` as a two-limb borrow comparison, at the first row of
an ordinary output that has a neighbouring ordinary output (window flag, column 2968).
The gates are defined by the trace builder from the amount limbs and the window flag, so they
hold arithmetically once the limbs are in 16-bit range and the amount is at least the floor.
No ledger fact is used. The 16-bit bit columns are summed by two column lemmas (`lowsum`,
`highsum`) first, so the gate proofs stay small.
-/

set_option maxHeartbeats 8000000

namespace Specie.Block.FloorAlg

open Specie.Machines.ColBuilder (col)

theorem amt_col0 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) : col 0 fr pp pub r = fr r 0 := rfl
theorem amt_col1 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) : col 1 fr pp pub r = fr r 1 := rfl

theorem col2919 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2919 fr pp pub r = Specie.Machines.ColBuilder.c2919 fr pp pub r := rfl

theorem col2920 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2920 fr pp pub r = Specie.Machines.ColBuilder.c2920 fr pp pub r := rfl

theorem col2921 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2921 fr pp pub r = Specie.Machines.ColBuilder.c2921 fr pp pub r := rfl

theorem col2922 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2922 fr pp pub r = Specie.Machines.ColBuilder.c2922 fr pp pub r := rfl

theorem col2923 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2923 fr pp pub r = Specie.Machines.ColBuilder.c2923 fr pp pub r := rfl

theorem col2924 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2924 fr pp pub r = Specie.Machines.ColBuilder.c2924 fr pp pub r := rfl

theorem col2925 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2925 fr pp pub r = Specie.Machines.ColBuilder.c2925 fr pp pub r := rfl

theorem col2926 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2926 fr pp pub r = Specie.Machines.ColBuilder.c2926 fr pp pub r := rfl

theorem col2927 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2927 fr pp pub r = Specie.Machines.ColBuilder.c2927 fr pp pub r := rfl

theorem col2928 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2928 fr pp pub r = Specie.Machines.ColBuilder.c2928 fr pp pub r := rfl

theorem col2929 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2929 fr pp pub r = Specie.Machines.ColBuilder.c2929 fr pp pub r := rfl

theorem col2930 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2930 fr pp pub r = Specie.Machines.ColBuilder.c2930 fr pp pub r := rfl

theorem col2931 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2931 fr pp pub r = Specie.Machines.ColBuilder.c2931 fr pp pub r := rfl

theorem col2932 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2932 fr pp pub r = Specie.Machines.ColBuilder.c2932 fr pp pub r := rfl

theorem col2933 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2933 fr pp pub r = Specie.Machines.ColBuilder.c2933 fr pp pub r := rfl

theorem col2934 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2934 fr pp pub r = Specie.Machines.ColBuilder.c2934 fr pp pub r := rfl

theorem col2935 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2935 fr pp pub r = Specie.Machines.ColBuilder.c2935 fr pp pub r := rfl

theorem col2936 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2936 fr pp pub r = Specie.Machines.ColBuilder.c2936 fr pp pub r := rfl

theorem col2937 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2937 fr pp pub r = Specie.Machines.ColBuilder.c2937 fr pp pub r := rfl

theorem col2938 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2938 fr pp pub r = Specie.Machines.ColBuilder.c2938 fr pp pub r := rfl

theorem col2939 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2939 fr pp pub r = Specie.Machines.ColBuilder.c2939 fr pp pub r := rfl

theorem col2940 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2940 fr pp pub r = Specie.Machines.ColBuilder.c2940 fr pp pub r := rfl

theorem col2941 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2941 fr pp pub r = Specie.Machines.ColBuilder.c2941 fr pp pub r := rfl

theorem col2942 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2942 fr pp pub r = Specie.Machines.ColBuilder.c2942 fr pp pub r := rfl

theorem col2943 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2943 fr pp pub r = Specie.Machines.ColBuilder.c2943 fr pp pub r := rfl

theorem col2944 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2944 fr pp pub r = Specie.Machines.ColBuilder.c2944 fr pp pub r := rfl

theorem col2945 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2945 fr pp pub r = Specie.Machines.ColBuilder.c2945 fr pp pub r := rfl

theorem col2946 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2946 fr pp pub r = Specie.Machines.ColBuilder.c2946 fr pp pub r := rfl

theorem col2947 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2947 fr pp pub r = Specie.Machines.ColBuilder.c2947 fr pp pub r := rfl

theorem col2948 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2948 fr pp pub r = Specie.Machines.ColBuilder.c2948 fr pp pub r := rfl

theorem col2949 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2949 fr pp pub r = Specie.Machines.ColBuilder.c2949 fr pp pub r := rfl

theorem col2950 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2950 fr pp pub r = Specie.Machines.ColBuilder.c2950 fr pp pub r := rfl

theorem col2951 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2951 fr pp pub r = Specie.Machines.ColBuilder.c2951 fr pp pub r := rfl

theorem col2952 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2952 fr pp pub r = Specie.Machines.ColBuilder.c2952 fr pp pub r := rfl

theorem col2968 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2968 fr pp pub r = Specie.Machines.ColBuilder.c2968 fr pp pub r := rfl

theorem col2967 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2967 fr pp pub r = Specie.Machines.ColBuilder.c2967 fr pp pub r := rfl

theorem col4378 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4378 fr pp pub r = fr r 4378 := rfl

theorem col4375 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4375 fr pp pub r = fr r 4375 := rfl

theorem bits16 (v : Int) : 0 + (v / 1 % 2) * 1 + (v / 2 % 2) * 2 + (v / 4 % 2) * 4 + (v / 8 % 2) * 8 + (v / 16 % 2) * 16 + (v / 32 % 2) * 32 + (v / 64 % 2) * 64 + (v / 128 % 2) * 128 + (v / 256 % 2) * 256 + (v / 512 % 2) * 512 + (v / 1024 % 2) * 1024 + (v / 2048 % 2) * 2048 + (v / 4096 % 2) * 4096 + (v / 8192 % 2) * 8192 + (v / 16384 % 2) * 16384 + (v / 32768 % 2) * 32768 = v % 65536 := by omega

theorem lowsum (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    0 + Specie.Machines.ColBuilder.c2919 fr pp pub r * 1 + Specie.Machines.ColBuilder.c2920 fr pp pub r * 2 + Specie.Machines.ColBuilder.c2921 fr pp pub r * 4 + Specie.Machines.ColBuilder.c2922 fr pp pub r * 8 + Specie.Machines.ColBuilder.c2923 fr pp pub r * 16 + Specie.Machines.ColBuilder.c2924 fr pp pub r * 32 + Specie.Machines.ColBuilder.c2925 fr pp pub r * 64 + Specie.Machines.ColBuilder.c2926 fr pp pub r * 128 + Specie.Machines.ColBuilder.c2927 fr pp pub r * 256 + Specie.Machines.ColBuilder.c2928 fr pp pub r * 512 + Specie.Machines.ColBuilder.c2929 fr pp pub r * 1024 + Specie.Machines.ColBuilder.c2930 fr pp pub r * 2048 + Specie.Machines.ColBuilder.c2931 fr pp pub r * 4096 + Specie.Machines.ColBuilder.c2932 fr pp pub r * 8192 + Specie.Machines.ColBuilder.c2933 fr pp pub r * 16384 + Specie.Machines.ColBuilder.c2934 fr pp pub r * 32768 = (if (Specie.Machines.ColBuilder.c2968 fr pp pub r + Specie.Machines.ColBuilder.c2967 fr pp pub r * fr r 4378 + pp r 0 * fr r 4375) = 0 then (0 : Int) else 1) * ((fr r 0 - 21000 + 65536 * Specie.Machines.ColBuilder.c2951 fr pp pub r) % 65536) := by
  simp only [Specie.Machines.ColBuilder.c2919, Specie.Machines.ColBuilder.c2920, Specie.Machines.ColBuilder.c2921, Specie.Machines.ColBuilder.c2922, Specie.Machines.ColBuilder.c2923, Specie.Machines.ColBuilder.c2924, Specie.Machines.ColBuilder.c2925, Specie.Machines.ColBuilder.c2926, Specie.Machines.ColBuilder.c2927, Specie.Machines.ColBuilder.c2928, Specie.Machines.ColBuilder.c2929, Specie.Machines.ColBuilder.c2930, Specie.Machines.ColBuilder.c2931, Specie.Machines.ColBuilder.c2932, Specie.Machines.ColBuilder.c2933, Specie.Machines.ColBuilder.c2934]
  by_cases hf : (Specie.Machines.ColBuilder.c2968 fr pp pub r + Specie.Machines.ColBuilder.c2967 fr pp pub r * fr r 4378 + pp r 0 * fr r 4375) = 0
  · simp [hf]
  · simp only [if_neg hf, one_mul]; exact bits16 _

theorem highsum (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    0 + Specie.Machines.ColBuilder.c2935 fr pp pub r * 1 + Specie.Machines.ColBuilder.c2936 fr pp pub r * 2 + Specie.Machines.ColBuilder.c2937 fr pp pub r * 4 + Specie.Machines.ColBuilder.c2938 fr pp pub r * 8 + Specie.Machines.ColBuilder.c2939 fr pp pub r * 16 + Specie.Machines.ColBuilder.c2940 fr pp pub r * 32 + Specie.Machines.ColBuilder.c2941 fr pp pub r * 64 + Specie.Machines.ColBuilder.c2942 fr pp pub r * 128 + Specie.Machines.ColBuilder.c2943 fr pp pub r * 256 + Specie.Machines.ColBuilder.c2944 fr pp pub r * 512 + Specie.Machines.ColBuilder.c2945 fr pp pub r * 1024 + Specie.Machines.ColBuilder.c2946 fr pp pub r * 2048 + Specie.Machines.ColBuilder.c2947 fr pp pub r * 4096 + Specie.Machines.ColBuilder.c2948 fr pp pub r * 8192 + Specie.Machines.ColBuilder.c2949 fr pp pub r * 16384 + Specie.Machines.ColBuilder.c2950 fr pp pub r * 32768 = (if (Specie.Machines.ColBuilder.c2968 fr pp pub r + Specie.Machines.ColBuilder.c2967 fr pp pub r * fr r 4378 + pp r 0 * fr r 4375) = 0 then (0 : Int) else 1) * ((fr r 1 - Specie.Machines.ColBuilder.c2951 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c2952 fr pp pub r) % 65536) := by
  simp only [Specie.Machines.ColBuilder.c2935, Specie.Machines.ColBuilder.c2936, Specie.Machines.ColBuilder.c2937, Specie.Machines.ColBuilder.c2938, Specie.Machines.ColBuilder.c2939, Specie.Machines.ColBuilder.c2940, Specie.Machines.ColBuilder.c2941, Specie.Machines.ColBuilder.c2942, Specie.Machines.ColBuilder.c2943, Specie.Machines.ColBuilder.c2944, Specie.Machines.ColBuilder.c2945, Specie.Machines.ColBuilder.c2946, Specie.Machines.ColBuilder.c2947, Specie.Machines.ColBuilder.c2948, Specie.Machines.ColBuilder.c2949, Specie.Machines.ColBuilder.c2950]
  by_cases hf : (Specie.Machines.ColBuilder.c2968 fr pp pub r + Specie.Machines.ColBuilder.c2967 fr pp pub r * fr r 4378 + pp r 0 * fr r 4375) = 0
  · simp [hf]
  · simp only [if_neg hf, one_mul]; exact bits16 _

private theorem product_mod_zero (a b p : Int) (hb : b = 0) : a * b % p = 0 := by simp [hb]

theorem floor_alg {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hwin : ∀ r, (Specie.Machines.ColBuilder.c2968 fr pp pub r + Specie.Machines.ColBuilder.c2967 fr pp pub r * fr r 4378 + pp r 0 * fr r 4375) ≠ 0 → (0 ≤ fr r 0 ∧ fr r 0 ≤ 65535) ∧ (0 ≤ fr r 1 ∧ fr r 1 ≤ 65535) ∧ 21000 ≤ fr r 0 + 65536 * fr r 1) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub)
      [Specie.Extracted.Floor.ogc4, Specie.Extracted.Floor.ogc5, Specie.Extracted.Floor.ogc6] := by
  have hP : (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).pub_ = pub := rfl
  have mc : ∀ r c, (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).main r c = col c fr pp pub r := fun _ _ => rfl
  have pred : (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).pp = pp := rfl
  intro g hg
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · intro r hr
    have hw := hwin r
    simp only [Specie.Extracted.Floor.ogc4, mc, hP, pred, col2919, col2920, col2921, col2922, col2923, col2924, col2925, col2926, col2927, col2928, col2929, col2930, col2931, col2932, col2933, col2934, col2935, col2936, col2937, col2938, col2939, col2940, col2941, col2942, col2943, col2944, col2945, col2946, col2947, col2948, col2949, col2950, col2951, col2952, col2968, col2967, col4378, col4375, amt_col0, amt_col1]
    try rw [lowsum fr pp pub r]
    try rw [highsum fr pp pub r]
    simp only [Specie.Machines.ColBuilder.c2951, Specie.Machines.ColBuilder.c2952]
    by_cases hf : (Specie.Machines.ColBuilder.c2968 fr pp pub r + Specie.Machines.ColBuilder.c2967 fr pp pub r * fr r 4378 + pp r 0 * fr r 4375) = 0
    · simp [hf]
    · obtain ⟨⟨h00, h01⟩, ⟨h10, h11⟩, hamt⟩ := hw hf
      apply product_mod_zero
      simp only [if_neg hf, one_mul]
      by_cases hb1 : fr r 0 < 21000 <;> by_cases hb2 : fr r 1 - 1 < 0 <;> by_cases hb3 : fr r 1 - 0 < 0 <;> simp [hb1, hb2, hb3] <;> omega
  · intro r hr
    have hw := hwin r
    simp only [Specie.Extracted.Floor.ogc5, mc, hP, pred, col2919, col2920, col2921, col2922, col2923, col2924, col2925, col2926, col2927, col2928, col2929, col2930, col2931, col2932, col2933, col2934, col2935, col2936, col2937, col2938, col2939, col2940, col2941, col2942, col2943, col2944, col2945, col2946, col2947, col2948, col2949, col2950, col2951, col2952, col2968, col2967, col4378, col4375, amt_col0, amt_col1]
    try rw [lowsum fr pp pub r]
    try rw [highsum fr pp pub r]
    simp only [Specie.Machines.ColBuilder.c2951, Specie.Machines.ColBuilder.c2952]
    by_cases hf : (Specie.Machines.ColBuilder.c2968 fr pp pub r + Specie.Machines.ColBuilder.c2967 fr pp pub r * fr r 4378 + pp r 0 * fr r 4375) = 0
    · simp [hf]
    · obtain ⟨⟨h00, h01⟩, ⟨h10, h11⟩, hamt⟩ := hw hf
      apply product_mod_zero
      simp only [if_neg hf, one_mul]
      by_cases hb1 : fr r 0 < 21000 <;> by_cases hb2 : fr r 1 - 1 < 0 <;> by_cases hb3 : fr r 1 - 0 < 0 <;> simp [hb1, hb2, hb3] <;> omega
  · intro r hr
    have hw := hwin r
    simp only [Specie.Extracted.Floor.ogc6, mc, hP, pred, col2919, col2920, col2921, col2922, col2923, col2924, col2925, col2926, col2927, col2928, col2929, col2930, col2931, col2932, col2933, col2934, col2935, col2936, col2937, col2938, col2939, col2940, col2941, col2942, col2943, col2944, col2945, col2946, col2947, col2948, col2949, col2950, col2951, col2952, col2968, col2967, col4378, col4375, amt_col0, amt_col1]
    try rw [lowsum fr pp pub r]
    try rw [highsum fr pp pub r]
    simp only [Specie.Machines.ColBuilder.c2951, Specie.Machines.ColBuilder.c2952]
    by_cases hf : (Specie.Machines.ColBuilder.c2968 fr pp pub r + Specie.Machines.ColBuilder.c2967 fr pp pub r * fr r 4378 + pp r 0 * fr r 4375) = 0
    · simp [hf]
    · obtain ⟨⟨h00, h01⟩, ⟨h10, h11⟩, hamt⟩ := hw hf
      apply product_mod_zero
      simp only [if_neg hf, one_mul]
      by_cases hb1 : fr r 0 < 21000 <;> by_cases hb2 : fr r 1 - 1 < 0 <;> by_cases hb3 : fr r 1 - 0 < 0 <;> simp [hb1, hb2, hb3] <;> omega

end Specie.Block.FloorAlg
