import Specie.Block.ComponentWitness
import Specie.Machines.KoalaLift

/-!
Canonical cells are inhabited: the premise `Specie.Machines.LiftCore.CanonCells` is satisfiable.
Every generated lift reads `CanonCells` (the field prime is prime and every main and public cell
is a canonical residue) as a hypothesis, and a hypothesis with no model would make those theorems
vacuous. The trace built by `ComponentWitness` is canonical: its main half is zero, and its public
half is canonical exactly when the header's words are residues, its base fee fits in 32 bits and
its two framing scalars are residues. The height cells need no extra hypothesis, since the bit
sums are bounded by their own bit weights, which is proved here.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

namespace Specie.Block.CanonWitness

open Specie.Trace Specie.Machines.LockAuth Specie.CV1
open Specie.Block.HeightBindingWitness

/-- The low limb is bounded by its sixteen bit weights, so it is below 2^16. -/
theorem bitSumLo_range (b : Nat → Int) (hb : ∀ i, i < 31 → b i = 0 ∨ b i = 1) :
    0 ≤ bitSumLo b ∧ bitSumLo b < 65536 := by
  have hb2 : ∀ i, i < 31 → 0 ≤ b i ∧ b i ≤ 1 := fun i hi => by
    rcases hb i hi with h | h <;> omega
  simp only [bitSumLo]
  have h0 := hb2 0 (by omega);  have h1 := hb2 1 (by omega)
  have h2 := hb2 2 (by omega);  have h3 := hb2 3 (by omega)
  have h4 := hb2 4 (by omega);  have h5 := hb2 5 (by omega)
  have h6 := hb2 6 (by omega);  have h7 := hb2 7 (by omega)
  have h8 := hb2 8 (by omega);  have h9 := hb2 9 (by omega)
  have h10 := hb2 10 (by omega); have h11 := hb2 11 (by omega)
  have h12 := hb2 12 (by omega); have h13 := hb2 13 (by omega)
  have h14 := hb2 14 (by omega); have h15 := hb2 15 (by omega)
  omega

/-- The high limb carries fifteen bits, so it is below 2^15. -/
theorem bitSumHi_range (b : Nat → Int) (hb : ∀ i, i < 31 → b i = 0 ∨ b i = 1) :
    0 ≤ bitSumHi b ∧ bitSumHi b < 32768 := by
  have hb2 : ∀ i, i < 31 → 0 ≤ b i ∧ b i ≤ 1 := fun i hi => by
    rcases hb i hi with h | h <;> omega
  simp only [bitSumHi]
  have h16 := hb2 16 (by omega); have h17 := hb2 17 (by omega)
  have h18 := hb2 18 (by omega); have h19 := hb2 19 (by omega)
  have h20 := hb2 20 (by omega); have h21 := hb2 21 (by omega)
  have h22 := hb2 22 (by omega); have h23 := hb2 23 (by omega)
  have h24 := hb2 24 (by omega); have h25 := hb2 25 (by omega)
  have h26 := hb2 26 (by omega); have h27 := hb2 27 (by omega)
  have h28 := hb2 28 (by omega); have h29 := hb2 29 (by omega)
  have h30 := hb2 30 (by omega)
  omega

/-- The constructed trace has canonical cells when the header's words are residues. -/
theorem canonCells_traceOf (segs h n : Nat) (parentRoot : Word) (hdr : Protocol.Header)
    (bhdr : Premises.Header)
    (hpar : ∀ i : Fin 12, 0 ≤ parentRoot i ∧ parentRoot i < 2130706433)
    (hst : ∀ i : Fin 12, 0 ≤ hdr.stateRoot i ∧ hdr.stateRoot i < 2130706433)
    (hex : ∀ i : Fin 12, 0 ≤ hdr.executionRoot i ∧ hdr.executionRoot i < 2130706433)
    (hfee : 0 ≤ hdr.baseFee ∧ hdr.baseFee < 4294967296)
    (hhas2 : 0 ≤ bhdr.has2 ∧ bhdr.has2 < 2130706433)
    (hplen : 0 ≤ bhdr.payloadLen ∧ bhdr.payloadLen < 2130706433) :
    Specie.Machines.LiftCore.CanonCells
      (Specie.Block.ComponentWitness.traceOf segs h n parentRoot hdr bhdr) where
  prime := Specie.Machines.MsgLane.koala_prime
  main := by
    intro r c
    show (0 : Int) ≤ 0 ∧ (0 : Int) < 2130706433
    exact ⟨le_refl 0, by norm_num⟩
  pub := by
    intro i
    have hlo := bitSumLo_range (bitOf hdr.height) (fun j _ => bitOf_01 hdr.height j)
    have hhi := bitSumHi_range (bitOf hdr.height) (fun j _ => bitOf_01 hdr.height j)
    have hm : 0 ≤ hdr.baseFee % 65536 ∧ hdr.baseFee % 65536 < 65536 :=
      ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
    have hd : 0 ≤ hdr.baseFee / 65536 ∧ hdr.baseFee / 65536 < 65536 := by
      constructor
      · exact Int.ediv_nonneg hfee.1 (by norm_num)
      · exact Int.ediv_lt_of_lt_mul (by norm_num) (by omega)
    show 0 ≤ Specie.Block.ComponentWitness.pubOf parentRoot hdr bhdr i
      ∧ Specie.Block.ComponentWitness.pubOf parentRoot hdr bhdr i < 2130706433
    unfold Specie.Block.ComponentWitness.pubOf
    split_ifs with c1 c2 c3 c4 c5 c6 c7 c8
    · exact hpar _
    · exact hst _
    · exact hex _
    · omega
    · omega
    · omega
    · omega
    · exact hhas2
    · exact hplen
    · exact ⟨le_refl 0, by norm_num⟩

/-- Non-vacuity: some trace satisfies `CanonCells`. -/
theorem canonCells_satisfiable : ∃ t : Trace, Specie.Machines.LiftCore.CanonCells t :=
  ⟨Specie.Block.ComponentWitness.traceOf 1 32 1 (fun _ => 0)
      { formatVersion := 0, height := 0, prevId := fun _ => 0, payloadRoot := fun _ => 0
        nTime := 0, nBits := 0, nNonce := 0, stateRoot := fun _ => 0, rulesVersion := 0
        extraNonce := 0, ringRoot := fun _ => 0, executionRoot := fun _ => 0
        bridgeRoot := fun _ => 0, baseFee := 0 }
      { height := 0, payloadLen := 0, has2 := 0 },
   canonCells_traceOf 1 32 1 _ _ _
     (fun _ => ⟨le_refl 0, by norm_num⟩) (fun _ => ⟨le_refl 0, by norm_num⟩)
     (fun _ => ⟨le_refl 0, by norm_num⟩) ⟨le_refl 0, by norm_num⟩
     ⟨le_refl 0, by norm_num⟩ ⟨le_refl 0, by norm_num⟩⟩

end Specie.Block.CanonWitness
