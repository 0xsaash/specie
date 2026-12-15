import Specie.Machines.LayoutJoint
import Specie.Block.HeightBindingWitness
import Specie.Machines.BlockPremises
import Specie.Machines.TxToState

/-!
Shows five of the six block-composition components hold of one constructed trace.
`ComponentProofs` assumes the AIR satisfaction, the segment height, three preprocessed layouts
and two weld structures (`Premises.FoldWelds`, `StateWelds`). This file builds a single trace
carrying the layouts and both welds, so everything except the AIR itself is shown jointly
satisfiable. The two welds pin some of the same public cells (height limbs 118 and 119), so
`height_agrees` shows their heights are forced equal; the joint statement is not vacuous. Not
claimed: that this trace satisfies `ModPremises` (its main half is zero). That half belongs to
the column builder.
-/

set_option linter.unusedVariables false

namespace Specie.Block.ComponentWitness

open Specie.Trace Specie.Machines.LockAuth Specie.CV1
open Specie.Block.HeightBindingWitness

/-- Two height-limb bindings on one trace pin the same height. -/
theorem height_agrees {t : Trace} {h1 h2 : Int} {b1 b2 : Nat → Int}
    (B1 : HeightLimbBinding t h1 b1) (B2 : HeightLimbBinding t h2 b2) : h1 = h2 := by
  rw [B1.height_eq, B2.height_eq, ← B1.lo_eq, ← B1.hi_eq, ← B2.lo_eq, ← B2.hi_eq]

/-- The public inputs the welds name, computed from the headers. -/
def pubOf (parentRoot : Word) (hdr : Protocol.Header) (bhdr : Premises.Header) : Row := fun c =>
  if h12 : c < 12 then parentRoot ⟨c, h12⟩
  else if h24 : c < 24 then hdr.stateRoot ⟨c - 12, by omega⟩
  else if h54 : 42 ≤ c ∧ c < 54 then hdr.executionRoot ⟨c - 42, by omega⟩
  else if c = 90 then hdr.baseFee % 65536
  else if c = 91 then hdr.baseFee / 65536
  else if c = 118 then bitSumLo (bitOf hdr.height)
  else if c = 119 then bitSumHi (bitOf hdr.height)
  else if c = 144 then bhdr.has2
  else if c = 158 then bhdr.payloadLen
  else 0

/-- A trace of the class carrying the header's welds, with a row above the block's last. -/
def traceOf (segs h n : Nat) (parentRoot : Word) (hdr : Protocol.Header)
    (bhdr : Premises.Header) : Trace :=
  { T := max (segs * h + 1) (n * 256)
    main := fun _ _ => 0
    pp := Specie.Machines.LayoutJoint.ppAll segs h n
    pub_ := pubOf parentRoot hdr bhdr }

/-- One trace satisfies the layouts and both welds, i.e. all but the AIR component. -/
theorem components_satisfiable (segs h n : Nat) (hsegs : 0 < segs) (h2 : 2 ≤ h) (hn : 0 < n)
    (parentRoot : Word) (hdr : Protocol.Header) (bhdr : Premises.Header)
    (hgt0 : 0 ≤ hdr.height) (hgt1 : hdr.height < 2130706433)
    (hheq : bhdr.height = hdr.height) :
    ∃ t : Trace, Specie.Layout.Layout segs h t.pp
      ∧ Specie.Machines.SigState.BatchLayout t n
      ∧ Specie.Machines.SigState.AuthLayout t n
      ∧ Specie.Premises.FoldWelds t bhdr segs h
      ∧ Specie.Machines.TxToState.StateWelds t hdr parentRoot := by
  have hsh : 0 < segs * h := Nat.mul_pos hsegs (by omega)
  have hT : segs * h < max (segs * h + 1) (n * 256) := lt_of_lt_of_le (by omega) (le_max_left _ _)
  have hbind : ∃ b, HeightLimbBinding (traceOf segs h n parentRoot hdr bhdr) hdr.height b :=
    heightBinding_exists _ hdr.height hgt0 hgt1 rfl rfl
  refine ⟨traceOf segs h n parentRoot hdr bhdr,
          Specie.Machines.LayoutJoint.layout_ppAll segs h n h2, ?_, ?_, ?_, ?_⟩
  · exact { n_pos := hn, rows := le_max_right _ _
            msgdone := fun r => rfl, last := fun r => rfl, glink := fun r => rfl
            msdbind := fun r => rfl, rsdbind := fun r => rfl }
  · exact { row := fun r => rfl, link := fun r => rfl, ht := fun r => rfl, seam := fun r => rfl }
  · exact { preprocessed_pinned := Specie.Machines.LayoutJoint.layout_ppAll segs h n h2
            height_bound := ⟨hsh, hT⟩
            height_binding := by rw [hheq]; exact hbind
            payload_len_weld := rfl
            has2_weld := rfl }
  · refine { r_weld := ?_, r'_weld := ?_, exec_weld := ?_, base_fee_weld := ?_,
             height_binding := hbind }
    · funext i; simp [traceOf, pubOf, i.isLt]
    · funext i
      have ha : ¬ (12 + (i : Nat) < 12) := by omega
      have hb : 12 + (i : Nat) < 24 := by omega
      simp [traceOf, pubOf, ha, hb]
    · funext i
      have h1 : ¬ (42 + (i : Nat) < 12) := by omega
      have h2 : ¬ (42 + (i : Nat) < 24) := by omega
      have h3 : 42 ≤ 42 + (i : Nat) ∧ 42 + (i : Nat) < 54 := by omega
      simp [traceOf, pubOf, h1, h2, h3]
    · show hdr.baseFee = hdr.baseFee % 65536 + 65536 * (hdr.baseFee / 65536)
      omega

end Specie.Block.ComponentWitness
