import Specie.Machines.DigestRows
import Specie.Machines.DigestList
import Specie.Protocol.ExecLink

/-!
The op list of the constructed trace equals the wire op table.

`DigestRows.gate_rows` selects the rows (row 1 of every segment after the coinbase ones),
`DigestList.opList_segments` turns that into a map of the leaf over the segments, and
`ExecLink.opTable_eq_map` says the wire table is the same map over `opSpecs`. The remaining premise
is the per-segment leaf equation `hleaf`: the trace's leaf `P opWord RIGHTB` on row 1 of segment `j`
is `specLeaf` of that segment's spec.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.DigestAssemble

open Specie.Trace Specie.Machines.WitnessInput Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Machines.OpDigest
open Specie.Machines.ConstructProbe Specie.Machines.LockAuth

/-- Given the per-segment leaf equation, the trace's op list is the wire op table. -/
theorem oplist_eq_table {Sig : Type} (H : Specie.Protocol.Prim) (b : Specie.Protocol.Body Sig) (T segs h n : Nat)
    (s : SelData) (wired : Nat → Nat → Specie.Poseidon2.St) (pub : Specie.Machines.ColBuilder.Row)
    (P : Specie.Machines.LockAuth.Word → Specie.Machines.LockAuth.Word → Specie.Machines.LockAuth.Word)
    (hp : opPreds (otOf (segSpecsOf H b) h) s) (hh : 2 ≤ h)
    (h1 : 1 ≤ b.coinbase.length) (h2 : b.coinbase.length ≤ 2)
    (hL : (segSpecsOf H b).length ≤ segs) (hT : segs * h < T)
    (hscb : s.pSCB2 = fun r => decide (r / h = 1 ∧ 2 ≤ b.coinbase.length))
    (hops : ∀ j (hj : j < (segSpecsOf H b).length), b.coinbase.length ≤ j → (segSpecsOf H b)[j].op ≤ 5)
    (hleaf : ∀ j (hj : j < (segSpecsOf H b).length), b.coinbase.length ≤ j →
      P (opWord (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (j * h + 1))
        (Specie.Machines.LockAuth.word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (j * h + 1) 1018)
        = Specie.Protocol.ExecLink.specLeaf H (segSpecsOf H b)[j]) :
    opList (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) P
      ((traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).T - 1) = Specie.Protocol.opTable H b := by
  set t := traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub with ht
  have hT' : t.T = T := rfl
  obtain ⟨hz, hne1⟩ := Specie.Machines.DigestRows.gate_rows T segs h n s wired (segSpecsOf H b) pub hp hh b.coinbase.length h1 h2 hL hscb hops
  have hne : ∀ j, b.coinbase.length ≤ j → j < (segSpecsOf H b).length →
      opGate t (j * h + 1) ≠ 0 := fun j a b' => by rw [hne1 j a b']; exact one_ne_zero
  have hlen : (segSpecsOf H b).length * h ≤ t.T - 1 := by
    have := Nat.mul_le_mul_right h hL
    omega
  rw [Specie.Machines.DigestList.opList_segments t P h (segSpecsOf H b).length b.coinbase.length hh hz hne hlen]
  rw [Specie.Machines.DigestList.filter_range_map (segSpecsOf H b) b.coinbase.length _ (Specie.Protocol.ExecLink.specLeaf H)
    (fun j hj hc => hleaf j hj hc)]
  have hdrop : (segSpecsOf H b).drop b.coinbase.length = Specie.Protocol.ExecLink.opSpecs H b := by
    unfold segSpecsOf
    rw [List.drop_left' (by simp)]
  rw [hdrop, Specie.Protocol.ExecLink.opTable_eq_map]

end Specie.Machines.DigestAssemble
