import Specie.Block.CompactSoundness

/-!
Proves the full compact schedule holds on the matrix constructed for a modeled block: every
request equality, flag and per-lane count booleanity, routed input equality and physical
permutation of lanes 3 to 7. Soundness needs only the weaker `CompactSchedule.Gates`; this
completeness result shows an honest prover can also meet every scheduling constraint.
-/
namespace Specie.Block.CompactSchedule
open Specie.Poseidon2 CompactConsumers CompactLane3
open CompactSoundness (Matrix RetainedSat rowInputs)

/-- Request columns in Rust's summation order for physical lanes 3 through 7. -/
def laneFlags : Fin 5 → List Nat
  | 0 => [3743, 3744, 3746, 3749, 3751, 3752, 3757]
  | 1 => [3747, 3753, 3758]
  | 2 => [3748, 3754]
  | 3 => [3745, 3750, 3755]
  | 4 => [3756]

def laneCount (r : Nat → K) (i : Fin 5) : K :=
  (laneFlags i).foldl (fun acc j => acc + r j) 0

/-- All request, booleanity and routing equalities, together with the physical permutations. -/
structure FullGates (r pp pn pi : Nat → K) : Prop extends Gates r pp pn pi where
  flagBool : ∀ s : Producer, r (CompactConsumers.flag s) * (r (CompactConsumers.flag s) - 1) = 0
  countBool : ∀ lane, laneCount r lane * (laneCount r lane - 1) = 0

theorem full_of_joint (g : CompactLane7.JointRow r pp pn pi x live seen more) (hh : 6 ≤ x.height) :
    FullGates r pp pn pi := by
  let L := g.lanes345
  have lane3 := CompactLane3.request_eq L.requests3 L.selectors
  have lane4 := CompactLane4.flag_eq L.requests4 L.selectors L.window
  have lane5 := CompactLane5.flag_eq L.requests5 L.selectors L.digest
  have lane6 := CompactLane6.flag_eq g.requests6 L.selectors hh g.schedule6
  have bool {v : K} {p : Prop} (eq : v = bit p) : v*(v-1) = 0 := by
    rw [eq]; unfold bit; split <;> simp
  refine ⟨of_joint g, ?_, ?_⟩
  · intro s
    cases s with
    | lane3 i => exact bool (lane3 i)
    | lane4 i => exact bool (lane4 i)
    | lane5 i => exact bool (lane5 i)
    | lane6 i => exact bool (lane6 i)
    | change => exact CompactLane7.count_boolean g
  · intro i
    fin_cases i <;> simp only [laneCount,laneFlags,List.foldl_cons,List.foldl_nil,zero_add]
    · exact CompactLane3.count_boolean hh lane3
    · exact CompactLane4.count_boolean L.requests4 L.selectors L.window
    · exact CompactLane5.count_boolean L.requests5 L.selectors L.digest
    · exact CompactLane6.count_boolean g.requests6 L.selectors hh g.schedule6
    · exact CompactLane7.count_boolean g

open Specie.Protocol Specie.Machines.WitnessSel Specie.Machines.SegGrammar Specie.Machines.LayoutJoint
open Specie.Gen.WitnessBool CompactLane3Witness

/-- One compact witness for the whole body meets the full schedule on every row, cyclically. -/
theorem scheduled_matrix_of_block (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → St) (pub : Nat → Int) (gross : Fin b.releases.length → UInt64)
    (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (groups T : Nat)
    (room : segs*h ≤ T) :
    let fixed := fun (n : Fin T) (j : Nat) => (ppAll segs h groups n.val j : K)
    let pi := fun j => (pub j : K)
    ∃ a : Matrix T,
      (∀ n, CompactLane7.PhysicalRow H b h pl ld sel rest wired pub gross segs groups T n (a n)) ∧
      ∀ n, FullGates (a n) (fixed n) (fixed (CompactWide.nextRow n)) pi := by
  intro fixed pi
  obtain ⟨a,rows⟩ := CompactLane7.rows_of_block H b h pl ld sel rest wired pub gross hs hcb hh fits groups T room
  exact ⟨a,rows,fun n => full_of_joint (rows n).1 hh⟩

end Specie.Block.CompactSchedule
