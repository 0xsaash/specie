import Specie.Block.CompactWotsGates
import Specie.Machines.SigLift

/-!
Proves that the signature batch trace built on the class fixed-column schedule has the layout
the signature lemmas assume: the XMSS authentication layout, boolean message mask columns, and
per-group layouts for the group, each of its sixteen words, the message sponge and the chain
index column. These facts connect the generic signature-state proofs to the compact AIR's
actual fixed columns.
-/

namespace Specie.Block.CompactSignatureLayout
set_option maxRecDepth 8192
open Specie.Poseidon2 Specie.Machines.LayoutJoint Specie.Machines.SigState CompactSoundness CompactSignature
open Specie.Machines.WotsChecksum Specie.Machines.WotsSponge Specie.Machines.WotsPacking

variable (a : Matrix T) (pi : Nat → K) (segs h groups : Nat)
local notation "bt" => batchTrace a (classFixed segs h groups) pi

theorem auth (fit : groups*256 ≤ T) : AuthLayout bt groups := by
  constructor <;> intro r <;> by_cases inside : r < T
  all_goals first
    | (simp only [batchTrace,CompactLedger.trace,CompactLedger.extend,dite_eq_left inside,classFixed,ppAll];
       simp (config := {decide := true}) only [↓reduceIte]; split <;> rfl)
    | (simp only [batchTrace,CompactLedger.trace,CompactLedger.extend,dite_eq_right inside]; split <;> first | rfl | omega)
    | (have small : r%256-133 < Specie.Poseidon2.p := by change _ < 2130706433; omega
       simp only [batchTrace,CompactLedger.trace,CompactLedger.extend,dite_eq_left inside,classFixed,ppAll]
       simp (config := {decide := true}) only [↓reduceIte]
       split <;> first | rfl | simp only [Int.cast_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt small])

/-- The message-lemma mask columns are boolean on the class schedule. -/
theorem laneCanon : Specie.Machines.MsgLaneLift.LaneCanon bt := by
  have mask (r c : Nat) (hc : c ∈ [0,33,34,35]) : (bt).pp r c = 0 ∨ (bt).pp r c = 1 := by
    by_cases inside : r < T
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;>
        simp only [batchTrace,CompactLedger.trace,CompactLedger.extend,dite_eq_left inside,classFixed,ppAll,Specie.Layout.ppOf] <;>
        simp (config := {decide := true}) only [↓reduceIte] <;> split <;> decide
    · left; simp [batchTrace,CompactLedger.trace,CompactLedger.extend,inside]
  refine ⟨(CompactLedger.canonical _ _ _).main,mask,?_,fun r _ => mask r 0 (by decide)⟩
  intro r hr
  left
  change r < T at hr
  simp (config := {decide := true}) [batchTrace,CompactLedger.trace,CompactLedger.extend,hr]

-- Columns 43 to 52 repeat in each group, except 47, which selects the last group.
private def localPP (k c : Nat) : Int := (((ppAll 0 0 1 k c : Int) : K).val : Int)

private theorem localCell {g k c : Nat} (fit : groups*256 ≤ T) (hg : g < groups) (hk : k < 256)
    (lo : 43 ≤ c) (hi : c ≤ 52) (notBind : c ≠ 47) : (bt).pp (g*256+k) c = localPP k c := by
  have inside : g*256+k < groups*256 := by omega
  have r : g*256+k < T := by omega
  have rem : (g*256+k)%256 = k := by omega
  unfold batchTrace CompactLedger.trace CompactLedger.extend localPP
  simp only [dite_eq_left r,classFixed]
  apply congrArg (fun x : Int => (((x : K).val : Nat) : Int))
  interval_cases c <;> try contradiction
  all_goals unfold ppAll; simp (config := {decide := true}) only
    [↓reduceIte,inside,rem,Nat.one_mul,Nat.mod_eq_of_lt hk,hk,true_and]

/-- Each signature group of 256 rows has the expected group layout. -/
theorem group {g : Nat} (fit : groups*256 ≤ T) (hg : g < groups) : GroupLayout bt (g*256) := by
  have cell {k c : Nat} := localCell a pi segs h groups (k:=k) (c:=c) fit hg
  have cert : ∀ i : Fin 133, localPP i.val 51 = wt i.val := by decide +kernel
  refine ⟨by change g*256+132 < T; omega,?_,?_,?_,?_,?_,?_⟩
  · exact (cell (k:=0) (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)
  · exact (cell (k:=0) (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)
  · intro k pos bound
    rw [cell (by change k ≤ 132 at bound; omega) (by decide) (by decide) (by decide)]
    exact (by decide +kernel : ∀ k : Fin 133, 0 < k.val → localPP k.val 44 = 0) ⟨k,by change k ≤ 132 at bound; omega⟩ pos
  · intro k pos bound
    rw [cell (by change k < 132 at bound; omega) (by decide) (by decide) (by decide)]
    exact (by decide +kernel : ∀ k : Fin 132, 0 < k.val → localPP k.val 45 = 1) ⟨k,bound⟩ pos
  · exact (cell (k:=132) (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)
  · intro k bound
    exact (cell (by change k ≤ 132 at bound; omega) (by decide) (by decide) (by decide)).trans (cert ⟨k,by change k ≤ 132 at bound; omega⟩)

theorem word {g j : Nat} (fit : groups*256 ≤ T) (hg : g < groups) (hj : j < 16) :
    WordLayout bt (g*256+8*j) := by
  have cell {k c : Nat} := localCell a pi segs h groups (k:=k) (c:=c) fit hg
  refine ⟨by change g*256+8*j+7 < T; omega,?_,?_,?_,?_⟩
  · exact (cell (by omega) (by decide) (by decide) (by decide)).trans ((by decide +kernel : ∀ j : Fin 16, localPP (8*j.val) 48 = 1) ⟨j,hj⟩)
  · intro m hm
    rw [Nat.add_assoc,cell (by omega) (by decide) (by decide) (by decide)]
    exact (by decide +kernel : ∀ j : Fin 16, ∀ m : Fin 7, localPP (8*j.val+m.val) 49 = 1) ⟨j,hj⟩ ⟨m,hm⟩
  · rw [Nat.add_assoc,cell (by omega) (by decide) (by decide) (by decide)]
    exact (by decide +kernel : ∀ j : Fin 16, localPP (8*j.val+7) 52 = 1) ⟨j,hj⟩
  · intro m hm
    rw [Nat.add_assoc,cell (by omega) (by decide) (by decide) (by decide)]
    exact (by decide +kernel : ∀ j : Fin 16, ∀ m : Fin 8, localPP (8*j.val+m.val) 50 = 4^m.val) ⟨j,hj⟩ ⟨m,by omega⟩

theorem sponge {g : Nat} (fit : groups*256 ≤ T) (hg : g < groups) : SpongeLayout bt (g*256) :=
  ⟨by change g*256+128 < T; omega,(group a pi segs h groups fit hg).first,
   fun j m hj hm => (word a pi segs h groups fit hg hj).wadv m hm,
   fun j hj => (word a pi segs h groups fit hg hj).wend⟩

/-- Fixed column 43 holds the chain row index `k` on the first 133 rows of each group. -/
theorem chainIndex {g k : Nat} (fit : groups*256 ≤ T) (hg : g < groups) (hk : k ≤ 132) :
    (bt).pp (g*256+k) 43 = (k : Int) :=
  (localCell a pi segs h groups fit hg (by omega) (by decide) (by decide) (by decide)).trans
    ((by decide +kernel : ∀ i : Fin 133, localPP i.val 43 = (i.val : Int)) ⟨k,by omega⟩)

end Specie.Block.CompactSignatureLayout
