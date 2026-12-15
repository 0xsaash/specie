import Specie.Block.CompactChainProjection
import Specie.Block.CompactTreeProjection
import Specie.Block.CompactSignedMessage

namespace Specie.Block.CompactOwnerHash
open Specie.Poseidon2 Specie.Machines.LockAuth CompactSoundness CompactDigestWitness
open CompactPermProjection CompactSignatureConstruction CompactRetainedProgram
open Specie.Machines.WotsChainEndpoint Specie.Machines.SigState

def word (a : Matrix T) (r : Fin T) (j : Nat) : Word :=
  fun i => ((a r (6203+(j+i.val))).val : Int)

def leftColumn : OwnerSite → Nat
  | .chain0 => 0 | .chain1 => 203 | .chain2 => 418 | .ends => 671
  | .pk => 879 | .inner => 1834 | .outer => 2049

def digit (a : Matrix T) (r : Fin T) : Int :=
  ((a r (6203+657) + a r (6203+658)*2).val : Int)

def rightWord (s : OwnerSite) (a fixed : Matrix T) (r : Fin T) : Word :=
  let kp := fun i : Fin 5 => ((a r (6203+(683+i.val))).val : Int)
  let chain := chainTweakOf kp ((fixed r 43).val : Int)
  match s with
  | .chain0 => chain (digit a r)
  | .chain1 => chain (digit a r+1)
  | .chain2 => chain (digit a r+2)
  | .ends => word a r 659
  | .pk => pkTweakOf kp
  | .inner => word a r 1846
  | .outer => tweakW (fun i => ((a r (6203+(1830+i.val))).val : Int))
      ((fixed r 60).val : Int) ((a r (6203+1829)).val : Int)

private theorem readCell (a fixed : Matrix T) (r : Fin T) (j : Nat) :
    cell (rowInputs true a fixed (fun _ => 0) r) j = a r (6203+j) :=
by
  change CompactWide.read (a r) (3759+j) = _
  simp [CompactWide.read,show ¬3759+j < 1903 by omega,show ¬3759+j < 2118 by omega,
    show ¬3759+j < 2333 by omega,show ¬3759+j < 2548 by omega]

private theorem fromSite (s : OwnerSite) (src fixed : Matrix T) (r : Fin T) :
    let a := fillWide src fixed
    let e := rowInputs true a fixed (fun _ => 0) r
    Specie.Gen.GenPermRaw.RawPermBlock (cell e) s.base (s.state e) := by
  intro a e
  have window : Window e s.slot := by
    intro k hk
    have limits := of_decide_eq_true hk
    have bounds : 2638 ≤ k ∧ k-2638 < 2640 := by cases s <;> simp only [OwnerSite.slot] at limits <;> omega
    have member : CompactSignatureWiring.isPermutation k = true := by
      cases s <;> simp only [OwnerSite.slot] at limits <;>
        simp [CompactSignatureWiring.isPermutation,CompactSignatureWiring.sites] <;> omega
    have eq := permutation_equations src fixed (fun _ => 0) r ⟨k-2638,bounds.2⟩
    simpa only [Nat.add_sub_of_le bounds.1] using eq (by simpa only [Nat.add_sub_of_le bounds.1] using member)
  cases s <;> first | exact chain0Block _ window | exact chain1Block _ window | exact chain2Block _ window
                    | exact endsBlock _ window | exact pkBlock _ window | exact innerBlock _ window | exact outerBlock _ window

set_option maxHeartbeats 6000000 in
private theorem lanes (s : OwnerSite) (a fixed : Matrix T) (r : Fin T) (j : Nat) (hj : j < 24) :
    s.state (rowInputs true a fixed (fun _ => 0) r) j =
      packW (ofWord (word a r (leftColumn s))) (ofWord (rightWord s a fixed r)) j := by
  have C (k : Nat) : (OwnerSite.col k).eval (rowInputs true a fixed (fun _ => 0) r) =
      a r (6203+k) := CompactNodeWitness.signature_main _ _ _ _ _
  have F (k : Nat) : (Pattern.op (.fixed false k)).eval (rowInputs true a fixed (fun _ => 0) r) = fixed r k := rfl
  have L (k : Nat) : (Pattern.op (.lit k)).eval (rowInputs true a fixed (fun _ => 0) r) = (k:K) := rfl
  have addP (x y : Pattern) : (x.add y).eval (rowInputs true a fixed (fun _ => 0) r) =
      x.eval (rowInputs true a fixed (fun _ => 0) r) + y.eval (rowInputs true a fixed (fun _ => 0) r) := rfl
  have mulP (x y : Pattern) : (x.mul y).eval (rowInputs true a fixed (fun _ => 0) r) =
      x.eval (rowInputs true a fixed (fun _ => 0) r) * y.eval (rowInputs true a fixed (fun _ => 0) r) := rfl
  cases s <;> interval_cases j <;> simp (config := {decide := true}) [OwnerSite.state,OwnerSite.lane,
    OwnerSite.chainLane,OwnerSite.pp,OwnerSite.lit,packW,ofWord,leftColumn,rightWord,word,
    chainTweakOf,pkTweakOf,tweakW,Specie.Machines.WotsPermLiftRaw.DOM_CHAIN,
    Specie.Machines.WotsPermLiftRaw.DOM_PK,DOM_TREE,digit,addP,mulP,C,F,L]

theorem hash_output (s : OwnerSite) (src fixed : Matrix T) (r : Fin T) :
    let a := fillWide src fixed
    word a r (s.base+191) = PZ (word a r (leftColumn s)) (rightWord s a fixed r) := by
  intro a
  have B := CompactChangeWord.withInput (Specie.Gen.GenPermConnect.raw_to_perm (fromSite s src fixed r))
    (lanes s a fixed r)
  funext i
  have out := Specie.Machines.PermFaithful.perm_block_faithful B i.val (by omega)
  rw [readCell] at out
  exact congrArg (fun z : K => (z.val : Int)) out

end Specie.Block.CompactOwnerHash
