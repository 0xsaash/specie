import Specie.Block.CompactWotsOwner

namespace Specie.Block.CompactXmssOwner
open Specie.Poseidon2 CompactSoundness CompactSignature CompactPermProjection CompactOwnerInputs
open Specie.Machines.LockAuth (Word)
open Specie.Protocol.SigVerifyInst Specie.Machines.SigState Specie.Machines.IndexWalk
open Specie.Machines.StateRail (orderL orderR)
open CompactOwnerHash (word rightWord)
open CompactWotsOwner (groupRow)

private theorem same_hash (x y u v : Word) (left : ∀ i, (x i : K) = (u i : K))
    (right : ∀ i, (y i : K) = (v i : K)) : PZ x y = PZ u v := by
  have l : ofWord x = ofWord u := by funext i; simp [ofWord,left]
  have h : ofWord y = ofWord v := by funext i; simp [ofWord,right]
  unfold PZ; rw [l,h]

variable {T : Nat} (block : Matrix T) (count : Nat) (active : Nat → Bool) (sig : Nat → SigWitness) (segs h : Nat)
local notation "fx" => classFixed (T:=T) segs h count
local notation "a" => built block fx count active sig
local notation "g" => groups count active sig
local notation "src" => seed block count sig
local notation "raw" => treeSeed src fx g

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem parent (r : Fin T) (p k : Nat) (inp : p < count) (hk : k < 16)
    (group : r.val/256 = p) (offset : r.val%256 = 133+k) (leaf : 0 ≤ (sig p).leafIndex ∧ (sig p).leafIndex < 2^16) :
    let s := sig p
    let sib := s.sibs ⟨k,hk⟩
    let bit := bitOf s.leafIndex k
    word a r 2264 = PZ (PZ (orderL bit (word a r 1803) sib) (orderR bit (word a r 1803) sib))
      (tweakW s.kpx k (idxOf s.leafIndex k)) := by
  intro s sib bit
  let ix := CompactPathWitness.index count (g).address r.val
  have inside : r.val < count*256 := by omega
  have on : CompactPathWitness.onPath count r.val := by unfold CompactPathWitness.onPath; omega
  have off : r.val%256-133 = k := by omega
  have index : ix = s.leafIndex.toNat / 2^k := by
    have small : s.leafIndex.toNat < 65536 := by dsimp [s]; omega
    simp only [ix,CompactPathWitness.index,ite_eq_left on,group,off,groups,addressOf,s,Nat.mod_eq_of_lt small]
  have bound : ix < 65536 := by rw [index]; exact (Nat.div_le_self _ _).trans_lt (by dsimp [s]; omega)
  have parity : ((ix%2 : Nat) : Int) = bit := by
    rw [index]; simp [bit,bitOf,Int.toNat_of_nonneg leaf.1,s]
  have parentIndex : ((ix/2 : Nat) : Int) = idxOf s.leafIndex k := by
    rw [index,Nat.div_div_eq_div_mul,←pow_succ]; simp [idxOf,s,Int.toNat_of_nonneg leaf.1]
  have read (j : Nat) (hj : j < 55) :
      a r (6203+(1803+j)) = CompactPathWitness.cell (raw r) count (g).address r.val j :=
    CompactPathWitness.path_cell raw fx count (g).address active r j hj
  have node (i : Fin 12) : a r (6203+(1803+i.val)) = raw r (8006+i.val) := by
    simpa only [CompactPathWitness.cell,ite_eq_left (show i.val < 24 by omega)] using read i.val (by omega)
  have brother (i : Fin 12) : raw r (8018+i.val) = (sib i : K) := by
    simpa only [group,off,sib,s] using sibling block fx count active sig r (by omega) (by omega) i
  have bitK : (bit : K) = (ix%2 : Nat) := by rw [←parity]; rfl
  have left (i : Fin 12) : (word a r 1834 i : K) = (orderL bit (word a r 1803) sib i : K) := by
    have eq := read (31+i.val) (by omega)
    simp only [CompactPathWitness.cell,ite_eq_right (by omega : ¬31+i.val < 24),
      ite_eq_right (by omega : 31+i.val ≠ 24),ite_eq_right (by omega : 31+i.val ≠ 25),
      ite_eq_right (by omega : 31+i.val ≠ 26),dite_eq_right (by omega : ¬31+i.val < 31),
      ite_eq_left (by omega : 31+i.val < 43),Nat.add_sub_cancel_left] at eq
    change a r (6203+(1803+(31+i.val))) = (ix%2 : Nat)*raw r (8018+i.val)+(1-(ix%2 : Nat))*raw r (8006+i.val) at eq
    rw [show 1803+(31+i.val)=1834+i.val by omega,brother] at eq
    simp only [orderL,word,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_one,Int.cast_natCast,ZMod.natCast_zmod_val,bitK]
    rw [eq,node]; exact add_comm _ _
  have right (i : Fin 12) : (word a r 1846 i : K) = (orderR bit (word a r 1803) sib i : K) := by
    have eq := read (43+i.val) (by omega)
    simp only [CompactPathWitness.cell,ite_eq_right (by omega : ¬43+i.val < 24),
      ite_eq_right (by omega : 43+i.val ≠ 24),ite_eq_right (by omega : 43+i.val ≠ 25),
      ite_eq_right (by omega : 43+i.val ≠ 26),dite_eq_right (by omega : ¬43+i.val < 31),
      ite_eq_right (by omega : ¬43+i.val < 43),Nat.add_sub_cancel_left] at eq
    change a r (6203+(1803+(43+i.val))) = (ix%2 : Nat)*raw r (8006+i.val)+(1-(ix%2 : Nat))*raw r (8018+i.val) at eq
    rw [show 1803+(43+i.val)=1846+i.val by omega,brother] at eq
    simp only [orderR,word,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_one,Int.cast_natCast,ZMod.natCast_zmod_val,bitK]
    rw [eq,node]; exact add_comm _ _
  have inner : word a r 2049 = PZ (word a r 1834) (word a r 1846) :=
    CompactOwnerHash.hash_output .inner _ fx r
  have outer : word a r 2264 = PZ (word a r 2049) (rightWord .outer a fx r) :=
    CompactOwnerHash.hash_output .outer _ fx r
  rw [outer,inner,same_hash _ _ _ _ left right]
  apply same_hash _ _ _ _ (fun _ => rfl)
  have ht : fx r 60 = (k:K) := by
    simp (config := {decide := true}) [classFixed,Specie.Machines.LayoutJoint.ppAll,inside,
      show 133≤r.val%256 by omega,show r.val%256≤148 by omega,off]
  have pid : a r (6203+1829) = (idxOf s.leafIndex k : K) := by
    rw [←parentIndex]; exact read 26 (by decide)
  have key (i : Fin 4) : a r (6203+(1830+i.val)) = (s.kpx i : K) := by
    have eq := read (27+i.val) (by omega)
    simp only [CompactPathWitness.cell,ite_eq_right (by omega : ¬27+i.val < 24),
      ite_eq_right (by omega : 27+i.val ≠ 24),ite_eq_right (by omega : 27+i.val ≠ 25),
      ite_eq_right (by omega : 27+i.val ≠ 26),dite_eq_left (by omega : 27+i.val < 31),
      CompactPathWitness.key,ite_eq_left on,group,groups,addressOf,Nat.add_sub_cancel_left] at eq
    rw [show 1803+(27+i.val)=1830+i.val by omega] at eq; exact eq
  intro i
  simp only [rightWord,tweakW]
  split <;> first | rfl | (split <;> first | (simpa using ht) | (split <;> first | (simpa using pid) |
    (split <;> first | rfl | simpa using key ⟨i.val-3,by omega⟩)))

set_option maxRecDepth 8192 in
theorem group_owner (p : Nat) (realGroup : p < count) (room : count*256 ≤ T)
    (v : VerifyReconstructed PZ root msg (sig p)) :
    CompactDeleteOrder.groupWord a .owner p = root := by
  let row (n : Nat) (hn : n ≤ 148) : Fin T := groupRow p n (by omega)
  let s := sig p
  let leaf := PZ (efoldOf PZ s 132) (Specie.Machines.WotsChainEndpoint.pkTweakOf s.kp)
  let siblings := fun k => if h : k < 16 then s.sibs ⟨k,h⟩ else Specie.Machines.LockAuth.ZERO
  let node := xnode PZ s.kpx leaf siblings (bitOf s.leafIndex) (idxOf s.leafIndex)
  have link (n : Nat) (path : 132 ≤ n ∧ n < 148) :
      word a (row (n+1) (by omega)) 1803 = word a (row n (by omega)) (if n=132 then 1778 else 2264) := by
    let r := row n (by omega)
    have off : r.val%256 = n := by dsimp [r,row,groupRow]; omega
    have inside : r.val < count*256 := by dsimp [r,row,groupRow]; omega
    have first : fx r 61 = if n=132 then 1 else 0 := by
      simp (config := {decide := true}) [classFixed,Specie.Machines.LayoutJoint.ppAll,off,inside]
    have later (ne : n ≠ 132) : fx r 59 = 1 := by
      simp (config := {decide := true}) [classFixed,Specie.Machines.LayoutJoint.ppAll,off,inside,
        show 133≤n by omega,path.2]
    have on : fx r 61 = 1 ∨ fx r 59 = 1 := by
      by_cases eq : n=132
      · exact Or.inl (by simp [first,eq])
      · exact Or.inr (later eq)
    have next : CompactWide.nextRow r = row (n+1) (by omega) := by
      apply Fin.ext
      change (p*256+n+1)%T = p*256+(n+1)
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    funext j
    have q := CompactNodeWitness.next_path_node (wotsSeed src fx g) fx count active (g).address r
      (by dsimp [r,row,groupRow]; omega) on j
    have sel : (if fx r 61 = 1 then 1778 else 2264 : Nat) = if n=132 then 1778 else 2264 := by
      rw [first]; by_cases isFirst : n=132 <;> simp [isFirst,show (0:K)≠1 by decide]
    rw [next,sel] at q
    exact congrArg (fun z : K => (z.val : Int)) q
  have step (k : Nat) (hk : k < 16) (current : word a (row (133+k) (by omega)) 1803 = node k) :
      word a (row (133+k) (by omega)) 2264 = node (k+1) := by
    have up := parent block count active sig segs h (row (133+k) (by omega)) p k realGroup hk
      (by dsimp [row,groupRow]; omega) (by dsimp [row,groupRow]; omega) v.2.2.2.2.1
    rw [current] at up
    simpa only [node,xnode,siblings,dite_eq_left hk] using up
  have entering (k : Nat) (hk : k < 16) : word a (row (133+k) (by omega)) 1803 = node k := by
    induction k with
    | zero =>
      rw [show word a (row (133+0) (by decide)) 1803 = word a (row 132 (by decide)) 1778 from link 132 (by decide)]
      exact CompactWotsOwner.leaf block count active sig segs h p realGroup room v
    | succ k ih =>
      rw [show word a (row (133+(k+1)) (by omega)) 1803 = word a (row (133+k) (by omega)) 2264 from
        (by simpa only [Nat.add_assoc,ite_eq_right (show 133+k≠132 by omega)] using link (133+k) (by omega))]
      exact step k (by omega) (ih (by omega))
  have final := step 15 (by decide) (entering 15 (by decide))
  rw [←show node 16 = root from v.2.2.2.2.2.symm,←final]
  funext j
  change ((CompactLedger.extend a (p*256+148) (6203+(2264+j.val))).val : Int) = _
  rw [CompactLedger.extend,dite_eq_left (show p*256+148<T by omega)]
  rfl

end Specie.Block.CompactXmssOwner
