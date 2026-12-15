import Specie.Block.CompactOwnerInputs

set_option maxRecDepth 8192

namespace Specie.Block.CompactWotsOwner
open Specie.Poseidon2 CompactSoundness CompactSignature CompactDigestWitness CompactPermProjection CompactOwnerInputs
open Specie.Protocol.SigVerifyInst Specie.Machines.WotsChainEndpoint
open Specie.Machines.LockAuth (Word)
open CompactOwnerHash (word rightWord)
open CompactInputWords (fieldWord)

theorem normal_hash (x y : Word) : fieldWord (PZ x y) = PZ x y := by
  funext i; simp [fieldWord,PZ]

theorem hash_normal_left (x y : Word) : PZ (fieldWord x) y = PZ x y := by
  have eq : ofWord (fieldWord x) = ofWord x := by funext i; simp [ofWord,fieldWord]
  unfold PZ; rw [eq]

private theorem same_right (x y z : Word) (same : ∀ i, (y i : K) = (z i : K)) :
    PZ x y = PZ x z := by
  have eq : ofWord y = ofWord z := by funext i; simp [ofWord,same]
  unfold PZ; rw [eq]

variable {T : Nat} (block : Matrix T) (count : Nat) (active : Nat → Bool) (sig : Nat → SigWitness) (segs h : Nat)
local notation "fx" => classFixed (T:=T) segs h count
local notation "a" => built block fx count active sig
local notation "g" => groups count active sig
local notation "src" => seed block count sig

private theorem key_at (r : Fin T) (inp : r.val/256 < count) (chain : r.val%256 < 133) (i : Fin 5) :
    a r (6203+(683+i.val)) = ((sig (r.val/256)).kp i : K) := by
  have eq := CompactEndsWitness.read_key (endsSeed src fx g) fx (g).toEnds r i
  change a r _ = (if r.val < count*256 ∧ r.val%256 < 133 then ((sig (r.val/256)).kp i : K) else 0) at eq
  rwa [ite_eq_left (show r.val < count*256 ∧ r.val%256 < 133 by omega)] at eq

private theorem chain_tag (kp : Fin 5 → Int) (kc : Fin 5 → Int) (index step : Int)
    (same : ∀ i, (kc i : K) = (kp i : K)) (x : Word) :
    PZ x (chainTweakOf kc index step) = PZ x (chainTweakOf kp index step) := by
  apply same_right; intro i; unfold chainTweakOf
  split <;> first | rfl | (split <;> first | rfl | (split <;> first | rfl | (split <;> first | rfl | apply same)))

set_option maxHeartbeats 1200000 in
theorem endpoint (r : Fin T) (inp : r.val/256 < count) (chain : r.val%256 < 133)
    (v : VerifyReconstructed PZ root msg (sig (r.val/256))) :
    word a r 659 = fieldWord (endsOf PZ (sig (r.val/256)) (r.val%256)) := by
  let d := CompactWotsWitness.digitAt count (g).toEnds.digits r.val
  let s := sig (r.val/256)
  let n := r.val%256
  let kp := fun i : Fin 5 => ((a r (6203+(683+i.val))).val : Int)
  let tw := chainTweakOf s.kp (n:Int)
  have D : ((d.val : Nat) : Int) = s.digits n := by
    simpa [d,CompactWotsWitness.digitAt,inp,chain,groups,CompactWordWitness.Groups.toEnds,s,n] using
      CompactSignedMessage.signature_digits v ⟨r.val%256,chain⟩
  have physical : CompactOwnerHash.digit a r = (d.val : Int) := by
    have eq := CompactEndsWitness.digit_value (endsSeed src fx g) fx (g).toEnds r
    change a r _ + a r _ * 2 = (d.val : K) at eq
    unfold CompactOwnerHash.digit
    rw [eq]; simp [Nat.mod_eq_of_lt (show d.val < Specie.Poseidon2.p by change d.val < 2130706433; omega)]
  have rowIndex : ((fx r 43).val : Int) = n := by
    have raw : fx r 43 = (n : K) := by
      simp (config := {decide := true}) [classFixed,Specie.Machines.LayoutJoint.ppAll,show r.val < count*256 by omega,chain,n]
      rfl
    rw [raw,ZMod.val_natCast,Nat.mod_eq_of_lt (by change n < 2130706433; dsimp [n]; omega)]
  have same (i : Fin 5) : (kp i : K) = (s.kp i : K) := by
    simpa only [kp,Int.cast_natCast,ZMod.natCast_zmod_val] using key_at block count active sig segs h r inp chain i
  have tags (x : Word) (j : Int) := chain_tag s.kp kp (n:Int) j same x
  have step0 : word a r 203 = PZ (word a r 0) (tw d.val) := by
    have eq : word a r 203 = PZ (word a r 0) (rightWord .chain0 a fx r) :=
      CompactOwnerHash.hash_output .chain0 _ fx r
    rw [eq]; simpa only [rightWord,rowIndex,physical] using tags (word a r 0) d.val
  have step1 : word a r 418 = PZ (word a r 203) (tw (d.val+1)) := by
    have eq : word a r 418 = PZ (word a r 203) (rightWord .chain1 a fx r) :=
      CompactOwnerHash.hash_output .chain1 _ fx r
    rw [eq]; simpa only [rightWord,rowIndex,physical] using tags (word a r 203) (d.val+1)
  have step2 : word a r 633 = PZ (word a r 418) (tw (d.val+2)) := by
    have eq : word a r 633 = PZ (word a r 418) (rightWord .chain2 a fx r) :=
      CompactOwnerHash.hash_output .chain2 _ fx r
    rw [eq]; simpa only [rightWord,rowIndex,physical] using tags (word a r 418) (d.val+2)
  have endWord : word a r 659 = word a r (CompactSignatureConstruction.chainBase d-3759) := by
    funext i
    exact congrArg (fun z : K => (z.val : Int)) (CompactWotsWitness.endpoint_choice _ fx count (g).toEnds.digits active (g).address r i)
  have first := sigma block fx count active sig r inp chain
  change word a r 659 = fieldWord (chainFrom PZ tw (s.digits n) (s.sigma n))
  rw [←D,endWord]
  generalize d = q at step0 step1 step2 ⊢
  fin_cases q <;> simp [CompactSignatureConstruction.chainBase,chainFrom,step2,step1,step0,first,
    hash_normal_left,normal_hash,s,n]

theorem hash_normal_right (x y : Word) : PZ x (fieldWord y) = PZ x y := by
  apply same_right; intro i; simp [fieldWord]

def groupRow (p n : Nat) (inside : p*256+n < T) : Fin T := ⟨p*256+n,inside⟩

theorem leaf (p : Nat) (realGroup : p < count) (room : count*256 ≤ T)
    (v : VerifyReconstructed PZ root msg (sig p)) :
    word a (groupRow p 132 (by omega)) 1778 =
      PZ (efoldOf PZ (sig p) 132) (pkTweakOf (sig p).kp) := by
  let row (n : Nat) (hn : n ≤ 132) : Fin T := groupRow p n (by omega)
  have idx (n : Nat) (hn : n ≤ 132) : (row n hn).val/256 = p := by dsimp [row,groupRow]; omega
  have off (n : Nat) (hn : n ≤ 132) : (row n hn).val%256 = n := by dsimp [row,groupRow]; omega
  have ends (n : Nat) (hn : n ≤ 132) :
      word a (row n hn) 659 = fieldWord (endsOf PZ (sig p) n) := by
    have eq := endpoint block count active sig segs h (row n hn)
      (by rw [idx n hn]; omega) (by rw [off n hn]; omega) (by simpa only [idx] using v)
    simpa only [idx,off] using eq
  have update (n : Nat) (hn : n < 132) :
      word a (row (n+1) (by omega)) 671 = word a (row n (by omega)) (if n=0 then 659 else 879) := by
    let r := row n (by omega)
    have next : CompactWide.nextRow r = row (n+1) (by omega) := by
      apply Fin.ext
      change (p*256+n+1)%T = p*256+(n+1)
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    funext j
    have eq := CompactEndsWitness.next_left (endsSeed src fx g) fx (g).toEnds room r
      (by change r.val < count*256 ∧ r.val%256 < 132; dsimp [r,row,groupRow]; omega) j
    rw [next,show r.val%256 = n from off n (by omega)] at eq
    exact congrArg (fun z : K => (z.val : Int)) eq
  have hash (n : Nat) (hn : n ≤ 132) :
      word a (row n hn) 879 = PZ (word a (row n hn) 671) (word a (row n hn) 659) :=
    CompactOwnerHash.hash_output .ends _ fx _
  have accumulated (n : Nat) (hn : n < 132) :
      word a (row (n+1) (by omega)) 671 = fieldWord (efoldOf PZ (sig p) n) := by
    induction n with
    | zero => rw [update 0 hn]; exact ends 0 (by decide)
    | succ n ih =>
      rw [update (n+1) hn,ite_eq_right (by omega),hash (n+1) (by omega),ih (by omega),ends (n+1) (by omega)]
      rw [efoldOf,normal_hash,hash_normal_left,hash_normal_right]
  let r := row 132 (by decide)
  have full : word a r 879 = efoldOf PZ (sig p) 132 := by
    rw [show word a r 879 = _ from hash 132 (by decide)]
    rw [show word a r 671 = _ from accumulated 131 (by decide),show word a r 659 = _ from ends 132 (by decide),
      hash_normal_left,hash_normal_right]
    rfl
  change word a r 1778 = _
  rw [show word a r 1778 = PZ (word a r 879) (rightWord .pk a fx r) from
    CompactOwnerHash.hash_output .pk _ fx r,full]
  apply same_right
  have kp (i : Fin 5) : a r (6203+(683+i.val)) = ((sig p).kp i : K) := by
    simpa only [idx,r] using key_at block count active sig segs h r
      (by dsimp [r,row,groupRow]; omega) (by dsimp [r,row,groupRow]; omega) i
  intro i
  simp only [rightWord,pkTweakOf]
  split <;> first | rfl | (split <;> first | rfl | (rename_i h; simpa using kp ⟨i.val-1,by omega⟩))

end Specie.Block.CompactWotsOwner
