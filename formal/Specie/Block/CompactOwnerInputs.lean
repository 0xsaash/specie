import Specie.Block.CompactOwnerHash

namespace Specie.Block.CompactOwnerInputs
open Specie.Poseidon2 Specie.Machines.LockAuth Specie.Protocol.SigVerifyInst
open CompactSoundness CompactDigestWitness
open CompactWordWitness (Groups)
open CompactOwnerHash (word)
open CompactSignedMessage (signatureWords)

def addressOf (s : SigWitness) : CompactPathWitness.Address :=
  ⟨⟨s.leafIndex.toNat % 65536,by omega⟩,fun i => (s.kpx i : K)⟩

def groups (count : Nat) (active : Nat → Bool) (sig : Nat → SigWitness) : Groups :=
  ⟨count,active,fun p => addressOf (sig p),fun p => signatureWords (sig p),fun p i => ((sig p).kp i : K)⟩

def data (sig : Nat → SigWitness) : CompactSpongeWitness.SignatureData :=
  ⟨fun p n i => ((sig p).sigma n i : K), fun p n i => ((sig p).sibs n i : K)⟩

abbrev seed (block : Matrix T) (count : Nat) (sig : Nat → SigWitness) : Matrix T :=
  fun r => CompactSpongeWitness.inputRow (block r) count (data sig) r.val

abbrev endsSeed (src fixed : Matrix T) (g : Groups) :=
  CompactEndsSetWitness.seedOf (CompactWordWitness.seedOf (CompactSpongeWitness.seedOf src fixed g) g) fixed g.toEnds

abbrev wotsSeed (src fixed : Matrix T) (g : Groups) :=
  CompactWotsWitness.wotsSeed (CompactEndsWitness.seedOf (endsSeed src fixed g) fixed g.toEnds)
    fixed g.count g.toEnds.digits

abbrev treeSeed (src fixed : Matrix T) (g : Groups) :=
  CompactNodeWitness.nodeSeed (wotsSeed src fixed g) fixed g.count g.active g.address

abbrev built (block fixed : Matrix T) (count : Nat) (active : Nat → Bool) (sig : Nat → SigWitness) :=
  CompactSpongeWitness.completed (seed block count sig) fixed (groups count active sig)

private theorem passthrough (src fixed : Matrix T) (g : Groups) (r : Fin T) (j : Nat)
    (keep : j < 6215 ∨ 8018 ≤ j) :
    wotsSeed src fixed g r j = src r j := by
  simp only [wotsSeed,CompactWotsWitness.wotsSeed,CompactWotsWitness.prepare,
    CompactWotsWitness.endpointRow,CompactWotsWitness.buildEndpoint,CompactWotsWitness.bits,
    CompactEndsWitness.seedOf,CompactEndsWitness.setupEnds,endsSeed,CompactEndsSetWitness.seedOf,
    CompactEndsSetWitness.setupSet,CompactWordWitness.seedOf,CompactWordWitness.setupWords,
    CompactSpongeWitness.seedOf,CompactSpongeWitness.setupSponge,
    dite_eq_right (by omega : ¬(6862 ≤ j ∧ j < 6874)),
    dite_eq_right (by omega : ¬(6874 ≤ j ∧ j < 6886)),
    dite_eq_right (by omega : ¬(6886 ≤ j ∧ j < 6891)),
    dite_eq_right (by omega : ¬(7106 ≤ j ∧ j < 7118)),
    dite_eq_right (by omega : ¬(7336 ≤ j ∧ j < 7348)),
    ite_eq_right (by omega : j ≠ 6860),ite_eq_right (by omega : j ≠ 6861),ite_eq_right (by omega : j ≠ 7333),ite_eq_right (by omega : j ≠ 7334),ite_eq_right (by omega : j ≠ 7335)]

theorem block_prefix (block fixed : Matrix T) (count : Nat) (active : Nat → Bool)
    (sig : Nat → SigWitness) (r : Fin T) (j : Nat) (hj : j < 6203) :
    built block fixed count active sig r j = block r j := by
  let src := seed block count sig
  let g := groups count active sig
  change CompactSignatureConstruction.fillWide (source (CompactPathWitness.pathSeed
    (treeSeed src fixed g) g.count g.address) fixed g.active) fixed r j = _
  rw [CompactSignatureConstruction.fillWide_block _ _ _ _ hj,
    CompactNodeWitness.source_prefix (wotsSeed src fixed g) _ _ _ _ _ _ (by omega),
    passthrough _ _ _ _ _ (Or.inl (by omega))]
  simp only [src,CompactSpongeWitness.inputRow,ite_eq_left hj]

theorem sigma (block fixed : Matrix T) (count : Nat) (active : Nat → Bool) (sig : Nat → SigWitness)
    (r : Fin T) (inp : r.val/256 < count) (chain : r.val%256 < 133) :
    word (built block fixed count active sig) r 0 =
      CompactInputWords.fieldWord ((sig (r.val/256)).sigma (r.val%256)) := by
  let src := seed block count sig
  let g := groups count active sig
  funext i
  have keep : ∀ i : Fin 12, CompactSignatureWiring.slotFor (3759+i.val) = none := by decide +kernel
  simp only [CompactOwnerHash.word,Nat.zero_add]
  change ((CompactSignatureConstruction.fillWide (source (CompactPathWitness.pathSeed (treeSeed src fixed g) g.count g.address) fixed g.active) fixed r (6203+i.val)).val : Int) = _
  rw [CompactSignatureConstruction.fillWide_other _ _ _ _ (keep i),
    CompactNodeWitness.source_prefix (wotsSeed src fixed g) _ _ _ _ _ _ (by omega),
    passthrough _ _ _ _ _ (Or.inl (by omega))]
  simp [src,CompactSpongeWitness.inputRow,inp,chain,data,CompactInputWords.fieldWord,
    show ¬6203+i.val < 6203 by omega,show 6203+i.val < 6215 by omega]

theorem sibling (block fixed : Matrix T) (count : Nat) (active : Nat → Bool) (sig : Nat → SigWitness)
    (r : Fin T) (inp : r.val/256 < count) (path : 133 ≤ r.val%256 ∧ r.val%256 < 149) (i : Fin 12) :
    let g := groups count active sig
    let src := seed block count sig
    treeSeed src fixed g r (8018+i.val) = ((sig (r.val/256)).sibs ⟨r.val%256-133,by omega⟩ i : K) := by
  intro g src
  unfold treeSeed CompactNodeWitness.nodeSeed CompactNodeWitness.setupNode
  rw [dite_eq_right (by omega),passthrough _ _ _ _ _ (Or.inr (by omega))]
  simp [src,CompactSpongeWitness.inputRow,data,inp,path,show ¬8018+i.val < 6203 by omega,
    show ¬r.val%256 < 133 by omega,show 8018+i.val < 8030 by omega]

end Specie.Block.CompactOwnerInputs
