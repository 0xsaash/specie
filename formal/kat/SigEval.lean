import Specie.Protocol.SigVerifyInst
import Specie.Block.NativeBlock
import Specie.Machines.ExpandLiftRaw
import Specie.Machines.AuthPathFold
import Specie.Machines.MsgConnection
import Specie.Machines.DigitExtraction
import Specie.Machines.Poseidon2Spec
import Specie.Machines.FieldCollision
import Mathlib.Tactic

/-!
Wire-signature verifier on arrays, with an adapter into `NativeVerify`.

`wire_sig` instantiates `SigVerify := NativeVerifyAtMsg PZ E`, whose conjuncts transcribe
`xmss_sig::verify`. This module is an array evaluator for that verification, with proofs that it
computes the model's definitions, plus an adapter turning a concrete verification into the
predicate.

Direction: computed root equals claimed root, plus decoding correspondences (words from the seed,
digits from the words, leaf index bound, arrays carrying the witness's field data), gives
`NativeVerify PZ EZ root seed s`, and at a message built from that seed `NativeVerifyAtMsg`. It does
not infer seed equality from message equality, assume expansion injectivity, or equate a trace
signature with a wire signature. Everything is stated at the concrete `PZ` and `EZ`, so there is no
new oracle. The four canonicality hypotheses (`sigma`, `auth`, `kp`, `kp_tree`) are what the wire
decoder enforces; the fifth, `words`, is derived (`canon_wordsA`).
-/

set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Specie.SigEval

open Specie.Machines.LockAuth Specie.Poseidon2 Specie.PermEval Specie.DigEval
open Specie.Protocol.SigVerifyInst Specie.Machines.WotsChainEndpoint Specie.Machines.SigState Specie.Machines.ExpandLiftRaw
open Specie.Machines.DigitExtraction


/-- `pzA` agrees with the permutation on all 24 lanes, not only the first twelve. -/
theorem pzA_lane {a b : Array K} {x y : Word} (ha : Holds a x) (hb : Holds b y) {i : Nat} (hi : i < 24) :
    (pzA a b).getD i 0 = permute (packW (ofWord x) (ofWord y)) i := by
  have hagree : Agree (fun j => if j < 12 then a.getD j 0 else b.getD (j - 12) 0)
      (packW (ofWord x) (ofWord y)) := by
    intro j hj
    simp only [packW]
    split
    · rename_i h12; exact ha j h12
    · rename_i h12; exact hb (j - 12) (by omega)
  calc (pzA a b).getD i 0
      = permute (fun j => if j < 12 then a.getD j 0 else b.getD (j - 12) 0) i := by
        simpa [pzA] using permArr_agree _ i hi
    _ = permute (packW (ofWord x) (ofWord y)) i := permute_congr hagree i hi


/-- `expand_seed_to_message`: permute [seed, DOM_DIGEST, 0^11], reusing `pzA`. -/
def expandA (d : Word) : Array K := pzA (toA12 d) (toA12 domDigestW)

theorem expandA_lane (d : Word) {i : Nat} (hi : i < 24) :
    (expandA d).getD i 0 = permute (packW (ofWord d) (ofWord domDigestW)) i :=
  pzA_lane (holds_toA12 d) (holds_toA12 domDigestW) hi

/-- The sixteen packed words, from an already-computed expansion. -/
def wordsOfA (e : Array K) : List Int :=
  (List.range 16).map (fun j => ((e.getD j 0).val : Int) % 65536)

def wordsA (d : Word) : List Int := wordsOfA (expandA d)

/-- The words are the model's `txWords` of the seed. -/
theorem wordsA_eq (d : Word) : wordsA d = Specie.Machines.MsgConnection.txWords EZ d := by
  simp only [wordsA, wordsOfA, Specie.Machines.MsgConnection.txWords]
  refine List.map_congr_left ?_
  intro j hj
  have hj16 : j < 16 := List.mem_range.1 hj
  rw [dif_pos hj16, expandA_lane d (by omega)]
  rfl

/-- Every word is canonical, being a residue mod 2^16 and 2^16 < p. -/
theorem canon_wordsA (d : Word) : ∀ w ∈ wordsA d, Specie.Machines.FieldCollision.Canon w := by
  intro w hw
  simp only [wordsA, wordsOfA, List.mem_map] at hw
  obtain ⟨j, _, rfl⟩ := hw
  refine ⟨Int.emod_nonneg _ (by norm_num), ?_⟩
  have := Int.emod_lt_of_pos (((expandA d).getD j 0).val : Int) (show (0:Int) < 65536 by norm_num)
  omega


/-- The 128 message digits, materialised once. -/
def msgDigs (words : List Int) : List Int := (List.range 128).map (fun i => msgDigitOf words i)

theorem msgDigs_get (words : List Int) {i : Nat} (hi : i < 128) :
    (msgDigs words).getD i 0 = msgDigitOf words i := by
  rw [msgDigs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- A bounded sum expressed as a fold, so the harness runs one pass. -/
theorem foldl_range_msgSum (f : Nat → Int) :
    ∀ n, (List.range n).foldl (fun a i => a + f i) 0 = msgSum f n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; rfl

/-- The checksum 384 minus the sum of the 128 message digits, over materialised digits. -/
def csOfA (m : List Int) : Int := 384 - (List.range 128).foldl (fun a i => a + m.getD i 0) 0

theorem csOfA_eq (words : List Int) : csOfA (msgDigs words) = csOf words := by
  simp only [csOfA, csOf, foldl_range_msgSum]
  rw [msgSum_congr 128 (fun i hi => msgDigs_get words hi)]

/-- The full digit vector: 128 message digits then five base-4 checksum digits. -/
def digitsOfA (m : List Int) (cs : Int) : List Int :=
  (List.range 133).map (fun i => if i < 128 then m.getD i 0 else (cs / 4 ^ (i - 128)) % 4)

def digitsA (words : List Int) : List Int := digitsOfA (msgDigs words) (csOfA (msgDigs words))

/-- The digits are the model's `digitsOf` of those words. -/
theorem digitsA_get (words : List Int) {i : Nat} (hi : i < 133) :
    (digitsA words).getD i 0 = digitsOf words i := by
  have h : (digitsA words).getD i 0
      = (if i < 128 then (msgDigs words).getD i 0 else csOfA (msgDigs words) / 4 ^ (i - 128) % 4) := by
    simp only [digitsA, digitsOfA]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp
  rw [h, csOfA_eq, digitsOf]
  split
  · rename_i hlt; exact msgDigs_get words hlt
  · rfl


/-- The addressed tweak block [DOM_CHAIN, chain, step, kp(5), 0^4]. -/
def chainTweakA (kp : Fin 5 → Int) (chainIdx step : Int) : Array K := toA12 (chainTweakOf kp chainIdx step)

/-- Runs a WOTS chain from digit d up to the fixed top step (L = 3). -/
def chainFromA (tw : Int → Array K) (d : Int) (x : Array K) : Array K :=
  if d = 0 then pzA (pzA (pzA x (tw 0)) (tw 1)) (tw 2)
  else if d = 1 then pzA (pzA x (tw 1)) (tw 2)
  else if d = 2 then pzA x (tw 2)
  else x

theorem chainFromA_holds {tw : Int → Array K} {twW : Int → Word} (htw : ∀ j, Holds (tw j) (twW j))
    {x : Array K} {xw : Word} (hx : Holds x xw) (d : Int) :
    Holds (chainFromA tw d x) (chainFrom PZ twW d xw) := by
  by_cases h0 : d = 0
  · simp only [chainFromA, chainFrom, if_pos h0]
    exact pzA_holds (pzA_holds (pzA_holds hx (htw 0)) (htw 1)) (htw 2)
  by_cases h1 : d = 1
  · simp only [chainFromA, chainFrom, if_neg h0, if_pos h1]
    exact pzA_holds (pzA_holds hx (htw 1)) (htw 2)
  by_cases h2 : d = 2
  · simp only [chainFromA, chainFrom, if_neg h0, if_neg h1, if_pos h2]
    exact pzA_holds hx (htw 2)
  · simp only [chainFromA, chainFrom, if_neg h0, if_neg h1, if_neg h2]
    exact hx

/-- Chain i run from its digit, the model's `endsOf` on arrays. -/
def endsA (kp : Fin 5 → Int) (digits : Nat → Int) (sig : Nat → Array K) (i : Nat) : Array K :=
  chainFromA (chainTweakA kp (i : Int)) (digits i) (sig i)

theorem endsA_holds {s : SigWitness} {sig : Nat → Array K}
    (hsig : ∀ i, Holds (sig i) (s.sigma i)) (i : Nat) :
    Holds (endsA s.kp s.digits sig i) (endsOf PZ s i) :=
  chainFromA_holds (fun j => holds_toA12 _) (hsig i) _

/-- The ordered fold of the endpoints in chain-index order. -/
def efoldA (ends : Nat → Array K) : Nat → Array K
  | 0 => ends 0
  | k + 1 => pzA (efoldA ends k) (ends (k + 1))

theorem efoldA_holds {s : SigWitness} {ends : Nat → Array K}
    (h : ∀ i, Holds (ends i) (endsOf PZ s i)) : ∀ k, Holds (efoldA ends k) (efoldOf PZ s k) := by
  intro k
  induction k with
  | zero => exact h 0
  | succ k ih => exact pzA_holds ih (h (k + 1))

/-- The WOTS public key (tree leaf): the endpoint fold, then the tweaked pk_tag absorb. -/
def leafA (kp : Fin 5 → Int) (ends : Nat → Array K) : Array K :=
  pzA (efoldA ends 132) (toA12 (pkTweakOf kp))

theorem leafA_holds {s : SigWitness} {ends : Nat → Array K}
    (h : ∀ i, Holds (ends i) (endsOf PZ s i)) :
    Holds (leafA s.kp ends) (PZ (efoldOf PZ s 132) (pkTweakOf s.kp)) :=
  pzA_holds (efoldA_holds h 132) (holds_toA12 _)


/-- `orderL b x y = (1-b)*x + b*y` on arrays, in arithmetic form. -/
def ordLA (b : Int) (x y : Array K) : Array K :=
  Array.ofFn (fun i : Fin 12 => (1 - (b : K)) * x.getD i.val 0 + (b : K) * y.getD i.val 0)

theorem ordLA_holds {x y : Array K} {xw yw : Word} (hx : Holds x xw) (hy : Holds y yw) (b : Int) :
    Holds (ordLA b x y) (Specie.Machines.StateRail.orderL b xw yw) := by
  intro i hi
  have hget : (ordLA b x y).getD i 0 = (1 - (b : K)) * x.getD i 0 + (b : K) * y.getD i 0 := by
    simp [ordLA, Array.getD, hi]
  rw [hget, hx i hi, hy i hi]
  simp only [Specie.Machines.StateRail.orderL, ofWord, dif_pos hi]
  push_cast
  ring

/-- `orderR` is `orderL` with the operands exchanged. -/
theorem ordRA_holds {x y : Array K} {xw yw : Word} (hx : Holds x xw) (hy : Holds y yw) (b : Int) :
    Holds (ordLA b y x) (Specie.Machines.StateRail.orderR b xw yw) := by
  have h := ordLA_holds hy hx b
  first | exact h | simpa only [Specie.Machines.StateRail.orderL, Specie.Machines.StateRail.orderR] using h

/-- One tree level, taking the node below as a parameter. -/
def levelA (kpx : Fin 4 → Int) (b : Int) (k : Nat) (ix : Int) (n sib : Array K) : Array K :=
  pzA (pzA (ordLA b n sib) (ordLA b sib n)) (toA12 (tweakW kpx k ix))

def xnodeA (kpx : Fin 4 → Int) (leaf : Array K) (sibs : Nat → Array K) (bits idx : Nat → Int) :
    Nat → Array K
  | 0 => leaf
  | k + 1 => levelA kpx (bits k) k (idx k) (xnodeA kpx leaf sibs bits idx k) (sibs k)

theorem xnodeA_holds {kpx : Fin 4 → Int} {leaf : Array K} {leafW : Word}
    {sibs : Nat → Array K} {sibsW : Nat → Word} {bits idx : Nat → Int}
    (hleaf : Holds leaf leafW) (hsibs : ∀ k, Holds (sibs k) (sibsW k)) :
    ∀ m, Holds (xnodeA kpx leaf sibs bits idx m) (xnode PZ kpx leafW sibsW bits idx m) := by
  intro m
  induction m with
  | zero => exact hleaf
  | succ k ih =>
    simp only [xnodeA, xnode, levelA]
    exact pzA_holds (pzA_holds (ordLA_holds ih (hsibs k) _) (ordRA_holds ih (hsibs k) _))
      (holds_toA12 _)


/-- The computed root: chain each element, compress to the leaf, fold the path. -/
def rootA (s : SigWitness) (sig sibs : Nat → Array K) : Array K :=
  xnodeA s.kpx (leafA s.kp (endsA s.kp s.digits sig)) sibs
    (Specie.Machines.IndexWalk.bitOf s.leafIndex) (Specie.Machines.IndexWalk.idxOf s.leafIndex) 16

/-- Every limb of a tree fold is canonical. -/
theorem canon_xnode {kpx : Fin 4 → Int} {leafW : Word} {sibsW : Nat → Word} {bits idx : Nat → Int}
    (hleaf : ∀ i : Fin 12, Specie.Machines.FieldCollision.Canon (leafW i)) :
    ∀ (m : Nat) (i : Fin 12), Specie.Machines.FieldCollision.Canon (xnode PZ kpx leafW sibsW bits idx m i) := by
  intro m
  induction m with
  | zero => exact fun i => hleaf i
  | succ k _ => intro i; simp only [xnode]; exact canon_PZ _ _ i

/-- The adapter: a concrete verification plus decoding correspondences gives `NativeVerify`. -/
theorem nativeVerify_of_eval {s : SigWitness} {seed root : Word} {sig sibs : Nat → Array K}
    (hsigC : ∀ i, i < 133 → ∀ j, Specie.Machines.FieldCollision.Canon (s.sigma i j))
    (hsibC : ∀ k : Fin 16, ∀ j, Specie.Machines.FieldCollision.Canon (s.sibs k j))
    (hkpC : ∀ j, Specie.Machines.FieldCollision.Canon (s.kp j))
    (hkpxC : ∀ j, Specie.Machines.FieldCollision.Canon (s.kpx j))
    (hwords : s.words = wordsA seed)
    (hdig : ∀ i, i < 133 → s.digits i = (digitsA s.words).getD i 0)
    (hidx : 0 ≤ s.leafIndex ∧ s.leafIndex < 2 ^ 16)
    (hsig : ∀ i, Holds (sig i) (s.sigma i))
    (hsib : ∀ k, Holds (sibs k) (if h : k < 16 then s.sibs ⟨k, h⟩ else ZERO))
    (hroot : root = wordOfK (rootA s sig sibs)) :
    NativeVerify PZ EZ root seed s := by
  have hwf : WellFormed s :=
    { sigma := hsigC, sibs := hsibC, kp := hkpC, kpx := hkpxC,
      words := by rw [hwords]; exact canon_wordsA seed }
  refine ⟨hwf, by rw [hwords, wordsA_eq], ?_, hidx, ?_⟩
  · intro i hi
    rw [hdig i hi, digitsA_get s.words hi]
  · rw [hroot]
    refine wordOfK_of_holds ?_ (canon_xnode (fun i => canon_PZ _ _ i) 16)
    exact xnodeA_holds (leafA_holds (endsA_holds hsig)) hsib 16

/-- The adapter at the transaction's message, built from the seed it was handed. -/
theorem nativeAtMsg_of_eval {s : SigWitness} {seed root : Word} {sig sibs : Nat → Array K}
    (hsigC : ∀ i, i < 133 → ∀ j, Specie.Machines.FieldCollision.Canon (s.sigma i j))
    (hsibC : ∀ k : Fin 16, ∀ j, Specie.Machines.FieldCollision.Canon (s.sibs k j))
    (hkpC : ∀ j, Specie.Machines.FieldCollision.Canon (s.kp j))
    (hkpxC : ∀ j, Specie.Machines.FieldCollision.Canon (s.kpx j))
    (hwords : s.words = wordsA seed)
    (hdig : ∀ i, i < 133 → s.digits i = (digitsA s.words).getD i 0)
    (hidx : 0 ≤ s.leafIndex ∧ s.leafIndex < 2 ^ 16)
    (hsig : ∀ i, Holds (sig i) (s.sigma i))
    (hsib : ∀ k, Holds (sibs k) (if h : k < 16 then s.sibs ⟨k, h⟩ else ZERO))
    (hroot : root = wordOfK (rootA s sig sibs)) :
    Specie.Block.NativeBlock.NativeVerifyAtMsg PZ EZ root (Specie.Machines.MsgLane.txMessage EZ PZ seed) s :=
  ⟨seed, rfl, nativeVerify_of_eval hsigC hsibC hkpC hkpxC hwords hdig hidx hsig hsib hroot⟩


/-- Signature element i, materialised. -/
def sigOf (s : SigWitness) (i : Nat) : Array K := toA12 (s.sigma i)
/-- Sibling k, materialised, with out-of-range indices giving ZERO. -/
def sibOf (s : SigWitness) (k : Nat) : Array K :=
  toA12 (if h : k < 16 then s.sibs ⟨k, h⟩ else ZERO)

theorem holds_sigOf (s : SigWitness) (i : Nat) : Holds (sigOf s i) (s.sigma i) := holds_toA12 _
theorem holds_sibOf (s : SigWitness) (k : Nat) :
    Holds (sibOf s k) (if h : k < 16 then s.sibs ⟨k, h⟩ else ZERO) := holds_toA12 _

/-- The root as an array; the harness reads limbs from this, not from `rootOf`. -/
def rootArr (s : SigWitness) : Array K := rootA s (sigOf s) (sibOf s)

/-- The root the verification computes for this witness, as an integer `Word`. -/
def rootOf (s : SigWitness) : Word := wordOfK (rootArr s)


/-- A `Word` whose limbs are canonical by construction (each is a field element's value). -/
def mkWK (xs : List Nat) : Word := fun i => (((xs.getD i.val 0 : Nat) : K).val : Int)

/-- One scalar element, canonical by construction. -/
def kOf (xs : List Nat) (j : Nat) : Int := (((xs.getD j 0 : Nat) : K).val : Int)

theorem canon_val (v : K) : Specie.Machines.FieldCollision.Canon ((v.val : Int)) := by
  refine ⟨Int.natCast_nonneg _, ?_⟩
  have h := ZMod.val_lt v
  simp only [Specie.Poseidon2.p] at h
  exact_mod_cast h

theorem canon_mkWK (xs : List Nat) (i : Fin 12) : Specie.Machines.FieldCollision.Canon (mkWK xs i) :=
  canon_val _

theorem canon_kOf (xs : List Nat) (j : Nat) : Specie.Machines.FieldCollision.Canon (kOf xs j) := canon_val _

end Specie.SigEval
