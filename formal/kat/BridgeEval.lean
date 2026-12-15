import Specie.Machines.BridgeModel
import Specie.Machines.Merkle
import Specie.Machines.Poseidon2Spec
import DigEvalMod
import Mathlib.Tactic

/-!
Array-level evaluators for the bridge model's leaves and roots, proved equal to the model.
The model's encodings are `Word`-valued (a function of 12 lanes), which re-derives intermediates
at every lane read; every value here is an `Array K`, i.e. data, and each evaluator has a
`Holds` theorem tying it to the model value, so there is no hand-written twin to drift.
The depth-30 registry and nullifier roots are sparse: `subS` prunes subtrees with no occupied
index to the all-ZERO ladder (`zRoot`), justified by `sub_zero` and `subS_holds`.
This file evaluates and relates only; it does not check the bridge relations themselves.
-/

set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Specie.BridgeEval

open Specie.Protocol Specie.Poseidon2 Specie.Machines.LockAuth Specie.PermEval Specie.DigEval
open Specie.Machines.BridgeModel
open Specie.Block.BridgeFinite

variable {H : Prim}


/-- The word `[x, 0^11]` as array data. -/
def limb0A (x : Int) : Array K := toA12 (limb0 x)

theorem limb0A_holds (x : Int) : Holds (limb0A x) (limb0 x) := holds_toA12 _

/-- The registry aux word `[DOM_REGISTRY, mono_lo, mono_hi, bal0..bal3, 0^5]`. -/
def auxWordA (Q : Params) (mono balance : Int) : Array K := toA12 (auxWord Q mono balance)

theorem auxWordA_holds (Q : Params) (mono balance : Int) :
    Holds (auxWordA Q mono balance) (auxWord Q mono balance) := holds_toA12 _

/-- Registry leaf: h2(h2(chain_id, h2(anchor, aux)), h2(next_value, [next_index, 0^11])). -/
def regLeafA (Q : Params) (e : Entry) : Array K :=
  pzA (pzA (toA12 e.chainId) (pzA (toA12 e.anchor) (auxWordA Q e.mono e.balance)))
      (pzA (toA12 e.nextValue) (limb0A e.nextIndex))

theorem regLeafA_holds (hP : H.P = PZ) (Q : Params) (e : Entry) :
    Holds (regLeafA Q e) (regLeaf Q H e) := by
  simp only [regLeafA, regLeaf, mutableWord, hP]
  exact pzA_holds (pzA_holds (holds_toA12 _) (pzA_holds (holds_toA12 _) (auxWordA_holds _ _ _)))
    (pzA_holds (holds_toA12 _) (limb0A_holds _))

def regLeafOfA (Q : Params) : Option Entry → Array K
  | none => toA12 ZERO
  | some e => regLeafA Q e

theorem regLeafOfA_holds (hP : H.P = PZ) (Q : Params) (o : Option Entry) :
    Holds (regLeafOfA Q o) (regLeafOf Q H o) := by
  cases o with
  | none => exact holds_toA12 _
  | some e => exact regLeafA_holds hP Q e

/-- Nullifier leaf: h2(v, h2(next_value, [next_index, 0^11])). -/
def nullLeafA (l : NLeaf) : Array K :=
  pzA (toA12 l.v) (pzA (toA12 l.nextValue) (limb0A l.nextIndex))

theorem nullLeafA_holds (hP : H.P = PZ) (l : NLeaf) : Holds (nullLeafA l) (nullLeaf H l) := by
  simp only [nullLeafA, nullLeaf, hP]
  exact pzA_holds (holds_toA12 _) (pzA_holds (holds_toA12 _) (limb0A_holds _))

def nullLeafOfA : Option NLeaf → Array K
  | none => toA12 ZERO
  | some l => nullLeafA l

theorem nullLeafOfA_holds (hP : H.P = PZ) (o : Option NLeaf) : Holds (nullLeafOfA o) (nullLeafOf H o) := by
  cases o with
  | none => exact holds_toA12 _
  | some l => exact nullLeafA_holds hP l

/-- Chain-separated nullifier key h2(chain_id, h2(nf, [DOM_NULLIFIER, 0^11])). -/
def nfKeyA (Q : Params) (chainId nf : Word) : Array K :=
  pzA (toA12 chainId) (pzA (toA12 nf) (limb0A Q.DOM_NULLIFIER))

theorem nfKeyA_holds (hP : H.P = PZ) (Q : Params) (chainId nf : Word) :
    Holds (nfKeyA Q chainId nf) (nfKey Q H chainId nf) := by
  simp only [nfKeyA, nfKey, hP]
  exact pzA_holds (holds_toA12 _) (pzA_holds (holds_toA12 _) (limb0A_holds _))


/-- Model-side ladder: the root of an all-ZERO subtree of height d. -/
def zlW : Nat → Word
  | 0 => ZERO
  | d + 1 => PZ (zlW d) (zlW d)

/-- The ladder as data; the child is bound once, so cost is linear in d. -/
def zRoot : Nat → Array K
  | 0 => toA12 ZERO
  | d + 1 => let z := zRoot d; pzA z z

theorem zRoot_holds : ∀ d, Holds (zRoot d) (zlW d) := by
  intro d; induction d with
  | zero => exact holds_toA12 ZERO
  | succ d ih => exact pzA_holds ih ih

/-- An all-ZERO subtree has the ladder rung as its root, which justifies pruning. -/
theorem sub_zero (st : Nat → Word) : ∀ D base, (∀ k, base ≤ k → k < base + 2 ^ D → st k = ZERO) →
    Specie.Machines.Merkle.sub PZ st D base = zlW D := by
  intro D
  induction D with
  | zero => intro base h; simpa [Specie.Machines.Merkle.sub, zlW] using h base le_rfl (by simp)
  | succ D ih =>
    intro base h
    have hpow : (2 : Nat) ^ (D + 1) = 2 ^ D + 2 ^ D := by rw [pow_succ]; omega
    have hl : Specie.Machines.Merkle.sub PZ st D base = zlW D := ih base (fun k h1 h2 => h k h1 (by omega))
    have hr : Specie.Machines.Merkle.sub PZ st D (base + 2 ^ D) = zlW D :=
      ih (base + 2 ^ D) (fun k h1 h2 => h k (by omega) (by omega))
    simp only [Specie.Machines.Merkle.sub, zlW, hl, hr]


/-- Subtree root at a base index, descending only into subtrees holding an occupied slot. -/
def subS (stA : Nat → Array K) (occ : List Nat) : Nat → Nat → Array K
  | 0, base => stA base
  | D + 1, base =>
      if occ.all (fun k => decide (k < base) || decide (base + 2 ^ (D + 1) ≤ k)) then zRoot (D + 1)
      else pzA (subS stA occ D base) (subS stA occ D (base + 2 ^ D))

theorem subS_holds {st : Nat → Word} {stA : Nat → Array K} (hst : ∀ b, Holds (stA b) (st b))
    {occ : List Nat} (hocc : ∀ k, k ∉ occ → st k = ZERO) :
    ∀ D base, Holds (subS stA occ D base) (Specie.Machines.Merkle.sub PZ st D base) := by
  intro D
  induction D with
  | zero => intro base; simpa [subS, Specie.Machines.Merkle.sub] using hst base
  | succ D ih =>
    intro base
    by_cases hall : occ.all (fun k => decide (k < base) || decide (base + 2 ^ (D + 1) ≤ k)) = true
    ·
      have hz : ∀ k, base ≤ k → k < base + 2 ^ (D + 1) → st k = ZERO := by
        intro k h1 h2
        apply hocc
        intro hmem
        have := (List.all_eq_true.mp hall) k hmem
        simp only [Bool.or_eq_true, decide_eq_true_eq] at this
        omega
      rw [subS, if_pos hall, sub_zero st (D + 1) base hz]
      exact zRoot_holds (D + 1)
    · rw [subS, if_neg hall, Specie.Machines.Merkle.sub]
      exact pzA_holds (ih base) (ih (base + 2 ^ D))

/-- Depth-D root of a sparse slot map. -/
def merkleS (stA : Nat → Array K) (occ : List Nat) (D : Nat) : Array K := subS stA occ D 0

theorem merkleS_holds {st : Nat → Word} {stA : Nat → Array K} (hst : ∀ b, Holds (stA b) (st b))
    {occ : List Nat} (hocc : ∀ k, k ∉ occ → st k = ZERO) (D : Nat) :
    Holds (merkleS stA occ D) (Specie.Machines.Merkle.merkle PZ D st) :=
  subS_holds hst hocc D 0


/-- The registry's depth-30 root, computed with pruning. -/
def registryRootS (Q : Params) (occ : List (Nat × Entry)) (D : Nat) : Array K :=
  merkleS (fun b => regLeafOfA Q (regOf occ b)) (occ.map Prod.fst) D

theorem registryRootS_holds (hP : H.P = PZ) (Q : Params) (occ : List (Nat × Entry)) :
    Holds (registryRootS Q occ 30) (registryRootM Q H (regOf occ)) := by
  simp only [registryRootS, registryRootM, hP]
  exact merkleS_holds (fun b => regLeafOfA_holds hP Q _) (fun k hk => by simp [regOf_none hk, regLeafOf]) 30

def nullifierRootS (occ : List (Nat × NLeaf)) (D : Nat) : Array K :=
  merkleS (fun b => nullLeafOfA (nullOf occ b)) (occ.map Prod.fst) D

theorem nullifierRootS_holds (hP : H.P = PZ) (occ : List (Nat × NLeaf)) :
    Holds (nullifierRootS occ 30) (nullifierRootM H (nullOf occ)) := by
  simp only [nullifierRootS, nullifierRootM, hP]
  exact merkleS_holds (fun b => nullLeafOfA_holds hP _) (fun k hk => by simp [nullOf_none hk, nullLeafOf]) 30


def bridgeStateRootA (Q : Params) (rr nr : Array K) : Array K := pzA (pzA rr nr) (limb0A Q.DOM_BRIDGE_ROOT)
def bridgeRootA (Q : Params) (rr nr dg : Array K) : Array K := pzA (bridgeStateRootA Q rr nr) dg

theorem bridgeStateRootA_holds (hP : H.P = PZ) (Q : Params) {rr nr : Array K} {b : BridgeM}
    (hr : Holds rr (registryRootM Q H b.reg)) (hn : Holds nr (nullifierRootM H b.null)) :
    Holds (bridgeStateRootA Q rr nr) (bridgeStateRootM Q H b) := by
  simp only [bridgeStateRootA, bridgeStateRootM, hP]
  exact pzA_holds (pzA_holds hr hn) (limb0A_holds _)

theorem bridgeRootA_holds (hP : H.P = PZ) (Q : Params) {rr nr dg : Array K} {b : BridgeM}
    (hr : Holds rr (registryRootM Q H b.reg)) (hn : Holds nr (nullifierRootM H b.null))
    (hd : Holds dg b.digest) :
    Holds (bridgeRootA Q rr nr dg) (bridgeRootM Q H b) := by
  simp only [bridgeRootA, bridgeRootM, hP]
  exact pzA_holds (by simpa [hP] using bridgeStateRootA_holds (H := H) hP Q hr hn) hd


/-- Commitment of the released coin (net, dest, derived release salt). -/
def releaseCoinA (Q : Params) (net : Int) (dest nf : Word) : Array K :=
  pzA (pzA (toA12 (amountWord net)) (toA12 dest)) (pzA (toA12 nf) (limb0A Q.DOM_BRIDGE_SALT))

theorem releaseCoinA_holds (hP : H.P = PZ) (Q : Params)
    (hsalt : ∀ nf, H.releaseSalt nf = H.P nf (limb0 Q.DOM_BRIDGE_SALT)) (r : Release) :
    Holds (releaseCoinA Q r.net r.dest r.nf) (commit H (releaseCoin H r)) := by
  simp only [releaseCoinA, commit, releaseCoin, hsalt, hP]
  exact pzA_holds (pzA_holds (holds_toA12 _) (holds_toA12 _)) (pzA_holds (holds_toA12 _) (limb0A_holds _))

/-- The op word `[op, txIdx, slot_lo, slot_hi, 0^8]`. -/
def opWordA (op txIdx : Int) (slot : Nat) : Array K :=
  toA12 (w fun i => if i = 0 then op else if i = 1 then txIdx
    else if i = 2 then (slot : Int) % 65536 else if i = 3 then (slot : Int) / 65536 else 0)

def opLeafA (op txIdx : Int) (slot : Nat) (right : Array K) : Array K := pzA (opWordA op txIdx slot) right

/-- Fold of a block's bridge-op leaves, acc = h2(acc, leaf), seeded with ZERO. -/
def bridgeDigestA (leaves : List (Array K)) : Array K := leaves.foldl pzA (toA12 ZERO)

theorem bridgeDigestA_holds {ls : List (Array K)} {xs : List Word} (h : List.Forall₂ Holds ls xs) :
    Holds (bridgeDigestA ls) (xs.foldl PZ ZERO) :=
  foldl_holds ls xs h _ _ (holds_toA12 ZERO)

end Specie.BridgeEval
