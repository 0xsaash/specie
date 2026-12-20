import Specie.Protocol.ValidBlock
import Specie.Machines.Merkle
import Mathlib.Tactic

/-!
Model of the bridge side state and its per-block transitions.
The state is the registry (per-chain reserve entries), the nullifier set and the block's
bridge-op digest, with their leaf encodings and Merkle roots. The transitions are lock,
register and release, transcribed from the C++ node (registry tree, nullifier tree and
`apply_releases`): a block applies its txs' registrations and locks in order, then its releases.
This is the concrete bridge state, step and root that the protocol statement is parameterised
over, the bridge counterpart of `RingModel`. Sorted lists compare words as 12-limb integers with
limb 11 most significant; a next-value of ZERO is the +infinity sentinel.
-/

set_option linter.unusedVariables false

namespace Specie.Machines.BridgeModel
open Specie.Machines.LockAuth Specie.Protocol

@[ext] structure Entry where
  chainId : Word
  anchor : Word
  mono : Int
  balance : Int
  nextIndex : Int
  nextValue : Word

abbrev RegistryM := Nat → Option Entry

structure NLeaf where
  v : Word
  nextIndex : Int
  nextValue : Word

abbrev NullifierM := Nat → Option NLeaf

/-- Bridge side state: registry, nullifier set, per-slot chain parameters and the op digest. -/
structure BridgeM where
  reg : RegistryM
  null : NullifierM
  params : Nat → Option RegParams
  digest : Word

def sentinelEntry : Entry := ⟨ZERO, ZERO, 0, 0, 0, ZERO⟩
def sentinelNLeaf : NLeaf := ⟨ZERO, 0, ZERO⟩
def genesisReg : RegistryM := fun k => if k = 0 then some sentinelEntry else none
def genesisNull : NullifierM := fun k => if k = 0 then some sentinelNLeaf else none
/-- Genesis bridge state: two sentinel-seeded trees, no registered chain, zero digest. -/
def genesisBridge : BridgeM := ⟨genesisReg, genesisNull, fun _ => none, ZERO⟩

def limb (x : Word) (i : Nat) : Int := if h : i < 12 then x ⟨i, h⟩ else 0
def limb0 (x : Int) : Word := w fun i => if i = 0 then x else 0

def auxWord (Q : Params) (mono balance : Int) : Word := w fun i =>
  if i = 0 then Q.DOM_REGISTRY else if i = 1 then mono % 65536 else if i = 2 then mono / 65536 % 65536
  else if i = 3 then balance % 65536 else if i = 4 then balance / 65536 % 65536
  else if i = 5 then balance / 4294967296 % 65536 else if i = 6 then balance / 281474976710656 % 65536 else 0
def mutableWord (Q : Params) (H : Prim) (anchor : Word) (mono balance : Int) : Word := H.P anchor (auxWord Q mono balance)
/-- Hash leaf of a registry entry. -/
def regLeaf (Q : Params) (H : Prim) (e : Entry) : Word :=
  H.P (H.P e.chainId (mutableWord Q H e.anchor e.mono e.balance)) (H.P e.nextValue (limb0 e.nextIndex))
def regLeafOf (Q : Params) (H : Prim) : Option Entry → Word
  | none => ZERO
  | some e => regLeaf Q H e
def registryRootM (Q : Params) (H : Prim) (r : RegistryM) : Word := Specie.Machines.Merkle.merkle H.P 30 (fun k => regLeafOf Q H (r k))

/-- Chain-separated nullifier key. -/
def nfKey (Q : Params) (H : Prim) (chainId nf : Word) : Word := H.P chainId (H.P nf (limb0 Q.DOM_NULLIFIER))
def nullLeaf (H : Prim) (l : NLeaf) : Word := H.P l.v (H.P l.nextValue (limb0 l.nextIndex))
def nullLeafOf (H : Prim) : Option NLeaf → Word
  | none => ZERO
  | some l => nullLeaf H l
def nullifierRootM (H : Prim) (n : NullifierM) : Word := Specie.Machines.Merkle.merkle H.P 30 (fun k => nullLeafOf H (n k))

/-- Hash of the registry root, nullifier root and the bridge-root domain tag. -/
def bridgeStateRootM (Q : Params) (H : Prim) (b : BridgeM) : Word :=
  H.P (H.P (registryRootM Q H b.reg) (nullifierRootM H b.null)) (limb0 Q.DOM_BRIDGE_ROOT)
/-- Bridge root: the state root combined with the block's bridge-op digest. -/
def bridgeRootM (Q : Params) (H : Prim) (b : BridgeM) : Word := H.P (bridgeStateRootM Q H b) b.digest

def lexLtFrom (x y : Word) : Nat → Prop
  | 0 => False
  | i + 1 => limb x i < limb y i ∨ (limb x i = limb y i ∧ lexLtFrom x y i)
def wordLt (x y : Word) : Prop := lexLtFrom x y 12
def isInf (x : Word) : Prop := x = ZERO

/-- Chain lookup considers only the slots allocated to registered chains. -/
def indexOf (r : RegistryM) (cid : Word) (i : Nat) : Prop :=
  ∃ e, r i = some e ∧ e.chainId = cid ∧ i ≠ 0
def Registered (r : RegistryM) (cid : Word) : Prop := ∃ i, indexOf r cid i
/-- A new registry key must be absent from every occupied slot, including the sentinel. -/
def KeyAbsent (r : RegistryM) (cid : Word) : Prop := ∀ i e, r i = some e → e.chainId ≠ cid

def updateBalance (r : RegistryM) (i : Nat) (f : Int → Int) : RegistryM :=
  fun k => if k = i then (r i).map (fun e => { e with balance := f e.balance }) else r k
/-- Lock: the chain is registered and its reserve grows by the locked amount; nothing else changes. -/
def LockStep (r : RegistryM) (cid : Word) (a : Int) (r' : RegistryM) : Prop :=
  ∃ i, indexOf r cid i ∧ r' = updateBalance r i (· + a)
def FreshIndex (r : RegistryM) (j : Nat) : Prop := r j = none ∧ ∀ k, k < j → r k ≠ none
def LowLeaf (r : RegistryM) (cid : Word) (low : Nat) (e : Entry) : Prop :=
  r low = some e ∧ wordLt e.chainId cid ∧ (isInf e.nextValue ∨ wordLt cid e.nextValue)
/-- Register: splice a new zero-balance entry at the next free index, after its low leaf. -/
def RegisterStep (r : RegistryM) (cid anchor : Word) (r' : RegistryM) : Prop :=
  KeyAbsent r cid ∧ ∃ j low e, FreshIndex r j ∧ j < 2 ^ 30 ∧ LowLeaf r cid low e ∧
    r' = fun k => if k = j then some ⟨cid, anchor, 0, 0, e.nextIndex, e.nextValue⟩
      else if k = low then some { e with nextIndex := j, nextValue := cid } else r k
def RegisterStepP (r : RegistryM) (ps : Nat → Option RegParams) (cid : Word) (p : RegParams) (r' : RegistryM) (ps' : Nat → Option RegParams) : Prop :=
  KeyAbsent r cid ∧ ∃ j low e, FreshIndex r j ∧ j < 2 ^ 30 ∧ LowLeaf r cid low e ∧
    r' = (fun k => if k = j then some ⟨cid, p.anchorGenesis, 0, 0, e.nextIndex, e.nextValue⟩
      else if k = low then some { e with nextIndex := j, nextValue := cid } else r k)
    ∧ ps' = fun k => if k = j then some p else ps k

def NullFresh (n : NullifierM) (j : Nat) : Prop := n j = none ∧ ∀ k, k < j → n k ≠ none
def NullLowLeaf (n : NullifierM) (v : Word) (low : Nat) (l : NLeaf) : Prop :=
  n low = some l ∧ wordLt l.v v ∧ (isInf l.nextValue ∨ wordLt v l.nextValue)
/-- Nullifier insert: the key is absent, then spliced in at the next free index. -/
def NullInsert (n : NullifierM) (v : Word) (n' : NullifierM) : Prop :=
  (∀ k l, n k = some l → l.v ≠ v) ∧ ∃ j low l, NullFresh n j ∧ j < 2 ^ 30 ∧ NullLowLeaf n v low l ∧
    n' = fun k => if k = j then some ⟨v, l.nextIndex, l.nextValue⟩
      else if k = low then some { l with nextIndex := j, nextValue := v } else n k

def TxStep (r : RegistryM) (ps : Nat → Option RegParams) (tx : Tx Sig) (r' : RegistryM) (ps' : Nat → Option RegParams) : Prop :=
  match tx.kind with
  | .spend => r' = r ∧ ps' = ps
  | .lock a o _ => LockStep r o.chainId a r' ∧ ps' = ps
  | .register cid p => RegisterStepP r ps cid p r' ps'
def TxsStep (r : RegistryM) (ps : Nat → Option RegParams) : List (Tx Sig) → RegistryM → (Nat → Option RegParams) → Prop
  | [], r', ps' => r' = r ∧ ps' = ps
  | tx :: rest, r', ps' => ∃ r1 ps1, TxStep r ps tx r1 ps1 ∧ TxsStep r1 ps1 rest r' ps'

def bridgeOps (H : Prim) (k : Nat) (tx : Tx Sig) : List Word :=
  match tx.kind with
  | .spend => []
  | .lock a _ mc => [opLeaf H 3 k 0 (H.P (amountWord a) mc)]
  | .register cid _ => [opLeaf H 5 k 0 (H.P cid cid)]
def bridgeLeaves (H : Prim) (txs : List (Tx Sig)) (rels : List Release) : List Word :=
  (List.range txs.length).flatMap (fun k => match txs[k]? with | some tx => bridgeOps H (k + 1) tx | none => [])
  ++ rels.map (fun r => relLeaf H txs.length r.slot r.gross.toNat (H.P (commit H (releaseCoin H r)) r.nf))
def bridgeDigestM (H : Prim) (txs : List (Tx Sig)) (rels : List Release) : Word := (bridgeLeaves H txs rels).foldl H.P ZERO

-- spec: rule:bridgein
/-- Per chain, the registry is registered and its balance covers the total gross of its releases. -/
def ReleaseCover (Q : Params) (r : RegistryM) (rels : List Release) : Prop :=
  ∀ rl ∈ rels, ∃ i e, r i = some e ∧ e.chainId = rl.chain
    ∧ ((rels.filter (fun x => x.chain = rl.chain)).map (fun x => x.gross)).sum ≤ e.balance
/-- One release: insert its nullifier against the carried root, then debit net plus fee. -/
def ReleaseApply (Q : Params) (H : Prim) (b : BridgeM) (rl : Release) (b' : BridgeM) : Prop :=
  NullInsert b.null (nfKey Q H rl.chain rl.nf) b'.null
  ∧ (∃ i e, b.reg i = some e ∧ e.chainId = rl.chain ∧ rl.gross ≤ e.balance
      ∧ b'.reg = updateBalance b.reg i (· - rl.gross))
  ∧ b'.params = b.params ∧ b'.digest = b.digest
def ReleasesStep (Q : Params) (H : Prim) (b : BridgeM) : List Release → BridgeM → Prop
  | [], b' => b' = b
  | rl :: rest, b' => ∃ b1, ReleaseApply Q H b rl b1 ∧ ReleasesStep Q H b1 rest b'

/-- Block bridge step: the txs' registry effects in order, then the releases. -/
def BridgeStepM (Q : Params) (H : Prim) (b : BridgeM) (txs : List (Tx Sig)) (rels : List Release) (b' : BridgeM) : Prop :=
  ∃ r1 ps1, TxsStep b.reg b.params txs r1 ps1 ∧ ReleaseCover Q r1 rels
    ∧ ReleasesStep Q H ⟨r1, b.null, ps1, bridgeDigestM H txs rels⟩ rels b'

/-- Public inputs of a foreign burn proof. -/
structure BurnPI where
  amount : Word
  dest : Word
  nf : Word
  chain : Word
  anchor : Word
  contract : Word

def ChainIdFoldCollision (Q : Params) (H : Prim) (p p' : RegParams) : Prop := chainIdFold Q H p = chainIdFold Q H p' ∧ p ≠ p'

-- spec: rule:staticanchor
/-- Every registered entry carries the parameters it was registered with and their static anchor. -/
def AnchorInv (Q : Params) (H : Prim) (r : RegistryM) (ps : Nat → Option RegParams) : Prop :=
  ∀ i e, r i = some e → i ≠ 0 → ∃ p : RegParams, ps i = some p ∧ chainIdFold Q H p = e.chainId ∧ e.anchor = p.anchorGenesis
/-- Registration can repoint the sentinel, whose key and reserve stay zero. -/
def SentinelInv (r : RegistryM) : Prop := ∃ e, r 0 = some e ∧ e.chainId = ZERO ∧ e.balance = 0

theorem slot_ne_zero_of_chain_ne_zero {r : RegistryM} {i : Nat} {e : Entry}
    (hs : SentinelInv r) (he : r i = some e) (hc : e.chainId ≠ ZERO) : i ≠ 0 := by
  rintro rfl
  obtain ⟨s, h0, hz, _⟩ := hs
  rw [h0] at he
  cases he
  exact hc hz

theorem LockStep.sentinel_unchanged {r r' : RegistryM} {cid : Word} {a : Int}
    (h : LockStep r cid a r') : r' 0 = r 0 := by
  obtain ⟨i, ⟨_, _, _, hi⟩, rfl⟩ := h
  simp [updateBalance, Ne.symm hi]

-- spec: rule:bridgein
/-- A release is accepted: registered chain, covered, fresh nullifier, matching verified burn. -/
def ReleaseAcceptedM (Q : Params) (H : Prim) (BurnVerified : Word → BurnPI → Prop) (b : BridgeM) (r : Release) : Prop :=
  ∃ (i : Nat) (e : Entry) (p : RegParams) (π : BurnPI),
    b.reg i = some e ∧ i ≠ 0 ∧ b.params i = some p ∧ e.chainId = r.chain ∧ chainIdFold Q H p = e.chainId
    ∧ r.gross ≤ e.balance
    ∧ (∀ k l, b.null k = some l → l.v ≠ nfKey Q H r.chain r.nf)
    ∧ BurnVerified p.releaseVkCommit π ∧ π.chain = r.chain ∧ π.dest = r.dest ∧ π.nf = r.nf
    ∧ π.amount = amountWord r.gross ∧ π.anchor = p.anchorGenesis ∧ π.anchor = e.anchor ∧ π.contract = p.burnContract

/-- Entry fields are canonical: mono below 2^32, balance below 2^64, next index below 2^30. -/
def WF (r : RegistryM) : Prop :=
  ∀ k e, r k = some e → 0 ≤ e.mono ∧ e.mono < 4294967296 ∧ 0 ≤ e.balance ∧ e.balance < 18446744073709551616
    ∧ 0 ≤ e.nextIndex ∧ e.nextIndex < 1073741824

theorem flatMap_range_nil {α : Type} (f : Nat → List α) : ∀ n, (∀ k', k' < n → f k' = []) → (List.range n).flatMap f = []
  | 0, _ => by simp
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_nil f n (fun k' hk' => h k' (by omega))]
    simp [h n (by omega)]

theorem flatMap_range_single {α : Type} (f : Nat → List α) (k : Nat) (x : List α) (hfk : f k = x) :
    ∀ n, k < n → (∀ k', k' < n → k' ≠ k → f k' = []) → (List.range n).flatMap f = x
  | 0, hk, _ => by omega
  | n + 1, hk, hother => by
    rw [List.range_succ, List.flatMap_append]
    by_cases hkn : k = n
    · subst hkn; rw [flatMap_range_nil f k (fun k' hk' => hother k' (by omega) (by omega))]; simp [hfk]
    · rw [flatMap_range_single f k x hfk n (by omega) (fun k' hk' hne => hother k' (by omega) hne)]
      simp [hother n (by omega) (Ne.symm hkn)]

theorem updateBalance_at (r : RegistryM) (i : Nat) (f : Int → Int) : updateBalance r i f i = (r i).map (fun e => { e with balance := f e.balance }) := by
  simp [updateBalance]
theorem updateBalance_ne (r : RegistryM) (i k : Nat) (f : Int → Int) (h : k ≠ i) : updateBalance r i f k = r k := by
  simp [updateBalance, h]

/-- Registry root after a lock: the entry re-encoded with its credited balance. -/
theorem lock_root (Q : Params) (H : Prim) (r : RegistryM) (i : Nat) (e : Entry) (hi : r i = some e) (a : Int) :
    registryRootM Q H (updateBalance r i (· + a))
      = Specie.Machines.Merkle.merkle H.P 30 (fun k => if k = i then regLeaf Q H { e with balance := e.balance + a } else regLeafOf Q H (r k)) := by
  unfold registryRootM; apply congrArg (Specie.Machines.Merkle.merkle H.P 30); funext k
  by_cases hk : k = i
  · subst hk; rw [updateBalance_at, hi]; simp [regLeafOf]
  · rw [updateBalance_ne r i k _ hk]; simp [hk]

end Specie.Machines.BridgeModel
