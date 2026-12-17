import Specie.Gen.AirColumns
import Specie.Machines.LockAuth

/-!
`ValidBlock` states validity of a header and decoded body relative to an authenticated parent
context and the entering state. It uses protocol terms and parameterized primitives; no trace,
AIR gate or proof appears in the proposition. Composition supplies its fields from component
results and explicit native and cryptographic premises. The supplier of each field is mapped in
formal/docs/validblock-field-map.md.
The file defines the consensus `Params`, the primitives `Prim`, the tx, body and header types,
the per-transaction rule set `ValidTx`, and the block rule set `ValidBlock`.
-/

set_option linter.unusedVariables false

namespace Specie.Protocol
open Specie.Machines.LockAuth (Word ZERO)

def w (f : Nat → Int) : Word := fun i => f i.val
def lo16 (x : Int) : Int := x % 65536
def hi16 (x : Int) : Int := x / 65536

/-- Consensus constants: amount bounds, capacities, fees, domain tags and fork schedule. -/
structure Params where
  netId : Int
  forkSchedule : List (Int × Int)
  FLOOR : Int
  A_MAX : Int
  MAX_RELEASE_AMOUNT : Int
  MAX_INPUTS : Nat
  MAX_OUTPUTS : Nat
  MAXCB : Nat
  CAPACITY : Nat
  AGG_LAG : Int
  REGISTRATION_FEE : Int
  DOM_DIGEST : Int
  DOM_LAST_OUTPUT : Int
  DOM_BRIDGE_MINT : Int
  DOM_REGISTRY : Int
  DOM_NULLIFIER : Int
  DOM_BRIDGE_ROOT : Int
  F_FEE : Int
  DOM_CHAIN_ID : Int
  DOM_BRIDGE_SALT : Int
  -- spec: def:capclass
  MAX_BLOCK_LOAD : Int
  MAX_PAYLOAD : Int
  FORMAT_VERSION : Nat
  ACCEPTED_RULES : List Nat
  MAX_TARGET_NBITS : Int
  FUTURE_BOUND : Int

/-- The cryptographic and arithmetic primitives the rules are stated over. -/
structure Prim where
  P : Word → Word → Word
  txMessage : Word → Word
  emission : Int → Int
  realizedFee : Int → Int → Int
  secFee : Int → Int → Int
  vsize : Nat → Nat → Nat → Int
  baseFeeNext : Int → Int → Int → Int
  blockLoad : Nat → Nat → Nat → Nat → Nat → Nat → Int
  blockCapacityLoad : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Int
  -- spec: def:asert
  asertNbits : Int → Int → Int → Int
  treeRoot : (Nat → Word) → Word
  coinbaseSalt : Int → Nat → Word
  -- spec: def:release
  releaseSalt : Word → Word
  payloadRoot : List Word → Word
  payloadLen : List Word → Int
  payloadBytes : List Word → Int

structure Coin where
  amount : Int
  owner : Word
  salt : Word

/-- The 12-limb word `[amount_lo16, amount_hi16, 0^10]` encoding an amount. -/
def amountWord (a : Int) : Word := w fun i => if i = 0 then lo16 a else if i = 1 then hi16 a else 0
-- spec: def:commit
/-- The state leaf `h2(h2(amount_word ‖ owner) ‖ salt)` of a coin. -/
def commit (H : Prim) (c : Coin) : Word := H.P (H.P (amountWord c.amount) c.owner) c.salt
/-- The fork id in force at a height: the last schedule entry activating at or below it. -/
def Params.forkIdAt (Q : Params) (h : Int) : Int :=
  (Q.forkSchedule.filter (fun e => e.1 ≤ h)).foldl (fun _ e => e.2) 0

def lastOutTag (Q : Params) : Word := w fun i => if i = 0 then Q.DOM_LAST_OUTPUT else 0

structure DomainCanon (Q : Params) : Prop where
  netId : 0 ≤ Q.netId ∧ Q.netId ≤ 4294967295
  forkId : ∀ h, 0 ≤ Q.forkIdAt h ∧ Q.forkIdAt h ≤ 4294967295

structure DomainAgrees (t : Specie.Trace.Trace) (Q : Params) (height : Int) extends DomainCanon Q : Prop where
  netLo : t.pub_ Specie.Gen.AirColumns.PI_NETWORK = lo16 Q.netId
  netHi : t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + 1) = hi16 Q.netId
  fork : ∀ r, t.main r Specie.Gen.AirColumns.FD_D = lo16 (Q.forkIdAt height)
            ∧ t.main r (Specie.Gen.AirColumns.FD_D + 1) = hi16 (Q.forkIdAt height)

theorem lastOutTag_eq (Q : Params) (h : Q.DOM_LAST_OUTPUT = 1279349588) :
    lastOutTag Q = Specie.Machines.LockAuth.lastOutW := by
  funext i; simp only [lastOutTag, Specie.Machines.LockAuth.lastOutW, w, h]

/-- The signed word for a tx's last output: owner and salt under a tag, amount unsigned. -/
def changeWord (Q : Params) (H : Prim) (c : Coin) : Word :=
  H.P (H.P (lastOutTag Q) c.owner) c.salt

-- spec: def:placement
/-- A consumed input: the coin it opens, its recorded slot and its signature. -/
structure Input (Sig : Type) where
  coin : Coin
  slot : Nat
  sig : Sig

structure Output where
  coin : Coin
  slot : Nat

-- spec: def:mintcommit
/-- A bridge lock's mint opening: chain id, token selector, destination and nonce. -/
structure MintOpening where
  chainId : Word
  mintSelector : Int
  dest : Word
  nonce : Word

-- spec: def:mintcommit
def tokenStruct (Q : Params) (mintSelector : Int) : Word := w fun i => if i = 0 then Q.DOM_BRIDGE_MINT else if i = 1 then mintSelector else 0
def tokenWord (Q : Params) (H : Prim) (chainId : Word) (mintSelector : Int) : Word := H.P (tokenStruct Q mintSelector) chainId
-- spec: def:mintcommit
/-- The mint commitment `h2(h2(token_word, dest), nonce)` of an opening. -/
def mintCommit (Q : Params) (H : Prim) (o : MintOpening) : Word := H.P (H.P (tokenWord Q H o.chainId o.mintSelector) o.dest) o.nonce
def MintOpening.canonical (o : MintOpening) : Prop := 0 ≤ o.mintSelector ∧ o.mintSelector < 2130706433

/-- The five registered spend-layer parameter words a version-3 tx carries. -/
structure RegParams where
  burnContract : Word
  anchorGenesis : Word
  recoveryRule : Word
  releaseVkCommit : Word
  config : Word
/-- The chain id: a fold of the five parameter words from the chain-id tag. -/
def chainIdFold (Q : Params) (H : Prim) (p : RegParams) : Word :=
  [p.burnContract, p.anchorGenesis, p.recoveryRule, p.releaseVkCommit, p.config].foldl H.P
    (w fun i => if i = 0 then Q.DOM_CHAIN_ID else 0)

inductive Kind
  | spend
  | lock (aLock : Int) (opening : MintOpening) (mintCommitment : Word)
  | register (chainId : Word) (params : RegParams)

structure Tx (Sig : Type) where
  kind : Kind
  inputs : List (Input Sig)
  outputs : List Output
  feeMax : Int
  expiry : Int

def Kind.version : Kind → Nat
  | .spend => 1
  | .lock _ _ _ => 2
  | .register _ _ => 3

-- spec: def:digest
/-- The transaction digest's structure word, one layout for every version. -/
def seed (Q : Params) (height : Int) (tx : Tx Sig) : Word :=
  let body : Nat → Int := fun k =>
    if k = 0 then tx.inputs.length else if k = 1 then tx.outputs.length
    else if k = 2 then lo16 tx.feeMax else if k = 3 then hi16 tx.feeMax
    else if k = 4 then lo16 tx.expiry else if k = 5 then hi16 tx.expiry else 0
  w fun i =>
    if i = 0 then Q.DOM_DIGEST
    else if i = 1 then tx.kind.version
    else if i ≤ 7 then body (i - 2)
    else if i = 8 then lo16 Q.netId else if i = 9 then hi16 Q.netId
    else if i = 10 then lo16 (Q.forkIdAt height) else hi16 (Q.forkIdAt height)

-- spec: def:digest
/-- The signed words of a tx: input commitments, outputs, then version-specific words. -/
def signedWords (Q : Params) (H : Prim) (tx : Tx Sig) : List Word :=
  tx.inputs.map (fun i => commit H i.coin)
  ++ (tx.outputs.dropLast.map (fun o => commit H o.coin))
  ++ (match tx.outputs.getLast? with | some o => [changeWord Q H o.coin] | none => [])
  ++ (match tx.kind with
      | .spend => []
      | .lock a cid mc => [mc, cid.chainId, amountWord a]
      | .register cid _ => [cid])

-- spec: def:digest, def:wots
/-- The transaction digest: the fold of the signed words from the seed. -/
def dig (Q : Params) (height : Int) (H : Prim) (tx : Tx Sig) : Word :=
  (signedWords Q H tx).foldl H.P (seed Q height tx)
def message (Q : Params) (height : Int) (H : Prim) (tx : Tx Sig) : Word := H.txMessage (dig Q height H tx)

def sumIn (tx : Tx Sig) : Int := (tx.inputs.map (fun i => i.coin.amount)).sum
def sumOut (tx : Tx Sig) : Int := (tx.outputs.map (fun o => o.coin.amount)).sum
/-- The version tail of the surplus: a lock's amount or a registration's burned fee. -/
def tail (Q : Params) (tx : Tx Sig) : Int :=
  match tx.kind with | .spend => 0 | .lock a _ _ => a | .register _ _ => Q.REGISTRATION_FEE

/-- The state: slot to leaf commitment, ZERO meaning empty. -/
abbrev State := Nat → Word

def State.clear (s : State) (k : Nat) : State := fun j => if j = k then ZERO else s j
def State.write (s : State) (k : Nat) (v : Word) : State := fun j => if j = k then v else s j

/-- Apply one tx: clear its input slots, write its output slots. -/
def applyTx (H : Prim) (s : State) (tx : Tx Sig) : State :=
  (tx.outputs.foldl (fun s o => s.write o.slot (commit H o.coin))
    (tx.inputs.foldl (fun s i => s.clear i.slot) s))

/-- A bridge-in release: nullifier, net amount, destination, slot and source chain. -/
structure Release where
  chain : Word
  nf : Word
  net : Int
  dest : Word
  slot : Nat
  -- spec: def:release
  gross : Int

/-- The structured block body: coinbase, matured inserts, txs, releases and wire words. -/
structure Body (Sig : Type) where
  coinbase : List Coin
  txs : List (Tx Sig)
  releases : List Release
  matured : List (Word × Nat)
  words : List Word

/-- The header format 2: commitments to the parent, payload, state, ring and execution. -/
structure Header where
  formatVersion : Nat
  height : Int
  prevId : Word
  payloadRoot : Word
  nTime : Int
  nBits : Int
  nNonce : Int
  stateRoot : Word
  rulesVersion : Nat
  extraNonce : Int
  ringRoot : Word
  executionRoot : Word
  bridgeRoot : Word
  baseFee : Int

/-- `child` links to `par` by id and by height. -/
def Linked (headerId : Header → Word) (child par : Header) : Prop :=
  child.prevId = headerId par ∧ child.height = par.height + 1
/-- An authenticated ancestor chain, newest first, each header linking to the next. -/
def Chain (headerId : Header → Word) : List Header → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => Linked headerId a b ∧ Chain headerId (b :: rest)


theorem Chain.head_height {headerId : Header → Word} :
    ∀ (x : Header) (xs : List Header), Chain headerId (x :: xs) →
      ((x :: xs).getLast?).map Header.height = some 0 → x.height = (xs.length : Int)
  | x, [], _, hc => by
    simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hc
    simpa using hc
  | x, y :: rest, hch, hc => by
    have hlink : Linked headerId x y := hch.1
    have hrest : Chain headerId (y :: rest) := hch.2
    have hc' : ((y :: rest).getLast?).map Header.height = some 0 := by
      simpa only [List.getLast?_cons_cons] using hc
    have hy : y.height = (rest.length : Int) := Chain.head_height y rest hrest hc'
    have hx : x.height = y.height + 1 := hlink.2
    rw [hx, hy]
    simp only [List.length_cons]
    push_cast
    ring

theorem Chain.exists_height_one {headerId : Header → Word} :
    ∀ (l : List Header), Chain headerId l → ((l.getLast?).map Header.height = some 0) →
      2 ≤ l.length → ∃ a ∈ l, a.height = 1
  | [], _, _, hlen => by simp at hlen
  | [_], _, _, hlen => by simp at hlen
  | x :: y :: rest, hch, hc, _ => by
    have hrest : Chain headerId (y :: rest) := hch.2
    have hc' : ((y :: rest).getLast?).map Header.height = some 0 := by
      simpa only [List.getLast?_cons_cons] using hc
    rcases Nat.eq_zero_or_pos rest.length with hr0 | hrpos
    ·
      refine ⟨x, by simp, ?_⟩
      have hx : x.height = ((y :: rest).length : Int) := Chain.head_height x (y :: rest) hch hc
      simp only [List.length_cons, hr0] at hx
      simpa using hx
    ·
      obtain ⟨a, ha, hah⟩ :=
        Chain.exists_height_one (y :: rest) hrest hc' (by simp only [List.length_cons]; omega)
      exact ⟨a, List.mem_cons_of_mem _ ha, hah⟩

theorem Chain.exists_height_one_of_parent {headerId : Header → Word}
    (par : Header) (older : List Header) (hch : Chain headerId (par :: older))
    (hc : ((par :: older).getLast?).map Header.height = some 0) (h1 : 1 ≤ par.height) :
    ∃ a ∈ par :: older, a.height = 1 := by
  have hh : par.height = (older.length : Int) := Chain.head_height par older hch hc
  refine Chain.exists_height_one (par :: older) hch hc ?_
  have hz : 1 ≤ (older.length : Int) := by rw [← hh]; exact h1
  have hn : 1 ≤ older.length := by exact_mod_cast hz
  simp only [List.length_cons]
  omega


/-- At height 2 or more, a height-1 ancestor exists and `nBits` is the prescribed value. -/
theorem Chain.difficulty_anchor {headerId : Header → Word} {H : Prim}
    (par hdr : Header) (older : List Header)
    (hchain : Chain headerId (par :: older))
    (hcov : ((par :: older).getLast?).map Header.height = some 0)
    (hheight : hdr.height = par.height + 1)
    (hdiff : 2 ≤ hdr.height → ∀ a ∈ par :: older, a.height = 1 →
      hdr.nBits = H.asertNbits a.nTime par.nTime par.height)
    (h2 : 2 ≤ hdr.height) :
    ∃ a ∈ par :: older,
      a.height = 1 ∧ hdr.nBits = H.asertNbits a.nTime par.nTime par.height := by
  have hpar : 1 ≤ par.height := by omega
  obtain ⟨a, ha, hah⟩ := Chain.exists_height_one_of_parent par older hchain hcov hpar
  exact ⟨a, ha, hah, hdiff h2 a ha hah⟩



/-- The median of a list of timestamps: the middle element of the sorted list. -/
def median (l : List Int) : Int := ((l.mergeSort fun a b => decide (a ≤ b))[l.length / 2]?).getD 0

/-- The authenticated chain context a block is validated against. -/
structure Context (Sig Ring Bridge : Type) where
  parent : Header
  older : List Header
  parentBody : Body Sig
  ring : Ring
  bridge : Bridge

/-- Temporary activation condition: the timestamp is at most local time plus the future bound. -/
def AcceptsNow (Q : Params) (networkTime : Int) (hdr : Header) : Prop := hdr.nTime ≤ networkTime + Q.FUTURE_BOUND

-- spec: def:execroot
/-- One leaf per executed op: `h2(op word ‖ right)` with type, tx index and slot. -/
def opLeaf (H : Prim) (op : Nat) (txIdx : Nat) (slot : Nat) (right : Word) : Word :=
  H.P (w fun i => if i = 0 then op else if i = 1 then txIdx else if i = 2 then (slot % 65536 : Nat) else if i = 3 then (slot / 65536 : Nat) else 0) right

/-- The op leaves of one tx: deletes, inserts, then its bridge op. -/
def txOps (H : Prim) (k : Nat) (tx : Tx Sig) : List Word :=
  tx.inputs.map (fun i => opLeaf H 0 k i.slot (commit H i.coin))
  ++ tx.outputs.map (fun o => opLeaf H 1 k o.slot (commit H o.coin))
  ++ (match tx.kind with
      | .spend => []
      | .lock a _ mc => [opLeaf H 3 k 0 (H.P (amountWord a) mc)]
      | .register cid _ => [opLeaf H 5 k 0 (H.P cid cid)])

def releaseCoin (H : Prim) (r : Release) : Coin := ⟨r.net, r.dest, H.releaseSalt r.nf⟩

def MAX_RELEASE_AMOUNT : Int := 1000000000

def MIN_LOCK_AMOUNT : Int := 21084

def releaseFee (Q : Params) (H : Prim) (height : Int) (gross : Int) : Int :=
  max Q.F_FEE (H.secFee height (2 * gross))

-- spec: def:release
def relLeaf (H : Prim) (txIdx : Nat) (slot : Nat) (gross : Nat) (right : Word) : Word :=
  H.P (w fun i => if i = 0 then 4 else if i = 1 then txIdx
    else if i = 2 then (slot % 65536 : Nat) else if i = 3 then (slot / 65536 : Nat)
    else if i = 4 then (gross % 65536 : Nat) else if i = 5 then (gross / 65536 : Nat) else 0) right

/-- The executed op table of a body: matured inserts, txs, then releases. -/
def opTable (H : Prim) (b : Body Sig) : List Word :=
  b.matured.map (fun m => opLeaf H 2 0 m.2 m.1)
  ++ (List.range b.txs.length).flatMap (fun k => match b.txs[k]? with | some tx => txOps H (k + 1) tx | none => [])
  ++ b.releases.map (fun r => relLeaf H b.txs.length r.slot r.gross.toNat (H.P (commit H (releaseCoin H r)) r.nf))

-- spec: def:placement
/-- Every slot consumed by a body's txs. -/
def consumedSlots (b : Body Sig) : List Nat := b.txs.flatMap (fun tx => tx.inputs.map (·.slot))
/-- Every slot written by a body: tx outputs, matured inserts and released coins. -/
def writtenSlots (b : Body Sig) : List Nat :=
  b.txs.flatMap (fun tx => tx.outputs.map (·.slot)) ++ b.matured.map (·.2) ++ b.releases.map (·.slot)

def totalInputs (b : Body Sig) : Nat := (b.txs.map (fun tx => tx.inputs.length)).sum
def totalOutputs (b : Body Sig) : Nat := (b.txs.map (fun tx => tx.outputs.length)).sum
def countKind (b : Body Sig) (v : Nat) : Nat := (b.txs.filter (fun tx => tx.kind.version = v)).length

def bridgeOpLimit : Nat := 32

def bridgeOpCount (b : Body Sig) : Nat :=
  (b.txs.map (fun tx => if tx.kind.version = 1 then 0 else 1)).sum + b.releases.length

def BridgeTxSuffix (txs : List (Tx Sig)) : Prop :=
  ∀ (j k : Nat) (a b : Tx Sig), txs[j]? = some a → txs[k]? = some b →
    j < k → a.kind.version ≠ 1 → b.kind.version ≠ 1

theorem bridgeOpCount_le_lengths (b : Body Sig) :
    bridgeOpCount b ≤ b.txs.length + b.releases.length := by
  unfold bridgeOpCount
  apply Nat.add_le_add_right
  induction b.txs with
  | nil => simp
  | cons tx rest ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    split <;> omega

theorem bridgeTxSuffix_of_last (txs : List (Tx Sig))
    (last : ∀ k tx, txs[k]? = some tx → tx.kind.version ≠ 1 → k + 1 = txs.length) :
    BridgeTxSuffix txs := by
  intro j k a b hj hk hjk ha
  have lengthEq := last j a hj ha
  have klt : k < txs.length := (List.getElem?_eq_some_iff.mp hk).1
  omega

/-- A valid v1/v2/v3 transaction against the parent state and the running state. -/
structure ValidTx (Q : Params) (H : Prim) (SigVerify : Word → Word → Sig → Prop)
    (height b : Int) (st run : State) (tx : Tx Sig) : Prop where
  n_in : 1 ≤ tx.inputs.length ∧ tx.inputs.length ≤ Q.MAX_INPUTS
  n_out : match tx.kind with
    | .spend => 1 ≤ tx.outputs.length ∧ tx.outputs.length ≤ Q.MAX_OUTPUTS
    | .lock _ _ _ => tx.outputs.length = 1
    | .register _ _ => tx.outputs.length = 1
  expiry : 1 ≤ tx.expiry ∧ height ≤ tx.expiry
  amounts : (∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ Q.A_MAX)
    ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ Q.A_MAX)
    ∧ 0 ≤ tx.feeMax ∧ tx.feeMax ≤ Q.A_MAX ∧ tx.expiry ≤ Q.A_MAX
  floor : 2 ≤ tx.outputs.length ∨ tx.kind.version = 2 → ∀ o ∈ tx.outputs, Q.FLOOR ≤ o.coin.amount
  slots_in_range : (∀ i ∈ tx.inputs, i.slot < Q.CAPACITY) ∧ (∀ o ∈ tx.outputs, o.slot < Q.CAPACITY)
  inputs_exist : ∀ i ∈ tx.inputs, st i.slot = commit H i.coin
  inputs_distinct : (tx.inputs.map (·.slot)).Nodup
  authorized : ∀ i ∈ tx.inputs, SigVerify i.coin.owner (message Q height H tx) i.sig
  outputs_empty : ∀ o ∈ tx.outputs, st o.slot = ZERO ∧ run o.slot = ZERO
  outputs_nonzero : ∀ o ∈ tx.outputs, commit H o.coin ≠ ZERO
  outputs_distinct : (tx.outputs.map (·.slot)).Nodup
  conservation : sumIn tx - sumOut tx - tail Q tx
    = H.realizedFee b (H.vsize tx.kind.version tx.inputs.length tx.outputs.length) + H.secFee height (sumIn tx)
  fee_ceiling : H.realizedFee b (H.vsize tx.kind.version tx.inputs.length tx.outputs.length)
    + H.secFee height (sumIn tx) ≤ tx.feeMax
  lock_amount : ∀ a cid mc, tx.kind = .lock a cid mc → Q.FLOOR ≤ a ∧ a ≤ Q.A_MAX ∧ MIN_LOCK_AMOUNT ≤ a
  lock_chain : ∀ a o mc, tx.kind = .lock a o mc → o.canonical ∧ mc = mintCommit Q H o
  lock_commitment : ∀ a cid mc, tx.kind = .lock a cid mc → mc ≠ ZERO
  register_chain : ∀ cid p, tx.kind = .register cid p → cid = chainIdFold Q H p

/-- The signed fee ceiling covers the security fee as well as the realized fee. -/
theorem ValidTx.ceiling_covers_sec_fee {Sig : Type} {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {height b : Int} {st run : State} {tx : Tx Sig}
    (V : ValidTx Q H SigVerify height b st run tx) :
    H.realizedFee b (H.vsize tx.kind.version tx.inputs.length tx.outputs.length)
      + H.secFee height (sumIn tx) ≤ tx.feeMax := V.fee_ceiling

-- ── the block rules (BlockReject + the header) ───────────────────────────────────────────────────────────────────
/-- The running state after the first `k` txs. -/
def runState (H : Prim) (st : State) (txs : List (Tx Sig)) : Nat → State
  | 0 => st
  | k + 1 => match txs[k]? with | some tx => applyTx H (runState H st txs k) tx | none => runState H st txs k

-- spec: def:pow
/-- `hdr ‖ body` extends the context from the parent state to the next state. -/
structure ValidBlock {Sig Ring Bridge : Type} (Q : Params) (H : Prim)
    (SigVerify : Word → Word → Sig → Prop)
    (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop)
    (ringPop : Ring → Int → List Word)
    (RingStep : Ring → Int → List Word → Ring → Prop)
    (ringRoot : Ring → Word)
    (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word)
    (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Sig Ring Bridge) (st : State) (hdr : Header) (body : Body Sig) (st' : State) (ring' : Ring) (bridge' : Bridge) : Prop where
  chain : Chain headerId (ctx.parent :: ctx.older)
  covered : ((ctx.parent :: ctx.older).getLast?).map Header.height = some 0
  parent_body : ctx.parent.payloadRoot = H.payloadRoot ctx.parentBody.words
  parent_parses : decode ctx.parent.rulesVersion ctx.parentBody.words
    = some (ctx.parentBody.coinbase.map (fun c => (c.amount, c.owner)), ctx.parentBody.matured.map (·.2), ctx.parentBody.txs, ctx.parentBody.releases)
  parent_state : H.treeRoot st = ctx.parent.stateRoot
  parent_ring : ringRoot ctx.ring = ctx.parent.ringRoot
  parent_bridge : bridgeRoot ctx.bridge = ctx.parent.bridgeRoot
  -- spec: rule:headervalid
  height : hdr.height = ctx.parent.height + 1
  prev : hdr.prevId = headerId ctx.parent
  version : hdr.formatVersion = Q.FORMAT_VERSION ∧ hdr.rulesVersion ∈ Q.ACCEPTED_RULES
  pow : PoWValid hdr
  difficulty : (2 ≤ hdr.height → ∀ a ∈ ctx.parent :: ctx.older, a.height = 1 →
      hdr.nBits = H.asertNbits a.nTime ctx.parent.nTime ctx.parent.height)
    ∧ (hdr.height < 2 → hdr.nBits = Q.MAX_TARGET_NBITS)
  time : median (((ctx.parent :: ctx.older).take 11).map Header.nTime) < hdr.nTime
  -- spec: rule:basefee
  base_fee : hdr.baseFee = H.baseFeeNext ctx.parent.baseFee (H.payloadLen ctx.parentBody.words)
    (H.blockLoad ctx.parentBody.coinbase.length (totalInputs ctx.parentBody) (totalOutputs ctx.parentBody)
      (countKind ctx.parentBody 2) (countKind ctx.parentBody 3) ctx.parentBody.releases.length)
  parses : decode hdr.rulesVersion body.words
    = some (body.coinbase.map (fun c => (c.amount, c.owner)), body.matured.map (·.2), body.txs, body.releases)
  payload : hdr.payloadRoot = H.payloadRoot body.words
  -- spec: def:capclass
  size : H.payloadBytes body.words ≤ Q.MAX_PAYLOAD
  capacity : H.blockCapacityLoad body.coinbase.length (totalInputs body) (totalOutputs body) (countKind body 2)
    (countKind body 3) body.matured.length body.releases.length ≤ Q.MAX_BLOCK_LOAD
  cb_count : 1 ≤ body.coinbase.length ∧ body.coinbase.length ≤ Q.MAXCB
  cb_amounts : ∀ c ∈ body.coinbase, 0 ≤ c.amount ∧ c.amount ≤ Q.A_MAX
  -- spec: rule:coinbase
  cb_emission : (body.coinbase.map (fun c => c.amount)).sum
    = H.emission hdr.height + (body.txs.map (fun tx => H.secFee hdr.height (sumIn tx))).sum
      + (body.releases.map (fun r => releaseFee Q H hdr.height r.gross)).sum
  cb_salt : ∀ k, ∀ c ∈ body.coinbase[k]?, c.salt = H.coinbaseSalt hdr.height k
  cb_leaves : ∀ c ∈ body.coinbase, commit H c ≠ ZERO
  matured_from_ring : body.matured.map (·.1) = ringPop ctx.ring hdr.height
  ring : RingStep ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)) ring'
  ring_root : hdr.ringRoot = ringRoot ring'
  txs : ∀ k, ∀ tx ∈ body.txs[k]?, ValidTx Q H SigVerify hdr.height hdr.baseFee st (runState H st body.txs k) tx
  no_reuse : (consumedSlots body).Nodup
  no_double_write : (writtenSlots body).Nodup
  inserts_empty : ∀ k ∈ body.matured.map (·.2) ++ body.releases.map (·.slot),
    k < Q.CAPACITY ∧ st k = ZERO ∧ k ∉ consumedSlots body
  releases : ∀ r ∈ body.releases, ReleaseAccepted ctx.bridge r
  release_height : body.releases ≠ [] → Q.AGG_LAG < hdr.height
  -- spec: def:release
  release_amounts : ∀ r ∈ body.releases,
    0 ≤ r.gross ∧ r.gross ≤ Q.A_MAX ∧ r.gross ≤ Q.MAX_RELEASE_AMOUNT
      ∧ r.net = r.gross - releaseFee Q H hdr.height r.gross ∧ Q.FLOOR ≤ r.net
  bridge : BridgeStep ctx.bridge body.txs body.releases bridge'
  bridge_root : hdr.bridgeRoot = bridgeRoot bridge'
  next_state : st' = (body.releases.foldl (fun s r => s.write r.slot (commit H (releaseCoin H r)))
    (body.matured.foldl (fun s m => s.write m.2 m.1) (runState H st body.txs body.txs.length)))
  state_root : hdr.stateRoot = H.treeRoot st'
  -- spec: def:execroot
  execution_root : hdr.executionRoot = (opTable H body).foldl H.P ZERO
  bridge_count : bridgeOpCount body ≤ bridgeOpLimit
  -- spec: rule:bridgeposition
  bridge_position : BridgeTxSuffix body.txs


/-- Membership in a one-element `ACCEPTED_RULES` is equality with its element. -/
theorem accepted_rules_singleton_iff {Q : Params} {v r : Nat} (h : Q.ACCEPTED_RULES = [r]) :
    v ∈ Q.ACCEPTED_RULES ↔ v = r := by
  rw [h]; exact List.mem_singleton

theorem rulesVersion_eq_of_singleton {Q : Params} {v r : Nat} (h : Q.ACCEPTED_RULES = [r])
    (hm : v ∈ Q.ACCEPTED_RULES) : v = r :=
  (accepted_rules_singleton_iff h).mp hm

/-- Under a one-element `ACCEPTED_RULES`, no other rules version validates. -/
theorem not_accepted_of_ne {Q : Params} {v r : Nat} (h : Q.ACCEPTED_RULES = [r]) (hne : v ≠ r) :
    v ∉ Q.ACCEPTED_RULES := fun hm => hne ((accepted_rules_singleton_iff h).mp hm)

end Specie.Protocol
