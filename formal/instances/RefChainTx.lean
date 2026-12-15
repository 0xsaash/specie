/-!
Discharges the transaction obligations of ValidTx and the block-level transaction fields.

Earlier instances use coinbase-only bodies, so ValidBlock's txs, no_reuse, no_double_write and
inserts_empty hold vacuously. This file instantiates ValidTx for a reference spend (1 input, 2
outputs, the shape whose vsize equals VSIZE_REF = 7527), a bridge lock and a bridge register, over a
constructed parent state and body. A block instance needs an authenticated 129-block chain, since
coinbases mature after 128 blocks, so none is claimed here.
Authorization is discharged from the exported XMSS signatures via array-side digest and root
evaluators; comparisons that need the evaluator (non-zero commitments, roots) are executed, not
kernel-checked, and are marked as such in the output.
-/

namespace Specie.RefChainTx

open Specie.Protocol Specie.Machines.LockAuth
open Specie.PermEval Specie.DigEval Specie.PowEval
open Specie.RefChainPrim (H Sg Qprod)


def commitAg (c : Coin) : Array Specie.Poseidon2.K :=
  pzA (pzA (toA12 (amountWord c.amount)) (toA12 c.owner)) (toA12 c.salt)

theorem commitAg_holds (c : Coin) : Holds (commitAg c) (commit H c) :=
  pzA_holds (pzA_holds (holds_toA12 _) (holds_toA12 _)) (holds_toA12 _)

theorem commit_canon (c : Coin) (i : Fin 12) : Specie.Machines.FieldCollision.Canon (commit H c i) :=
  Specie.Machines.FieldCollision.pz_canon _ _ i

theorem zero_bytes : Specie.Machines.PowSpec.powDigestBytes ZERO = List.replicate 48 0 := by decide

/-- A coin commitment is not the empty sentinel, given the evaluator's comparison with 48 zero bytes. -/
theorem commit_ne_zero_of_bytes (c : Coin)
    (hexec : powDigestBytesA (commitAg c) ≠ List.replicate 48 0) : commit H c ≠ ZERO := by
  intro hz; apply hexec
  rw [powDigestBytesA_eq (commitAg_holds c) (commit_canon c), hz, zero_bytes]


def wordOf (a : Int) : Word := fun i => if i.val = 0 then a else 0

def inCoin  : Coin :=
  { amount := 50000, owner := Specie.SigEval.mkWK Specie.RefChainTxSigData.ownerRootSpend, salt := wordOf 21 }
def outCoin0 : Coin := { amount := 21000, owner := wordOf 12, salt := wordOf 22 }
def outCoin1 : Coin := { amount := 28978, owner := wordOf 13, salt := wordOf 23 }
def matCoin : Coin := { amount := 7, owner := wordOf 14, salt := wordOf 24 }

def inSlot : Nat := 7
def outSlot0 : Nat := 11
def outSlot1 : Nat := 12
def matSlot : Nat := 20



def sigHole : Sg :=
  { words := [], digits := fun _ => 0, sigma := fun _ => ZERO, kp := fun _ => 0,
    sibs := fun _ => ZERO, kpx := fun _ => 0, leafIndex := 0 }

def txOpenings : Tx Sg :=
  { kind := .spend
    inputs := [{ coin := inCoin, slot := inSlot, sig := sigHole }]
    outputs := [{ coin := outCoin0, slot := outSlot0 }, { coin := outCoin1, slot := outSlot1 }]
    feeMax := 22
    expiry := 100 }


def sRef : Specie.Protocol.SigVerifyInst.SigWitness where
  words := Specie.RefChainTxSigData.wordsLSpend
  digits := fun i => Specie.RefChainTxSigData.digitsLSpend.getD i 0
  sigma := fun i => Specie.SigEval.mkWK (Specie.RefChainTxSigData.sigmaLSpend.getD i [])
  kp := fun j => Specie.SigEval.kOf Specie.RefChainTxSigData.kpLSpend j.val
  sibs := fun k => Specie.SigEval.mkWK (Specie.RefChainTxSigData.authLSpend.getD k.val [])
  kpx := fun j => Specie.SigEval.kOf Specie.RefChainTxSigData.kpxLSpend j.val
  leafIndex := Specie.RefChainTxSigData.leafIndexSpend

def txRef : Tx Sg :=
  { kind := .spend
    inputs := [{ coin := inCoin, slot := inSlot, sig := sRef }]
    outputs := [{ coin := outCoin0, slot := outSlot0 }, { coin := outCoin1, slot := outSlot1 }]
    feeMax := 22
    expiry := 100 }

theorem dig_ignores_sig {hgt : Int} :
    dig (height := hgt) Qprod H txRef = dig (height := hgt) Qprod H txOpenings := rfl

def stRef : State := State.write (fun _ => ZERO) inSlot (commit H inCoin)


theorem vsize_is_the_reference : H.vsize txRef.kind.version txRef.inputs.length txRef.outputs.length = 7527 := by
  decide

theorem realized_fee_is_the_base_fee :
    H.realizedFee 2 (H.vsize txRef.kind.version txRef.inputs.length txRef.outputs.length) = 2 := by
  decide

theorem sec_fee_at (height s : Int) (h0 : 0 ≤ height) (hle : height ≤ 100) :
    H.secFee height s = s * 4 / 10000 := by
  show Specie.Machines.SecFee.secFeeOf height s = s * 4 / 10000
  exact Specie.Machines.SecFee.secFeeOf_below_epoch7 h0 (by simp [Specie.CV1.HALVING_INTERVAL]; omega)

/-- The reference spend's security fee is 20 units on its 50000-unit gross input. -/
theorem sec_fee_of_ref (height : Int) (h0 : 0 ≤ height) (hle : height ≤ 100) :
    H.secFee height (sumIn txRef) = 20 := by
  rw [sec_fee_at height _ h0 hle]; simp [sumIn, txRef, inCoin]


theorem f_n_in (Q : Params) (hQ : 1 ≤ Q.MAX_INPUTS) :
    1 ≤ txRef.inputs.length ∧ txRef.inputs.length ≤ Q.MAX_INPUTS :=
  ⟨by decide, by simpa [txRef] using hQ⟩

theorem f_expiry (height : Int) (h : height ≤ 100) : 1 ≤ txRef.expiry ∧ height ≤ txRef.expiry :=
  ⟨by decide, by simpa [txRef] using h⟩

theorem f_floor (Q : Params) (hQ : Q.FLOOR ≤ 21000) :
    (2 ≤ txRef.outputs.length ∨ txRef.kind.version = 2) → ∀ o ∈ txRef.outputs, Q.FLOOR ≤ o.coin.amount := by
  intro _ o ho
  simp only [txRef, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ho
  rcases ho with h | h
  · subst h; simpa [outCoin0] using hQ
  · subst h; exact le_trans hQ (by decide)

theorem f_inputs_exist : ∀ i ∈ txRef.inputs, stRef i.slot = commit H i.coin := by
  intro i hi
  simp only [txRef, List.mem_singleton] at hi
  subst hi; simp [stRef, State.write]

theorem f_inputs_distinct : (txRef.inputs.map (·.slot)).Nodup := by decide

/-- Every output slot is empty in both the parent and the running state. -/
theorem f_outputs_empty : ∀ o ∈ txRef.outputs, stRef o.slot = ZERO ∧ stRef o.slot = ZERO := by
  intro o ho
  simp only [txRef, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ho
  have hz : ∀ k : Nat, k ≠ inSlot → stRef k = ZERO := by
    intro k hk; simp [stRef, State.write, hk]
  rcases ho with h | h
  · subst h; exact ⟨hz _ (by decide), hz _ (by decide)⟩
  · subst h; exact ⟨hz _ (by decide), hz _ (by decide)⟩

theorem f_outputs_distinct : (txRef.outputs.map (·.slot)).Nodup := by decide

/-- Inputs minus outputs equals the realized fee plus the security fee (22 units). -/
theorem f_conservation (Q : Params) (height : Int) (h0 : 0 ≤ height) (hle : height ≤ 100) :
    sumIn txRef - sumOut txRef - tail Q txRef
      = H.realizedFee 2 (H.vsize txRef.kind.version txRef.inputs.length txRef.outputs.length)
        + H.secFee height (sumIn txRef) := by
  rw [realized_fee_is_the_base_fee, sec_fee_of_ref height h0 hle]
  simp [sumIn, sumOut, tail, txRef, inCoin, outCoin0, outCoin1]

theorem f_fee_ceiling (height : Int) (h0 : 0 ≤ height) (hle : height ≤ 100) :
    H.realizedFee 2 (H.vsize txRef.kind.version txRef.inputs.length txRef.outputs.length)
      + H.secFee height (sumIn txRef) ≤ txRef.feeMax := by
  rw [realized_fee_is_the_base_fee, sec_fee_of_ref height h0 hle]; decide


theorem f_lock_amount (Q : Params) :
    ∀ a o mc, txRef.kind = .lock a o mc → Q.FLOOR ≤ a ∧ a ≤ Q.A_MAX ∧ MIN_LOCK_AMOUNT ≤ a := by
  intro a o mc h; simp [txRef] at h

theorem f_lock_chain (Q : Params) :
    ∀ a o mc, txRef.kind = .lock a o mc → o.canonical ∧ mc = mintCommit Q H o := by
  intro a o mc h; simp [txRef] at h

theorem f_lock_commitment : ∀ a o mc, txRef.kind = .lock a o mc → mc ≠ ZERO := by
  intro a o mc h; simp [txRef] at h

theorem f_register_chain (Q : Params) :
    ∀ cid p, txRef.kind = .register cid p → cid = chainIdFold Q H p := by
  intro cid p h; simp [txRef] at h


theorem validTx_ref (Q : Params) (SigVerify : Word → Word → Sg → Prop) (height : Int)
    (hQin : 1 ≤ Q.MAX_INPUTS) (hQout : 2 ≤ Q.MAX_OUTPUTS) (hQfloor : Q.FLOOR ≤ 21000)
    (hQamax : 50000 ≤ Q.A_MAX) (hQcap : 12 < Q.CAPACITY)
    (h0 : 0 ≤ height) (hexp : height ≤ 100)
    (hauth : SigVerify inCoin.owner (message (height := height) Q H txRef) sRef)
    (hx0 : powDigestBytesA (commitAg outCoin0) ≠ List.replicate 48 0)
    (hx1 : powDigestBytesA (commitAg outCoin1) ≠ List.replicate 48 0) :
    ValidTx Q H SigVerify height 2 stRef stRef txRef where
  n_in := f_n_in Q hQin
  n_out := ⟨by decide, by simpa [txRef] using hQout⟩
  expiry := f_expiry height hexp
  amounts := by
    refine ⟨?_, ?_, by decide,
            le_trans (by decide : txRef.feeMax ≤ (50000:Int)) hQamax,
            le_trans (by decide : txRef.expiry ≤ (50000:Int)) hQamax⟩
    · intro i hi
      simp only [txRef, List.mem_singleton] at hi
      subst hi; exact ⟨by decide, by simpa [inCoin] using hQamax⟩
    · intro o ho
      simp only [txRef, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ho
      rcases ho with h | h
      · subst h
        exact ⟨by decide, le_trans (by decide : (21000:Int) ≤ 50000) hQamax⟩
      · subst h
        exact ⟨by decide, le_trans (by decide : (28978:Int) ≤ 50000) hQamax⟩
  floor := f_floor Q hQfloor
  slots_in_range := by
    constructor
    · intro i hi
      simp only [txRef, List.mem_singleton] at hi
      subst hi; exact lt_trans (by decide : inSlot < 12) hQcap
    · intro o ho
      simp only [txRef, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ho
      rcases ho with h | h
      · subst h; exact lt_trans (by decide : outSlot0 < 12) hQcap
      · subst h; simpa [outSlot1] using hQcap
  inputs_exist := f_inputs_exist
  inputs_distinct := f_inputs_distinct
  authorized := by
    intro i hi
    simp only [txRef, List.mem_singleton] at hi
    subst hi; exact hauth
  outputs_empty := f_outputs_empty
  outputs_nonzero := by
    intro o ho
    simp only [txRef, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ho
    rcases ho with h | h
    · subst h; exact commit_ne_zero_of_bytes outCoin0 hx0
    · subst h; exact commit_ne_zero_of_bytes outCoin1 hx1
  outputs_distinct := f_outputs_distinct
  conservation := f_conservation Q height h0 hexp
  fee_ceiling := f_fee_ceiling height h0 hexp
  lock_amount := f_lock_amount Q
  lock_chain := f_lock_chain Q
  lock_commitment := f_lock_commitment
  register_chain := f_register_chain Q


/-- A Params carrying only what the digest reads; all other fields are zero. -/
def QT : Params :=
  { netId := 1, forkSchedule := [(0, 0)], FLOOR := 0, A_MAX := 0, MAX_INPUTS := 0, MAX_OUTPUTS := 0, MAXCB := 0, CAPACITY := 0,
    AGG_LAG := 0, MAX_RELEASE_AMOUNT := 1000000000, REGISTRATION_FEE := 0, DOM_DIGEST := Specie.Machines.ExpandLiftRaw.DOM_DIGEST, DOM_LAST_OUTPUT := 1279349588,
    DOM_BRIDGE_MINT := 0, DOM_REGISTRY := 0, DOM_NULLIFIER := 0, DOM_BRIDGE_ROOT := 0,
    F_FEE := 0, DOM_CHAIN_ID := 0, DOM_BRIDGE_SALT := 0,
    MAX_BLOCK_LOAD := 0, MAX_PAYLOAD := 0, FORMAT_VERSION := 0, ACCEPTED_RULES := [],
    MAX_TARGET_NBITS := 0, FUTURE_BOUND := 0 }


def changeWordA (Q : Params) (c : Coin) : Array Specie.Poseidon2.K :=
  pzA (pzA (toA12 (lastOutTag Q)) (toA12 c.owner)) (toA12 c.salt)

theorem changeWordA_holds (Q : Params) (c : Coin) : Holds (changeWordA Q c) (changeWord Q H c) :=
  pzA_holds (pzA_holds (holds_toA12 _) (holds_toA12 _)) (holds_toA12 _)

/-- The reference transaction's signed words: input commitment, first output, last output's change word. -/
theorem signedWords_txRef (Q : Params) :
    signedWords Q H txRef = [commit H inCoin, commit H outCoin0, changeWord Q H outCoin1] := by
  simp [signedWords, txRef]

/-- The reference transaction's digest computed on the array evaluator. -/
def digA (Q : Params) (hgt : Int) : Array Specie.Poseidon2.K :=
  pzA (pzA (pzA (toA12 (seed (height := hgt) Q txRef)) (commitAg inCoin))
    (commitAg outCoin0)) (changeWordA Q outCoin1)

theorem digA_holds (Q : Params) (hgt : Int) :
    Holds (digA Q hgt) (dig (height := hgt) Q H txRef) := by
  show Holds _ (List.foldl H.P (seed (height := hgt) Q txRef)
    (signedWords Q H txRef))
  rw [signedWords_txRef]
  exact pzA_holds (pzA_holds (pzA_holds (holds_toA12 _) (commitAg_holds inCoin))
    (commitAg_holds outCoin0)) (changeWordA_holds Q outCoin1)


/-- A witness expanding the transaction's digest verifies at its own root under the verifier. -/
theorem authorized_of_witness (Q : Params) (hgt : Int) (Hm : Prim) (s : Specie.Protocol.SigVerifyInst.SigWitness)
    (tx : Tx Sg)
    (hmsg : Hm.txMessage = Specie.Machines.MsgLane.txMessage Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ)
    (hsigC : ∀ i, i < 133 → ∀ j, Specie.Machines.FieldCollision.Canon (s.sigma i j))
    (hsibC : ∀ k : Fin 16, ∀ j, Specie.Machines.FieldCollision.Canon (s.sibs k j))
    (hkpC : ∀ j, Specie.Machines.FieldCollision.Canon (s.kp j))
    (hkpxC : ∀ j, Specie.Machines.FieldCollision.Canon (s.kpx j))
    (hwords : s.words = Specie.SigEval.wordsA (dig (height := hgt) Q Hm tx))
    (hdig : ∀ i, i < 133 → s.digits i = (Specie.SigEval.digitsA s.words).getD i 0)
    (hidx : 0 ≤ s.leafIndex ∧ s.leafIndex < 2 ^ 16) :
    Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ
      (Specie.SigEval.rootOf s) (message (height := hgt) Q Hm tx) s := by
  have hm : message (height := hgt) Q Hm tx
      = Specie.Machines.MsgLane.txMessage Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ (dig (height := hgt) Q Hm tx) := by
    show Hm.txMessage (dig (height := hgt) Q Hm tx) = _
    rw [hmsg]
  rw [hm]
  exact Specie.SigEval.nativeAtMsg_of_eval hsigC hsibC hkpC hkpxC hwords hdig hidx
    (Specie.SigEval.holds_sigOf s) (Specie.SigEval.holds_sibOf s) rfl

/-- ValidTx.authorized holds for a transaction whose inputs are owned by the witness's root. -/
theorem authorized_at_witness_owner (Q : Params) (hgt : Int) (Hm : Prim)
    (s : Specie.Protocol.SigVerifyInst.SigWitness) (tx : Tx Sg)
    (hmsg : Hm.txMessage = Specie.Machines.MsgLane.txMessage Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ)
    (hsigC : ∀ i, i < 133 → ∀ j, Specie.Machines.FieldCollision.Canon (s.sigma i j))
    (hsibC : ∀ k : Fin 16, ∀ j, Specie.Machines.FieldCollision.Canon (s.sibs k j))
    (hkpC : ∀ j, Specie.Machines.FieldCollision.Canon (s.kp j))
    (hkpxC : ∀ j, Specie.Machines.FieldCollision.Canon (s.kpx j))
    (hwords : s.words = Specie.SigEval.wordsA (dig (height := hgt) Q Hm tx))
    (hdig : ∀ i, i < 133 → s.digits i = (Specie.SigEval.digitsA s.words).getD i 0)
    (hidx : 0 ≤ s.leafIndex ∧ s.leafIndex < 2 ^ 16)
    (howner : ∀ i ∈ tx.inputs, i.coin.owner = Specie.SigEval.rootOf s)
    (hwit : ∀ i ∈ tx.inputs, i.sig = s) :
    ∀ i ∈ tx.inputs,
      Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ
        i.coin.owner (message (height := hgt) Q Hm tx) i.sig := by
  intro i hi
  rw [howner i hi, hwit i hi]
  exact authorized_of_witness Q hgt Hm s tx hmsg hsigC hsibC hkpC hkpxC hwords hdig hidx

theorem authorized_of_witness_at_H (Q : Params) {hgt : Int}
    (s : Specie.Protocol.SigVerifyInst.SigWitness) (tx : Tx Sg)
    (hsigC : ∀ i, i < 133 → ∀ j, Specie.Machines.FieldCollision.Canon (s.sigma i j))
    (hsibC : ∀ k : Fin 16, ∀ j, Specie.Machines.FieldCollision.Canon (s.sibs k j))
    (hkpC : ∀ j, Specie.Machines.FieldCollision.Canon (s.kp j))
    (hkpxC : ∀ j, Specie.Machines.FieldCollision.Canon (s.kpx j))
    (hwords : s.words = Specie.SigEval.wordsA (dig (height := hgt) Q H tx))
    (hdig : ∀ i, i < 133 → s.digits i = (Specie.SigEval.digitsA s.words).getD i 0)
    (hidx : 0 ≤ s.leafIndex ∧ s.leafIndex < 2 ^ 16) :
    Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ
      (Specie.SigEval.rootOf s) (message (height := hgt) Q H tx) s :=
  authorized_of_witness Q hgt H s tx rfl hsigC hsibC hkpC hkpxC hwords hdig hidx


def mintCommitA (Q : Params) (o : MintOpening) : Array Specie.Poseidon2.K :=
  pzA (pzA (pzA (toA12 (tokenStruct Q o.mintSelector)) (toA12 o.chainId)) (toA12 o.dest)) (toA12 o.nonce)

theorem mintCommitA_holds (Q : Params) (o : MintOpening) :
    Holds (mintCommitA Q o) (mintCommit Q H o) :=
  pzA_holds (pzA_holds (pzA_holds (holds_toA12 _) (holds_toA12 _)) (holds_toA12 _)) (holds_toA12 _)

/-- The input coin of the bridge-lock transaction, owned by the exported lock signer root. -/
def lockCoin : Coin :=
  { amount := 50000, owner := Specie.SigEval.mkWK Specie.RefChainTxSigData.ownerRootLock, salt := wordOf 21 }
def stLock : State := State.write (fun _ => ZERO) inSlot (commit H lockCoin)

def sLock : Specie.Protocol.SigVerifyInst.SigWitness where
  words := Specie.RefChainTxSigData.wordsLLock
  digits := fun i => Specie.RefChainTxSigData.digitsLLock.getD i 0
  sigma := fun i => Specie.SigEval.mkWK (Specie.RefChainTxSigData.sigmaLLock.getD i [])
  kp := fun j => Specie.SigEval.kOf Specie.RefChainTxSigData.kpLLock j.val
  sibs := fun k => Specie.SigEval.mkWK (Specie.RefChainTxSigData.authLLock.getD k.val [])
  kpx := fun j => Specie.SigEval.kOf Specie.RefChainTxSigData.kpxLLock j.val
  leafIndex := Specie.RefChainTxSigData.leafIndexLock

def sReg : Specie.Protocol.SigVerifyInst.SigWitness where
  words := Specie.RefChainTxSigData.wordsLRegister
  digits := fun i => Specie.RefChainTxSigData.digitsLRegister.getD i 0
  sigma := fun i => Specie.SigEval.mkWK (Specie.RefChainTxSigData.sigmaLRegister.getD i [])
  kp := fun j => Specie.SigEval.kOf Specie.RefChainTxSigData.kpLRegister j.val
  sibs := fun k => Specie.SigEval.mkWK (Specie.RefChainTxSigData.authLRegister.getD k.val [])
  kpx := fun j => Specie.SigEval.kOf Specie.RefChainTxSigData.kpxLRegister j.val
  leafIndex := Specie.RefChainTxSigData.leafIndexRegister

def oRef : MintOpening :=
  { chainId := wordOf 31, mintSelector := 7, dest := wordOf 32, nonce := wordOf 33 }

/-- The lock transaction: one output, so the floor rule is exempt by arity. -/
def txLock : Tx Sg :=
  { kind := .lock 28978 oRef (mintCommit Qprod H oRef)
    inputs := [{ coin := lockCoin, slot := inSlot, sig := sLock }]
    outputs := [{ coin := outCoin0, slot := outSlot0 }]
    feeMax := 22
    expiry := 100 }

/-- The mint commitment is not the sentinel, given the evaluator's comparison. -/
theorem mint_ne_zero_of_bytes
    (hexec : powDigestBytesA (mintCommitA Qprod oRef) ≠ List.replicate 48 0) :
    mintCommit Qprod H oRef ≠ ZERO := by
  intro hz; apply hexec
  rw [powDigestBytesA_eq (mintCommitA_holds Qprod oRef)
        (fun i => Specie.Machines.FieldCollision.pz_canon _ _ i), hz, zero_bytes]

/-- ValidTx for a bridge lock, with authorization as a premise. -/
theorem validTx_lock (SigVerify : Word → Word → Sg → Prop) (height : Int)
    (h0 : 0 ≤ height) (hexp : height ≤ 100)
    (hauth : SigVerify lockCoin.owner (message (height := height) Qprod H txLock) sLock)
    (hmint : powDigestBytesA (mintCommitA Qprod oRef) ≠ List.replicate 48 0)
    (hx0 : powDigestBytesA (commitAg outCoin0) ≠ List.replicate 48 0) :
    ValidTx Qprod H SigVerify height 2 stLock stLock txLock where
  n_in := ⟨by decide, by decide⟩
  n_out := by show txLock.outputs.length = 1; decide
  expiry := ⟨by decide, by simpa [txLock] using hexp⟩
  amounts := by
    refine ⟨?_, ?_, by decide, by decide, by decide⟩
    · intro i hi; simp only [txLock, List.mem_singleton] at hi; subst hi; exact ⟨by decide, by decide⟩
    · intro o ho; simp only [txLock, List.mem_singleton] at ho; subst ho; exact ⟨by decide, by decide⟩
  floor := by intro _ o ho; simp only [txLock, List.mem_singleton] at ho; subst o; decide
  slots_in_range := by
    constructor
    · intro i hi; simp only [txLock, List.mem_singleton] at hi; subst hi; decide
    · intro o ho; simp only [txLock, List.mem_singleton] at ho; subst ho; decide
  inputs_exist := by
    intro i hi; simp only [txLock, List.mem_singleton] at hi; subst hi; simp [stLock, State.write]
  inputs_distinct := by decide
  authorized := by
    intro i hi; simp only [txLock, List.mem_singleton] at hi; subst hi; exact hauth
  outputs_empty := by
    intro o ho; simp only [txLock, List.mem_singleton] at ho; subst ho
    exact ⟨by simp [stLock, State.write, outSlot0, inSlot], by simp [stLock, State.write, outSlot0, inSlot]⟩
  outputs_nonzero := by
    intro o ho; simp only [txLock, List.mem_singleton] at ho; subst ho
    exact commit_ne_zero_of_bytes outCoin0 hx0
  outputs_distinct := by decide
  conservation := by rw [sec_fee_at height _ h0 hexp]; decide
  fee_ceiling := by rw [sec_fee_at height _ h0 hexp]; decide
  lock_amount := by intro a o mc h; simp only [txLock, Kind.lock.injEq] at h; obtain ⟨rfl, _, _⟩ := h; exact ⟨by decide, by decide, by decide⟩
  lock_chain := by intro a o mc h; simp only [txLock, Kind.lock.injEq] at h; obtain ⟨_, rfl, rfl⟩ := h; exact ⟨⟨by decide, by decide⟩, rfl⟩
  lock_commitment := by intro a o mc h; simp only [txLock, Kind.lock.injEq] at h; obtain ⟨_, rfl, rfl⟩ := h; exact mint_ne_zero_of_bytes hmint
  register_chain := by intro cid p h; simp [txLock] at h

theorem chainIdFoldA_holds (Q : Params) (p : RegParams) :
    Holds (chainIdFoldA Q p) (chainIdFold Q H p) :=
  Specie.DigEval.chainIdFoldA_holds (H := H) rfl Q p

def pRef : RegParams :=
  { burnContract := wordOf 43, anchorGenesis := wordOf 44, recoveryRule := wordOf 45,
    releaseVkCommit := wordOf 46, config := wordOf 47 }

/-- The register input; it covers REGISTRATION_FEE = 1050000. -/
def regCoin : Coin :=
  { amount := 1100000,
    owner := Specie.SigEval.mkWK Specie.RefChainTxSigData.ownerRootRegister, salt := wordOf 61 }
def regOut : Coin := { amount := 889558, owner := wordOf 62, salt := wordOf 63 }
def regSlot : Nat := 8
def regOutSlot : Nat := 13

def stReg : State := State.write (fun _ => ZERO) regSlot (commit H regCoin)

def txReg : Tx Sg :=
  { kind := .register (chainIdFold Qprod H pRef) pRef
    inputs := [{ coin := regCoin, slot := regSlot, sig := sReg }]
    outputs := [{ coin := regOut, slot := regOutSlot }]
    feeMax := 442
    expiry := 100 }

/-- ValidTx for a bridge register, which has exactly one output. -/
theorem validTx_register (SigVerify : Word → Word → Sg → Prop) (height : Int)
    (h0 : 0 ≤ height) (hexp : height ≤ 100)
    (hauth : SigVerify regCoin.owner (message (height := height) Qprod H txReg) sReg)
    (hx : powDigestBytesA (commitAg regOut) ≠ List.replicate 48 0) :
    ValidTx Qprod H SigVerify height 2 stReg stReg txReg where
  n_in := ⟨by decide, by decide⟩
  n_out := by show txReg.outputs.length = 1; decide
  expiry := ⟨by decide, by simpa [txReg] using hexp⟩
  amounts := by
    refine ⟨?_, ?_, by decide, by decide, by decide⟩
    · intro i hi; simp only [txReg, List.mem_singleton] at hi; subst hi; exact ⟨by decide, by decide⟩
    · intro o ho; simp only [txReg, List.mem_singleton] at ho; subst ho; exact ⟨by decide, by decide⟩
  floor := by intro _ o ho; simp only [txReg, List.mem_singleton] at ho; subst o; decide
  slots_in_range := by
    constructor
    · intro i hi; simp only [txReg, List.mem_singleton] at hi; subst hi; decide
    · intro o ho; simp only [txReg, List.mem_singleton] at ho; subst ho; decide
  inputs_exist := by
    intro i hi; simp only [txReg, List.mem_singleton] at hi; subst hi; simp [stReg, State.write]
  inputs_distinct := by decide
  authorized := by
    intro i hi; simp only [txReg, List.mem_singleton] at hi; subst hi; exact hauth
  outputs_empty := by
    intro o ho; simp only [txReg, List.mem_singleton] at ho; subst ho
    exact ⟨by simp [stReg, State.write, regOutSlot, regSlot], by simp [stReg, State.write, regOutSlot, regSlot]⟩
  outputs_nonzero := by
    intro o ho; simp only [txReg, List.mem_singleton] at ho; subst ho
    exact commit_ne_zero_of_bytes regOut hx
  outputs_distinct := by decide
  conservation := by rw [sec_fee_at height _ h0 hexp]; decide
  fee_ceiling := by rw [sec_fee_at height _ h0 hexp]; decide
  lock_amount := by intro a o mc h; simp [txReg] at h
  lock_chain := by intro a o mc h; simp [txReg] at h
  lock_commitment := by intro a o mc h; simp [txReg] at h
  register_chain := by intro cid p h; simp only [txReg, Kind.register.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl


def bodyRef : Body Sg :=
  { coinbase := [inCoin]
    txs := [txRef]
    releases := []
    matured := [(commit H matCoin, matSlot)]
    words := [] }

theorem b_no_reuse : (consumedSlots bodyRef).Nodup := by decide

theorem b_no_double_write : (writtenSlots bodyRef).Nodup := by decide

theorem b_inserts_empty (Q : Params) (hQcap : 20 < Q.CAPACITY) :
    ∀ k ∈ bodyRef.matured.map (·.2) ++ bodyRef.releases.map (·.slot),
      k < Q.CAPACITY ∧ stRef k = ZERO ∧ k ∉ consumedSlots bodyRef := by
  intro k hk
  simp only [bodyRef, List.map_cons, List.map_nil, List.append_nil, List.mem_singleton] at hk
  subst hk
  refine ⟨hQcap, ?_, by decide⟩
  simp [stRef, State.write, matSlot, inSlot]

/-- ValidBlock.txs over the body's single transaction. -/
theorem b_txs (Q : Params) (SigVerify : Word → Word → Sg → Prop) (height : Int)
    (hQin : 1 ≤ Q.MAX_INPUTS) (hQout : 2 ≤ Q.MAX_OUTPUTS) (hQfloor : Q.FLOOR ≤ 21000)
    (hQamax : 50000 ≤ Q.A_MAX) (hQcap : 12 < Q.CAPACITY)
    (h0 : 0 ≤ height) (hexp : height ≤ 100)
    (hauth : SigVerify inCoin.owner (message (height := height) Q H txRef) sRef)
    (hx0 : powDigestBytesA (commitAg outCoin0) ≠ List.replicate 48 0)
    (hx1 : powDigestBytesA (commitAg outCoin1) ≠ List.replicate 48 0) :
    ∀ k, ∀ tx ∈ bodyRef.txs[k]?,
      ValidTx Q H SigVerify height 2 stRef (runState H stRef bodyRef.txs k) tx := by
  intro k tx htx
  cases k with
  | zero =>
    simp [bodyRef] at htx
    subst htx
    exact validTx_ref Q SigVerify height hQin hQout hQfloor hQamax hQcap h0 hexp hauth hx0 hx1
  | succ n =>
    simp [bodyRef] at htx

theorem validTx_at_Qprod (SigVerify : Word → Word → Sg → Prop) (height : Int)
    (h0 : 0 ≤ height) (hexp : height ≤ 100)
    (hauth : SigVerify inCoin.owner (message (height := height) Qprod H txRef) sRef)
    (hx0 : powDigestBytesA (commitAg outCoin0) ≠ List.replicate 48 0)
    (hx1 : powDigestBytesA (commitAg outCoin1) ≠ List.replicate 48 0) :
    ValidTx Qprod H SigVerify height 2 stRef stRef txRef :=
  validTx_ref Qprod SigVerify height (by decide) (by decide) (by decide) (by decide) (by decide)
    h0
    hexp hauth hx0 hx1

/-- The production floor equals the outputs' amount, so the floor rule binds with no slack. -/
theorem Qprod_floor_is_tight : Qprod.FLOOR = outCoin0.amount := by decide



/-- The exported digits equal digitsA of the exported words, checked by decide. -/
theorem sRef_digits : ∀ i, i < 133 →
    sRef.digits i = (Specie.SigEval.digitsA sRef.words).getD i 0 := by
  decide

theorem sRef_canon_sigma : ∀ i, i < 133 → ∀ j, Specie.Machines.FieldCollision.Canon (sRef.sigma i j) :=
  fun _ _ _ => Specie.SigEval.canon_mkWK _ _
theorem sRef_canon_sibs : ∀ k : Fin 16, ∀ j, Specie.Machines.FieldCollision.Canon (sRef.sibs k j) :=
  fun _ _ => Specie.SigEval.canon_mkWK _ _
theorem sRef_canon_kp : ∀ j, Specie.Machines.FieldCollision.Canon (sRef.kp j) :=
  fun _ => Specie.SigEval.canon_kOf _ _
theorem sRef_canon_kpx : ∀ j, Specie.Machines.FieldCollision.Canon (sRef.kpx j) :=
  fun _ => Specie.SigEval.canon_kOf _ _

/-- The exported leaf index is within the 2^16-leaf tree. -/
theorem sRef_idx : 0 ≤ sRef.leafIndex ∧ sRef.leafIndex < 2 ^ 16 := by decide

/-- The owner equals the root the evaluator computes, given the executed limb comparison. -/
theorem owner_is_the_witness_root
    (hexec : ∀ i : Fin 12, (Specie.SigEval.rootArr sRef).getD i.val 0
      = ((Specie.RefChainTxSigData.ownerRootSpend.getD i.val 0 : Nat) : Specie.Poseidon2.K)) :
    Specie.SigEval.rootOf sRef = inCoin.owner := by
  funext i
  show (((Specie.SigEval.rootArr sRef).getD i.val 0).val : Int) = _
  rw [hexec i]
  rfl


/-- The digest expansion computed from an array that holds the seed. -/
def expandAA (a : Array Specie.Poseidon2.K) : Array Specie.Poseidon2.K :=
  pzA a (toA12 Specie.Machines.ExpandLiftRaw.domDigestW)

/-- The sixteen packed words of the expansion. -/
def wordsAA (a : Array Specie.Poseidon2.K) : List Int := Specie.SigEval.wordsOfA (expandAA a)

/-- The array and Word-level expansions agree when the array holds the seed. -/
theorem wordsAA_eq_wordsA {a : Array Specie.Poseidon2.K} {d : Word} (h : Holds a d) :
    wordsAA a = Specie.SigEval.wordsA d := by
  simp only [wordsAA, Specie.SigEval.wordsA, Specie.SigEval.wordsOfA, expandAA,
             Specie.SigEval.expandA]
  refine List.map_congr_left ?_
  intro j hj
  have hj16 : j < 16 := List.mem_range.mp hj
  rw [Specie.SigEval.pzA_lane h (holds_toA12 _) (by omega),
      Specie.SigEval.pzA_lane (holds_toA12 d) (holds_toA12 _) (by omega)]

/-- The exported words equal the expansion of the array-side digest, from an executed comparison. -/
theorem sRef_words_of_exec (hgt : Int) (h : sRef.words = wordsAA (digA Qprod hgt)) :
    sRef.words = Specie.SigEval.wordsA (dig (height := hgt) Qprod H txRef) :=
  h.trans (wordsAA_eq_wordsA (digA_holds Qprod hgt))

/-- The owner equals the evaluator's root, from an executed limb-by-limb comparison. -/
theorem owner_of_exec
    (h : ∀ i : Fin 12, (Specie.SigEval.rootArr sRef).getD i.val 0
      = ((Specie.RefChainTxSigData.ownerRootSpend.getD i.val 0 : Nat) : Specie.Poseidon2.K)) :
    Specie.SigEval.rootOf sRef = inCoin.owner := owner_is_the_witness_root h


private theorem foldl_snd_zero (l : List (Int × Int)) (x : Int) (hx : x = 0)
    (hl : ∀ e ∈ l, e.2 = 0) : l.foldl (fun _ e => e.2) x = 0 := by
  induction l generalizing x with
  | nil => simpa using hx
  | cons a t ih =>
      simp only [List.foldl_cons]
      exact ih a.2 (hl a List.mem_cons_self)
        (fun e he => hl e (List.mem_cons_of_mem a he))

/-- The fork id is 0 at every height: one epoch declared from height 0. -/
theorem forkIdAt_Qprod (h : Int) : Qprod.forkIdAt h = 0 := by
  show (Qprod.forkSchedule.filter (fun e => e.1 ≤ h)).foldl (fun _ e => e.2) 0 = 0
  refine foldl_snd_zero _ 0 rfl (fun e he => ?_)
  have hm : e ∈ Qprod.forkSchedule := List.mem_of_mem_filter he
  have hs : Qprod.forkSchedule = [((0 : Int), (0 : Int))] := rfl
  rw [hs] at hm
  simp only [List.mem_singleton] at hm
  simp [hm]

/-- The digest seed is the same at any two heights. -/
theorem seed_height_agnostic (h₁ h₂ : Int) (tx : Tx Sg) :
    seed Qprod h₁ tx = seed Qprod h₂ tx := by
  unfold seed
  simp only [forkIdAt_Qprod]

/-- The transaction digest is the same at any two heights. -/
theorem dig_height_agnostic (h₁ h₂ : Int) (tx : Tx Sg) :
    dig (height := h₁) Qprod H tx = dig (height := h₂) Qprod H tx := by
  unfold dig
  rw [seed_height_agnostic h₁ h₂]

/-- The message every input signs is the same at any two heights. -/
theorem message_height_agnostic (h₁ h₂ : Int) (tx : Tx Sg) :
    message (height := h₁) Qprod H tx = message (height := h₂) Qprod H tx := by
  unfold message
  rw [dig_height_agnostic h₁ h₂]


theorem validTx_signed (height : Int) (h0 : 0 ≤ height) (hexp : height ≤ 100)
    (hgt : Int) (hwexec : sRef.words = wordsAA (digA Qprod hgt))
    (hroot : ∀ i : Fin 12, (Specie.SigEval.rootArr sRef).getD i.val 0
      = ((Specie.RefChainTxSigData.ownerRootSpend.getD i.val 0 : Nat) : Specie.Poseidon2.K))
    (hx0 : powDigestBytesA (commitAg outCoin0) ≠ List.replicate 48 0)
    (hx1 : powDigestBytesA (commitAg outCoin1) ≠ List.replicate 48 0) :
    ValidTx Qprod H
      (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
      height 2 stRef stRef txRef := by
  refine validTx_at_Qprod _ height h0 hexp ?_ hx0 hx1
  have hown := owner_is_the_witness_root hroot
  have hver := authorized_of_witness_at_H Qprod sRef txRef
    sRef_canon_sigma sRef_canon_sibs sRef_canon_kp sRef_canon_kpx
    (sRef_words_of_exec hgt hwexec) sRef_digits sRef_idx
  rw [message_height_agnostic hgt height] at hver
  rw [← hown]
  exact hver


def txBytes (a : Array Specie.Poseidon2.K) : List Nat := powDigestBytesA a

def agreeI (name : String) (got want : List Int) : IO Nat := do
  if got == want then do IO.println s!"  ok    {name}"; pure 0
  else do IO.println s!"  FAIL  {name}: the two do not agree"; pure 1

def agree (name : String) (got want : List Nat) : IO Nat := do
  if got == want then do IO.println s!"  ok    {name}"; pure 0
  else do IO.println s!"  FAIL  {name}: the two do not agree"; pure 1

def digLimbs : List Nat := (List.range 12).map (fun i => ((digA Qprod Specie.RefChainTxSigData.signingHeight).getD i 0).val)

def rootLimbs : List Nat :=
  (List.range 12).map (fun i => ((Specie.SigEval.rootArr sRef).getD i 0).val)


/-- The lock's digest on the array side, including the mint commitment, chain id and lock word. -/
def digALock (hgt : Int) : Array Specie.Poseidon2.K :=
  pzA (pzA (pzA (pzA (pzA (toA12 (seed (height := hgt) Qprod txLock))
    (commitAg lockCoin))
    (changeWordA Qprod outCoin0)) (mintCommitA Qprod oRef)) (toA12 oRef.chainId)) (toA12 (amountWord 28978))

theorem digALock_holds (hgt : Int) :
    Holds (digALock hgt) (dig (height := hgt) Qprod H txLock) := by
  show Holds _ (List.foldl H.P (seed (height := hgt) Qprod txLock)
    (signedWords Qprod H txLock))
  have hsw : signedWords Qprod H txLock
      = [commit H lockCoin, changeWord Qprod H outCoin0, mintCommit Qprod H oRef, oRef.chainId,
         amountWord 28978] := by simp [signedWords, txLock]
  rw [hsw]
  exact pzA_holds (pzA_holds (pzA_holds (pzA_holds (pzA_holds (holds_toA12 _)
    (commitAg_holds lockCoin)) (changeWordA_holds Qprod outCoin0)) (mintCommitA_holds Qprod oRef))
    (holds_toA12 _)) (holds_toA12 _)

/-- The register's digest on the array side, ending with the chain id. -/
def digAReg (hgt : Int) : Array Specie.Poseidon2.K :=
  pzA (pzA (pzA (toA12 (seed (height := hgt) Qprod txReg))
    (commitAg regCoin)) (changeWordA Qprod regOut))
    (chainIdFoldA Qprod pRef)

theorem digAReg_holds (hgt : Int) :
    Holds (digAReg hgt) (dig (height := hgt) Qprod H txReg) := by
  show Holds _ (List.foldl H.P (seed (height := hgt) Qprod txReg)
    (signedWords Qprod H txReg))
  have hsw : signedWords Qprod H txReg
      = [commit H regCoin, changeWord Qprod H regOut, chainIdFold Qprod H pRef] := by
    simp [signedWords, txReg]
  rw [hsw]
  exact pzA_holds (pzA_holds (pzA_holds (holds_toA12 _) (commitAg_holds regCoin))
    (changeWordA_holds Qprod regOut)) (chainIdFoldA_holds Qprod pRef)

theorem sLock_digits : ∀ i, i < 133 →
    sLock.digits i = (Specie.SigEval.digitsA sLock.words).getD i 0 := by decide
theorem sReg_digits : ∀ i, i < 133 →
    sReg.digits i = (Specie.SigEval.digitsA sReg.words).getD i 0 := by decide
theorem sLock_idx : 0 ≤ sLock.leafIndex ∧ sLock.leafIndex < 2 ^ 16 := by decide
theorem sReg_idx : 0 ≤ sReg.leafIndex ∧ sReg.leafIndex < 2 ^ 16 := by decide

/-- The lock's authorization is discharged from the exported signature and executed comparisons. -/
theorem validTx_lock_signed (height : Int) (h0 : 0 ≤ height) (hexp : height ≤ 100)
    (hgt : Int) (hw : sLock.words = wordsAA (digALock hgt))
    (hr : ∀ i : Fin 12, (Specie.SigEval.rootArr sLock).getD i.val 0
      = ((Specie.RefChainTxSigData.ownerRootLock.getD i.val 0 : Nat) : Specie.Poseidon2.K))
    (hmint : powDigestBytesA (mintCommitA Qprod oRef) ≠ List.replicate 48 0)
    (hx0 : powDigestBytesA (commitAg outCoin0) ≠ List.replicate 48 0) :
    ValidTx Qprod H
      (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
      height 2 stLock stLock txLock := by
  refine validTx_lock _ height h0 hexp ?_ hmint hx0
  have hown : Specie.SigEval.rootOf sLock = lockCoin.owner := by
    funext i
    show (((Specie.SigEval.rootArr sLock).getD i.val 0).val : Int) = _
    rw [hr i]; rfl
  have hver := authorized_of_witness_at_H Qprod sLock txLock
    (fun _ _ _ => Specie.SigEval.canon_mkWK _ _) (fun _ _ => Specie.SigEval.canon_mkWK _ _)
    (fun _ => Specie.SigEval.canon_kOf _ _) (fun _ => Specie.SigEval.canon_kOf _ _)
    (hw.trans (wordsAA_eq_wordsA (digALock_holds hgt))) sLock_digits sLock_idx
  rw [message_height_agnostic hgt height] at hver
  rw [← hown]; exact hver

/-- The register's authorization is discharged from the exported signature and executed comparisons. -/
theorem validTx_register_signed (height : Int) (h0 : 0 ≤ height) (hexp : height ≤ 100)
    (hgt : Int) (hw : sReg.words = wordsAA (digAReg hgt))
    (hr : ∀ i : Fin 12, (Specie.SigEval.rootArr sReg).getD i.val 0
      = ((Specie.RefChainTxSigData.ownerRootRegister.getD i.val 0 : Nat) : Specie.Poseidon2.K))
    (hx : powDigestBytesA (commitAg regOut) ≠ List.replicate 48 0) :
    ValidTx Qprod H
      (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
      height 2 stReg stReg txReg := by
  refine validTx_register _ height h0 hexp ?_ hx
  have hown : Specie.SigEval.rootOf sReg = regCoin.owner := by
    funext i
    show (((Specie.SigEval.rootArr sReg).getD i.val 0).val : Int) = _
    rw [hr i]; rfl
  have hver := authorized_of_witness_at_H Qprod sReg txReg
    (fun _ _ _ => Specie.SigEval.canon_mkWK _ _) (fun _ _ => Specie.SigEval.canon_mkWK _ _)
    (fun _ => Specie.SigEval.canon_kOf _ _) (fun _ => Specie.SigEval.canon_kOf _ _)
    (hw.trans (wordsAA_eq_wordsA (digAReg_holds hgt))) sReg_digits sReg_idx
  rw [message_height_agnostic hgt height] at hver
  rw [← hown]; exact hver

def digLockLimbs : List Nat := (List.range 12).map (fun i => ((digALock Specie.RefChainTxSigData.signingHeight).getD i 0).val)
def digRegLimbs : List Nat := (List.range 12).map (fun i => ((digAReg Specie.RefChainTxSigData.signingHeight).getD i 0).val)
def mintLimbs : List Nat :=
  (List.range 12).map (fun i => ((mintCommitA Qprod oRef).getD i 0).val)
def chainLimbs : List Nat :=
  (List.range 12).map (fun i => ((chainIdFoldA Qprod pRef).getD i 0).val)
def rootLockLimbs : List Nat :=
  (List.range 12).map (fun i => ((Specie.SigEval.rootArr sLock).getD i 0).val)
def rootRegLimbs : List Nat :=
  (List.range 12).map (fun i => ((Specie.SigEval.rootArr sReg).getD i 0).val)

def differ (name : String) (got want : List Nat) : IO Nat := do
  if got != want then do IO.println s!"  ok    {name}"; pure 0
  else do IO.println s!"  FAIL  {name}: INDISTINGUISHABLE"; pure 1

def discharge : IO Nat := do
  let mut bad := 0
  if h : powDigestBytesA (commitAg outCoin0) = List.replicate 48 0 then
    IO.println "  FAIL  discharge out0: the commitment IS the zero word"
    bad := bad + 1
  else
    have _ := commit_ne_zero_of_bytes outCoin0 h
    IO.println "  ok    discharge out0: commit_ne_zero_of_bytes APPLIED — output 0's commitment ≠ ZERO"
  if h : powDigestBytesA (commitAg outCoin1) = List.replicate 48 0 then
    IO.println "  FAIL  discharge out1: the commitment IS the zero word"
    bad := bad + 1
  else
    have _ := commit_ne_zero_of_bytes outCoin1 h
    IO.println "  ok    discharge out1: commit_ne_zero_of_bytes APPLIED — output 1's commitment ≠ ZERO"
  if hw : sRef.words = wordsAA (digA Qprod Specie.RefChainTxSigData.signingHeight) then
    if hr : ∀ i : Fin 12, (Specie.SigEval.rootArr sRef).getD i.val 0
              = ((Specie.RefChainTxSigData.ownerRootSpend.getD i.val 0 : Nat) : Specie.Poseidon2.K) then
      if h0 : powDigestBytesA (commitAg outCoin0) = List.replicate 48 0 then
        IO.println "  FAIL  discharge authorized: output 0's commitment IS the zero word"
        bad := bad + 1
      else if h1 : powDigestBytesA (commitAg outCoin1) = List.replicate 48 0 then
        IO.println "  FAIL  discharge authorized: output 1's commitment IS the zero word"
        bad := bad + 1
      else
        have _ := validTx_signed 2 (by decide) (by decide) Specie.RefChainTxSigData.signingHeight hw hr h0 h1
        IO.println "  ok    discharge authorized: validTx_signed APPLIED — ValidTx at Qprod under the"
        IO.println "        ENDPOINT's verifier (NativeVerifyAtMsg PZ EZ), with NO authorization premise."
        IO.println "        production's signature VERIFIES, at the root this evaluator recomputed, over"
        IO.println "        the digest both languages agree on."
    else
      IO.println "  FAIL  discharge authorized: the evaluator's XMSS root is NOT the exported owner"
      bad := bad + 1
  else
    IO.println "  FAIL  discharge authorized: the exported words are NOT the digest's expansion"
    bad := bad + 1
  if hm : powDigestBytesA (mintCommitA Qprod oRef) = List.replicate 48 0 then
    IO.println "  FAIL  discharge lock: the mint commitment IS the zero word"
    bad := bad + 1
  else if hxl : powDigestBytesA (commitAg outCoin0) = List.replicate 48 0 then
    IO.println "  FAIL  discharge lock: output 0's commitment IS the zero word"
    bad := bad + 1
  else
    have _ := mint_ne_zero_of_bytes hm
    IO.println "  ok    discharge lock: mint_ne_zero_of_bytes APPLIED — the mint commitment ≠ ZERO, so"
    IO.println "        lock_commitment holds and the three lock fields FIRE rather than being vacuous."
  if hw : sLock.words = wordsAA (digALock Specie.RefChainTxSigData.signingHeight) then
    if hr : ∀ i : Fin 12, (Specie.SigEval.rootArr sLock).getD i.val 0
              = ((Specie.RefChainTxSigData.ownerRootLock.getD i.val 0 : Nat) : Specie.Poseidon2.K) then
      if hm : powDigestBytesA (mintCommitA Qprod oRef) = List.replicate 48 0 then
        IO.println "  FAIL  discharge lock authorized: the mint commitment IS the zero word"
        bad := bad + 1
      else if h0 : powDigestBytesA (commitAg outCoin0) = List.replicate 48 0 then
        IO.println "  FAIL  discharge lock authorized: the output's commitment IS the zero word"
        bad := bad + 1
      else
        have _ := validTx_lock_signed 2 (by decide) (by decide) Specie.RefChainTxSigData.signingHeight hw hr hm h0
        IO.println "  ok    discharge lock authorized: validTx_lock_signed APPLIED — a BRIDGE LOCK is a"
        IO.println "        ValidTx at Qprod under the endpoint's verifier, with NO authorization premise."
    else
      IO.println "  FAIL  discharge lock authorized: the evaluator's root is NOT the exported lock owner"
      bad := bad + 1
  else
    IO.println "  FAIL  discharge lock authorized: the lock's exported words are NOT its digest's expansion"
    bad := bad + 1
  if hw : sReg.words = wordsAA (digAReg Specie.RefChainTxSigData.signingHeight) then
    if hr : ∀ i : Fin 12, (Specie.SigEval.rootArr sReg).getD i.val 0
              = ((Specie.RefChainTxSigData.ownerRootRegister.getD i.val 0 : Nat) : Specie.Poseidon2.K) then
      if hx : powDigestBytesA (commitAg regOut) = List.replicate 48 0 then
        IO.println "  FAIL  discharge register authorized: the output's commitment IS the zero word"
        bad := bad + 1
      else
        have _ := validTx_register_signed 2 (by decide) (by decide) Specie.RefChainTxSigData.signingHeight hw hr hx
        IO.println "  ok    discharge register authorized: validTx_register_signed APPLIED — a BRIDGE"
        IO.println "        REGISTER is a ValidTx at Qprod under the endpoint's verifier, unpremised."
    else
      IO.println "  FAIL  discharge register authorized: the evaluator's root is NOT the exported owner"
      bad := bad + 1
  else
    IO.println "  FAIL  discharge register authorized: the register's words are NOT its digest's expansion"
    bad := bad + 1
  pure bad

def txMain : IO Unit := do
  let mut bad := 0
  bad := bad + (← differ "out0: the commitment is not the 48 zero bytes"
                   (txBytes (commitAg outCoin0)) (List.replicate 48 0))
  bad := bad + (← differ "out1: the commitment is not the 48 zero bytes"
                   (txBytes (commitAg outCoin1)) (List.replicate 48 0))
  bad := bad + (← differ "discrimination: the two outputs' commitments DIFFER"
                   (txBytes (commitAg outCoin0)) (txBytes (commitAg outCoin1)))
  bad := bad + (← differ "discrimination: changing the AMOUNT changes the commitment"
                   (txBytes (commitAg outCoin0))
                   (txBytes (commitAg { outCoin0 with amount := outCoin0.amount + 1 })))
  bad := bad + (← differ "discrimination: changing the OWNER changes the commitment"
                   (txBytes (commitAg outCoin0))
                   (txBytes (commitAg { outCoin0 with owner := wordOf 99 })))
  bad := bad + (← differ "discrimination: changing the SALT changes the commitment"
                   (txBytes (commitAg outCoin0))
                   (txBytes (commitAg { outCoin0 with salt := wordOf 99 })))
  IO.println s!"  dig   reference tx digest (QT, DOM_DIGEST=SPTX): {txBytes (digA QT Specie.RefChainTxSigData.signingHeight)}"
  bad := bad + (← agree "dig(txRef): Lean's evaluator agrees with production's tx_wire::dig (12 limbs)"
                   digLimbs Specie.RefChainTxSigData.seedLimbsSpend)
  bad := bad + (← differ "discrimination: the digest is NOT the exported XMSS root"
                   digLimbs Specie.RefChainTxSigData.ownerRootSpend)
  bad := bad + (← agreeI "the exported words ARE the expansion of dig(txRef) (array side)"
                   sRef.words (wordsAA (digA Qprod Specie.RefChainTxSigData.signingHeight)))
  bad := bad + (← agree "the evaluator's XMSS root IS the exported owner (12 limbs)"
                   rootLimbs Specie.RefChainTxSigData.ownerRootSpend)
  bad := bad + (← differ "discrimination: the root is NOT the WOTS leaf (tree layer does work)"
                   rootLimbs Specie.RefChainTxSigData.leafLimbsSpend)
  bad := bad + (← differ "lock: the mint commitment is not the 48 zero bytes"
                   (txBytes (mintCommitA Qprod oRef)) (List.replicate 48 0))
  bad := bad + (← differ "discrimination: a different token id gives a different mint commitment"
                   (txBytes (mintCommitA Qprod oRef))
                   (txBytes (mintCommitA Qprod { oRef with mintSelector := oRef.mintSelector + 1 })))
  bad := bad + (← differ "discrimination: a different chain id gives a different mint commitment"
                   (txBytes (mintCommitA Qprod oRef))
                   (txBytes (mintCommitA Qprod { oRef with chainId := wordOf 99 })))
  bad := bad + (← differ "register: a different parameter word gives a different chain id"
                   (txBytes (chainIdFoldA Qprod pRef))
                   (txBytes (chainIdFoldA Qprod { pRef with config := wordOf 99 })))
  bad := bad + (← agree "dig(txLock): Lean's evaluator agrees with production's tx_wire::dig (12 limbs)"
                   digLockLimbs Specie.RefChainTxSigData.seedLimbsLock)
  bad := bad + (← agree "dig(txReg): Lean's evaluator agrees with production's tx_wire::dig (12 limbs)"
                   digRegLimbs Specie.RefChainTxSigData.seedLimbsRegister)
  bad := bad + (← agree "mintCommit(oRef): agrees with production's mint commitment (12 limbs)"
                   mintLimbs Specie.RefChainTxSigData.mintCommitLimbs)
  bad := bad + (← agree "chainIdFold(pRef): agrees with production's chain id (12 limbs)"
                   chainLimbs Specie.RefChainTxSigData.chainIdLimbs)
  bad := bad + (← agree "the lock witness's XMSS root IS the exported lock owner (12 limbs)"
                   rootLockLimbs Specie.RefChainTxSigData.ownerRootLock)
  bad := bad + (← agree "the register witness's XMSS root IS the exported register owner (12 limbs)"
                   rootRegLimbs Specie.RefChainTxSigData.ownerRootRegister)
  bad := bad + (← differ "discrimination: the spend's and the lock's owners DIFFER"
                   Specie.RefChainTxSigData.ownerRootSpend Specie.RefChainTxSigData.ownerRootLock)
  bad := bad + (← differ "discrimination: the lock's and the register's owners DIFFER"
                   Specie.RefChainTxSigData.ownerRootLock Specie.RefChainTxSigData.ownerRootRegister)
  bad := bad + (← differ "discrimination: the spend's and the lock's digests DIFFER" digLimbs digLockLimbs)
  bad := bad + (← differ "discrimination: the lock's and the register's digests DIFFER"
                   digLockLimbs digRegLimbs)
  bad := bad + (← discharge)
  if bad == 0 then
    IO.println "  EXEC  limb-wise agreements against production for all three digests, all three XMSS"
    IO.println "        roots, the mint commitment and the chain id; discrimination controls separating"
    IO.println "        every pair of the three; and the composed statements APPLIED to those"
    IO.println "        application is TYPECHECKED, so a comparison cannot drift from the statement it"
    IO.println "        discharges — but the branch is chosen by COMPILED EXECUTION and proof terms are"
    IO.println "        ERASED, so no closed kernel-checked theorem is produced here."
  else
    IO.println s!"  {bad} executed check(s) FAILED"

end Specie.RefChainTx

/-- `--run` looks for `main` at the ROOT namespace -/
def main : IO Unit := Specie.RefChainTx.txMain
