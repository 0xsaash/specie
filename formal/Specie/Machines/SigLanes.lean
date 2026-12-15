import Specie.Gen.WitnessBool
import Specie.Machines.WitnessSel
import Specie.Protocol.SigVerifyInst
import Specie.Machines.DigitExtraction
import Specie.Gen.PubOfBlock
import Specie.Machines.MsgLane
import Specie.Protocol.ExecLink
import Specie.Protocol.ValidBlock

/-!
Signature-batch witness lanes, computed from the block's signatures.

The composed trace (block_wots24) gives every signature a group of 256 rows: rows 0..132 are its
133 WOTS chain rows, rows 133..148 its 16 XMSS auth rows, and the rest are padding. MB_IS_REAL is
1 on every row of a real group. Groups follow the block's inputs in block order (the delete
segments' order); the class pads the batch with no-op groups carrying the all-zero message's
signature. ValidBlock stays abstract in Sig; sw projects a signature to the XMSS/WOTS witness,
so a different scheme is a new instantiation, not a new theorem.
-/

set_option linter.unusedVariables false

namespace Specie.Machines.SigLanes

open Specie.Protocol.SigVerifyInst Specie.Gen.PubOfBlock Specie.Gen.WitnessBool

/-- Rows per signature group. -/
def GROUP : Nat := 256
/-- WOTS chains per signature. -/
def CHAINS : Nat := 133
/-- XMSS tree height. -/
def XH : Nat := 16

/-- The block's signatures in block order: every input of every transaction. -/
def sigsOf {Sig : Type} (sw : Sig → SigWitness) (b : Specie.Protocol.Body Sig) : List SigWitness :=
  b.txs.flatMap (fun tx => tx.inputs.map (fun i => sw i.sig))

/-- The class-padding group's signature: the all-zero message with zero chain elements and seeds. -/
def dummySig : SigWitness where
  words := List.replicate 16 0
  digits := Specie.Machines.DigitExtraction.digitsOf (List.replicate 16 0)
  sigma := fun _ => Specie.Machines.LockAuth.ZERO
  kp := fun _ => 0
  sibs := fun _ => Specie.Machines.LockAuth.ZERO
  kpx := fun _ => 0
  leafIndex := 0

/-- The signature the row's group carries. -/
def sigAt (sigs : List SigWitness) (r : Nat) : SigWitness := sigs.getD (r / GROUP) dummySig

def isChain (r : Nat) : Bool := decide (r % GROUP < CHAINS)
def isAuth (r : Nat) : Bool := decide (CHAINS ≤ r % GROUP ∧ r % GROUP < CHAINS + XH)
/-- The XMSS level of an auth row. -/
def level (r : Nat) : Nat := r % GROUP - CHAINS

def isReal (sigs : List SigWitness) (r : Nat) : Bool := decide (r / GROUP < sigs.length)

def mbA0 (sigs : List SigWitness) (r i : Nat) : Int :=
  if isChain r then lb ((sigAt sigs r).sigma (r % GROUP)) i else 0
def mbD0 (sigs : List SigWitness) (r : Nat) : Bool :=
  isChain r && decide ((sigAt sigs r).digits (r % GROUP) % 2 = 1)
def mbD1 (sigs : List SigWitness) (r : Nat) : Bool :=
  isChain r && decide (((sigAt sigs r).digits (r % GROUP) / 2) % 2 = 1)
def mbKPW (sigs : List SigWitness) (r i : Nat) : Int :=
  if isChain r then (if h : i < 5 then (sigAt sigs r).kp ⟨i, h⟩ else 0) else 0

def xmSib (sigs : List SigWitness) (r i : Nat) : Int :=
  if isAuth r then (if h : level r < 16 then lb ((sigAt sigs r).sibs ⟨level r, h⟩) i else 0) else 0
def xmBit (sigs : List SigWitness) (r : Nat) : Bool :=
  isAuth r && decide (((sigAt sigs r).leafIndex / 2 ^ level r) % 2 = 1)
def xmPidx (sigs : List SigWitness) (r : Nat) : Int :=
  if isAuth r then (sigAt sigs r).leafIndex / 2 ^ (level r + 1) else 0
/-- The leaf index shifted by the row's level (GIDX = 2 * PIDX + BIT). -/
def xmGidx (sigs : List SigWitness) (r : Nat) : Int :=
  if isAuth r then (sigAt sigs r).leafIndex / 2 ^ level r else 0
def xmKpx (sigs : List SigWitness) (r i : Nat) : Int :=
  if isAuth r then (if h : i < 4 then (sigAt sigs r).kpx ⟨i, h⟩ else 0) else 0

/-- The message a signature signs: the fold of its 16 packed words. -/
def msgOf (P : Specie.Machines.LockAuth.Word → Specie.Machines.LockAuth.Word → Specie.Machines.LockAuth.Word) (s : SigWitness) : Specie.Machines.LockAuth.Word :=
  (s.words.map Specie.Machines.MsgLane.single).foldl P Specie.Machines.LockAuth.ZERO

/-- The number of deletes strictly before segment k, which is its signature's group index. -/
def delIdx (ss : List Specie.Protocol.ExecLink.OpSpec) (k : Nat) : Nat := (ss.take k).countP (fun a => a.op == 0)

/-- The message word the row carries: the signed message on a delete's row 0, else zero. -/
def msgWord (P : Specie.Machines.LockAuth.Word → Specie.Machines.LockAuth.Word → Specie.Machines.LockAuth.Word) (sigs : List SigWitness)
    (ss : List Specie.Protocol.ExecLink.OpSpec) (h : Nat) (r : Nat) : Specie.Machines.LockAuth.Word :=
  if r % h = 0 ∧ (ss[r / h]?.map (·.op)) = some 0 then msgOf P (sigs.getD (delIdx ss (r / h)) dummySig)
  else Specie.Machines.LockAuth.ZERO

/-- Limb i of the MSG lane. -/
def msgLane (P : Specie.Machines.LockAuth.Word → Specie.Machines.LockAuth.Word → Specie.Machines.LockAuth.Word) (sigs : List SigWitness)
    (ss : List Specie.Protocol.ExecLink.OpSpec) (h : Nat) (r i : Nat) : Int :=
  lb (msgWord P sigs ss h r) i

/-- The message of the transaction with 1-based index t (0 selects none). -/
def txMsgOf {Sig : Type} (Q : Specie.Protocol.Params) (height : Int) (H : Specie.Protocol.Prim) (b : Specie.Protocol.Body Sig)
    (t : Nat) : Specie.Machines.LockAuth.Word :=
  if t = 0 then Specie.Machines.LockAuth.ZERO
  else match b.txs[t - 1]? with
    | some tx => Specie.Protocol.message Q height H tx
    | none => Specie.Machines.LockAuth.ZERO

/-- The block-side MSG lane: the message of the delete's transaction on its commit row 0. -/
def msgLaneTx {Sig : Type} (Q : Specie.Protocol.Params) (height : Int) (H : Specie.Protocol.Prim) (b : Specie.Protocol.Body Sig)
    (ss : List Specie.Protocol.ExecLink.OpSpec) (h : Nat) (r i : Nat) : Int :=
  if r % h = 0 ∧ (ss[r / h]?.map (·.op)) = some 0 then lb (txMsgOf Q height H b ((ss[r / h]?.map (·.txi)).getD 0)) i else 0

/-- The record with its signature lanes set from the block; everything else is rest's. -/
def withSig {Sig : Type} (Q : Specie.Protocol.Params) (height : Int) (H : Specie.Protocol.Prim) (sw : Sig → SigWitness)
    (b : Specie.Protocol.Body Sig) (h : Nat) (rest : SelData) : SelData :=
  { rest with
    dMSG := msgLaneTx Q height H b (Specie.Machines.WitnessSel.segSpecsOf H b) h
    dMB_A0 := mbA0 (sigsOf sw b)
    pMB_D0 := mbD0 (sigsOf sw b)
    pMB_D1 := mbD1 (sigsOf sw b)
    dMB_KPW := mbKPW (sigsOf sw b)
    pMB_IS_REAL := isReal (sigsOf sw b)
    dXM_SIB := xmSib (sigsOf sw b)
    pXM_BIT := xmBit (sigsOf sw b)
    dXM_PIDX := xmPidx (sigsOf sw b)
    dXM_GIDX := xmGidx (sigsOf sw b)
    dXM_KPX := xmKpx (sigsOf sw b) }

end Specie.Machines.SigLanes
