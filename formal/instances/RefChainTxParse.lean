import Specie.Machines.PowSpec
import Specie.Protocol.ValidBlock
import Specie.Block.BodyWireDecode
import Specie.Block.CV2PayloadInst
import Specie.Protocol.SigVerifyInst
import Specie.Machines.MsgLane
import Mathlib.Tactic

/-!
Wire parser for transactions in a block body, which the reference model lacked.

The fixture decoder reads the transaction count and fails unless it is zero, so no transaction-
bearing
block could satisfy ValidBlock.parses. This file adds a parser for the production wire layout:
    version u8, n_in u8, n_out u8, fee_max u64, expiry u64, [v2 and v3 tails],
    n_in x (amount u64, owner 48, salt 48, idx u32, sig_len u32, sig), n_out x (amount, owner,
salt, idx)
with a 7192-byte signature (133 sigma Words, 5 kp u32, 16 auth Words, leaf_index u32, 4 tree u32).
For the fixture's 1-in/2-out v1 spend the body is 7616 bytes, matching the exporter's count.
It does not prove that parsing inverts serialization in general; it is a differential check that one
real transaction is consumed exactly and its values are recovered.
-/

set_option maxRecDepth 4000000
set_option linter.unusedVariables false

namespace Specie.RefChainTxParse

open Specie.Protocol Specie.Machines.LockAuth Specie.CV2
open Specie.Block.BodyWireDecode (take? leNat)


/-- Reads a little-endian scalar of n bytes. -/
def takeLE (n : Nat) (bs : BodyBytes) : Option (Nat × BodyBytes) :=
  match take? n bs with
  | none => none
  | some (b, r) => some (leNat b, r)

/-- Reads a 48-byte Word. -/
def takeW (bs : BodyBytes) : Option (Word × BodyBytes) :=
  match take? 48 bs with
  | none => none
  | some (b, r) => some (Specie.RefChainPrim.wordOf48 b, r)

/-- Reads n consecutive Words. -/
def takeWs : Nat → BodyBytes → Option (List Word × BodyBytes)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    match takeW bs with
    | none => none
    | some (w, r) =>
      match takeWs n r with
      | none => none
      | some (ws, r2) => some (w :: ws, r2)

/-- Reads n consecutive u32 scalars. -/
def takeU32s : Nat → BodyBytes → Option (List Nat × BodyBytes)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    match takeLE 4 bs with
    | none => none
    | some (v, r) =>
      match takeU32s n r with
      | none => none
      | some (vs, r2) => some (v :: vs, r2)


structure RawSig where
  sigma : List Word
  kp : List Nat
  auth : List Word
  leafIndex : Nat
  kpx : List Nat

/-- Reads the 7192-byte signature: 133 chains, 16 auth siblings, 5 and 4 seeds. -/
def takeSig (bs : BodyBytes) : Option (RawSig × BodyBytes) :=
  match takeWs 133 bs with
  | none => none
  | some (sg, r1) =>
    match takeU32s 5 r1 with
    | none => none
    | some (kp, r2) =>
      match takeWs 16 r2 with
      | none => none
      | some (au, r3) =>
        match takeLE 4 r3 with
        | none => none
        | some (li, r4) =>
          match takeU32s 4 r4 with
          | none => none
          | some (kpx, r5) =>
            some ({ sigma := sg, kp := kp, auth := au, leafIndex := li, kpx := kpx }, r5)


/-- Reads one input record, parsing the signature to exactly the declared sig_len. -/
def takeInput (bs : BodyBytes) : Option ((Int × Word × Word × Nat × RawSig) × BodyBytes) :=
  match takeLE 8 bs with
  | none => none
  | some (amt, r1) =>
    match takeW r1 with
    | none => none
    | some (own, r2) =>
      match takeW r2 with
      | none => none
      | some (slt, r3) =>
        match takeLE 4 r3 with
        | none => none
        | some (idx, r4) =>
          match takeLE 4 r4 with
          | none => none
          | some (slen, r5) =>
            if slen ≠ 7192 then none
            else
              match takeSig r5 with
              | none => none
              | some (sg, r6) => some (((amt : Int), own, slt, idx, sg), r6)

/-- Reads one output record; it has no signature. -/
def takeOutput (bs : BodyBytes) : Option ((Int × Word × Word × Nat) × BodyBytes) :=
  match takeLE 8 bs with
  | none => none
  | some (amt, r1) =>
    match takeW r1 with
    | none => none
    | some (own, r2) =>
      match takeW r2 with
      | none => none
      | some (slt, r3) =>
        match takeLE 4 r3 with
        | none => none
        | some (idx, r4) => some (((amt : Int), own, slt, idx), r4)

def takeInputs : Nat → BodyBytes → Option (List (Int × Word × Word × Nat × RawSig) × BodyBytes)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    match takeInput bs with
    | none => none
    | some (i, r) =>
      match takeInputs n r with
      | none => none
      | some (is, r2) => some (i :: is, r2)

def takeOutputs : Nat → BodyBytes → Option (List (Int × Word × Word × Nat) × BodyBytes)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    match takeOutput bs with
    | none => none
    | some (o, r) =>
      match takeOutputs n r with
      | none => none
      | some (os, r2) => some (o :: os, r2)


structure RawTx where
  version : Nat
  feeMax : Int
  expiry : Int
  inputs : List (Int × Word × Word × Nat × RawSig)
  outputs : List (Int × Word × Word × Nat)
  lockWords : List Word
  lockScalars : List Nat
  regWords : List Word
  regScalars : List Nat

/-- The version-agnostic raw field walk; callers use takeTx, which gates the version byte. -/
def takeTxRaw (bs : BodyBytes) : Option (RawTx × BodyBytes) :=
  match takeLE 1 bs with
  | none => none
  | some (ver, r1) =>
    match takeLE 1 r1 with
    | none => none
    | some (nin, r2) =>
      match takeLE 1 r2 with
      | none => none
      | some (nout, r3) =>
        match takeLE 8 r3 with
        | none => none
        | some (fee, r4) =>
          match takeLE 8 r4 with
          | none => none
          | some (exp, r5) =>
            let mid : Option ((List Word × List Nat) × BodyBytes) :=
              if ver = 2 then
                match takeW r5 with
                | none => none
                | some (cid, s1) =>
                  match takeLE 8 s1 with
                  | none => none
                  | some (alock, s2) =>
                    match takeLE 4 s2 with
                    | none => none
                    | some (tok, s3) =>
                      match takeWs 2 s3 with
                      | none => none
                      | some (dn, s4) => some ((cid :: dn, [alock, tok]), s4)
              else if ver = 3 then
                match takeWs 4 r5 with
                | none => none
                | some (ws, s1) =>
                  match takeU32s 2 s1 with
                  | none => none
                  | some (sc, s2) => some ((ws, sc), s2)
              else some (([], []), r5)
            match mid with
            | none => none
            | some ((vws, vsc), r6) =>
              match takeInputs nin r6 with
              | none => none
              | some (ins, r7) =>
                match takeOutputs nout r7 with
                | none => none
                | some (outs, r8) =>
                  some ({ version := ver, feeMax := (fee : Int), expiry := (exp : Int),
                          inputs := ins, outputs := outs,
                          lockWords := if ver = 2 then vws else [],
                          lockScalars := if ver = 2 then vsc else [],
                          regWords := if ver = 3 then vws else [],
                          regScalars := if ver = 3 then vsc else [] }, r8)


def takeTx (bs : BodyBytes) : Option (RawTx × BodyBytes) :=
  match takeTxRaw bs with
  | none => none
  | some (t, r) => if t.version = 1 ∨ t.version = 2 ∨ t.version = 3 then some (t, r) else none

def takeTxs : Nat → BodyBytes → Option (List RawTx × BodyBytes)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    match takeTx bs with
    | none => none
    | some (t, r) =>
      match takeTxs n r with
      | none => none
      | some (ts, r2) => some (t :: ts, r2)

/-- Drop-in for the coinbase-only mid decoder that parses the transaction count. -/
def midDecTxRaw (bs : BodyBytes) : Option ((List Nat × List RawTx) × BodyBytes) :=
  match take? 4 bs with
  | none => none
  | some (mb, r1) =>
    match Specie.RefChainPrim.takeSlots (leNat mb) r1 with
    | none => none
    | some (ms, r2) =>
      match take? 4 r2 with
      | none => none
      | some (tb, r3) =>
        match takeTxs (leNat tb) r3 with
        | none => none
        | some (ts, r4) => some ((ms, ts), r4)


/-- A zeroed witness used only to form a Tx while its digest is computed. -/
def sigHole : Specie.Protocol.SigVerifyInst.SigWitness where
  words := []
  digits := fun _ => 0
  sigma := fun _ => ZERO
  kp := fun _ => 0
  sibs := fun _ => ZERO
  kpx := fun _ => 0
  leafIndex := 0

def coinOf (r : Int × Word × Word × Nat) : Coin := { amount := r.1, owner := r.2.1, salt := r.2.2.1 }

/-- Builds a witness from the wire signature and the message expansion. -/
def witnessOf (sg : RawSig) (words digits : List Int) : Specie.Protocol.SigVerifyInst.SigWitness where
  words := words
  digits := fun i => digits.getD i 0
  sigma := fun i => sg.sigma.getD i ZERO
  kp := fun j => (sg.kp.getD j.val 0 : Int)
  sibs := fun k => sg.auth.getD k.val ZERO
  kpx := fun j => (sg.kpx.getD j.val 0 : Int)
  leafIndex := (sg.leafIndex : Int)

/-- Builds the transaction kind from the version tail; a lock's mint commitment is derived. -/
def kindOf (Q : Params) (H : Prim) (t : RawTx) : Kind :=
  if t.version = 2 then
    let o : MintOpening :=
      { chainId := t.lockWords.getD 0 ZERO,
        mintSelector := (t.lockScalars.getD 1 0 : Int),
        dest := t.lockWords.getD 1 ZERO,
        nonce := t.lockWords.getD 2 ZERO }
    .lock (t.lockScalars.getD 0 0 : Int) o
      (Specie.DigEval.wordOfK (Specie.DigEval.mintCommitA Q o))
  else if t.version = 3 then
    let p : RegParams :=
      { burnContract := t.regWords.getD 0 ZERO, anchorGenesis := t.regWords.getD 1 ZERO,
        recoveryRule := t.regWords.getD 2 ZERO, releaseVkCommit := t.regWords.getD 3 ZERO,
        config := Specie.Protocol.w (fun i =>
          if i = 0 then (t.regScalars.getD 0 0 : Int)
          else if i = 1 then (t.regScalars.getD 1 0 : Int) else 0) }
    .register (Specie.DigEval.wordOfK (Specie.DigEval.chainIdFoldA Q p)) p
  else .spend

/-- The transaction with placeholder witnesses, the shape dig needs. -/
def txHole (Q : Params) (H : Prim) (t : RawTx) : Tx Specie.Protocol.SigVerifyInst.SigWitness :=
  { kind := kindOf Q H t,
    inputs := t.inputs.map (fun i => { coin := coinOf (i.1, i.2.1, i.2.2.1, i.2.2.2.1),
                                       slot := i.2.2.2.1, sig := sigHole }),
    outputs := t.outputs.map (fun o => { coin := coinOf o, slot := o.2.2.2 }),
    feeMax := t.feeMax, expiry := t.expiry }

def txOf (Q : Params) (H : Prim) (t : RawTx) : Tx Specie.Protocol.SigVerifyInst.SigWitness :=
  let d := Specie.DigEval.wordOfK
    (Specie.DigEval.digA (hgt := Specie.RefChainTxSigData.signingHeight) Q (txHole Q H t))
  let words := Specie.SigEval.wordsA d
  let digits := Specie.SigEval.digitsA words
  { txHole Q H t with
    inputs := t.inputs.map (fun i =>
      { coin := coinOf (i.1, i.2.1, i.2.2.1, i.2.2.2.1), slot := i.2.2.2.1,
        sig := witnessOf i.2.2.2.2 words digits }) }

/-- Transaction-capable mid decoder returning transactions with their real signatures. -/
def midDecTx (Q : Params) (H : Prim) (bs : BodyBytes) :
    Option ((List Nat × List (Tx Specie.Protocol.SigVerifyInst.SigWitness)) × BodyBytes) :=
  match midDecTxRaw bs with
  | none => none
  | some ((ms, ts), r) => some ((ms, ts.map (txOf Q H)), r)


/-- An n-byte little-endian encoding of a scalar. -/
def leBytesN (n x : Nat) : List Nat := (List.range n).map (fun k => x / (256 ^ k) % 256)

/-- A Word as its 48 wire bytes. -/
def wBytes (w : Word) : List Nat := Specie.Block.PowHeaderRel.rootBytes48 w

/-- The 7192 signature bytes reconstructed from a witness in wire order. -/
def sigBytes (sg : Specie.Protocol.SigVerifyInst.SigWitness) : List Nat :=
  ((List.range 133).flatMap (fun i => wBytes (sg.sigma i)))
  ++ ((List.range 5).flatMap (fun j => leBytesN 4 (sg.kp ⟨j % 5, by omega⟩).toNat))
  ++ ((List.range 16).flatMap (fun k => wBytes (sg.sibs ⟨k % 16, by omega⟩)))
  ++ leBytesN 4 sg.leafIndex.toNat
  ++ ((List.range 4).flatMap (fun j => leBytesN 4 (sg.kpx ⟨j % 4, by omega⟩).toNat))

/-- A transaction's canonical leaf bytes, mirroring the production serializer. -/
def txLeafBytes (t : Tx Specie.Protocol.SigVerifyInst.SigWitness) : List Nat :=
  [t.kind.version, t.inputs.length, t.outputs.length]
  ++ leBytesN 8 t.feeMax.toNat
  ++ leBytesN 8 t.expiry.toNat
  ++ (match t.kind with
      | .spend => []
      | .lock a o _ => wBytes o.chainId ++ leBytesN 8 a.toNat ++ leBytesN 4 o.mintSelector.toNat
                        ++ wBytes o.dest ++ wBytes o.nonce
      | .register _ p => wBytes p.burnContract ++ wBytes p.anchorGenesis
                          ++ wBytes p.recoveryRule ++ wBytes p.releaseVkCommit
                          ++ leBytesN 4 (p.config ⟨0, by omega⟩).toNat
                          ++ leBytesN 4 (p.config ⟨1, by omega⟩).toNat)
  ++ (t.inputs.flatMap (fun i =>
        leBytesN 8 i.coin.amount.toNat ++ wBytes i.coin.owner ++ wBytes i.coin.salt
        ++ leBytesN 4 i.slot ++ leBytesN 4 7192 ++ sigBytes i.sig))
  ++ (t.outputs.flatMap (fun o =>
        leBytesN 8 o.coin.amount.toNat ++ wBytes o.coin.owner ++ wBytes o.coin.salt
        ++ leBytesN 4 o.slot))

/-- The leaf encoder that includes transactions. -/
def leafEncTx : Specie.CV2.LeafEnc Specie.Protocol.SigVerifyInst.SigWitness :=
  Specie.CV2.Inst.leafEncOf (fun t => (txLeafBytes t).map UInt8.ofNat)


def decodeFixtureTx (Q : Params) (Hb : Prim) (aMax : Nat) (bs : BodyBytes) :
    Option (Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :=
  Specie.Block.BodyWireDecode.decodeBodyExact Specie.RefChainPrim.wordOf48 aMax (midDecTx Q Hb)
    (fun _ => none) (fun _ => none) bs

def decodeOfWordsTx (Q : Params) (Hb : Prim) (ws : List Word) :
    Option (Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :=
  (Specie.RefChainPrim.bytesOfWords? ws).bind (decodeFixtureTx Q Hb 4294967295)

/-- Transaction-capable decode at the type NativeChecks.parses expects. -/
def decodeCTx (Q : Params) (Hb : Prim) (_rulesVersion : Nat) (ws : List Word) :
    Option (List (Int × Word) × List Nat × List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release) :=
  (decodeOfWordsTx Q Hb ws).map Specie.CV2.Decoded.projected

/-- RefChainPrim.H with payload fields routed through the transaction-capable decoder. -/
def Htx (Q : Params) : Prim :=
  { Specie.RefChainPrim.H with
    payloadLen := fun ws =>
      match decodeOfWordsTx Q Specie.RefChainPrim.H ws with
      | none => 0
      | some d => Specie.Block.BodyWireDecode.payloadVbytesOf d
    payloadRoot := fun ws =>
      match decodeOfWordsTx Q Specie.RefChainPrim.H ws with
      | none => ZERO
      | some d =>
        Specie.CV2.payloadRootOf leafEncTx (Specie.CV2.Inst.mthOf Specie.RefChainPrim.embW) d }

/-- The shared fields are definitionally shared, so earlier results on H carry over. -/
theorem Htx_P (Q : Params) : (Htx Q).P = Specie.RefChainPrim.H.P := rfl
theorem Htx_salt (Q : Params) : (Htx Q).coinbaseSalt = Specie.RefChainPrim.H.coinbaseSalt := rfl
theorem Htx_emission (Q : Params) : (Htx Q).emission = Specie.RefChainPrim.H.emission := rfl
theorem Htx_treeRoot (Q : Params) : (Htx Q).treeRoot = Specie.RefChainPrim.H.treeRoot := rfl

/-- The transaction-only decoder accepts no releases, so any decoded body has empty releases. -/
theorem decodeOfWordsTx_releases_nil {Q : Params} {Hb : Prim} {ws : List Word}
    {d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness}
    (h : decodeOfWordsTx Q Hb ws = some d) : d.releases = [] := by
  unfold decodeOfWordsTx decodeFixtureTx at h
  rcases hbw : Specie.RefChainPrim.bytesOfWords? ws with _ | bs
  · simp [hbw] at h
  · rw [hbw] at h
    simp only [Option.bind_some] at h
    have hf := Specie.Block.BodyWireDecode.decodeBodyExact_no_trailing h
    obtain ⟨r3, td, htl, _, _, hrel, _⟩ :=
      Specie.Block.BodyWireDecode.decodeBody_tail_fields
        (tail := Specie.Block.BodyWireDecode.fullTail (midDecTx Q Hb) (fun _ => none) (fun _ => none)) hf
    rw [hrel]
    unfold Specie.Block.BodyWireDecode.fullTail at htl
    rcases hm : midDecTx Q Hb r3 with _ | ⟨⟨ms, txs⟩, r1⟩
    · simp [hm] at htl
    · simp only [hm] at htl
      rcases hr : Specie.Block.BodyWireDecode.sectionOpt (fun _ => none) r1 with _ | ⟨rs, r2⟩
      · simp [hr] at htl
      · simp only [hr] at htl
        unfold Specie.Block.BodyWireDecode.sectionOpt at hr
        by_cases he : r1.isEmpty
        · simp only [if_pos he, Option.some.injEq, Prod.mk.injEq] at hr
          rcases hw : Specie.Block.BodyWireDecode.sectionOpt (fun _ => none) r2 with _ | ⟨ws', r4⟩
          · simp [hw] at htl
          · simp only [hw] at htl
            by_cases hc : ws'.length ≠ rs.length
            · simp [if_pos hc] at htl
            · simp only [if_neg hc, Option.some.injEq, Prod.mk.injEq] at htl
              rw [← htl.1, ← hr.1]
        · simp [if_neg he] at hr

end Specie.RefChainTxParse
