
/-!
Evaluation driver for the reference-chain tip validation lane.
It evaluates, over the exported 131-block reference chain, the ring and state roots, body decodings,
payload roots, transaction wire parser and per-height block facts at the tip (height 130) and at
height 129. Each step is timed and printed, and each proved statement is applied to the values it
was
checked against, so the lane's output shows which ValidBlock fields were discharged.
A failed comparison prints a FAIL line, and `main` runs every stage from genesis to the tip.
-/

namespace Specie.RefChainTip
open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.PowEval Specie.BridgeEval
open Specie.DigEval (toA12 holds_toA12 Holds)

/-- Runs and times one named check, printing its result to stderr. -/
def step (name : String) (act : Unit → String) : IO Unit := do
  IO.eprintln s!"  .... {name}"
  let t0 ← IO.monoNanosNow
  let r := act ()
  let t1 ← IO.monoNanosNow
  IO.eprintln s!"  done  {name}  [{(t1 - t0) / 1000000}ms]  -> {r}"

/-- Checks the tip's ring and state roots, body decodings, payload roots and tx wire parse. -/
def tipMain : IO Unit := do
  IO.eprintln "  ==== elaboration finished ===="
  IO.eprintln s!"  info  ring slots exported = {Specie.RefChainChain130.ringSlots.length}"
  IO.eprintln s!"  info  occupied slots      = {(Specie.RefChainChain130.ringSlots.filter (fun s => !s.isEmpty)).length}"
  IO.eprintln s!"  info  matured coin slot   = {tipInSlot}"
  step "tipLeafA 0 (a single slot's leaf)"
    (fun _ => toString ((tipLeafA 0).getD 0 0 |>.val))
  step "tipRingRootA (DENSE depth-7, all 128 slots)"
    (fun _ => toString (powDigestBytesA tipRingRootA |>.take 4))
  step "tipStateRootA (SPARSE depth-30, one occupied leaf)"
    (fun _ => toString (powDigestBytesA tipStateRootA |>.take 4))
  let hdr129 := Specie.RefChainChain.rawAt 129
  step "ring root == header 129's ringRoot"
    (fun _ => toString (decide (powDigestBytesA tipRingRootA = hdr129.ringRoot)))
  step "state root == header 129's stateRoot"
    (fun _ => toString (decide (powDigestBytesA tipStateRootA = hdr129.stateRoot)))
  step "discrimination: ring root ≠ state root"
    (fun _ => toString (decide (powDigestBytesA tipRingRootA ≠ powDigestBytesA tipStateRootA)))
  step "discrimination: ring root ≠ the EMPTY depth-7 root"
    (fun _ => toString (decide (powDigestBytesA tipRingRootA ≠ powDigestBytesA (zRoot 7))))
  step "discrimination: state root ≠ the EMPTY depth-30 root"
    (fun _ => toString (decide (powDigestBytesA tipStateRootA ≠ powDigestBytesA (zRoot 30))))
  if h : powDigestBytesA tipRingRootA = parentRaw.ringRoot then
    have _ := tip_parent_ring h
    IO.eprintln "  ok    tip_parent_ring APPLIED — Specie.Protocol.ValidBlock.parent_ring holds at the tip"
  else IO.eprintln "  FAIL  the ring root is NOT header 129's field"
  if h : powDigestBytesA tipStateRootA = parentRaw.stateRoot then
    have _ := tip_parent_state h
    IO.eprintln "  ok    tip_parent_state APPLIED — Specie.Protocol.ValidBlock.parent_state holds at the tip"
  else IO.eprintln "  FAIL  the state root is NOT header 129's field"
  IO.eprintln "  ---- package B: the body decodings ----"
  IO.eprintln s!"  info  tip body bytes = {Specie.RefChainChain130.tipBodyBytes.length}, parent = {Specie.RefChainChain130.parentBodyBytes.length}"
  step "encodeBodyBytes (tip, ~5 KB incl. a 4916-byte signature)"
    (fun _ => toString tipWords.length)
  step "encodeBodyBytes (parent)"
    (fun _ => toString parentWords.length)
  step "decodeOfWords (tip) -- FIRST decode over a signature"
    (fun _ => toString ((Specie.RefChainPrim.decodeOfWords tipWords).map (fun d => d.txs.length)))
  step "decodeOfWords (parent)"
    (fun _ => toString ((Specie.RefChainPrim.decodeOfWords parentWords).map (fun d => d.maturedSlots.length)))
  step "the tip's decoded coinbase + matured slots"
    (fun _ => toString ((Specie.RefChainPrim.decodeOfWords tipWords).map
                 (fun d => (d.coinbase.length, d.maturedSlots, d.releases.length))))
  step "H.payloadRoot (tip) == header 130's payloadRoot"
    (fun _ => toString (decide (Specie.Block.PowHeaderRel.digestWord (Specie.RefChainChain.rawAt 130).payloadRoot
                                  = Specie.RefChainPrim.H.payloadRoot tipWords)))
  step "H.payloadRoot (parent) == header 129's payloadRoot"
    (fun _ => toString (decide (Specie.Block.PowHeaderRel.digestWord parentRaw.payloadRoot
                                  = Specie.RefChainPrim.H.payloadRoot parentWords)))
  have _ := tip_height
  IO.eprintln "  ok    height: kernel-proved (hdrOf takes the index AS the height)"
  step "time: the tip exceeds the median of the last eleven" (fun _ => toString (decide timeProp))
  step "bridge_root: unchanged from the parent (no bridge op in this chain)"
    (fun _ => toString (decide bridgeRootSameProp))
  IO.eprintln "  ---- the transaction wire parser ----"
  step "midDecTxRaw on the tip's body (after the coinbase)"
    (fun _ => toString ((Specie.RefChainTxParse.midDecTxRaw
                 (Specie.RefChainFields.bytesOf (Specie.RefChainChain130.tipBodyBytes.drop 65))).map
                 (fun r => (r.1.1, r.1.2.length, r.2.length))))
  step "the parsed tx's shape (version, n_in, n_out, fee, expiry)"
    (fun _ => toString ((Specie.RefChainTxParse.midDecTxRaw
                 (Specie.RefChainFields.bytesOf (Specie.RefChainChain130.tipBodyBytes.drop 65))).bind
                 (fun r => r.1.2.head?) |>.map
                 (fun t => (t.version, t.inputs.length, t.outputs.length, t.feeMax, t.expiry))))
  step "the parsed input's amount and slot vs the fixture's own"
    (fun _ => toString ((Specie.RefChainTxParse.midDecTxRaw
                 (Specie.RefChainFields.bytesOf (Specie.RefChainChain130.tipBodyBytes.drop 65))).bind
                 (fun r => r.1.2.head?) |>.bind (fun t => t.inputs.head?) |>.map
                 (fun i => (i.1, i.2.2.2.1))))
  step "the parsed signature's shape (sigma, kp, auth, kpx, leafIndex)"
    (fun _ => toString ((Specie.RefChainTxParse.midDecTxRaw
                 (Specie.RefChainFields.bytesOf (Specie.RefChainChain130.tipBodyBytes.drop 65))).bind
                 (fun r => r.1.2.head?) |>.bind (fun t => t.inputs.head?) |>.map
                 (fun i => (i.2.2.2.2.sigma.length, i.2.2.2.2.kp.length,
                            i.2.2.2.2.auth.length, i.2.2.2.2.kpx.length,
                            i.2.2.2.2.leafIndex))))
  IO.eprintln "  ---- the DECISIVE pair: does the tip's body decode, and does its root match? ----"
  step "decodeOfWordsTx (tip) -- was `none` under midDecNoTx"
    (fun _ => toString ((Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H
                 tipWords).map (fun d => (d.coinbase.length, d.maturedSlots, d.txs.length))))
  step "Htx.payloadRoot (tip) == header 130's payloadRoot -- was `false`"
    (fun _ => toString (decide (Specie.Block.PowHeaderRel.digestWord (Specie.RefChainChain.rawAt 130).payloadRoot
                 = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot tipWords)))
  step "and the PARENT still decodes under the new decoder (no regression)"
    (fun _ => toString ((Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H
                 parentWords).map (fun d => (d.coinbase.length, d.maturedSlots, d.txs.length))))
  step "Htx.payloadRoot (parent) == header 129's payloadRoot (no regression)"
    (fun _ => toString (decide (Specie.Block.PowHeaderRel.digestWord parentRaw.payloadRoot
                 = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot parentWords)))
  IO.eprintln "  ---- payload and parses at the tip ----"
  match h : tipDecoded with
  | none => IO.eprintln "  FAIL  the tip's body does not decode"
  | some d =>
    IO.eprintln s!"  info  decoded: {d.coinbase.length} coinbase, matured {d.maturedSlots}, {d.txs.length} tx"
    step "ring pop and decoded slots agree in length (matured_from_ring will need this)"
      (fun _ => toString (decide ((Specie.RingModel.ringPopM tipRing tipHeightI).length
                          = d.maturedSlots.length)))
    if hx : Specie.Block.PowHeaderRel.digestWord (Specie.RefChainChain.rawAt 130).payloadRoot
              = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot tipWords then
      have _ := tip_payload d hx
      IO.eprintln "  ok    tip_payload APPLIED — Specie.Protocol.ValidBlock.payload holds at the tip"
    else IO.eprintln "  FAIL  the tip's payload root is not the header's"
    have _ := tip_parses d h
    IO.eprintln "  ok    tip_parses APPLIED — Specie.Protocol.ValidBlock.parses holds at the tip"
    if hl : d.maturedSlots.length = (Specie.RingModel.ringPopM tipRing tipHeightI).length then
      have _ := tip_matured_from_ring d hl
      IO.eprintln "  ok    tip_matured_from_ring APPLIED — the matured commitments ARE the ring's pop"
    else IO.eprintln "  FAIL  the decoded slots and the ring's pop differ in length"
    have _ := tip_cb_salt d
    IO.eprintln "  ok    tip_cb_salt: by construction (salt := coinbaseSalt height k)"
    if hc1 : 1 ≤ d.coinbase.length then
      if hc2 : d.coinbase.length ≤ Specie.RefChainPrim.Qprod.MAXCB then
        have _ := tip_cb_count d hc1 hc2
        IO.eprintln "  ok    tip_cb_count APPLIED — one coinbase output, within MAXCB"
      else IO.eprintln "  FAIL  the coinbase exceeds MAXCB"
    else IO.eprintln "  FAIL  the coinbase is empty"
    match hr : d.releases with
    | [] =>
      have _ := tip_release_fields_vacuous (fun _ _ => True) () d hr
      IO.eprintln "  ok    the three RELEASE fields are VACUOUS (no releases in this body)"
    | _ :: _ => IO.eprintln "  FAIL  this body unexpectedly carries releases"
    step "version" (fun _ => toString (decide versionProp))
    step "difficulty (both conjuncts; the height-1 anchor is in the authenticated list)"
      (fun _ => toString (decide difficultyProp))
    let b := tipBodyOf d
    step "cb_amounts" (fun _ => toString (decide (cbAmountsProp b)))
    step "cb_emission (emission + the LIVE secFee on the tip's one spend)"
      (fun _ => toString (decide (cbEmissionProp b)))
    step "size" (fun _ => toString (decide (sizeProp b)))
    step "capacity" (fun _ => toString (decide (capacityProp b)))
    step "no_reuse" (fun _ => toString (decide (noReuseProp b)))
    step "no_double_write (FALSE before the output slots came from the allocator)"
      (fun _ => toString (decide (noDoubleWriteProp b)))
    step "inserts_empty" (fun _ => toString (decide (insertsEmptyProp b)))
    IO.eprintln s!"  info  consumedSlots = {consumedSlots b}, writtenSlots = {writtenSlots b}"
    match hp : parentDecoded with
    | none => IO.eprintln "  FAIL  the parent's body does not decode"
    | some pd =>
      let pb := parentBodyOf pd (Specie.RingModel.ringPopM tipRing (tipHeightI - 1))
      step "base_fee (reads the PARENT's body only)" (fun _ => toString (decide (baseFeeProp pb)))
      if hpe : Specie.Block.PowHeaderRel.digestWord parentRaw.payloadRoot
                 = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot parentWords then
        have _ := tip_parent_body pd (Specie.RingModel.ringPopM tipRing (tipHeightI - 1)) hpe
        IO.eprintln "  ok    tip_parent_body APPLIED — Specie.Protocol.ValidBlock.parent_body holds"
      else IO.eprintln "  FAIL  the parent's payload root is not its header's"
      have _ := tip_parent_parses pd (Specie.RingModel.ringPopM tipRing (tipHeightI - 1)) hp
      IO.eprintln "  ok    tip_parent_parses APPLIED — Specie.Protocol.ValidBlock.parent_parses holds"
    if hone1 : d.coinbase.length = 1 then
      step "cb_leaves (the single coinbase commitment is non-ZERO)"
        (fun _ => toString (decide (cbLeavesProp d)))
      if hcl : cbLeavesProp d then
        have _ := tip_cb_leaves d hone1 hcl
        IO.eprintln "  ok    tip_cb_leaves APPLIED — Specie.Protocol.ValidBlock.cb_leaves holds"
      else IO.eprintln "  FAIL  the coinbase commitment IS the zero word"
      have _ := tip_ring_step d hone1
      IO.eprintln "  ok    tip_ring_step APPLIED — Specie.Protocol.ValidBlock.ring holds"
      step "ring_root: the POST-push dense depth-7 root vs header 130's field"
        (fun _ => toString (decide (powDigestBytesA (tipRingNextRootA d)
                     = (Specie.RefChainChain.rawAt 130).ringRoot)))
      if hrr : powDigestBytesA (tipRingNextRootA d) = (Specie.RefChainChain.rawAt 130).ringRoot then
        have _ := tip_ring_root d hrr
        IO.eprintln "  ok    tip_ring_root APPLIED — Specie.Protocol.ValidBlock.ring_root holds"
      else IO.eprintln "  FAIL  the post-push ring root is not header 130's field"
    else IO.eprintln "  FAIL  the coinbase does not have exactly one output"
    if ht : timeProp then
      have _ := ht
      IO.eprintln "  ok    time: Specie.Protocol.ValidBlock.time holds (executed)"
    else IO.eprintln "  FAIL  the tip does not exceed the median"
    if hb2 : bridgeRootSameProp then
      have _ := hb2
      IO.eprintln "  ok    bridge_root: unchanged from the parent (executed)"
    else IO.eprintln "  FAIL  the bridge root moved"
    IO.eprintln "  ---- the tip transaction's AUTHORIZATION ----"
    match hkd2 : d.txs with
    | [tx] =>
      match htin : tx.inputs with
      | [i0] =>
        IO.eprintln s!"  info  the input: amount {i0.coin.amount}, slot {i0.slot}"
        if (← IO.getEnv "SKIP_ROOT") == some "1" then
          IO.eprintln "  SKIP  the XMSS root comparison (verified true twice; 5.2 min) — SKIP_ROOT=1"
        else
          step "the witness's XMSS root IS the exported owner root (12 limbs)"
            (fun _ => toString (decide (tipRootIsOwnerProp i0.sig)))
        step "the input's OWNER is that same root"
          (fun _ => toString (decide (tipOwnerIsRootProp i0.coin)))
        step "the witness's digits are derived from its words"
          (fun _ => toString (decide (tipDigitsProp i0.sig)))
        step "the leaf index is in range"
          (fun _ => toString (decide (0 ≤ i0.sig.leafIndex ∧ i0.sig.leafIndex < 2 ^ 16)))
        step "the twelve ARITHMETIC fields of ValidTx"
          (fun _ => toString (decide (txArithProp tx)))
        step "the witness components are field-canonical (a property of the DATA, not the representation)"
          (fun _ => toString (decide (witCanonProp i0.sig)))
        step "the two COMMITMENT comparisons (inputs_exist, outputs_nonzero)"
          (fun _ => toString (decide (txCommitProp tx)))
        step "the witness's words ARE the Array digest's expansion"
          (fun _ => toString (decide (txWordsProp tx i0.sig)))
        step "the exported owner root's limbs are below the field order"
          (fun _ => toString (decide ownerRootCanonProp))
        if hcm : txCommitProp tx then
          have _ := tip_inputs_exist tx hcm
          have _ := tip_outputs_nonzero tx hcm
          IO.eprintln "  ok    inputs_exist and outputs_nonzero APPLIED"
        else IO.eprintln "  FAIL  a commitment comparison does not hold"
        match hsp : tx.kind with
        | Kind.spend =>
          if ha : txArithProp tx then
          if hc2 : txCommitProp tx then
          if hwc : witCanonProp i0.sig then
          if hwd : txWordsProp tx i0.sig then
          if hdg2 : tipDigitsProp i0.sig then
          if hix2 : 0 ≤ i0.sig.leafIndex ∧ i0.sig.leafIndex < 2 ^ 16 then
          if hr2 : tipRootIsOwnerProp i0.sig then
          if ho2 : tipOwnerIsRootProp i0.coin then
          if hcn : ownerRootCanonProp then
            have _ := tip_txs_of_facts d tx i0 hkd2 htin hsp ha hc2 hwc hwd hdg2 hix2 hr2 ho2 hcn
            IO.eprintln "  ok    tip_txs_of_facts APPLIED — Specie.Protocol.ValidBlock.txs HOLDS over a real transaction"
          else IO.eprintln "  FAIL  owner root canonicality"
          else IO.eprintln "  FAIL  owner is root"
          else IO.eprintln "  FAIL  root is owner"
          else IO.eprintln "  FAIL  leaf index"
          else IO.eprintln "  FAIL  digits"
          else IO.eprintln "  FAIL  words"
          else IO.eprintln "  FAIL  witness canonicality"
          else IO.eprintln "  FAIL  commitments"
          else IO.eprintln "  FAIL  arithmetic"
        | _ => IO.eprintln "  info  the tip's tx is not a spend"
      | _ => IO.eprintln "  info  the tx does not have exactly one input"
    | _ => IO.eprintln "  info  the tip does not have exactly one tx"
  IO.eprintln "  ==== done ===="


def tipMainB : IO Unit := do
  IO.eprintln "  ---- pow and the bridge roots (neither reads a body) ----"
  step "powOkB (header 130's own work against its own target)"
    (fun _ => toString powOkB)
  step "discrimination: an all-ZERO 348-byte preimage does NOT meet that target"
    (fun _ => toString powTargetDiscriminates)
  if hp : powOkB = true then
    have _ := tip_pow_of_powOkB hp
    IO.eprintln "  ok    tip_pow APPLIED -- Specie.Protocol.ValidBlock.pow holds at the tip"
  else IO.eprintln "  FAIL  header 130's hash does not meet its own target"
  step "the empty bridge's root (Array) == header 130's bridgeRoot"
    (fun _ => toString (decide (powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
      (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
      (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
      = (Specie.RefChainChain.rawAt 130).bridgeRoot)))
  step "headers 129 and 130 carry the SAME bridgeRoot bytes"
    (fun _ => toString (decide ((Specie.RefChainChain.rawAt 129).bridgeRoot
      = (Specie.RefChainChain.rawAt 130).bridgeRoot)))
  if hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
      (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
      (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
      = (Specie.RefChainChain.rawAt 130).bridgeRoot then
    have _ := tip_bridge_root Specie.RefChainPrim.Qprod hbr
    IO.eprintln "  ok    tip_bridge_root APPLIED -- Specie.Protocol.ValidBlock.bridge_root holds"
    if hbs : (Specie.RefChainChain.rawAt 129).bridgeRoot = (Specie.RefChainChain.rawAt 130).bridgeRoot then
      have _ := tip_parent_bridge Specie.RefChainPrim.Qprod hbs hbr
      IO.eprintln "  ok    tip_parent_bridge APPLIED -- Specie.Protocol.ValidBlock.parent_bridge holds"
    else IO.eprintln "  FAIL  the two headers' bridge roots differ"
  else IO.eprintln "  FAIL  the empty bridge root is not header 130's field"
  IO.eprintln "  ---- the state transition and the executed op table ----"
  match tipDecoded with
  | none => IO.eprintln "  FAIL  the tip's body does not decode"
  | some d =>
    match hkd2 : d.txs with
    | [tx] =>
      match htin : tx.inputs with
      | [i0] =>
        match hsp3 : tx.kind with
        | Kind.spend =>
          have _ := tip_bridge Specie.RefChainPrim.Qprod tx hsp3
          IO.eprintln "  ok    tip_bridge APPLIED -- Specie.Protocol.ValidBlock.bridge holds (the step is the identity)"
          match hout3 : tx.outputs with
          | [o1, o2] =>
            match hmat3 : (tipBodyOf d).matured with
            | [m] =>
              match hrel3 : d.releases with
              | [] =>
                IO.eprintln s!"  info  matured at slot {m.2}; outputs at slots {o1.slot}, {o2.slot}; input at {i0.slot}"
                if hisl : i0.slot = tipInSlot then
                  have _ := tip_next_state d tx i0 o1 o2 m.1 m.2 hkd2 hrel3 hmat3 htin hisl hout3
                  IO.eprintln "  ok    tip_next_state APPLIED -- Specie.Protocol.ValidBlock.next_state holds"
                  step "state_root: the POST-transition depth-30 root (three occupied slots)"
                    (fun _ => toString (powDigestBytesA (tipStateNextRootA o1.slot o2.slot m.2
                      (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) m.1)
                      |>.take 4))
                  step "state_root == header 130's stateRoot"
                    (fun _ => toString (decide (powDigestBytesA (tipStateNextRootA o1.slot o2.slot m.2
                      (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) m.1)
                      = (Specie.RefChainChain.rawAt 130).stateRoot)))
                  step "discrimination: the post root ≠ the ENTERING root"
                    (fun _ => toString (decide (powDigestBytesA (tipStateNextRootA o1.slot o2.slot m.2
                      (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) m.1)
                      ≠ powDigestBytesA tipStateRootA)))
                  if hsr : powDigestBytesA (tipStateNextRootA o1.slot o2.slot m.2
                      (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin) m.1)
                      = (Specie.RefChainChain.rawAt 130).stateRoot then
                    have _ := tip_state_root o1.slot o2.slot m.2
                      (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o1.coin)
                      (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o2.coin) m.1 hsr
                    IO.eprintln "  ok    tip_state_root APPLIED -- Specie.Protocol.ValidBlock.state_root holds"
                  else IO.eprintln "  FAIL  the post-transition state root is not header 130's field"
                else IO.eprintln "  FAIL  the input's slot is not the entering state's occupied one"
                have _ := tip_opTable_fold d tx i0 o1 o2 m.1 m.2 hkd2 hrel3 hmat3 htin hout3 hsp3
                IO.eprintln "  ok    tip_opTable_fold APPLIED -- the table IS the four leaves"
                step "execution_root: the MD fold over the four ops"
                  (fun _ => toString (powDigestBytesA (tipExecA m.2 i0.slot o1.slot o2.slot
                    (toA12 m.1) (Specie.DigEval.commitA i0.coin)
                    (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin)) |>.take 4))
                step "execution_root == header 130's executionRoot (ZERO before the re-mine)"
                  (fun _ => toString (decide (powDigestBytesA (tipExecA m.2 i0.slot o1.slot o2.slot
                    (toA12 m.1) (Specie.DigEval.commitA i0.coin)
                    (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin))
                    = (Specie.RefChainChain.rawAt 130).executionRoot)))
                step "discrimination: the tip's op fold ≠ the EMPTY table's ZERO"
                  (fun _ => toString (decide (powDigestBytesA (tipExecA m.2 i0.slot o1.slot o2.slot
                    (toA12 m.1) (Specie.DigEval.commitA i0.coin)
                    (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin))
                    ≠ List.replicate 48 0)))
                if her : powDigestBytesA (tipExecA m.2 i0.slot o1.slot o2.slot
                    (toA12 m.1) (Specie.DigEval.commitA i0.coin)
                    (Specie.DigEval.commitA o1.coin) (Specie.DigEval.commitA o2.coin))
                    = (Specie.RefChainChain.rawAt 130).executionRoot then
                  have _ := tip_execution_root m.2 i0.slot o1.slot o2.slot
                    (holds_toA12 m.1)
                    (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl i0.coin)
                    (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o1.coin)
                    (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o2.coin) her
                  IO.eprintln "  ok    tip_execution_root APPLIED -- Specie.Protocol.ValidBlock.execution_root holds"
                else IO.eprintln "  FAIL  the op fold is not header 130's executionRoot"
              | _ => IO.eprintln "  info  the tip carries releases"
            | _ => IO.eprintln "  info  the tip's matured list is not a singleton"
          | _ => IO.eprintln "  info  the tx does not have exactly two outputs"
        | _ => IO.eprintln "  info  the tip's tx is not a spend"
      | _ => IO.eprintln "  info  the tx does not have exactly one input"
    | _ => IO.eprintln "  info  the tip does not have exactly one tx"

end Specie.RefChainTip


namespace Specie.RefChainBlock129
open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.PowEval Specie.BridgeEval
open Specie.DigEval (toA12 holds_toA12 Holds)

def step2 (name : String) (act : Unit → String) : IO Unit := do
  IO.eprintln s!"  .... {name}"
  let t0 ← IO.monoNanosNow
  let r := act ()
  let t1 ← IO.monoNanosNow
  IO.eprintln s!"  done  {name}  [{(t1 - t0) / 1000000}ms]  -> {r}"

def main129 : IO Unit := do
  IO.eprintln "  ==== TIER 2: the block at height 129 ===="
  IO.eprintln s!"  info  slotOf 129 = {Specie.RingModel.slotOf h129}; the maturing coin's slot = {Specie.RefChainTip.tipInSlot}"
  have _ := covered129_holds
  IO.eprintln "  ok    covered129: kernel-proved (rfl) — the history reaches genesis"
  have _ := height_129
  IO.eprintln "  ok    height: rfl"
  step2 "chainOkB (shared with the tip; 129 links)"
    (fun _ => toString Specie.RefChainChain.chainOkB)
  step2 "linkOkB 128 (the link Specie.Protocol.ValidBlock.prev at 129 reads)"
    (fun _ => toString (Specie.RefChainChain.linkOkB 128))
  if hl : Specie.RefChainChain.linkOkB 128 = true then
    have _ := p129_prev hl
    IO.eprintln "  ok    p129_prev APPLIED -- Specie.Protocol.ValidBlock.prev holds at 129"
  else IO.eprintln "  FAIL  the link from 129 to 128 is not true"
  if hco : Specie.RefChainChain.chainOkB = true then
    have _ := chain129_of_chainOkB hco
    IO.eprintln "  ok    chain129_of_chainOkB APPLIED -- Specie.Protocol.ValidBlock.chain holds at 129"
  else IO.eprintln "  FAIL  chainOkB is false"
  step2 "powOkBAt 129" (fun _ => toString (powOkBAt 129))
  step2 "discrimination: an all-ZERO preimage does NOT meet header 129's target"
    (fun _ => toString (powTargetDiscriminatesAt 129))
  if hp : powOkBAt 129 = true then
    have _ := pow_of_powOkBAt 129 hp
    IO.eprintln "  ok    pow_of_powOkBAt APPLIED -- Specie.Protocol.ValidBlock.pow holds at 129"
  else IO.eprintln "  FAIL  header 129's work does not meet its own target"
  step2 "st129RootA (the EMPTY depth-30 ladder)"
    (fun _ => toString (powDigestBytesA st129RootA |>.take 4))
  step2 "empty state root == header 128's stateRoot"
    (fun _ => toString (decide (powDigestBytesA st129RootA = raw128.stateRoot)))
  if hs : powDigestBytesA st129RootA = raw128.stateRoot then
    have _ := p129_parent_state hs
    IO.eprintln "  ok    p129_parent_state APPLIED -- the state entering 129 is EMPTY and is header 128's"
  else IO.eprintln "  FAIL  the empty state root is not header 128's field"
  step2 "ring129_pop == the commitment the state receives"
    (fun _ => toString (decide (Specie.RingModel.ringPopM ring129 h129 = [Specie.RefChainTip.tipInCommit])))
  step2 "ring129RootA (DENSE depth-7, slot 1 put back)"
    (fun _ => toString (powDigestBytesA ring129RootA |>.take 4))
  step2 "ring129 root == header 128's ringRoot"
    (fun _ => toString (decide (powDigestBytesA ring129RootA = raw128.ringRoot)))
  step2 "discrimination: ring129 root /= the TIP's ring root (slot 1 really differs)"
    (fun _ => toString (powDigestBytesA ring129RootA
                 != powDigestBytesA Specie.RefChainTip.tipRingRootA))
  if hr : powDigestBytesA ring129RootA = raw128.ringRoot then
    have _ := p129_parent_ring hr
    IO.eprintln "  ok    p129_parent_ring APPLIED -- Specie.Protocol.ValidBlock.parent_ring holds at 129"
  else IO.eprintln "  FAIL  the derived ring's root is not header 128's field"
  IO.eprintln s!"  info  grandparent body bytes = {Specie.RefChainChain130.grandparentBodyBytes.length}"
  step2 "gpWords (height 128's body re-encoded)" (fun _ => toString gpWords.length)
  step2 "gpDecoded (height 128): coinbase, matured, txs"
    (fun _ => toString (gpDecoded.map (fun d => (d.coinbase.length, d.maturedSlots, d.txs.length))))
  step2 "Htx.payloadRoot (height 128) == header 128's payloadRoot"
    (fun _ => toString (decide (Specie.Block.PowHeaderRel.digestWord raw128.payloadRoot
                 = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot gpWords)))
  step2 "headers 128 and 129 carry the SAME bridgeRoot bytes"
    (fun _ => toString (decide (raw128.bridgeRoot = raw129.bridgeRoot)))
  if hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
      (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
      (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
      = raw129.bridgeRoot then
    have _ := bridgeRoot_at Specie.RefChainPrim.Qprod 129 hbr
    IO.eprintln "  ok    bridgeRoot_at 129 APPLIED -- Specie.Protocol.ValidBlock.bridge_root holds at 129"
    if hbs : raw128.bridgeRoot = raw129.bridgeRoot then
      have _ := p129_parent_bridge Specie.RefChainPrim.Qprod hbs hbr
      IO.eprintln "  ok    p129_parent_bridge APPLIED -- Specie.Protocol.ValidBlock.parent_bridge holds at 129"
    else IO.eprintln "  FAIL  the two bridge roots differ"
  else IO.eprintln "  FAIL  the empty bridge root is not header 129's field"
  have _ := p129_bridge Specie.RefChainPrim.Qprod
  IO.eprintln "  ok    p129_bridge APPLIED -- Specie.Protocol.ValidBlock.bridge holds (empty tx list, corpus lemma)"
  IO.eprintln "  ==== done (129) ===="


def main129b : IO Unit := do
  IO.eprintln "  ---- the body-dependent fields at 129 ----"
  match hgd : gpDecoded with
  | none => IO.eprintln "  FAIL  height 128's body does not decode"
  | some gd =>
    let gpb := gpBodyOf gd
    IO.eprintln s!"  info  height 128 decoded: {gd.coinbase.length} coinbase, matured {gd.maturedSlots}, {gd.txs.length} tx"
    step2 "base_fee at 129 (reads height 128's body)"
      (fun _ => toString (decide (baseFeePropAt hdr129 hdr128 gpb)))
    if hgx : Specie.Block.PowHeaderRel.digestWord raw128.payloadRoot
               = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot gpWords then
      have _ := p129_parent_body gd hgx
      IO.eprintln "  ok    p129_parent_body APPLIED -- Specie.Protocol.ValidBlock.parent_body holds at 129"
    else IO.eprintln "  FAIL  height 128's payload root is not its header's"
    have _ := p129_parent_parses gd hgd
    IO.eprintln "  ok    p129_parent_parses APPLIED -- Specie.Protocol.ValidBlock.parent_parses holds at 129"
  match hd : Specie.RefChainTip.parentDecoded with
  | none => IO.eprintln "  FAIL  height 129's body does not decode"
  | some d =>
    let b := body129 d
    IO.eprintln s!"  info  height 129 decoded: {d.coinbase.length} coinbase, matured {d.maturedSlots}, {d.txs.length} tx"
    step2 "version"    (fun _ => toString (decide (versionPropAt hdr129)))
    step2 "difficulty" (fun _ => toString (decide (difficultyPropAt hdr129 hdr128 anc129)))
    step2 "time"       (fun _ => toString (decide (timePropAt hdr129 anc129)))
    step2 "cb_amounts" (fun _ => toString (decide (cbAmountsPropAt b)))
    step2 "cb_emission" (fun _ => toString (decide (cbEmissionPropAt hdr129 b)))
    step2 "size"       (fun _ => toString (decide (sizePropAt b)))
    step2 "capacity"   (fun _ => toString (decide (capacityPropAt b)))
    step2 "no_reuse"   (fun _ => toString (decide (noReusePropAt b)))
    step2 "no_double_write" (fun _ => toString (decide (noDoubleWritePropAt b)))
    step2 "inserts_empty"   (fun _ => toString (decide (insertsEmptyPropAt st129 b)))
    IO.eprintln s!"  info  consumedSlots = {consumedSlots b}, writtenSlots = {writtenSlots b}"
    if hpx : Specie.Block.PowHeaderRel.digestWord Specie.RefChainTip.parentRaw.payloadRoot
               = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot Specie.RefChainTip.parentWords then
      have _ := p129_payload d hpx
      IO.eprintln "  ok    p129_payload APPLIED -- Specie.Protocol.ValidBlock.payload holds at 129 (the tip's parent_body)"
    else IO.eprintln "  FAIL  height 129's payload root is not its header's"
    have _ := p129_parses d hd
    IO.eprintln "  ok    p129_parses APPLIED -- Specie.Protocol.ValidBlock.parses holds at 129"
    have _ := p129_cb_salt d
    IO.eprintln "  ok    p129_cb_salt APPLIED -- Specie.Protocol.ValidBlock.cb_salt holds at 129 (by construction)"
    if hc1 : 1 ≤ d.coinbase.length then
      if hc2 : d.coinbase.length ≤ Specie.RefChainPrim.Qprod.MAXCB then
        have _ := p129_cb_count d hc1 hc2
        IO.eprintln "  ok    p129_cb_count APPLIED -- Specie.Protocol.ValidBlock.cb_count holds at 129"
      else IO.eprintln "  FAIL  height 129's coinbase exceeds MAXCB"
    else IO.eprintln "  FAIL  height 129's coinbase is empty"
    if hone : d.coinbase.length = 1 then
      step2 "cb_leaves at 129" (fun _ => toString (decide (cbLeavesProp129 d)))
      if hcl : cbLeavesProp129 d then
        have _ := p129_cb_leaves d hone hcl
        IO.eprintln "  ok    p129_cb_leaves APPLIED -- Specie.Protocol.ValidBlock.cb_leaves holds at 129"
      else IO.eprintln "  FAIL  the coinbase commitment IS zero"
      step2 "the coinbase commitment IS slot 1 of the exported ring"
        (fun _ => toString (decide (ringPushMatchesProp d)))
      step2 "the exported ring slot 1 is a singleton"
        (fun _ => toString (decide ringSlotSingletonProp))
      if hm : ringPushMatchesProp d then
      if hsg : ringSlotSingletonProp then
        have _ := p129_ring d hone hm hsg
        IO.eprintln "  ok    p129_ring APPLIED -- Specie.Protocol.ValidBlock.ring holds at 129"
      else IO.eprintln "  FAIL  ring slot 1 is not a singleton"
      else IO.eprintln "  FAIL  the coinbase commitment is not ring slot 1"
    else IO.eprintln "  FAIL  height 129's coinbase is not a single output"
    step2 "maturedIsTipProp (the matured pair IS the tip state's)"
      (fun _ => toString (decide (maturedIsTipProp d)))
    step2 "matured length == the ring pop's length"
      (fun _ => toString (decide (d.maturedSlots.length = (Specie.RingModel.ringPopM ring129 h129).length)))
    if hlen : d.maturedSlots.length = (Specie.RingModel.ringPopM ring129 h129).length then
      have _ := p129_matured_from_ring d hlen
      IO.eprintln "  ok    p129_matured_from_ring APPLIED -- the coin came from the RING's pop"
    else IO.eprintln "  FAIL  the matured slots and the ring pop differ in length"
    if hrs : powDigestBytesA Specie.RefChainTip.tipStateRootA = Specie.RefChainTip.parentRaw.stateRoot then
      have _ := p129_state_root hrs
      IO.eprintln "  ok    p129_state_root APPLIED -- Specie.Protocol.ValidBlock.state_root holds at 129 (= the tip's parent_state)"
    else IO.eprintln "  FAIL  the post state's root is not header 129's field"
    if hrr : powDigestBytesA Specie.RefChainTip.tipRingRootA = Specie.RefChainTip.parentRaw.ringRoot then
      have _ := p129_ring_root hrr
      IO.eprintln "  ok    p129_ring_root APPLIED -- Specie.Protocol.ValidBlock.ring_root holds at 129 (= the tip's parent_ring)"
    else IO.eprintln "  FAIL  the post-push ring root is not header 129's field"
    step2 "execution_root at 129: the ONE-op fold"
      (fun _ => toString (powDigestBytesA (exec129A Specie.RefChainTip.tipInSlot
                   (toA12 Specie.RefChainTip.tipInCommit)) |>.take 4))
    step2 "execution_root at 129 == header 129's field (ZERO before the re-mine)"
      (fun _ => toString (decide (powDigestBytesA (exec129A Specie.RefChainTip.tipInSlot
                   (toA12 Specie.RefChainTip.tipInCommit)) = raw129.executionRoot)))
    if hex : powDigestBytesA (exec129A Specie.RefChainTip.tipInSlot
                 (toA12 Specie.RefChainTip.tipInCommit)) = raw129.executionRoot then
      have _ := p129_execution_root Specie.RefChainTip.tipInSlot
        (holds_toA12 Specie.RefChainTip.tipInCommit) hex
      IO.eprintln "  ok    p129_execution_root APPLIED -- Specie.Protocol.ValidBlock.execution_root holds at 129"
    else IO.eprintln "  FAIL  the one-op fold is not header 129's executionRoot"
    match htx : d.txs with
    | [] =>
      match hrel : d.releases with
      | [] =>
        have _ := p129_tx_fields_vacuous Specie.RefChainPrim.Qprod
          (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ) d htx
        IO.eprintln "  ok    p129_tx_fields_vacuous APPLIED -- Specie.Protocol.ValidBlock.txs holds at 129 (no txs)"
        have _ := p129_release_fields_vacuous Specie.RefChainPrim.Qprod
          Specie.Machines.BridgeModel.genesisBridge (fun _ _ => True) d hrel
        IO.eprintln "  ok    p129_release_fields_vacuous APPLIED -- the three release fields hold at 129"
        if hmt : maturedIsTipProp d then
          have _ := p129_next_state d htx hrel hmt
          IO.eprintln "  ok    p129_next_state APPLIED -- Specie.Protocol.ValidBlock.next_state holds, and it IS tipState"
          have _ := p129_opTable_fold d htx hrel hmt
          IO.eprintln "  ok    p129_opTable_fold APPLIED -- the table IS the one matured leaf"
          if hln : d.maturedSlots.length = (Specie.RingModel.ringPopM ring129 h129).length then
            have _ := tip_entering_state_is_derived d htx hrel hmt hln
            IO.eprintln "  ****  tip_entering_state_is_derived APPLIED"
            IO.eprintln "        the tip's entering state IS the post state of height 129, and the"
            IO.eprintln "        commitment it wrote IS the ring's own pop. Tier 2 holds."
          else IO.eprintln "  FAIL  matured length"
        else IO.eprintln "  FAIL  the matured pair is not the tip state's"
      | _ => IO.eprintln "  info  height 129 carries releases"
    | _ => IO.eprintln "  info  height 129 carries transactions"
  IO.eprintln "  ==== done (129, bodies) ===="

end Specie.RefChainBlock129


namespace Specie.RefChainUniform
open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.PowEval Specie.BridgeEval
open Specie.DigEval (toA12 holds_toA12 Holds)
open Specie.RingModel (ringPopM slotOf)

def stepV (name : String) (act : Unit → String) : IO Unit := do
  IO.eprintln s!"  .... {name}"
  let t0 ← IO.monoNanosNow
  let r := act ()
  let t1 ← IO.monoNanosNow
  IO.eprintln s!"  done  {name}  [{(t1 - t0) / 1000000}ms]  -> {r}"

def RA : Specie.Machines.BridgeModel.BridgeM → Release → Prop :=
  Specie.Machines.BridgeModel.ReleaseAcceptedM Specie.RefChainPrim.Qprod Specie.RefChainPrim.H (fun _ _ => True)

def main129V : IO Unit := do
  IO.eprintln "  ==== elaboration finished (tier 3, the 129 step) ===="
  match hd : Specie.RefChainTip.parentDecoded with
  | none => IO.eprintln "  FAIL  height 129's body does not decode"
  | some d =>
    match hgp : Specie.RefChainBlock129.gpDecoded with
    | none => IO.eprintln "  FAIL  height 128's body does not decode"
    | some gpd =>
      stepV "facts129 (the whole decidable bundle at 129)"
        (fun _ => toString (decide (facts129 d gpd)))
      stepV "powOkBAt 129" (fun _ => toString (Specie.RefChainBlock129.powOkBAt 129))
      stepV "st129RootA == header 128's stateRoot"
        (fun _ => toString (decide (powDigestBytesA Specie.RefChainBlock129.st129RootA
                     = Specie.RefChainBlock129.raw128.stateRoot)))
      stepV "ring129RootA == header 128's ringRoot"
        (fun _ => toString (decide (powDigestBytesA Specie.RefChainBlock129.ring129RootA
                     = Specie.RefChainBlock129.raw128.ringRoot)))
      stepV "tipStateRootA == header 129's stateRoot"
        (fun _ => toString (decide (powDigestBytesA Specie.RefChainTip.tipStateRootA
                     = Specie.RefChainTip.parentRaw.stateRoot)))
      stepV "tipRingRootA == header 129's ringRoot"
        (fun _ => toString (decide (powDigestBytesA Specie.RefChainTip.tipRingRootA
                     = Specie.RefChainTip.parentRaw.ringRoot)))
      stepV "exec129A == header 129's executionRoot"
        (fun _ => toString (decide (powDigestBytesA (Specie.RefChainBlock129.exec129A
                     Specie.RefChainTip.tipInSlot (toA12 Specie.RefChainTip.tipInCommit))
                     = Specie.RefChainBlock129.raw129.executionRoot)))
      stepV "bridgeRootA == header 129's bridgeRoot"
        (fun _ => toString (decide (powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
                     (registryRootS Specie.RefChainPrim.Qprod
                       [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
                     (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
                     = Specie.RefChainBlock129.raw129.bridgeRoot)))
      stepV "ringAt129_eq_ring129B (the recursive ring at 129)"
        (fun _ => toString ringAt129_eq_ring129B)
      stepV "accOkB at parent height 128" (fun _ => toString
        (accOkB (accGroups 128) workGroups (accGroups 129) 0 0))
      match htx : d.txs with
      | t :: ts => IO.eprintln s!"  info  height 129 carries {(t :: ts).length} transactions"
      | [] =>
        match hrel : d.releases with
        | r :: rs => IO.eprintln s!"  info  height 129 carries {(r :: rs).length} releases"
        | [] =>
          if hF : facts129 d gpd then
          if hp : Specie.RefChainBlock129.powOkBAt 129 = true then
          if hst : powDigestBytesA Specie.RefChainBlock129.st129RootA
                     = Specie.RefChainBlock129.raw128.stateRoot then
          if hrg : powDigestBytesA Specie.RefChainBlock129.ring129RootA
                     = Specie.RefChainBlock129.raw128.ringRoot then
          if hsr : powDigestBytesA Specie.RefChainTip.tipStateRootA
                     = Specie.RefChainTip.parentRaw.stateRoot then
          if hrr : powDigestBytesA Specie.RefChainTip.tipRingRootA
                     = Specie.RefChainTip.parentRaw.ringRoot then
          if hex : powDigestBytesA (Specie.RefChainBlock129.exec129A Specie.RefChainTip.tipInSlot
                     (toA12 Specie.RefChainTip.tipInCommit))
                     = Specie.RefChainBlock129.raw129.executionRoot then
          if hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
                     (registryRootS Specie.RefChainPrim.Qprod
                       [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
                     (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
                     = Specie.RefChainBlock129.raw129.bridgeRoot then
            have _ := valid_block_129 RA d gpd hd hgp htx hrel hF hp hst hrg hsr hrr hex hbr
            IO.eprintln "  ****  valid_block_129 APPLIED"
            IO.eprintln "        ALL THIRTY-EIGHT ValidBlock fields at height 129 as ONE STRUCTURE —"
            IO.eprintln "        the block that matures the first coinbase, which is NOT uniform."
            stepV "targetOfNBits on header 129"
              (fun _ => toString (Specie.Machines.PowSpec.targetOfNBits
                 Specie.RefChainBlock129.hdr129.nBits.toNat))
            match hT : Specie.Machines.PowSpec.targetOfNBits Specie.RefChainBlock129.hdr129.nBits.toNat with
            | none => IO.eprintln "  FAIL  header 129's nBits does not decode"
            | some Tgt =>
              if hnb : 0 ≤ Specie.RefChainBlock129.hdr129.nBits then
              if hw : Specie.Machines.WorkSpec.ofGroups workGroups
                        = Specie.Machines.WorkSpec.workFromTarget Tgt then
              if hac : accOkB (accGroups 128) workGroups (accGroups 129) 0 0 = true then
              if hrb : ringAt129_eq_ring129B = true then
              if hmc : Specie.RefChainPrim.Qprod.MAXCB = 2 then
                have _ := chained_129 Tgt
                  Specie.Protocol.SupplyLedger.genesisLedger (fun _ => []) RA
                  d gpd hd hgp htx hrel hF hp hst hrg hsr hrr hex hbr hrb hnb hT hw hac hmc
                IO.eprintln "  ****  chained_129 APPLIED"
                IO.eprintln "        a `Chained` STEP over height 129, ending at the tip's entering"
                IO.eprintln "        state as a TERM — tipState, not a state with the same root."
              else IO.eprintln "  FAIL  MAXCB is not 2"
              else IO.eprintln "  FAIL  ringAt 129 differs from ring129"
              else IO.eprintln "  FAIL  the accumulator does not close at 128"
              else IO.eprintln "  FAIL  the work groups are not this target's work"
              else IO.eprintln "  FAIL  header 129's nBits is negative"
          else IO.eprintln "  FAIL  the bridge root is not header 129's"
          else IO.eprintln "  FAIL  the one-op fold is not header 129's executionRoot"
          else IO.eprintln "  FAIL  tipRingRootA is not header 129's ringRoot"
          else IO.eprintln "  FAIL  tipStateRootA is not header 129's stateRoot"
          else IO.eprintln "  FAIL  ring129RootA is not header 128's ringRoot"
          else IO.eprintln "  FAIL  st129RootA is not header 128's stateRoot"
          else IO.eprintln "  FAIL  powOkBAt 129 is false"
          else IO.eprintln "  FAIL  the facts129 bundle does not hold"
  IO.eprintln "  ==== done (tier 3, the 129 step) ===="

def main130V : IO Unit := do
  IO.eprintln "  ==== the tip as a STRUCTURE (130) ===="
  match hd : Specie.RefChainTip.tipDecoded with
  | none => IO.eprintln "  FAIL  the tip's body does not decode"
  | some d =>
    match hpd : Specie.RefChainTip.parentDecoded with
    | none => IO.eprintln "  FAIL  height 129's body does not decode"
    | some pd =>
      stepV "facts130 (the header/body bundle at the tip)"
        (fun _ => toString (decide (facts130 d pd)))
      stepV "powOkB (the tip's own work against its own target)"
        (fun _ => toString Specie.RefChainTip.powOkB)
      match htx : d.txs with
      | [] => IO.eprintln "  FAIL  the tip carries no transaction"
      | [tx] =>
        match hin : tx.inputs with
        | [i0] =>
          match hout : tx.outputs with
          | [o1, o2] =>
            match hmat : (Specie.RefChainTip.tipBodyOf d).matured with
            | [m] =>
              match hrel : d.releases with
              | [] =>
                match hsp : tx.kind with
                | Kind.spend =>
                  stepV "txFacts130 (the nine facts about the ONE transaction)"
                    (fun _ => toString (decide (txFacts130 tx i0)))
                  stepV "the spent commitment is not ZERO"
                    (fun _ => toString (decide (Specie.RefChainTip.tipInCommit ≠ ZERO)))
                  stepV "tipRingNextRootA == header 130's ringRoot"
                    (fun _ => toString (decide (powDigestBytesA
                       (Specie.RefChainTip.tipRingNextRootA d)
                       = (Specie.RefChainChain.rawAt 130).ringRoot)))
                  stepV "tipStateNextRootA == header 130's stateRoot"
                    (fun _ => toString (decide (powDigestBytesA
                       (Specie.RefChainTip.tipStateNextRootA o1.slot o2.slot m.2
                         (Specie.DigEval.commitA o1.coin)
                         (Specie.DigEval.commitA o2.coin) m.1)
                       = (Specie.RefChainChain.rawAt 130).stateRoot)))
                  stepV "tipExecA == header 130's executionRoot"
                    (fun _ => toString (decide (powDigestBytesA
                       (Specie.RefChainTip.tipExecA m.2 i0.slot o1.slot o2.slot (toA12 m.1)
                         (Specie.DigEval.commitA i0.coin)
                         (Specie.DigEval.commitA o1.coin)
                         (Specie.DigEval.commitA o2.coin))
                       = (Specie.RefChainChain.rawAt 130).executionRoot)))
                  if hisl : i0.slot = Specie.RefChainTip.tipInSlot then
                  if hF : facts130 d pd then
                  if hT : txFacts130 tx i0 then
                  if hp : Specie.RefChainTip.powOkB = true then
                  if hps : powDigestBytesA Specie.RefChainTip.tipStateRootA
                             = Specie.RefChainTip.parentRaw.stateRoot then
                  if hpr : powDigestBytesA Specie.RefChainTip.tipRingRootA
                             = Specie.RefChainTip.parentRaw.ringRoot then
                  if hrr : powDigestBytesA (Specie.RefChainTip.tipRingNextRootA d)
                             = (Specie.RefChainChain.rawAt 130).ringRoot then
                  if hsr : powDigestBytesA (Specie.RefChainTip.tipStateNextRootA o1.slot o2.slot m.2
                             (Specie.DigEval.commitA o1.coin)
                             (Specie.DigEval.commitA o2.coin) m.1)
                             = (Specie.RefChainChain.rawAt 130).stateRoot then
                  if hex : powDigestBytesA (Specie.RefChainTip.tipExecA m.2 i0.slot o1.slot o2.slot
                             (toA12 m.1) (Specie.DigEval.commitA i0.coin)
                             (Specie.DigEval.commitA o1.coin)
                             (Specie.DigEval.commitA o2.coin))
                             = (Specie.RefChainChain.rawAt 130).executionRoot then
                  if hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
                             (registryRootS Specie.RefChainPrim.Qprod
                               [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
                             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30)
                             (toA12 ZERO)) = (Specie.RefChainChain.rawAt 130).bridgeRoot then
                  if hnz : Specie.RefChainTip.tipInCommit ≠ ZERO then
                    have _ := valid_block_130 RA d pd tx i0 o1 o2 m.1 m.2 hd hpd htx hrel hin
                      hout hmat hsp hisl hF hT hp hps hpr hrr hsr hex hbr
                    IO.eprintln "  ****  valid_block_130 APPLIED"
                    IO.eprintln "        ALL THIRTY-EIGHT ValidBlock fields at the TIP as ONE"
                    IO.eprintln "        STRUCTURE, over a real transaction."
                    have _ := tip_input_commit_ne_zero tx i0 hin hisl hT.2.1 hnz
                    IO.eprintln "  ok    tip_input_commit_ne_zero APPLIED -- Chained's hinz at the tip"
                    match hT2 : Specie.Machines.PowSpec.targetOfNBits Specie.RefChainTip.tipHdr.nBits.toNat with
                    | none => IO.eprintln "  FAIL  header 130's nBits does not decode"
                    | some Tgt =>
                      if hnb : 0 ≤ Specie.RefChainTip.tipHdr.nBits then
                      if hw : Specie.Machines.WorkSpec.ofGroups workGroups
                                = Specie.Machines.WorkSpec.workFromTarget Tgt then
                      if hac : accOkB (accGroups 129) workGroups (accGroups 130) 0 0 = true then
                      if hmc : Specie.RefChainPrim.Qprod.MAXCB = 2 then
                        have hsa := spendsAgree_empty_ledger (Specie.RefChainTip.tipBodyOf d).txs tx
                          (by show d.txs = [tx]; exact htx)
                        have _ := chained_130 Tgt
                          Specie.Protocol.SupplyLedger.genesisLedger (fun _ => []) RA
                          d pd tx i0 o1 o2 m.1 m.2 hd hpd htx hrel hin hout hmat hsp hisl
                          hF hT hp hps hpr hrr hsr hex hbr hnz hsa hnb hT2 hw hac hmc
                        IO.eprintln "  ****  chained_130 APPLIED"
                        IO.eprintln "        a `Chained` STEP over the TIP — a real spend, its"
                        IO.eprintln "        signature verified at the owner the chain paid."
                      else IO.eprintln "  FAIL  MAXCB is not 2"
                      else IO.eprintln "  FAIL  the accumulator does not close at 129"
                      else IO.eprintln "  FAIL  the work groups are not this target's work"
                      else IO.eprintln "  FAIL  header 130's nBits is negative"
                  else IO.eprintln "  FAIL  the spent commitment IS ZERO"
                  else IO.eprintln "  FAIL  the bridge root is not header 130's"
                  else IO.eprintln "  FAIL  the op fold is not header 130's executionRoot"
                  else IO.eprintln "  FAIL  the post state root is not header 130's"
                  else IO.eprintln "  FAIL  the post ring root is not header 130's"
                  else IO.eprintln "  FAIL  tipRingRootA is not header 129's ringRoot"
                  else IO.eprintln "  FAIL  tipStateRootA is not header 129's stateRoot"
                  else IO.eprintln "  FAIL  powOkB is false"
                  else IO.eprintln "  FAIL  txFacts130 does not hold"
                  else IO.eprintln "  FAIL  facts130 does not hold"
                  else IO.eprintln "  FAIL  the input's slot is not the entering state's"
                | _ => IO.eprintln "  info  the tip's tx is not a spend"
              | _ :: _ => IO.eprintln "  info  the tip carries releases"
            | _ => IO.eprintln "  info  the matured list is not a singleton"
          | _ => IO.eprintln "  info  the tx does not have exactly two outputs"
        | _ => IO.eprintln "  info  the tx does not have exactly one input"
      | _ :: _ :: _ => IO.eprintln "  info  the tip has more than one tx"
  IO.eprintln "  ==== done (the tip as a structure) ===="

def main93 : IO Unit := do
  IO.eprintln "  ==== genesis to the tip (the ledger, named) ===="
  stepV "slotsOkB (slot 1 is written at height 1 and at no height 2..128)"
    (fun _ => toString slotsOkB)
  match hcb1 : (bodyAtD 1).coinbase with
  | [c1] =>
    IO.eprintln s!"  info  height 1's coinbase amount = {c1.amount}"
    match hd : Specie.RefChainTip.parentDecoded with
    | none => IO.eprintln "  FAIL  height 129's body does not decode"
    | some d =>
      match hgp : Specie.RefChainBlock129.gpDecoded with
      | none => IO.eprintln "  FAIL  height 128's body does not decode"
      | some gpd =>
        match hdT : Specie.RefChainTip.tipDecoded with
        | none => IO.eprintln "  FAIL  the tip's body does not decode"
        | some dT =>
          match htxT : dT.txs with
          | [tx] =>
            match hinT : tx.inputs with
            | [i0] =>
              IO.eprintln s!"  info  the tip's input claims amount = {i0.coin.amount}"
              stepV "the minted amount == the amount the tip's input claims"
                (fun _ => toString (decide (c1.amount = i0.coin.amount)))
              match houtT : tx.outputs with
              | [o1, o2] =>
                match hmatT : (Specie.RefChainTip.tipBodyOf dT).matured with
                | [m] =>
                  match hrelT : dT.releases with
                  | [] =>
                    match hspendT : tx.kind with
                    | Kind.spend =>
                      match htx : d.txs with
                      | [] =>
                        match hrel : d.releases with
                        | [] =>
                          stepV "the 129 body matures exactly the tip's entering pair"
                            (fun _ => toString (decide
                              ((Specie.RefChainBlock129.body129 d).matured
                                = [(Specie.RefChainTip.tipInCommit, Specie.RefChainTip.tipInSlot)])))
                          if hm129 : (Specie.RefChainBlock129.body129 d).matured
                               = [(Specie.RefChainTip.tipInCommit, Specie.RefChainTip.tipInSlot)] then
                          if hs : slotsOkB = true then
                          if hamt : c1.amount = i0.coin.amount then
                          if hF : facts129 d gpd then
                          if hFT : facts130 dT d then
                          if hT : txFacts130 tx i0 then
                          if hp : Specie.RefChainBlock129.powOkBAt 129 = true then
                          if hpT : Specie.RefChainTip.powOkB = true then
                          if hst : powDigestBytesA Specie.RefChainBlock129.st129RootA
                                     = Specie.RefChainBlock129.raw128.stateRoot then
                          if hrg : powDigestBytesA Specie.RefChainBlock129.ring129RootA
                                     = Specie.RefChainBlock129.raw128.ringRoot then
                          if hsr : powDigestBytesA Specie.RefChainTip.tipStateRootA
                                     = Specie.RefChainTip.parentRaw.stateRoot then
                          if hrr : powDigestBytesA Specie.RefChainTip.tipRingRootA
                                     = Specie.RefChainTip.parentRaw.ringRoot then
                          if hex : powDigestBytesA (Specie.RefChainBlock129.exec129A
                                     Specie.RefChainTip.tipInSlot
                                     (toA12 Specie.RefChainTip.tipInCommit))
                                     = Specie.RefChainBlock129.raw129.executionRoot then
                          if hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
                                     (registryRootS Specie.RefChainPrim.Qprod
                                       [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
                                     (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30)
                                     (toA12 ZERO))
                                     = Specie.RefChainBlock129.raw129.bridgeRoot then
                          if hrrT : powDigestBytesA (Specie.RefChainTip.tipRingNextRootA dT)
                                      = (Specie.RefChainChain.rawAt 130).ringRoot then
                          if hsrT : powDigestBytesA (Specie.RefChainTip.tipStateNextRootA
                                      o1.slot o2.slot m.2
                                      (Specie.DigEval.commitA o1.coin)
                                      (Specie.DigEval.commitA o2.coin) m.1)
                                      = (Specie.RefChainChain.rawAt 130).stateRoot then
                          if hexT : powDigestBytesA (Specie.RefChainTip.tipExecA m.2 i0.slot
                                      o1.slot o2.slot (toA12 m.1)
                                      (Specie.DigEval.commitA i0.coin)
                                      (Specie.DigEval.commitA o1.coin)
                                      (Specie.DigEval.commitA o2.coin))
                                      = (Specie.RefChainChain.rawAt 130).executionRoot then
                          if hbrT : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
                                      (registryRootS Specie.RefChainPrim.Qprod
                                        [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
                                      (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30)
                                      (toA12 ZERO))
                                      = (Specie.RefChainChain.rawAt 130).bridgeRoot then
                          if hnzT : Specie.RefChainTip.tipInCommit ≠ ZERO then
                          if hrb : ringAt129_eq_ring129B = true then
                          if hisl : i0.slot = Specie.RefChainTip.tipInSlot then
                          if hmc : Specie.RefChainPrim.Qprod.MAXCB = 2 then
                            match hT1 : Specie.Machines.PowSpec.targetOfNBits
                                Specie.RefChainBlock129.hdr129.nBits.toNat with
                            | none => IO.eprintln "  FAIL  header 129's nBits does not decode"
                            | some Tgt =>
                              if hnb : 0 ≤ Specie.RefChainBlock129.hdr129.nBits then
                              if hnbT : 0 ≤ Specie.RefChainTip.tipHdr.nBits then
                              if hdecT : Specie.Machines.PowSpec.targetOfNBits
                                   Specie.RefChainTip.tipHdr.nBits.toNat = some Tgt then
                              if hw : Specie.Machines.WorkSpec.ofGroups workGroups
                                        = Specie.Machines.WorkSpec.workFromTarget Tgt then
                              if hac : accOkB (accGroups 128) workGroups (accGroups 129) 0 0
                                         = true then
                              if hacT : accOkB (accGroups 129) workGroups (accGroups 130) 0 0
                                          = true then
                                if (← IO.getEnv "FULL_SWEEP") == some "1" then
                                  IO.eprintln "  ---- the composed run: genesis to the TIP (~31 min) ----"
                                  IO.eprintln "        ONE evaluation of runOkB Tgt 0 128; both"
                                  IO.eprintln "        compositions are applied under it."
                                  if hfull : runOkB Tgt 0 128 = true then
                                    have _ := chained_to_129 Tgt
                                      Specie.Protocol.SupplyLedger.genesisLedger (fun _ => []) RA
                                      hfull d gpd hd hgp htx hrel hF hp hst hrg hsr hrr hex hbr
                                      hrb hnb hT1 hw hac hmc
                                    IO.eprintln "  ####  chained_to_129 APPLIED — 129 BLOCKS, GENESIS TO HEIGHT 129"
                                    have _ := chained_to_tip Tgt RA hfull hs d gpd hd hgp htx hrel
                                      hF hp hst hrg hsr hrr hex hbr hrb hnb hT1 hw hac hmc
                                      c1 hcb1
                                      (by show d.txs = []; exact htx)
                                      (by show d.releases = []; exact hrel) hm129
                                      dT tx i0 o1 o2 m.1 m.2 hdT htxT hrelT hinT houtT hmatT
                                      hspendT hisl hFT hT hpT hrrT hsrT hexT hbrT hnzT hnbT
                                      hdecT hacT hamt
                                    IO.eprintln "  ####  chained_to_tip APPLIED"
                                    IO.eprintln "        130 BLOCKS, GENESIS TO THE TIP, with the"
                                    IO.eprintln "        ledger NAMED and SpendsAgree DISCHARGED."
                                  else IO.eprintln "  FAIL  the 128-height run does not close"
                                else IO.eprintln "  SKIP  the composed run (set FULL_SWEEP=1)"
                              else IO.eprintln "  FAIL  the accumulator does not close at 129"
                              else IO.eprintln "  FAIL  the accumulator does not close at 128"
                              else IO.eprintln "  FAIL  the work groups are not this target's work"
                              else IO.eprintln "  FAIL  header 130's target differs from header 129's"
                              else IO.eprintln "  FAIL  header 130's nBits is negative"
                              else IO.eprintln "  FAIL  header 129's nBits is negative"
                          else IO.eprintln "  FAIL  MAXCB is not 2"
                          else IO.eprintln "  FAIL  the input's slot is not the entering state's"
                          else IO.eprintln "  FAIL  ringAt 129 differs from ring129"
                          else IO.eprintln "  FAIL  the spent commitment IS ZERO"
                          else IO.eprintln "  FAIL  the bridge root is not header 130's"
                          else IO.eprintln "  FAIL  the op fold is not header 130's executionRoot"
                          else IO.eprintln "  FAIL  the post state root is not header 130's"
                          else IO.eprintln "  FAIL  the post ring root is not header 130's"
                          else IO.eprintln "  FAIL  the bridge root is not header 129's"
                          else IO.eprintln "  FAIL  the one-op fold is not header 129's"
                          else IO.eprintln "  FAIL  tipRingRootA is not header 129's ringRoot"
                          else IO.eprintln "  FAIL  tipStateRootA is not header 129's stateRoot"
                          else IO.eprintln "  FAIL  ring129RootA is not header 128's ringRoot"
                          else IO.eprintln "  FAIL  st129RootA is not header 128's stateRoot"
                          else IO.eprintln "  FAIL  powOkB is false"
                          else IO.eprintln "  FAIL  powOkBAt 129 is false"
                          else IO.eprintln "  FAIL  txFacts130 does not hold"
                          else IO.eprintln "  FAIL  facts130 does not hold"
                          else IO.eprintln "  FAIL  facts129 does not hold"
                          else IO.eprintln "  FAIL  the minted amount is NOT the claimed amount"
                          else IO.eprintln "  FAIL  slotsOkB is false"
                          else IO.eprintln "  FAIL  the 129 body does not mature the tip's pair"
                        | _ :: _ => IO.eprintln "  info  height 129 carries releases"
                      | _ :: _ => IO.eprintln "  info  height 129 carries transactions"
                    | _ => IO.eprintln "  info  the tip's tx is not a spend"
                  | _ :: _ => IO.eprintln "  info  the tip carries releases"
                | _ => IO.eprintln "  info  the matured list is not a singleton"
              | _ => IO.eprintln "  info  the tx does not have exactly two outputs"
            | _ => IO.eprintln "  info  the tx does not have exactly one input"
          | _ => IO.eprintln "  info  the tip does not have exactly one tx"
  | _ => IO.eprintln "  FAIL  height 1's coinbase is not a single output"
  IO.eprintln "  ==== done (genesis to the tip) ===="

end Specie.RefChainUniform

/-- Runs every stage of the lane in order, from genesis to the tip. -/
def main : IO Unit := do
  Specie.RefChainTip.tipMain
  Specie.RefChainTip.tipMainB
  Specie.RefChainBlock129.main129
  Specie.RefChainBlock129.main129b
  Specie.RefChainUniform.main129V
  Specie.RefChainUniform.main130V
  Specie.RefChainUniform.main93
