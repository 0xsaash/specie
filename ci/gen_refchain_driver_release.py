#!/usr/bin/env python3
"""Generate the Lean driver ci/lean/refchain_tip_driver_release.lean (release-tip scenario).

Scenario: block 130 is a v3 BRIDGE_REGISTER (second signing identity, real wrap-VK commitment),
block 131 a v2 BRIDGE_LOCK of its output, and block 132 (the tip) one op-4 BRIDGE_RELEASE. The
driver is the lock-scenario driver (ci/lean/refchain_tip_driver_lock.lean) renamed onto the
release modules; blocks 130 and 131 are parents whose completeness claims are not carried, and
completeness is proven at 132. The release evidence is written into main93's innermost scope:
  * the decoded release against the exporter's record, the derived salt and released coin
    commitment, roots before and after, the reserve decrement by exactly net + fee, the witness
    and payload checks;
  * valid_block_132, chained_132, completeness_132 and the genesis-to-132 chained_to_tip run;
  * REJECTS controls on the release tail (perturbed amount, bad gross, over-reserve, replayed
    nullifier, perturbed salt, release before registry or lock, leaf index, bounds, height rule).
ReleaseAccepted is instantiated with a trivial predicate: the theorems take it abstractly, so
nothing here shows the production verifier accepts the release.
Usage: gen_refchain_driver_release.py [repo_root]
"""
import pathlib, re, sys



R = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[1]
d = (R / "ci/lean/refchain_tip_driver_lock.lean").read_text()


def one(s, old, new, label, n=1):
    assert s.count(old) == n, (label, old[:80], "expected", n, "found", s.count(old))
    return s.replace(old, new)


d = d.split("\n", 1)[1]
d = re.sub(r"\bSpecie\.RefChain131Lock\b", "Specie.RefChain132Release", d)
d = re.sub(r"\bSpecie\.RefChainLock\b", "Specie.RefChainRelease", d)
d = re.sub(r"\bSpecie\.RefChainBlock130Lock\b", "Specie.RefChainBlock130Release", d)
d = re.sub(r"\bSpecie\.RefChainTipLock\b", "Specie.RefChainBlock131Release", d)
d = re.sub(r"\bSpecie\.RefChainUniformLock\b", "Specie.RefChainUniformRelease", d)
n_before = len(re.findall(r"RefChain132Release\.(?:grandparent|parent|tip)BodyBytes", d))
d = re.sub(r"RefChain132Release\.(grandparent|parent|tip)BodyBytes",
           lambda m: {"grandparent": "RefChain132Release.body129Bytes", "parent": "RefChain132Release.grandparentBodyBytes", "tip": "RefChain132Release.parentBodyBytes"}[m.group(1)], d)
assert n_before >= 6, n_before
d = one(d, "def RA : Specie.Machines.BridgeModel.BridgeM → Release → Prop :=\n  Specie.Machines.BridgeModel.ReleaseAcceptedM Specie.RefChainPrim.Qprod Specie.RefChainPrim.H (fun _ _ => True)\n",
        "/-- `ReleaseAccepted` is an ABSTRACT parameter of every instance theorem; the driver instantiates it with the trivial predicate. THIS SHOWS NOTHING ABOUT THE PRODUCTION VERIFIER: that the\n    release is accepted is the Rust side's `accept_release_stateless` result (`Foldable`), asserted by `prover/fold/specie-fold/tests/tier1_chain_release_produce.rs`. -/\ndef RA : Specie.Machines.BridgeModel.BridgeM → Release → Prop := fun _ _ => True\n", "RA")

a0 = d.index("                                                            -- the completeness theorem at the tip\n")
b0 = d.index("                                                            -- Chained at the tip, over the one coin the ledger holds at the spent slot\n")
d = d[:a0] + d[b0:]
assert "RefChainCompleteTipLock" not in d

fs0 = d.index('                                                                              if (← IO.getEnv "FULL_SWEEP") == some "1" then\n')
fs1 = d.index('                                                                              else IO.eprintln "  SKIP  the composed run (set FULL_SWEEP=1)"\n') \
    + len('                                                                              else IO.eprintln "  SKIP  the composed run (set FULL_SWEEP=1)"\n')
FS = d[fs0:fs1]
IND0 = " " * 78
assert FS.startswith(IND0 + "if (←")
FS = one(FS, "hdecT hacT hamt hggp hg129 hg130\n", "hdecT hacT hamt hggp hg129 hg130\n", "tmp") if False else FS
old_tail = "                                                                                    hneL hBL FL TL LF hpowL hrrL hsrL hexL hbrL hamtL hnbL hdecL haccL hg131\n"
new_tail = old_tail + "                                                                                    dR r m2.1 m2.2 nfk hdR htxR hrelR hmatR hnfkR hBR hRAR FR hamtR hhR hpowR hrrR hsrR hexR hbrR hrelcR hnbR hdecR haccR hg132\n"
FS = one(FS, old_tail, new_tail, "chained_to_tip call")
FS = FS.replace("132 BLOCKS (heights 0..131), GENESIS TO THE TIP, with the", "133 BLOCKS (heights 0..132), GENESIS TO THE TIP (a RELEASE), with the")

B3, B5, T5, U5, C5 = "Specie.RefChainBlock130Release", "Specie.RefChainBlock131Release", "Specie.RefChainTipRelease", "Specie.RefChainUniformRelease", "Specie.RefChain132Release"
Q = "Specie.RefChainPrim.Qprod"
HR = "Specie.RefChainReleaseParse.Hrel Specie.RefChainPrim.Qprod"
RB = f"{T5}.tipBodyOf ({B5}.tipRingNext ({B3}.tipRingNext dT) dL) dR"
RAW = "Specie.RefChainRelease.rawAt"
ROCC = f"({T5}.tipRelOcc cid p a r nfk)"
LOCK = f"({B5}.tipLockOcc cid p a)"
SENT = "[(0, Specie.Machines.BridgeModel.sentinelNLeaf)]"
WL, NL, AN = f"{B3}.wordList", f"{B3}.natList", f"{B3}.arrNats"
RELROOT = f"(bridgeRootA {Q} (registryRootS {Q} {ROCC}.1 30) (nullifierRootS {ROCC}.2 30) ({T5}.tipRelDigestA r))"
LOCKROOT = f"(bridgeRootA {Q} (registryRootS {Q} {LOCK} 30) (nullifierRootS {SENT} 30) ({B5}.tipLockDigestA a (Specie.DigEval.mintCommitA {Q} o)))"
RCA = f"({T5}.relCommitA r.net r.dest (toA12 r.nf))"
STATEA = f"({T5}.tipStateNextRootA m.2 oc.slot mM.2 m2.2 r.slot m.1 (Specie.DigEval.commitA oc.coin) mM.1 m2.1 {RCA})"
EXECA = f"({T5}.tipExecA m2.2 r.slot r.gross.toNat (toA12 m2.1) {RCA} (toA12 r.nf))"
RINGA = f"({T5}.tipRingNextRootA ({B5}.tipRingNext ({B3}.tipRingNext dT) dL) dR)"
TXR = "Specie.RefChainTipRelease"


def dig(x):
    return f"decide (powDigestBytesA {x} = ({RAW} 132).{{F}})"


def stepl(name, expr):
    return ("s", name, expr)


STEPS = []
S = STEPS.append
S(("m", "match hdR : " + T5 + ".tipDecoded with", "| some dR =>", "  FAIL  the release tip's body does not decode"))
S(("m", "match htxR : dR.txs with", "| [] =>", "  FAIL  the release tip carries a transaction"))
S(("m", "match hrelR : dR.releases with", "| [r] =>", "  FAIL  the release tip does not carry exactly one release"))
S(("m", f"match hmatR : ({RB}).matured with", "| [m2] =>", "  FAIL  the release tip does not mature exactly one coin"))
S(("l", "let nfk := Specie.DigEval.wordOfK (nfKeyA Specie.RefChainPrim.Qprod r.chain r.nf)"))
S(("l", f"have hnfkR : nfk = Specie.Machines.BridgeModel.nfKey {Q} ({HR}) r.chain r.nf := {T5}.nfk_eq r.chain r.nf"))
S(("l", 'IO.eprintln "  ==== the RELEASE tip as a STRUCTURE (132), over block 131 ===="'))
E = [
 ("the decoded release chain_id == the exporter's release chain_id", f"decide ({WL} r.chain = {NL} {C5}.rel_chain_id)"),
 ("the decoded release net == the exporter's net, and the gross matches the exporter and equals net plus its priced release fee", f"decide (r.net = ({C5}.rel_net : Int) ∧ r.gross = ({C5}.rel_gross : Int) ∧ r.net + releaseFee {Q} ({HR}) 132 r.gross = r.gross)"),
 ("the decoded release dest == the exporter's", f"decide ({WL} r.dest = {NL} {C5}.rel_dest)"),
 ("the decoded release nf == the exporter's", f"decide ({WL} r.nf = {NL} {C5}.rel_nf)"),
 ("the decoded release slot (the placement slot idx) == the exporter's idx; the op-4 leaf's tx index is 0 (no ordinary tx), as the exporter's", f"decide (r.slot = {C5}.rel_idx ∧ dR.txs.length = {C5}.rel_tx_index ∧ {C5}.rel_op_type = 4)"),
 ("the derived salt (Array h2(nf, [DOM_BRIDGE_SALT, 0^11])) limbs == the exporter's derived_salt", f"{AN} ({T5}.relSaltA (toA12 r.nf)) == {C5}.rel_derived_salt"),
 ("the released coin's commitment (Array) limbs == the exporter's coin", f"{AN} {RCA} == {C5}.rel_coin"),
 ("the registry root BEFORE the release (block 131's lock, Array) limbs == the exporter's release registry_root_before", f"{AN} (registryRootS {Q} {LOCK} 30) == {C5}.rel_registry_root_before"),
 ("the registry root AFTER the release (the entry debited by the gross, Array) limbs == the exporter's release registry_root_after", f"{AN} (registryRootS {Q} {ROCC}.1 30) == {C5}.rel_registry_root_after"),
 ("the nullifier root BEFORE the release (the sentinel alone, Array) limbs == the exporter's release nullifier_root_before", f"{AN} (nullifierRootS {SENT} 30) == {C5}.rel_nullifier_root_before"),
 ("the nullifier root AFTER the release (the key spliced in, Array) limbs == the exporter's release nullifier_root_after", f"{AN} (nullifierRootS {ROCC}.2 30) == {C5}.rel_nullifier_root_after"),
 ("the nullifier root MOVED: after != before", f"decide (¬ ({AN} (nullifierRootS {ROCC}.2 30) = {AN} (nullifierRootS {SENT} 30)))"),
 ("the release's bridge-op digest (the op-4 leaf, Array) limbs == the exporter's release bridge_op_digest", f"{AN} ({T5}.tipRelDigestA r) == {C5}.rel_bridge_op_digest"),
 ("the bridge root BEFORE the release (Array) limbs == the exporter's release bridge_root_before", f"{AN} {LOCKROOT} == {C5}.rel_bridge_root_before"),
 ("the bridge root AFTER the release (Array) limbs == the exporter's release bridge_root_after", f"{AN} {RELROOT} == {C5}.rel_bridge_root_after"),
 ("the reserve fell by exactly the GROSS (exporter: reserve_before - reserve_after == the decoded gross)", f"decide (({C5}.rel_reserve_before : Int) - ({C5}.rel_reserve_after : Int) = r.gross)"),
 ("the registered chain's entry carries reserve a_lock before and a_lock - gross after (slot 1 of the two registries)",
  f"decide ((Specie.Block.BridgeFinite.regOf {LOCK} 1).map (fun e => e.balance) = some a ∧ (Specie.Block.BridgeFinite.regOf {ROCC}.1 1).map (fun e => e.balance) = some (a - r.gross) ∧ a = ({C5}.rel_reserve_before : Int))"),
 ("the release's chain id IS block 130's registered chain id", "decide (r.chain = cid)"),
 ("the release phase succeeds (the one executed Boolean Specie.Protocol.ValidBlock.bridge rests on: Specie.Block.BridgeExec.runBlockReleases yields Some)", f"{T5}.tipRelB cid p a r nfk"),
 ("the post-release bridge root == header 132's bridgeRoot", f"decide (powDigestBytesA {RELROOT} = ({RAW} 132).bridgeRoot)"),
 ("the bridge root moved: header 132's bridgeRoot != header 131's", f"decide (({RAW} 132).bridgeRoot ≠ ({RAW} 131).bridgeRoot)"),
 ("the post-release state root == header 132's stateRoot", f"decide (powDigestBytesA {STATEA} = ({RAW} 132).stateRoot)"),
 ("the op fold (matured insert, op-4 release leaf) == header 132's executionRoot", f"decide (powDigestBytesA {EXECA} = ({RAW} 132).executionRoot)"),
 ("the post-release ring root == header 132's ringRoot", f"decide (powDigestBytesA {RINGA} = ({RAW} 132).ringRoot)"),
 ("the payload root over the decoded body (coinbase leaf, release leaf with sha256(witness)) == header 132's payloadRoot", f"decide (Specie.Block.PowHeaderRel.digestWord ({RAW} 132).payloadRoot = ({HR}).payloadRoot {T5}.tipWords)"),
 ("payloadLen of the release body == 13 + 56 + 152 (the 152-per-release term is LIVE)", f"decide (({HR}).payloadLen {T5}.tipWords = 13 + 56 + 152)"),
 ("payloadBytes exceeds the witness (proof + release VK), so the witness is IN the payload, and is within MAX_PAYLOAD", f"match dR.witnesses with | [w] => decide (w.proofBytes.length + w.vkBytes.length < ({HR}).payloadBytes {T5}.tipWords ∧ ({HR}).payloadBytes {T5}.tipWords ≤ {Q}.MAX_PAYLOAD) | _ => false"),
 ("the coinbase pays emission(132) plus the priced release fee: the release's fee is the coinbase's third component (exporter: coinbase_fee_component)", f"decide ({T5}.cbEmissionProp ({RB}) ∧ ({C5}.rel_coinbase_fee_component : Int) = releaseFee {Q} ({HR}) 132 r.gross ∧ ({RB}).releases.length = 1)"),
 ("the witness's lengths (proof, release VK) == the exporter's", f"match dR.witnesses with | [w] => decide (w.proofBytes.length = {C5}.rel_witness_proof_bytes ∧ w.vkBytes.length = {C5}.rel_witness_vk_bytes) | _ => false"),
 ("the witness's five registration words ARE block 130's registered params, and their chain-id fold IS the release's chain id",
  f"match dR.witnesses with | [w] => decide ({WL} w.paramWords.burnContract = {WL} p.burnContract ∧ {WL} w.paramWords.anchorGenesis = {WL} p.anchorGenesis ∧ {WL} w.paramWords.recoveryRule = {WL} p.recoveryRule ∧ {WL} w.paramWords.releaseVkCommit = {WL} p.releaseVkCommit ∧ {WL} w.paramWords.config = {WL} p.config ∧ r.chain = Specie.DigEval.wordOfK (Specie.DigEval.chainIdFoldA {Q} w.paramWords)) | _ => false"),
 ("the witness's release_vk_commit word == the exporter's release record's == block 130's REGISTERED release_vk_commit (the real wrap-VK commitment)",
  f"match dR.witnesses with | [w] => decide ({WL} w.paramWords.releaseVkCommit = {NL} {C5}.rel_release_vk_commit ∧ {NL} {C5}.rel_release_vk_commit = {NL} {C5}.reg_release_vk_commit) | _ => false"),
]
for n, e in E:
    S(("s", n, e))
PERT = "(fun i : Fin 12 => if i.val = 0 then {w} i + 1 else {w} i)"
rgross = "{ r with gross := r.gross + 1 }"
RCA_N = f"({T5}.relCommitA (r.net + 1) r.dest (toA12 r.nf))"
STATE_N = f"({T5}.tipStateNextRootA m.2 oc.slot mM.2 m2.2 r.slot m.1 (Specie.DigEval.commitA oc.coin) mM.1 m2.1 {RCA_N})"
EXEC_N = f"({T5}.tipExecA m2.2 r.slot r.gross.toNat (toA12 m2.1) {RCA_N} (toA12 r.nf))"
RCA_B = f"(Specie.DigEval.pzA (Specie.DigEval.pzA (toA12 (amountWord r.net)) (toA12 r.dest)) (Specie.DigEval.pzA (toA12 r.nf) (Specie.BridgeEval.limb0A (Specie.RefChainPrim.DOM_BRIDGE_SALT + 1))))"
STATE_B = f"({T5}.tipStateNextRootA m.2 oc.slot mM.2 m2.2 r.slot m.1 (Specie.DigEval.commitA oc.coin) mM.1 m2.1 {RCA_B})"
RCA_S = f"({T5}.relCommitA r.net r.dest (toA12 r.nf))"
STATE_S = f"({T5}.tipStateNextRootA m.2 oc.slot mM.2 m2.2 (r.slot + 1) m.1 (Specie.DigEval.commitA oc.coin) mM.1 m2.1 {RCA_S})"
EXEC_S = f"({T5}.tipExecA m2.2 (r.slot + 1) r.gross.toNat (toA12 m2.1) {RCA_S} (toA12 r.nf))"
nf2 = PERT.format(w="r.nf")
nfk2 = f"(Specie.DigEval.wordOfK (nfKeyA {Q} r.chain {nf2}))"
r_nf2 = f"{{ r with nf := {nf2} }}"
ROCC_NF = f"({T5}.tipRelOcc cid p a {r_nf2} {nfk2})"
RELROOT_NF = f"(bridgeRootA {Q} (registryRootS {Q} {ROCC_NF}.1 30) (nullifierRootS {ROCC_NF}.2 30) ({T5}.tipRelDigestA {r_nf2}))"
PAYR = f"({HR}).payloadRoot"
CTRL = [
 ("REJECTS a perturbed release amount in the released coin's commitment (net + 1: the state root is not header 132's)", f"decide (¬ (powDigestBytesA {STATE_N} = ({RAW} 132).stateRoot))"),
 ("REJECTS a perturbed release amount in the op table (the op-4 leaf at net + 1 does not give header 132's executionRoot)", f"decide (¬ (powDigestBytesA {EXEC_N} = ({RAW} 132).executionRoot))"),
 ("REJECTS a perturbed release amount in the PAYLOAD (the release leaf at gross + 1 does not give header 132's payloadRoot)",
  f"decide (¬ (Specie.Block.PowHeaderRel.digestWord ({RAW} 132).payloadRoot = Specie.CV2.payloadRootOf Specie.RefChainReleaseParse.leafEncRel (Specie.CV2.Inst.mthOf Specie.RefChainPrim.embW) {{ dR with releases := [{rgross}] }}))"),
 ("REJECTS a perturbed release destination in the PAYLOAD (the release leaf's dest word)",
  f"decide (¬ (Specie.Block.PowHeaderRel.digestWord ({RAW} 132).payloadRoot = Specie.CV2.payloadRootOf Specie.RefChainReleaseParse.leafEncRel (Specie.CV2.Inst.mthOf Specie.RefChainPrim.embW) {{ dR with releases := [{{ r with dest := {PERT.format(w='r.dest')} }}] }}))"),
 ("REJECTS a release whose slot (the leaf's idx) is perturbed in the PAYLOAD (idx + 1 does not give header 132's payloadRoot)",
  f"decide (¬ (Specie.Block.PowHeaderRel.digestWord ({RAW} 132).payloadRoot = Specie.CV2.payloadRootOf Specie.RefChainReleaseParse.leafEncRel (Specie.CV2.Inst.mthOf Specie.RefChainPrim.embW) {{ dR with releases := [{{ r with slot := r.slot + 1 }}] }}))"),
 ("REJECTS a release whose slot (the released coin's index) is perturbed in the state root (idx + 1 does not give header 132's stateRoot)", f"decide (¬ (powDigestBytesA {STATE_S} = ({RAW} 132).stateRoot))"),
 ("REJECTS a release whose slot is perturbed in the op table (the op-4 leaf's slot at idx + 1 does not give header 132's executionRoot)", f"decide (¬ (powDigestBytesA {EXEC_S} = ({RAW} 132).executionRoot))"),
 ("REJECTS a perturbed release salt (a coin salted under another domain tag does not give header 132's stateRoot)", f"decide (¬ (powDigestBytesA {STATE_B} = ({RAW} 132).stateRoot))"),
 ("REJECTS a reserve debit one unit above the recorded gross",
  f"decide (¬ ({AN} (registryRootS {Q} ((1, ⟨cid, p.anchorGenesis, 0, a - (r.gross + 1), Specie.Machines.BridgeModel.sentinelEntry.nextIndex, Specie.Machines.BridgeModel.sentinelEntry.nextValue⟩) :: {LOCK}) 30) = {C5}.rel_registry_root_after))"),
 ("REJECTS a release debited by the NET only (a debit of net does not give the exporter's registry_root_after: the fee is part of the gross)",
  f"decide (¬ ({AN} (registryRootS {Q} ((1, ⟨cid, p.anchorGenesis, 0, a - r.net, Specie.Machines.BridgeModel.sentinelEntry.nextIndex, Specie.Machines.BridgeModel.sentinelEntry.nextValue⟩) :: {LOCK}) 30) = {C5}.rel_registry_root_after))"),
 ("REJECTS a gross release above the funded reserve", f"decide ({T5}.tipRelB cid p a {{ r with gross := a + 1 }} nfk = false)"),
 ("REJECTS a gross release two units above the funded reserve", f"decide ({T5}.tipRelB cid p a {{ r with gross := a + 2 }} nfk = false)"),
 ("REJECTS a REPLAYED nullifier: the same release TWICE in one block (the second splice finds the key present, the run fails)",
  f"decide ((Specie.Block.BridgeExec.runBlockReleases {Q} [(r, {T5}.tipRelWit cid p a nfk), (r, {T5}.tipRelWit cid p a nfk)] {LOCK} {SENT}).isSome = false)"),
 ("REJECTS a REPLAYED nullifier against the POST-release nullifier tree (a later block releasing the same burn: the key is already present)",
  f"decide ((Specie.Block.BridgeExec.runBlockReleases {Q} [(r, {T5}.tipRelWit cid p a nfk)] {ROCC}.1 {ROCC}.2).isSome = false)"),
 ("the control is not vacuous: the SAME single release is accepted against the registry the exporter recorded", f"decide ((Specie.Block.BridgeExec.runBlockReleases {Q} [(r, {T5}.tipRelWit cid p a nfk)] {LOCK} {SENT}).isSome = true)"),
 ("REJECTS a release BEFORE the registry exists (the registry before block 130's registration: no entry for the chain)",
  f"decide ((Specie.Block.BridgeExec.runBlockReleases {Q} [(r, {T5}.tipRelWit cid p a nfk)] [(0, Specie.Machines.BridgeModel.sentinelEntry)] {SENT}).isSome = false)"),
 ("REJECTS a release BEFORE the lock funded the reserve (block 130's registry: reserve 0, the gross is above it)",
  f"decide ((Specie.Block.BridgeExec.runBlockReleases {Q} [(r, {T5}.tipRelWit cid p a nfk)] ({B3}.tipRegOcc cid p) {SENT}).isSome = false)"),
 ("REJECTS a release under another chain id (the chain is not registered: the release phase fails)", f"decide ({T5}.tipRelB cid p a {{ r with chain := {PERT.format(w='r.chain')} }} nfk = false)"),
 ("REJECTS a perturbed release nullifier in header 132's bridgeRoot (the key and the digest of another nf do not give the header's field)", f"decide (¬ (powDigestBytesA {RELROOT_NF} = ({RAW} 132).bridgeRoot))"),
 ("REJECTS the unchanged block-131 bridge root as header 132's bridgeRoot", f"decide (¬ (powDigestBytesA {LOCKROOT} = ({RAW} 132).bridgeRoot))"),
 ("REJECTS the unchanged block-131 state root as header 132's stateRoot", f"decide (¬ (powDigestBytesA ({B5}.tipStateNextRootA m.2 oc.slot mM.2 m.1 (Specie.DigEval.commitA oc.coin) mM.1) = ({RAW} 132).stateRoot))"),
 ("REJECTS a release amount below FLOOR", f"decide (¬ {T5}.relAmtProp {{ r with net := {Q}.FLOOR - 1 }})"),
 ("REJECTS a release above MAX_RELEASE_AMOUNT", f"decide (¬ {T5}.relAmtProp {{ r with gross := {Q}.MAX_RELEASE_AMOUNT + 1 }})"),
 ("accepts the minimum net and maximum gross", f"decide ({T5}.relAmtProp {{ r with net := {Q}.FLOOR, gross := 21016 }} ∧ {T5}.relAmtProp {{ r with gross := {Q}.MAX_RELEASE_AMOUNT, net := {Q}.MAX_RELEASE_AMOUNT - releaseFee {Q} (Specie.RefChainReleaseParse.Hrel {Q}) 132 {Q}.MAX_RELEASE_AMOUNT }})"),
 ("REJECTS a release at a height at or below AGG_LAG (ReleaseAtRampHeight: height 6 is not above the aggregate lag)", f"decide (¬ ({Q}.AGG_LAG < (Specie.RefChainRelease.hdrOf 6).height))"),
 ("the decoder gates are PER KIND: the spend gate, block 131's lock gate and block 130's register gate are all FALSE of the release body, the release gate is true",
  f"decide (Specie.Block.GatedDecode.bodyGateB ({RB}) = false ∧ {B5}.bodyGateLockB ({RB}) = false ∧ {B3}.bodyGateRegB ({RB}) = false ∧ {T5}.bodyGateRelB ({RB}) = true)"),
 ("REJECTS a release body whose nullifier is non-canonical (the release gate goes false)", f"decide ({T5}.bodyGateRelB {{ ({RB}) with releases := [{{ r with nf := fun _ => 2130706433 }}] }} = false)"),
 ("REJECTS a release body whose slot is not below CAPACITY (the release gate goes false)", f"decide ({T5}.bodyGateRelB {{ ({RB}) with releases := [{{ r with slot := 1073741824 }}] }} = false)"),
 ("the release's commitment is not the sentinel (Array: its 48 bytes are not all zero)", f"decide (powDigestBytesA {RCA} ≠ List.replicate 48 0)"),
]
for n, e in CTRL:
    S(("s", n, e))
CF = "Specie.RefChainCompleteTipRelease.completeFacts132F5"
S(("s", "completeFacts132F5 (the facts completeness_132F5 assumes about the decoded blocks)", f"decide ({CF} dR dL dT r m2.1 m2.2 mM.1 m.1)"))
S(("s", "coinsCheckB (heights 1..129: one coinbase, its push is the exported commitment, its coin is canonical)", "Specie.RefChainCompleteTip.coinsCheckB"))
S(("s", "ringAt131_eq_nextB (the recursive ring at 131 IS block 130's tipRingNext, all 128 slots)", "Specie.RefChainCompleteTipRelease.ringAt131_eq_nextB dT"))
for n, e in [
    ("completeFacts132F5 REJECTS a non-canonical release nullifier", f"decide (¬ {CF} dR dL dT {{ r with nf := fun _ => 2130706433 }} m2.1 m2.2 mM.1 m.1)"),
    ("completeFacts132F5 REJECTS a non-canonical release destination", f"decide (¬ {CF} dR dL dT {{ r with dest := fun _ => 2130706433 }} m2.1 m2.2 mM.1 m.1)"),
    ("completeFacts132F5 REJECTS a release slot past 2^30", f"decide (¬ {CF} dR dL dT {{ r with slot := 1073741824 }} m2.1 m2.2 mM.1 m.1)"),
    ("completeFacts132F5 REJECTS a matured slot past 2^30", f"decide (¬ {CF} dR dL dT r m2.1 1073741824 mM.1 m.1)"),
    ("completeFacts132F5 REJECTS a non-canonical matured word", f"decide (¬ {CF} dR dL dT r (fun _ => 2130706433) m2.2 mM.1 m.1)"),
    ("completeFacts132F5 REJECTS a non-canonical block-131 matured word (the state entering 132 must be canonical)", f"decide (¬ {CF} dR dL dT r m2.1 m2.2 (fun _ => 2130706433) m.1)"),
    ("completeFacts132F5 REJECTS a non-canonical block-130 matured word (the state entering 132 must be canonical)", f"decide (¬ {CF} dR dL dT r m2.1 m2.2 mM.1 (fun _ => 2130706433))"),
]:
    S(("s", n, e))
IFS = [
 ("hBR", f"{T5}.tipRelB cid p a r nfk = true", "the release is not accepted by the release phase over block 131's registry"),
 ("FR", f"{U5}.facts132 [m.2, oc.slot, mM.2] dR dL dT", "facts132 does not hold"),
 ("hamtR", f"{T5}.relAmtProp r", "the release's net is out of range"),
 ("hhR", f"{T5}.relHeightProp", "the release is at or below the aggregate lag"),
 ("hpowR", f"{T5}.powOkB = true", "header 132's hash does not meet its own target"),
 ("hrrR", f"powDigestBytesA {RINGA} = ({RAW} 132).ringRoot", "the post-release ring root is not header 132's"),
 ("hsrR", f"powDigestBytesA {STATEA} = ({RAW} 132).stateRoot", "the post-release state root is not header 132's"),
 ("hexR", f"powDigestBytesA {EXECA} = ({RAW} 132).executionRoot", "the op fold is not header 132's executionRoot"),
 ("hbrR", f"powDigestBytesA {RELROOT} = ({RAW} 132).bridgeRoot", "the post-release bridge root is not header 132's"),
 ("hrelcR", f"powDigestBytesA {RCA} ≠ List.replicate 48 0", "the released coin's commitment IS the sentinel"),
 ("hnbR", f"0 ≤ {T5}.tipHdr.nBits", "header 132's nBits is negative"),
 ("hdecR", f"Specie.Machines.PowSpec.targetOfNBits {T5}.tipHdr.nBits.toNat = some Tgt", "header 132's target differs from header 129's"),
 ("haccR", "Specie.RefChainUniform.accOkB (Specie.RefChainUniform.accGroups 131) Specie.RefChainUniform.workGroups (Specie.RefChainUniform.accGroups 132) 0 0 = true", "the accumulator does not close at 132"),
 ("hg132", f"{T5}.bodyGateRelB ({RB}) = true", "the production decoder's (release) gate fails on the tip body"),
]
for nm, prop, fail in IFS:
    S(("i", nm, prop, fail))
APPLY = f'''have hRAR : RA ({B5}.tipBridgeNext cid p a mcL) r := trivial
have _ := {U5}.valid_block_132 RA dT dL oc cid p m.1 m.2 a o mcL mM.1 mM.2 hdT hdL LF.1 dR r m2.1 m2.2 nfk hdR htxR hrelR hmatR hnfkR hBR hRAR FR hamtR hhR hpowR hsrL hrrL hbrL hrrR hsrR hexR hbrR
-- The same application, with release acceptance derived rather than assumed.
-- `RA` above is `fun _ _ => True`, which shows nothing about the production verifier. ONE decidable
-- check identifies the decoded chain id, registration parameters, locked amount and release record
-- with the values the acceptance theorem names -- `cid` against `reg_chain_id`, which the steps
-- above already decide, carried to the release's `rel_chain_id` inside the theorem -- and its
-- SUCCESS BRANCH supplies those proofs. The only premise left for release acceptance is `BV`, the
-- foreign burn-proof verdict, which stays a parameter of the applied term.
if hID : Specie.Release132Accept.Identified cid p a r then
  have _ := fun (BV : Specie.Machines.LockAuth.Word → Specie.Block.BatchBurn.Statement → Prop)
                (hBV : BV Specie.Release132Accept.relAccept.witnessVkCommit
                          Specie.Release132Accept.statement) =>
    {U5}.valid_block_132
      (Specie.Machines.BridgeModel.ReleaseAcceptedM Specie.RefChainPrim.Qprod
        Specie.Release132Accept.Hr (fun vk r => Specie.Block.BatchBurn.verifiedMember Specie.Release132Accept.Hr BV vk r 1 0 0 0))
      dT dL oc cid p m.1 m.2 a o mcL mM.1 mM.2 hdT hdL LF.1 dR r m2.1 m2.2 nfk hdR htxR hrelR hmatR hnfkR hBR
      (Specie.Release132Accept.releaseAccepted_identified _ cid p a mcL r hID (Specie.Release132Accept.member_of_batch BV hBV))
      FR hamtR hhR hpowR hsrL hrrL hbrL hrrR hsrR hexR hbrR
  IO.eprintln "  ****  valid_block_132 APPLIED with release acceptance DERIVED"
  IO.eprintln "        the four identifications are DISCHARGED by the check above, not assumed;"
  IO.eprintln "        the foreign burn-proof verdict BV is the ONLY remaining premise"
else
  IO.eprintln "  FAIL  the decoded chain id / params / locked amount / release are not the exporter's"
IO.eprintln "  ****  valid_block_132 APPLIED"
IO.eprintln "        ALL THIRTY-NINE ValidBlock fields at the TIP as ONE STRUCTURE: ONE op-4 RELEASE, over block 131's lock"
IO.eprintln "        (releases / release_height / release_amounts REAL, the `+ sum of priced release fees` coinbase term, the release leaf in the payload,"
IO.eprintln "        the released coin in next_state / state_root, the op-4 leaf, the reserve debit and the nullifier splice in bridge / bridge_root)."
IO.eprintln "        `ReleaseAccepted` is an ABSTRACT parameter (instantiated trivially here): this does NOT show the production verifier accepts the release."
have _ := {T5}.tip_bridge cid p a mcL r nfk hnfkR hBR
IO.eprintln "  ok    tip_bridge APPLIED (132) -- Specie.Protocol.ValidBlock.bridge holds (ReleaseCover + ReleasesStep from the executed release phase)"
have _ := {T5}.tip_bridge_root {Q} cid p a mcL r nfk hbrR
IO.eprintln "  ok    tip_bridge_root APPLIED (132) -- Specie.Protocol.ValidBlock.bridge_root holds (the debited registry, the spliced nullifier tree, the op-4 digest)"
have _ := {T5}.tip_opTable_fold ({B5}.tipRingNext ({B3}.tipRingNext dT) dL) dR r m2.1 m2.2 htxR hrelR hmatR
IO.eprintln "  ok    tip_opTable_fold APPLIED (132) -- the table IS the two leaves (matured insert, op-4 release)"
have _ := {T5}.tip_execution_root m2.2 r.slot r.gross.toNat (holds_toA12 m2.1) ({T5}.relCommitA_holds r) (holds_toA12 r.nf) hexR
IO.eprintln "  ok    tip_execution_root APPLIED (132) -- Specie.Protocol.ValidBlock.execution_root holds"
have _ := {T5}.tip_next_state ({B5}.tipRingNext ({B3}.tipRingNext dT) dL) ({B5}.tipStateNextOf m.2 oc.slot mM.2 m.1 (commit Specie.RefChainPrim.H oc.coin) mM.1) m.2 oc.slot mM.2 m.1 (commit Specie.RefChainPrim.H oc.coin) mM.1 dR r m2.1 m2.2 htxR hrelR hmatR rfl
IO.eprintln "  ok    tip_next_state APPLIED (132) -- Specie.Protocol.ValidBlock.next_state holds (the matured coin and the RELEASED coin written over block 131's state)"
have _ := {T5}.tip_state_root m.2 oc.slot mM.2 m2.2 r.slot m.1 (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl oc.coin) ({T5}.relCommitA_holds r) mM.1 m2.1 hsrR
IO.eprintln "  ok    tip_state_root APPLIED (132) -- Specie.Protocol.ValidBlock.state_root holds"
have _ := {T5}.tip_release_fields ({B5}.tipRingNext ({B3}.tipRingNext dT) dL) RA ({B5}.tipBridgeNext cid p a mcL) dR r hrelR hRAR hamtR hhR
IO.eprintln "  ok    tip_release_fields APPLIED (132) -- Specie.Protocol.ValidBlock.releases (ReleaseAccepted, ABSTRACT), release_height and release_amounts hold"
have _ := {T5}.tip_pow_of_powOkB hpowR
IO.eprintln "  ok    tip_pow APPLIED (132) -- Specie.Protocol.ValidBlock.pow holds"
have _ := {T5}.tip_rel_commit_ne_zero r hrelcR
IO.eprintln "  ok    tip_rel_commit_ne_zero APPLIED (132) -- Chained's hrelnz: the released coin's commitment is not the sentinel"
if hcf : {CF} dR dL dT r m2.1 m2.2 mM.1 m.1 then
if hcc : Specie.RefChainCompleteTip.coinsCheckB = true then
if hr131 : Specie.RefChainCompleteTipRelease.ringAt131_eq_nextB dT = true then
  have _ := Specie.RefChainCompleteTipRelease.completeness_132F5_at RA dT dL txL i0L oc cid p m.1 m.2 a o mcL mM.1 mM.2 hdT hdL htxL hrelL hinL houtL hlock LF.1 dR r m2.1 m2.2 nfk hdR htxR hrelR hmatR hnfkR hBR hRAR FR hamtR hhR hpowR hsrL hrrL hbrL hrrR hsrR hexR hbrR hcf hcc hr131
  IO.eprintln "  ****  completeness_132F5 APPLIED"
  IO.eprintln "        the completeness theorem at the TIP, over a real RELEASE on a live parent: BC.rel REAL (nullifier, destination, derived salt, net), hpay's 152 * releases term,"
  IO.eprintln "        a five-slot free witness; `ReleaseAccepted` abstract."
else IO.eprintln "  FAIL  Specie.RefChainUniform.ringAt 131 is not block 130's ring after its push"
else IO.eprintln "  FAIL  coinsCheckB did not hold"
else IO.eprintln "  FAIL  completeFacts132F5 did not hold"
have _ := {U5}.chained_132 Tgt Specie.Protocol.SupplyLedger.genesisLedger (fun _ => []) RA dT dL oc cid p m.1 m.2 a o mcL mM.1 mM.2 hdT hdL LF.1 dR r m2.1 m2.2 nfk hdR htxR hrelR hmatR hnfkR hBR hRAR FR hamtR hhR hpowR hsrL hrrL hbrL hrrR hsrR hexR hbrR hrelcR hnbR hdecR hw haccR hmc hg132 hg131
IO.eprintln "  ****  chained_132 APPLIED"
IO.eprintln "        a `Chained` STEP over the RELEASE tip (hinz and hsa vacuous: no transaction; hrelnz the released coin's commitment)."'''

def nest(steps, tail, ind):
    out, closers, cur = [], [], ind
    for s in steps:
        if s[0] == "m":
            out += [cur + s[1], cur + s[2]]
            closers.append(cur + '| _ => IO.eprintln "' + s[3] + '"')
            cur += "  "
        elif s[0] == "i":
            out.append(cur + f"if {s[1]} : {s[2]} then")
            closers.append(cur + 'else IO.eprintln "  FAIL  ' + s[3] + '"')
            cur += "  "
        elif s[0] == "l":
            out.append(cur + s[1])
        elif s[0] == "s":
            out += [cur + f'stepV "{s[1]}"', cur + f"  (fun _ => toString ({s[2]}))"]
    for t in tail:
        out.append(cur + t if t.strip() else "")
    out += list(reversed(closers))
    return out


depth_before = len([s for s in STEPS if s[0] in ("m", "i")])
tail = APPLY.split("\n")
inner_ind = IND0 + "  " * depth_before
FS_lines = FS.rstrip("\n").split("\n")
FS_re = [(" " * (len(inner_ind) - len(IND0)) + l) if l.strip() else l for l in FS_lines]
lines = nest(STEPS, [], IND0)
out, closers, cur = [], [], IND0
for s in STEPS:
    if s[0] == "m":
        out += [cur + s[1], cur + s[2]]
        closers.append(cur + '| _ => IO.eprintln "' + s[3] + '"')
        cur += "  "
    elif s[0] == "i":
        out.append(cur + f"if {s[1]} : {s[2]} then")
        closers.append(cur + 'else IO.eprintln "  FAIL  ' + s[3] + '"')
        cur += "  "
    elif s[0] == "l":
        out.append(cur + s[1])
    else:
        out += [cur + f'stepV "{s[1]}"', cur + f"  (fun _ => toString ({s[2]}))"]
for t in tail:
    out.append(cur + t if t.strip() else "")
out += FS_re
out += list(reversed(closers))
NEST = "\n".join(out) + "\n"
d = d[:fs0] + NEST + d[fs1:]
d = one(d, "mM.1 mM.2 hdL htxL", "mM.1 mM.2 hdL htxL", "sanity") if False else d
d = d.replace("-- GENERATED by ci/gen_refchain_driver_lock.py", "-- GENERATED by ci/gen_refchain_driver_release.py")
hdr = "-- GENERATED by ci/gen_refchain_driver_release.py from the lock driver (ci/lean/refchain_tip_driver_lock.lean). Do not edit.\n"
(R / "ci/lean/refchain_tip_driver_release.lean").write_text(hdr + "\n" + d.lstrip("\n"))
print("wrote ci/lean/refchain_tip_driver_release.lean")
