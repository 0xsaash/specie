#!/usr/bin/env python3
"""Generate the Lean driver ci/lean/refchain_tip_driver_lock.lean (lock-tip scenario).

Scenario: block 130 is a v3 BRIDGE_REGISTER paying a second signing identity, and block 131 (the
tip) is a v2 BRIDGE_LOCK of that output. The driver is derived from the register-scenario driver
(ci/lean/refchain_tip_driver_register.lean) by renaming it onto the lock modules and editing it:
  * keeps the block-130 evidence (tipMain, tipMainB, main130V), reading block 130 from the
    parent bodies, and drops the old completeness block (completeness now holds at 131);
  * adds main131V: the lock tip as a structure over block 130, with the decoded lock and the
    registry, nullifier and bridge roots compared against the exporter's record, plus REJECTS
    controls on the lock tail (chain id, amount, unregistered chain, mint commitment, bounds,
    opening canonicality, bridge and execution roots);
  * extends main93, the genesis-to-tip composed run, with block 131 (chained_to_tip, FULL_SWEEP=1).
Every edit asserts that its anchor occurs the expected number of times.
Usage: gen_refchain_driver_lock.py [repo_root]
"""
import pathlib, re, sys



R = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[1]
d = (R / "ci/lean/refchain_tip_driver_register.lean").read_text()


def one(s, old, new, label, n=1):
    assert s.count(old) == n, (label, old[:80], "expected", n, "found", s.count(old))
    return s.replace(old, new)


d = d.split("\n", 1)[1]
d = re.sub(r"\bSpecie\.RefChain130Register\b", "Specie.RefChain131Lock", d)
d = re.sub(r"\bSpecie\.RefChainRegister\b", "Specie.RefChainLock", d)
d = re.sub(r"\bSpecie\.RefChainTipRegister\b", "Specie.RefChainBlock130Lock", d)
d = re.sub(r"\bSpecie\.RefChainUniformRegister\b", "Specie.RefChainUniformLock", d)
n_tip = d.count("RefChain131Lock.tipBodyBytes")
d = d.replace("RefChain131Lock.parentBodyBytes", "RefChain131Lock.@@GP@@")
d = d.replace("RefChain131Lock.tipBodyBytes", "RefChain131Lock.parentBodyBytes")
d = d.replace("RefChain131Lock.@@GP@@", "RefChain131Lock.grandparentBodyBytes")
assert n_tip >= 5, n_tip
assert "RefChainCompleteTipRegister" in d
a0 = d.index('                    stepV "completeFacts130 (the facts completeness_130 assumes about the decoded tip)"')
b0 = d.index("                    have _ := tip_input_commit_ne_zero tx i0 hin hisl hT.2.1 hnz")
d = d[:a0] + d[b0:]
assert "RefChainCompleteTipRegister" not in d, "a completeness reference survived"
d = d.replace("-- height 129's evidence", "-- height 129's evidence")

OLD_CALL = """                                      hspendT hcidT hBT hisl hFT hT hpT hrrT hsrT hexT hbr0T hbrT hnzT hnbT
                                      hdecT hacT hamt hggp hg129 hg130
"""
NEW_CALL = """                                      hspendT hcidT hBT hisl hFT hT hpT hrrT hsrT hexT hbr0T hbrT hnzT hnbT
                                      hdecT hacT hamt hggp hg129 hg130
                                      dL txL i0L oc a o mcL mM.1 mM.2 hdL htxL hrelL hinL houtL hmatL hlock hislotL
                                      hneL hBL FL TL LF hpowL hrrL hsrL hexL hbrL hamtL hnbL hdecL haccL hg131
"""
d = one(d, OLD_CALL, NEW_CALL, "chained_to_tip call")
d = one(d, 'IO.eprintln "  ####  chained_to_tip APPLIED"', 'IO.eprintln "  ####  chained_to_tip APPLIED"', "needle kept")
d = d.replace("130 BLOCKS, GENESIS TO THE TIP, with the", "132 BLOCKS (heights 0..131), GENESIS TO THE TIP, with the")


def nest(steps, body, ind):
    if not steps:
        return [" " * ind + l if l else l for l in body]
    s, rest = steps[0], steps[1:]
    pad = " " * ind
    if s[0] == "l":
        return [pad + s[1]] + nest(rest, body, ind)
    if s[0] == "m":
        _, h, expr, pat, fail = s
        out = [f"{pad}match {h} : {expr} with", f"{pad}| {pat} =>"]
        out += nest(rest, body, ind + 2)
        out += [f'{pad}| _ => IO.eprintln "  FAIL  {fail}"']
        return out
    _, h, prop, fail = s
    out = [f"{pad}if {h} : {prop} then"]
    out += nest(rest, body, ind + 2)
    out += [f'{pad}else IO.eprintln "  FAIL  {fail}"']
    return out


Q = "Specie.RefChainPrim.Qprod"
H = "Specie.RefChainPrim.H"
T4, B4, C4 = "Specie.RefChainTipLock", "Specie.RefChainBlock130Lock", "Specie.RefChainLock"
K = "Specie.RefChain131Lock"
RING130 = f"({B4}.tipRingNext dT)"
BODYL = f"({T4}.tipBodyOf {RING130} dL)"

GUARDS93 = [
    ("m", "hdL", f"{T4}.tipDecoded", "some dL", "the lock tip's body does not decode"),
    ("m", "htxL", "dL.txs", "[txL]", "the lock tip does not carry exactly one transaction"),
    ("m", "hinL", "txL.inputs", "[i0L]", "the lock does not have exactly one input"),
    ("m", "houtL", "txL.outputs", "[oc]", "the lock does not have exactly one output"),
    ("m", "hmatL", f"{BODYL}.matured", "[mM]", "the lock tip does not mature exactly one coin"),
    ("m", "hrelL", "dL.releases", "[]", "the lock tip carries releases"),
    ("m", "hlockT", "txL.kind", "Kind.lock a o mcL", "the tip's transaction is not a lock"),
    ("i", "hislotL", "i0L.slot = o1.slot", "the lock's input slot is not block 130's output slot"),
    ("i", "hneL", "o1.slot ≠ m.2", "block 130's output slot is its matured slot"),
    ("i", "hBL", f"{T4}.tipLockB cid p o.chainId a = true", "the lock is not a LockStep over block 130's registry (the chain is not registered, or the credit disagrees)"),
    ("i", "FL", f"Specie.RefChainUniformLock.facts131 [o1.slot, m.2] dL dT", "facts131 does not hold"),
    ("i", "TL", f"Specie.RefChainUniformLock.txFacts131 [o1.slot, m.2] o1.slot (Specie.DigEval.commitA o1.coin) txL i0L", "txFacts131 does not hold"),
    ("i", "LF", "Specie.RefChainUniformLock.lockFacts131 txL a o mcL", "lockFacts131 does not hold"),
    ("i", "hpowL", f"{T4}.powOkB = true", "header 131's hash does not meet its own target"),
    ("i", "hrrL", f"powDigestBytesA ({T4}.tipRingNextRootA {RING130} dL) = ({C4}.rawAt 131).ringRoot", "the post-lock ring root is not header 131's"),
    ("i", "hsrL", f"powDigestBytesA ({T4}.tipStateNextRootA m.2 oc.slot mM.2 m.1 (Specie.DigEval.commitA oc.coin) mM.1) = ({C4}.rawAt 131).stateRoot", "the post-lock state root is not header 131's"),
    ("i", "hexL", f"powDigestBytesA ({T4}.tipExecA mM.2 i0L.slot oc.slot a (toA12 mM.1) (Specie.DigEval.commitA i0L.coin) (Specie.DigEval.commitA oc.coin) (Specie.DigEval.mintCommitA {Q} o)) = ({C4}.rawAt 131).executionRoot", "the op fold is not header 131's executionRoot"),
    ("i", "hbrL", f"powDigestBytesA (bridgeRootA {Q} (registryRootS {Q} ({T4}.tipLockOcc cid p a) 30) (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) ({T4}.tipLockDigestA a (Specie.DigEval.mintCommitA {Q} o))) = ({C4}.rawAt 131).bridgeRoot", "the post-lock bridge root is not header 131's"),
    ("i", "hamtL", "o1.coin.amount = i0L.coin.amount", "block 130's output amount is not the lock's claimed input amount"),
    ("i", "hnbL", f"0 ≤ {T4}.tipHdr.nBits", "header 131's nBits is negative"),
    ("i", "hdecL", f"Specie.Machines.PowSpec.targetOfNBits {T4}.tipHdr.nBits.toNat = some Tgt", "header 131's target differs from header 129's"),
    ("i", "haccL", "Specie.RefChainUniform.accOkB (Specie.RefChainUniform.accGroups 130) Specie.RefChainUniform.workGroups (Specie.RefChainUniform.accGroups 131) 0 0 = true", "the accumulator does not close at 131"),
    ("i", "hg131", f"{T4}.bodyGateLockB {BODYL} = true", "the production decoder's (lock) gate fails on the tip body"),
]
GUARDS93 = [(g[0], "hlock" if g[1] == "hlockT" else g[1]) + g[2:] for g in GUARDS93]

f0 = d.index('                                if (← IO.getEnv "FULL_SWEEP") == some "1" then\n')
f1 = d.index('                                else IO.eprintln "  SKIP  the composed run (set FULL_SWEEP=1)"\n', f0)
f1 += len('                                else IO.eprintln "  SKIP  the composed run (set FULL_SWEEP=1)"\n')
FULL = [l[32:] if l.startswith(" " * 32) else l for l in d[f0:f1].rstrip("\n").split("\n")]
assert d[f1:].lstrip().startswith("else IO.eprintln \"  FAIL  the production decoder's (register) gate fails on the tip body\""), d[f1:f1 + 200]
nested = nest(GUARDS93, FULL, 32)
d = d[:f0] + "\n".join(nested) + "\n" + d[f1:]

Qb = f"{Q}"
M131_HEAD = r'''
/-! ### THE LOCK TIP (131) AS A STRUCTURE, over block 130 -/

def main131V : IO Unit := do
  IO.eprintln "  ==== the LOCK tip as a STRUCTURE (131), over block 130 ===="
'''
STEPS131 = [
    ("m", "hd130", f"{B4}.tipDecoded", "some d130", "block 130's body does not decode"),
    ("m", "hd", f"{T4}.tipDecoded", "some d", "the lock tip's body does not decode"),
    ("m", "htx130", "d130.txs", "[tx130]", "block 130 does not carry exactly one transaction"),
    ("m", "hin130", "tx130.inputs", "[i0']", "block 130's transaction does not have exactly one input"),
    ("m", "hout130", "tx130.outputs", "[o1]", "block 130's transaction does not have exactly one output"),
    ("m", "hmat130", f"({B4}.tipBodyOf d130).matured", "[m130]", "block 130 does not mature exactly one coin"),
    ("m", "hrel130", "d130.releases", "[]", "block 130 carries releases"),
    ("m", "hreg130", "tx130.kind", "Kind.register cid p", "block 130's transaction is not a register"),
    ("m", "htx", "d.txs", "[tx]", "the lock tip does not carry exactly one transaction"),
    ("m", "hin", "tx.inputs", "[i0]", "the lock does not have exactly one input"),
    ("m", "hout", "tx.outputs", "[oc]", "the lock does not have exactly one output"),
    ("m", "hmat", f"({T4}.tipBodyOf ({B4}.tipRingNext d130) d).matured", "[m]", "the lock tip does not mature exactly one coin"),
    ("m", "hrel", "d.releases", "[]", "the lock tip carries releases"),
    ("m", "hlock", "tx.kind", "Kind.lock a o mcL", "the tip's transaction is not a lock"),
]
RING = f"({B4}.tipRingNext d130)"
BODY = f"({T4}.tipBodyOf {RING} d)"
mc0, ms0 = "m130.1", "m130.2"
BRIDGE130 = (f"bridgeRootA {Q} (registryRootS {Q} ({B4}.tipRegOcc cid p) 30) (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) "
             f"({B4}.tipBridgeDigestA (toA12 cid))")
LOCKA = f"{T4}.tipLockDigestA a (Specie.DigEval.mintCommitA {Q} o)"
BRIDGE131 = (f"bridgeRootA {Q} (registryRootS {Q} ({T4}.tipLockOcc cid p a) 30) (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) ({LOCKA})")
STATEROOT131 = f"{T4}.tipStateNextRootA {ms0} oc.slot m.2 {mc0} (Specie.DigEval.commitA oc.coin) m.1"
EXEC131 = f"{T4}.tipExecA m.2 i0.slot oc.slot a (toA12 m.1) (Specie.DigEval.commitA i0.coin) (Specie.DigEval.commitA oc.coin) (Specie.DigEval.mintCommitA {Q} o)"
HASH = f"Specie.RefChainTipLock.tipHdr"

EV = []


def sv(name, expr):
    EV.append(f'stepV "{name}"\n  (fun _ => toString ({expr}))')


WL = f"{B4}.wordList"
NL = f"{B4}.natList"
AN = f"{B4}.arrNats"
sv("the decoded lock chain_id == the exporter's lock chain_id", f"decide ({WL} o.chainId = {NL} {K}.lk_chain_id)")
sv("the decoded lock opening (dest, nonce, mint_selector) == the exporter's", f"decide ({WL} o.dest = {NL} {K}.lk_dest ∧ {WL} o.nonce = {NL} {K}.lk_nonce ∧ o.mintSelector = ({K}.lk_mint_selector : Int))")
sv("the decoded a_lock == the exporter's a_lock", f"decide (a = ({K}.lk_a_lock : Int))")
sv("the decoded mint commitment == the exporter's mint_commitment (Array limbs)", f"{AN} (Specie.DigEval.mintCommitA {Q} o) == {K}.lk_mint_commitment")
sv("the decoded lock's input (slot, amount) == the exporter's", f"decide (i0.slot = {K}.lk_in_slot ∧ i0.coin.amount = ({K}.lk_in_amount : Int))")
sv("the decoded lock's change output (slot, amount, owner, salt) == the exporter's", f"decide (oc.slot = {K}.lk_out_slot ∧ oc.coin.amount = ({K}.lk_change_amount : Int) ∧ {WL} oc.coin.owner = {NL} {K}.lk_change_owner ∧ {WL} oc.coin.salt = {NL} {K}.lk_change_salt)")
sv("the decoded lock's fee ceiling and expiry == the exporter's", f"decide (tx.feeMax = ({K}.lk_fee_max : Int) ∧ tx.expiry = ({K}.lk_expiry : Int))")
sv("the registry root BEFORE the lock (block 130's registration, Array) limbs == the exporter's lock registry_root_before", f"{AN} (registryRootS {Q} ({B4}.tipRegOcc cid p) 30) == {K}.lk_registry_root_before")
sv("the registry root AFTER the lock (Array) limbs == the exporter's lock registry_root_after", f"{AN} (registryRootS {Q} ({T4}.tipLockOcc cid p a) 30) == {K}.lk_registry_root_after")
sv("the nullifier root (unchanged by a lock) limbs == the exporter's lock nullifier_root", f"{AN} (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) == {K}.lk_nullifier_root")
sv("the lock's bridge-op digest (the op-3 leaf, Array) limbs == the exporter's lock bridge_op_digest", f"{AN} ({LOCKA}) == {K}.lk_bridge_op_digest")
sv("the bridge root BEFORE the lock (Array) limbs == the exporter's lock bridge_root_before", f"{AN} ({BRIDGE130}) == {K}.lk_bridge_root_before")
sv("the bridge root AFTER the lock (Array) limbs == the exporter's lock bridge_root_after", f"{AN} ({BRIDGE131}) == {K}.lk_bridge_root_after")
sv("the reserve rose by exactly a_lock (exporter: reserve_after - reserve_before == the decoded a_lock)", f"decide (({K}.lk_reserve_after : Int) - ({K}.lk_reserve_before : Int) = a)")
sv("the registered chain's entry carries reserve 0 before and a_lock after (slot 1 of the two occupancies)",
   f"decide (({B4}.tipRegOcc cid p).map (fun e => e.2.balance) = [0, 0] ∧ ({T4}.tipLockOcc cid p a).map (fun e => e.2.balance) = [0, a])")
sv("the lock's chain id is the registered chain id of block 130 (the one block 130's params fold to)", f"decide (o.chainId = cid)")
sv("the post-lock bridge root == header 131's bridgeRoot", f"decide (powDigestBytesA ({BRIDGE131}) = ({C4}.rawAt 131).bridgeRoot)")
sv("the bridge root moved: header 131's bridgeRoot != header 130's", f"decide (({C4}.rawAt 131).bridgeRoot ≠ ({C4}.rawAt 130).bridgeRoot)")
sv("the post-lock state root == header 131's stateRoot", f"decide (powDigestBytesA ({STATEROOT131}) = ({C4}.rawAt 131).stateRoot)")
sv("the op fold (matured, delete, insert, op-3 lock leaf) == header 131's executionRoot", f"decide (powDigestBytesA ({EXEC131}) = ({C4}.rawAt 131).executionRoot)")
sv("the post-lock ring root == header 131's ringRoot", f"decide (powDigestBytesA ({T4}.tipRingNextRootA {RING} d) = ({C4}.rawAt 131).ringRoot)")
sv("REJECTS a lock whose chain id is perturbed (the chain is then not registered: the LockStep Boolean goes false)",
   f"decide ({T4}.tipLockB cid p (fun i => if i.val = 0 then o.chainId i + 1 else o.chainId i) a = false)")
sv("REJECTS a lock credited with a perturbed amount (a + 1 against the registry the exporter recorded: the LockStep Boolean goes false)",
   f"decide (Specie.Block.BridgeFinite.lockStepB ({B4}.tipRegOcc cid p) ({T4}.tipLockOcc cid p a) o.chainId (a + 1) 1 = false)")
sv("REJECTS a lock against an UNREGISTERED chain (the registry BEFORE block 130's registration: the LockStep Boolean goes false)",
   f"decide (Specie.Block.BridgeFinite.lockStepB [(0, Specie.Machines.BridgeModel.sentinelEntry)] ({T4}.tipLockOcc cid p a) o.chainId a 1 = false)")
sv("REJECTS a perturbed lock amount in header 131's bridgeRoot (the registry and the digest recomputed at a + 1 do not give the header's field)",
   f"decide (powDigestBytesA (bridgeRootA {Q} (registryRootS {Q} ({T4}.tipLockOcc cid p (a + 1)) 30) (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) ({T4}.tipLockDigestA (a + 1) (Specie.DigEval.mintCommitA {Q} o))) ≠ ({C4}.rawAt 131).bridgeRoot)")
sv("REJECTS the unchanged block-130 bridge root as header 131's bridgeRoot",
   f"decide (powDigestBytesA ({BRIDGE130}) ≠ ({C4}.rawAt 131).bridgeRoot)")
sv("REJECTS a perturbed lock amount in the op table (the op-3 leaf at a + 1 does not give header 131's executionRoot)",
   f"decide (powDigestBytesA ({T4}.tipExecA m.2 i0.slot oc.slot (a + 1) (toA12 m.1) (Specie.DigEval.commitA i0.coin) (Specie.DigEval.commitA oc.coin) (Specie.DigEval.mintCommitA {Q} o)) ≠ ({C4}.rawAt 131).executionRoot)")
sv("REJECTS a mint commitment that is not the Array evaluation of the opening (lock_chain's equality)",
   f"decide (¬ ((fun i : Fin 12 => if i.val = 0 then mcL i + 1 else mcL i) = Specie.DigEval.wordOfK (Specie.DigEval.mintCommitA {Q} o)))")
sv("REJECTS a lock amount below MIN_LOCK_AMOUNT", f"decide (¬ {T4}.lockAmtProp (Specie.Protocol.MIN_LOCK_AMOUNT - 1))")
sv("REJECTS a lock amount above A_MAX", f"decide (¬ {T4}.lockAmtProp ({Q}.A_MAX + 1))")
sv("accepts a lock amount of exactly MIN_LOCK_AMOUNT (21,084 units)", f"decide ({T4}.lockAmtProp (Specie.Protocol.MIN_LOCK_AMOUNT))")
sv("REJECTS a non-canonical mint selector (the opening's scalar must be < p)", f"decide (¬ ({{ o with mintSelector := 2130706433 }} : MintOpening).canonical)")
sv("the witness's words ARE the Array digest over the REAL lock (the signed message binds chain_id, mint commitment and a_lock)", f"decide ({T4}.txWordsProp tx i0.sig)")
sv("REJECTS a perturbed lock chain id in the SIGNED message (the digest over a different chain id is not the witness's words)",
   f"decide (¬ {T4}.txWordsProp {{ tx with kind := Kind.lock a {{ o with chainId := fun i => if i.val = 0 then o.chainId i + 1 else o.chainId i }} mcL }} i0.sig)")
sv("REJECTS a perturbed lock amount in the SIGNED message (the digest over a + 1 is not the witness's words)",
   f"decide (¬ {T4}.txWordsProp {{ tx with kind := Kind.lock (a + 1) o mcL }} i0.sig)")
sv("REJECTS a perturbed mint commitment in the SIGNED message (the digest over another commitment is not the witness's words)",
   f"decide (¬ {T4}.txWordsProp {{ tx with kind := Kind.lock a o (fun i => if i.val = 0 then mcL i + 1 else mcL i) }} i0.sig)")
sv("the mint commitment is not the sentinel (Array: its 48 bytes are not all zero)",
   f"decide (powDigestBytesA (Specie.DigEval.mintCommitA {Q} o) ≠ List.replicate 48 0)")

CHECK_GUARDS = [
    ("i", "hps", f"powDigestBytesA ({B4}.tipStateNextRootA o1.slot {ms0} (Specie.DigEval.commitA o1.coin) {mc0}) = ({C4}.rawAt 130).stateRoot", "block 130's post-state root is not header 130's"),
    ("i", "hrr0", f"powDigestBytesA ({B4}.tipRingNextRootA d130) = ({C4}.rawAt 130).ringRoot", "block 130's post-push ring root is not header 130's"),
    ("i", "hbr0", f"powDigestBytesA ({BRIDGE130}) = ({C4}.rawAt 130).bridgeRoot", "block 130's post-registration bridge root is not header 130's"),
    ("i", "hislot", "i0.slot = o1.slot", "the lock's input slot is not block 130's output slot"),
    ("i", "hne", f"o1.slot ≠ {ms0}", "block 130's output slot is its matured slot"),
    ("i", "hB", f"{T4}.tipLockB cid p o.chainId a = true", "the lock is not a LockStep over block 130's registry"),
    ("i", "F", f"Specie.RefChainUniformLock.facts131 [o1.slot, {ms0}] d d130", "facts131 does not hold"),
    ("i", "T", f"Specie.RefChainUniformLock.txFacts131 [o1.slot, {ms0}] o1.slot (Specie.DigEval.commitA o1.coin) tx i0", "txFacts131 does not hold"),
    ("i", "LF", "Specie.RefChainUniformLock.lockFacts131 tx a o mcL", "lockFacts131 does not hold"),
    ("i", "hamt", "o1.coin.amount = i0.coin.amount", "block 130's output amount is not the lock's claimed input amount"),
    ("i", "hpow", f"{T4}.powOkB = true", "header 131's hash does not meet its own target"),
    ("i", "hrr", f"powDigestBytesA ({T4}.tipRingNextRootA {RING} d) = ({C4}.rawAt 131).ringRoot", "the post-lock ring root is not header 131's"),
    ("i", "hsr", f"powDigestBytesA ({STATEROOT131}) = ({C4}.rawAt 131).stateRoot", "the post-lock state root is not header 131's"),
    ("i", "hex", f"powDigestBytesA ({EXEC131}) = ({C4}.rawAt 131).executionRoot", "the op fold is not header 131's executionRoot"),
    ("i", "hbr", f"powDigestBytesA ({BRIDGE131}) = ({C4}.rawAt 131).bridgeRoot", "the post-lock bridge root is not header 131's"),
]

BODY131 = r'''have _ := Specie.RefChainUniformLock.valid_block_131 RA d130 o1 cid p __MC0__ __MS0__ hd130 d tx i0 oc a o mcL m.1 m.2 hd htx hrel hin hout hmat hlock
  hislot hne hB F T LF hpow hps hrr0 hbr0 hrr hsr hex hbr
IO.eprintln "  ****  valid_block_131 APPLIED"
IO.eprintln "        ALL THIRTY-NINE ValidBlock fields at the TIP as ONE STRUCTURE: a LOCK, over block 130's"
IO.eprintln "        register output (ValidTx.lock_amount / lock_chain / lock_commitment, the LockStep, the op-3 leaf)."
-- the lock-specific fields, applied one by one
have hmcW : mcL = mintCommit Specie.RefChainPrim.Qprod (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) o :=
  LF.1.trans (Specie.DigEval.mintCommitW (H := Specie.RefChainPrim.H) rfl Specie.RefChainPrim.Qprod o)
have hlH : Holds (Specie.DigEval.mintCommitA Specie.RefChainPrim.Qprod o) mcL := by
  rw [hmcW]; exact Specie.DigEval.mintCommitA_holds (H := Specie.RefChainPrim.H) rfl Specie.RefChainPrim.Qprod o
have hocc : ∀ k, k ∉ [o1.slot, __MS0__] →
    Specie.RefChainBlock130Lock.tipStateNextOf o1.slot __MS0__ (commit Specie.RefChainPrim.H o1.coin) __MC0__ k = ZERO :=
  fun k hk => Specie.RefChainBlock130Lock.tipStateNext_empty_off o1.slot __MS0__ _ _ k hk
have hst : Specie.RefChainBlock130Lock.tipStateNextOf o1.slot __MS0__ (commit Specie.RefChainPrim.H o1.coin) __MC0__ o1.slot
    = commit Specie.RefChainPrim.H o1.coin := by
  simp [Specie.RefChainBlock130Lock.tipStateNextOf, State.write, hne]
have _ := Specie.RefChainTipLock.tip_txs_of_facts (Specie.RefChainBlock130Lock.tipRingNext d130)
  (Specie.RefChainBlock130Lock.tipStateNextOf o1.slot __MS0__ (commit Specie.RefChainPrim.H o1.coin) __MC0__) [o1.slot, __MS0__] hocc o1.slot o1.coin hst d tx i0 a o mcL
  htx hin hlock LF.1 LF.2.1 LF.2.2.1 LF.2.2.2.1 LF.2.2.2.2 T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2.1 T.2.2.2.2.2.1 T.2.2.2.2.2.2.1 T.2.2.2.2.2.2.2.1 T.2.2.2.2.2.2.2.2
IO.eprintln "  ok    tip_txs_of_facts APPLIED (131) -- Specie.Protocol.ValidBlock.txs HOLDS over a real LOCK (lock_amount, lock_chain, lock_commitment are real)"
have _ := Specie.RefChainTipLock.tip_bridge Specie.RefChainPrim.Qprod tx cid p a o mcL hlock hB
IO.eprintln "  ok    tip_bridge APPLIED (131) -- Specie.Protocol.ValidBlock.bridge holds (the LOCK step: the registered chain, reserve + a_lock)"
have _ := Specie.RefChainTipLock.tip_bridge_root Specie.RefChainPrim.Qprod cid p a hlH hbr
IO.eprintln "  ok    tip_bridge_root APPLIED (131) -- Specie.Protocol.ValidBlock.bridge_root holds (the credited registry, the op-3 digest)"
have _ := Specie.RefChainTipLock.tip_opTable_fold (Specie.RefChainBlock130Lock.tipRingNext d130) d tx i0 oc a o mcL m.1 m.2 htx hrel hmat hin hout hlock
IO.eprintln "  ok    tip_opTable_fold APPLIED (131) -- the table IS the four leaves (matured, delete, insert, op-3 lock)"
have _ := Specie.RefChainTipLock.tip_execution_root m.2 i0.slot oc.slot a (holds_toA12 m.1)
  (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl i0.coin)
  (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl oc.coin) hlH hex
IO.eprintln "  ok    tip_execution_root APPLIED (131) -- Specie.Protocol.ValidBlock.execution_root holds"
have hclear : State.clear (Specie.RefChainBlock130Lock.tipStateNextOf o1.slot __MS0__ (commit Specie.RefChainPrim.H o1.coin) __MC0__) i0.slot
    = State.write (fun _ => ZERO) __MS0__ __MC0__ := by
  rw [hislot]; exact Specie.RefChainTipLock.clear_after130 o1.slot __MS0__ _ __MC0__ hne
have _ := Specie.RefChainTipLock.tip_next_state (Specie.RefChainBlock130Lock.tipRingNext d130)
  (Specie.RefChainBlock130Lock.tipStateNextOf o1.slot __MS0__ (commit Specie.RefChainPrim.H o1.coin) __MC0__) __MS0__ __MC0__ d tx i0 oc m.1 m.2 htx hrel hmat hin hout hclear
IO.eprintln "  ok    tip_next_state APPLIED (131) -- Specie.Protocol.ValidBlock.next_state holds (block 130's matured coin survives)"
have _ := Specie.RefChainTipLock.tip_state_root __MS0__ oc.slot m.2 __MC0__
  (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl oc.coin) m.1 hsr
IO.eprintln "  ok    tip_state_root APPLIED (131) -- Specie.Protocol.ValidBlock.state_root holds"
have _ := Specie.RefChainTipLock.tip_pow_of_powOkB hpow
IO.eprintln "  ok    tip_pow APPLIED (131) -- Specie.Protocol.ValidBlock.pow holds"
-- the completeness theorem at the tip
stepV "completeFacts131F4 (the facts completeness_131F4 assumes about the decoded blocks)"
  (fun _ => toString (decide (Specie.RefChainCompleteTipLock.completeFacts131F4 d d130 tx i0 oc o m.1 m.2 __MC0__)))
stepV "coinsCheckB (heights 1..129: one coinbase, its push is the exported commitment, its coin is canonical)"
  (fun _ => toString Specie.RefChainCompleteTip.coinsCheckB)
stepV "ringAt131_eq_nextB (the recursive ring at 131 IS block 130's tipRingNext, all 128 slots)"
  (fun _ => toString (Specie.RefChainCompleteTipLock.ringAt131_eq_nextB d130))
if hcf : Specie.RefChainCompleteTipLock.completeFacts131F4 d d130 tx i0 oc o m.1 m.2 __MC0__ then
if hcc : Specie.RefChainCompleteTip.coinsCheckB = true then
if hr131 : Specie.RefChainCompleteTipLock.ringAt131_eq_nextB d130 = true then
  have _ := Specie.RefChainCompleteTipLock.completeness_131F4_at RA d130 tx130 i0' o1 cid p __MC0__ __MS0__ hd130 htx130 hrel130 hin130 hout130 hreg130
    d tx i0 oc a o mcL m.1 m.2 hd htx hrel hin hout hmat hlock hislot hne hB F T LF hpow hps hrr0 hbr0 hrr hsr hex hbr hcf hcc hr131
  IO.eprintln "  ****  completeness_131F4 APPLIED"
  IO.eprintln "        the completeness theorem at the TIP, over a real LOCK on a live parent: BC (tlock REAL) TC hSig"
  IO.eprintln "        hst carry content, not vacuity."
else IO.eprintln "  FAIL  Specie.RefChainUniform.ringAt 131 is not block 130's ring after its push"
else IO.eprintln "  FAIL  coinsCheckB did not hold"
else IO.eprintln "  FAIL  completeFacts131F4 did not hold"
stepV "completeFacts131F4 REJECTS an expiry past 2^32-1"
  (fun _ => toString (decide (¬ Specie.RefChainCompleteTipLock.completeFacts131F4 d d130 { tx with expiry := 4294967296 } i0 oc o m.1 m.2 __MC0__)))
stepV "completeFacts131F4 REJECTS a matured slot past 2^30"
  (fun _ => toString (decide (¬ Specie.RefChainCompleteTipLock.completeFacts131F4 d d130 tx i0 oc o m.1 1073741824 __MC0__)))
stepV "completeFacts131F4 REJECTS a non-canonical input owner"
  (fun _ => toString (decide (¬ Specie.RefChainCompleteTipLock.completeFacts131F4 d d130 tx
    { i0 with coin := { i0.coin with owner := fun _ => 2130706433 } } oc o m.1 m.2 __MC0__)))
stepV "completeFacts131F4 REJECTS a non-canonical matured word"
  (fun _ => toString (decide (¬ Specie.RefChainCompleteTipLock.completeFacts131F4 d d130 tx i0 oc o (fun _ => 2130706433) m.2 __MC0__)))
stepV "completeFacts131F4 REJECTS a non-canonical signature word"
  (fun _ => toString (decide (¬ Specie.RefChainCompleteTipLock.completeFacts131F4 d d130 tx
    { i0 with sig := { i0.sig with words := [2130706433] } } oc o m.1 m.2 __MC0__)))
stepV "completeFacts131F4 REJECTS a non-canonical lock chain id (BC.tlock's chain-id conjunct)"
  (fun _ => toString (decide (¬ Specie.RefChainCompleteTipLock.completeFacts131F4 d d130 tx i0 oc
    { o with chainId := fun _ => 2130706433 } m.1 m.2 __MC0__)))
stepV "completeFacts131F4 REJECTS a non-canonical lock destination word"
  (fun _ => toString (decide (¬ Specie.RefChainCompleteTipLock.completeFacts131F4 d d130 tx i0 oc
    { o with dest := fun _ => 2130706433 } m.1 m.2 __MC0__)))
stepV "completeFacts131F4 REJECTS a non-canonical block-130 matured word (the state entering 131 must be canonical)"
  (fun _ => toString (decide (¬ Specie.RefChainCompleteTipLock.completeFacts131F4 d d130 tx i0 oc o m.1 m.2 (fun _ => 2130706433))))
-- Chained at the tip, over the one coin the ledger holds at the spent slot
have hsc : (Specie.Protocol.SupplyLedger.writeL Specie.Protocol.SupplyLedger.genesisLedger o1.slot o1.coin) i0.slot = some o1.coin := by
  rw [hislot]; simp [Specie.Protocol.SupplyLedger.writeL]
have hsa := Specie.RefChainUniformLock.tip_spendsAgree131 (Specie.Protocol.SupplyLedger.writeL Specie.Protocol.SupplyLedger.genesisLedger o1.slot o1.coin)
  (Specie.RefChainTipLock.tipBodyOf (Specie.RefChainBlock130Lock.tipRingNext d130) d).txs tx i0 o1.coin hsc
  (by show d.txs = [tx]; exact htx) hin hamt
match hT2 : Specie.Machines.PowSpec.targetOfNBits Specie.RefChainTipLock.tipHdr.nBits.toNat with
| none => IO.eprintln "  FAIL  header 131's nBits does not decode"
| some Tgt =>
  if hnb : 0 ≤ Specie.RefChainTipLock.tipHdr.nBits then
  if hw : Specie.Machines.WorkSpec.ofGroups Specie.RefChainUniform.workGroups = Specie.Machines.WorkSpec.workFromTarget Tgt then
  if hac : Specie.RefChainUniform.accOkB (Specie.RefChainUniform.accGroups 130) Specie.RefChainUniform.workGroups (Specie.RefChainUniform.accGroups 131) 0 0 = true then
  if hmc : Specie.RefChainPrim.Qprod.MAXCB = 2 then
  if hg131 : Specie.RefChainTipLock.bodyGateLockB (Specie.RefChainTipLock.tipBodyOf (Specie.RefChainBlock130Lock.tipRingNext d130) d) = true then
  if hg130 : Specie.RefChainBlock130Lock.bodyGateRegB (Specie.RefChainBlock130Lock.tipBodyOf d130) = true then
    have _ := chained_131 Tgt (Specie.Protocol.SupplyLedger.writeL Specie.Protocol.SupplyLedger.genesisLedger o1.slot o1.coin) (fun _ => []) RA
      d130 o1 cid p __MC0__ __MS0__ hd130 d tx i0 oc a o mcL m.1 m.2 hd htx hrel hin hout hmat hlock hislot hne hB F T LF
      hpow hps hrr0 hbr0 hrr hsr hex hbr hsa hnb hT2 hw hac hmc hg131 hg130
    IO.eprintln "  ****  chained_131 APPLIED"
    IO.eprintln "        a `Chained` STEP over the LOCK tip -- its signature verified at the owner block 130 paid,"
    IO.eprintln "        SpendsAgree discharged over the coin the ledger holds at the spent slot."
  else IO.eprintln "  FAIL  the production decoder's (register) gate fails on block 130's body"
  else IO.eprintln "  FAIL  the production decoder's (lock) gate fails on the tip body"
  else IO.eprintln "  FAIL  MAXCB is not 2"
  else IO.eprintln "  FAIL  the accumulator does not close at 131"
  else IO.eprintln "  FAIL  the work groups are not this target's work"
  else IO.eprintln "  FAIL  header 131's nBits is negative"'''.replace("__MC0__", mc0).replace("__MS0__", ms0)

body_lines = BODY131.split("\n")
head_steps = [("l", l) for ev in EV for l in ev.split("\n")]
M131 = M131_HEAD + "\n".join(nest(STEPS131 + head_steps + CHECK_GUARDS, body_lines, 2)) + '\n  IO.eprintln "  ==== done (the lock tip as a structure) ===="\n'

d = one(d, "def main93 : IO Unit := do\n", M131.lstrip("\n") + "\ndef main93 : IO Unit := do\n", "main131V before main93")
d = one(d, "  Specie.RefChainUniformLock.main130V\n", "  Specie.RefChainUniformLock.main130V\n  Specie.RefChainUniformLock.main131V\n", "main call")
out = R / "ci/lean/refchain_tip_driver_lock.lean"
out.write_text("-- GENERATED by ci/gen_refchain_driver_lock.py from the register driver (ci/lean/refchain_tip_driver_register.lean). Do not edit.\n" + d)
print("wrote", out, len(d.splitlines()), "lines")
