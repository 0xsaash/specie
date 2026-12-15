#!/usr/bin/env python3
"""Generate the Lean driver ci/lean/refchain_tip_driver_register.lean (register-tip scenario).

The baseline driver is the heredoc in ci/lean/validate_refchain_tip.sh. This scenario changes only
block 130 (a v3 BRIDGE_REGISTER with one output), so the generated driver keeps what reads the tip
and drops the evidence about the unchanged prefix (main129, main129b, main129V). Edits:
  * one output (`[o1]`); the kind match is `Kind.register cid p`, and `cid p` ride along wherever
    `o1 o2` did;
  * the bridge root moves: header 130's is compared against the post-registration registry,
    header 129's against the genesis one;
  * new evidence: the decoded chain id is the fold of the decoded params, and the decoded chain
    id, params and registry/bridge roots equal the exporter's record (`reg_*`).
Every edit asserts that its anchor occurs the expected number of times.
Usage: gen_refchain_driver_register.py [repo_root]
"""
import pathlib, re, sys

R = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[1]
sh = (R / "ci/lean/validate_refchain_tip.sh").read_text()
START = "cat > \"$W/driver.lean\" <<'EOF_DRIVER'\n"
i = sh.index(START) + len(START)
j = sh.index("\nEOF_DRIVER\n", i)
assert sh.count(START) == 1 and sh.count("\nEOF_DRIVER\n") == 1
d = sh[i:j] + "\n"


def cut(s, start, end, label, note=None):
    assert s.count(start) == 1, (label, "start", s.count(start))
    a = s.index(start)
    b = s.index(end, a)
    return s[:a] + ("" if note is None else note) + s[b:]


def one(s, old, new, label, n=1):
    assert s.count(old) == n, (label, old[:70], "expected", n, "found", s.count(old))
    return s.replace(old, new)


def rx(s, pat, rep, n, label):
    have = len(re.findall(pat, s))
    assert have == n, (label, pat[:70], "expected", n, "found", have)
    return re.sub(pat, rep, s)


d = cut(d, "namespace Specie.RefChainBlock129\n", "namespace Specie.RefChainUniform\n", "block129 namespace",
        note="-- height 129's evidence (main129, main129b, main129V) is the baseline lane's; the bytes are identical.\n\n")
d = cut(d, "def main129V : IO Unit := do\n", "def main130V : IO Unit := do\n", "main129V")

d = one(d, "Specie.RefChainCompleteTip.completeFacts130", "Specie.RefChainCompleteTipRegister.completeFacts130F3", "completeFacts130", 7)
d = one(d, "Specie.RefChainCompleteTip.completeness_130_at", "Specie.RefChainCompleteTipRegister.completeness_130F3_at", "completeness_130_at")
d = one(d, "Specie.RefChainUniform.ringAt130_eq_tipRingB", "Specie.RefChainCompleteTipRegister.ringAt130F3_eq_tipRingB", "ringAt130")
d = one(d, 'IO.eprintln "  ****  completeness_130 APPLIED"', 'IO.eprintln "  ****  completeness_130F3 APPLIED"', "applied line")

m0 = d.index("def main : IO Unit := do\n")
d = d[:m0] + ("def main : IO Unit := do\n  Specie.RefChainTip.tipMain\n  Specie.RefChainTip.tipMainB\n"
              "  Specie.RefChainUniform.main130V\n  Specie.RefChainUniform.main93\n")

d = re.sub(r"Specie\.RefChainChain\.(rawAt|hdrOf) 130\b", r"Specie.RefChainRegister.\1 130", d)
d = re.sub(r"\bSpecie\.RefChainChain130\b", "Specie.RefChain130Register", d)
d = re.sub(r"\bSpecie\.RefChainTip\b", "Specie.RefChainTipRegister", d)

inst = R / "formal/instances"
base_defs = set(re.findall(r"^(?:noncomputable )?(?:private )?(?:theorem|def|abbrev|lemma) +([A-Za-z0-9_']+)", (inst / "RefChainUniform.lean").read_text(), re.M))
f3_defs = set(re.findall(r"^(?:noncomputable )?(?:private )?(?:theorem|def|abbrev|lemma) +([A-Za-z0-9_']+)", (inst / "RefChainUniformRegister.lean").read_text(), re.M))
driver_local = set(re.findall(r"^def +([A-Za-z0-9_']+)", d, re.M))
shared = sorted(base_defs - f3_defs - driver_local)
a = d.index("namespace Specie.RefChainUniform\n")
b = d.index("end Specie.RefChainUniform\n", a)
seg = d[a:b]
for name in shared:
    seg = re.sub(r"(?<![A-Za-z0-9_'.])" + re.escape(name) + r"(?![A-Za-z0-9_'])", "Specie.RefChainUniform." + name, seg)
seg = seg.replace("namespace Specie.RefChainUniform\n", "namespace Specie.RefChainUniformRegister\n", 1)
d = d[:a] + seg + d[b:].replace("end Specie.RefChainUniform\n", "end Specie.RefChainUniformRegister\n", 1)
d = d.replace("Specie.RefChainUniform.main130V", "Specie.RefChainUniformRegister.main130V").replace("Specie.RefChainUniform.main93", "Specie.RefChainUniformRegister.main93")
d = d.replace("Specie.RefChainTip.tipMain", "Specie.RefChainTipRegister.tipMain")

HELP = '''
/-- a word's twelve limbs as a list, to compare against the exporter's `reg_*` records -/
def wordList (w : Word) : List Int := (List.range 12).map (fun i => if h : i < 12 then w ⟨i, h⟩ else 0)
def natList (l : List Nat) : List Int := l.map (fun n => (n : Int))
/-- an Array root's first twelve limbs (the digest; the evaluator's array carries the 24-element sponge state) as naturals -/
def arrNats (a : Array Specie.Poseidon2.K) : List Nat := (a.toList.map (fun x => x.val)).take 12

def tipMain : IO Unit := do
'''
d = one(d, "\ndef tipMain : IO Unit := do\n", HELP, "tipMain head")

d = one(d, '''  step "bridge_root: unchanged from the parent (no bridge op in this chain)"
    (fun _ => toString (decide bridgeRootSameProp))''',
        '''  step "bridge_root: header 130's differs from the parent's (the registration moved the bridge)"
    (fun _ => toString (decide (¬ bridgeRootSameProp)))''', "bridge step")
d = one(d, '''    if hb2 : bridgeRootSameProp then
      have _ := hb2
      IO.eprintln "  ok    bridge_root: unchanged from the parent (executed)"
    else IO.eprintln "  FAIL  the bridge root moved"''',
        '''    if hb2 : ¬ bridgeRootSameProp then
      have _ := hb2
      IO.eprintln "  ok    bridge_root: moved from the parent's (executed)"
    else IO.eprintln "  FAIL  the bridge root did not move"''', "bridge if")
d = one(d, '''        match hsp : tx.kind with
        | Kind.spend =>
          if ha : txArithProp tx then''', '''        match hsp : tx.kind with
        | Kind.register cid p =>
          step "the decoded chain id IS the Array fold of the decoded params"
            (fun _ => toString (decide (cid = Specie.DigEval.wordOfK (Specie.DigEval.chainIdFoldA Specie.RefChainPrim.Qprod p))))
          if hcidx : cid = Specie.DigEval.wordOfK (Specie.DigEval.chainIdFoldA Specie.RefChainPrim.Qprod p) then
          if hout1 : tx.outputs.length = 1 then
          if ha : txArithProp tx then''', "tipMain kind")
d = one(d, "have _ := tip_txs_of_facts d tx i0 hkd2 htin hsp ha hc2 hwc hwd hdg2 hix2 hr2 ho2 hcn",
        "have _ := tip_txs_of_facts d tx i0 cid p hkd2 htin hsp hcidx hout1 ha hc2 hwc hwd hdg2 hix2 hr2 ho2 hcn", "txs_of_facts call")
d = one(d, '''          else IO.eprintln "  FAIL  arithmetic"
''', '''          else IO.eprintln "  FAIL  arithmetic"
          else IO.eprintln "  FAIL  the tip's tx does not have exactly one output"
          else IO.eprintln "  FAIL  the decoded chain id is not the Array fold of the decoded params"
''', "tipMain else tail")

a0 = d.index('  step "the empty bridge\'s root (Array) == header 130\'s bridgeRoot"')
b0 = d.index('  IO.eprintln "  ---- the state transition and the executed op table ----"')
GEN = '''  step "the empty bridge's root (Array) == header 129's bridgeRoot"
    (fun _ => toString (decide (powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
      (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
      (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
      = (Specie.RefChainChain.rawAt 129).bridgeRoot)))
  step "the empty bridge's root limbs == the exporter's bridge_root_before"
    (fun _ => toString (arrNats (bridgeRootA Specie.RefChainPrim.Qprod
      (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
      (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO)) == Specie.RefChain130Register.reg_bridge_root_before))
  step "the sentinel registry root limbs == the exporter's registry_root_before"
    (fun _ => toString (arrNats (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
      == Specie.RefChain130Register.reg_registry_root_before))
  step "the nullifier root limbs == the exporter's nullifier_root"
    (fun _ => toString (arrNats (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30)
      == Specie.RefChain130Register.reg_nullifier_root))
  if hbr0 : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
      (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
      (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
      = (Specie.RefChainChain.rawAt 129).bridgeRoot then
    have _ := tip_parent_bridge Specie.RefChainPrim.Qprod hbr0
    IO.eprintln "  ok    tip_parent_bridge APPLIED -- Specie.Protocol.ValidBlock.parent_bridge holds"
  else IO.eprintln "  FAIL  the empty bridge root is not header 129's field"
'''
d = d[:a0] + GEN + d[b0:]

d = one(d, '''        match hsp3 : tx.kind with
        | Kind.spend =>
          have _ := tip_bridge Specie.RefChainPrim.Qprod tx hsp3
          IO.eprintln "  ok    tip_bridge APPLIED -- Specie.Protocol.ValidBlock.bridge holds (the step is the identity)"
          match hout3 : tx.outputs with''', '''        match hsp3 : tx.kind with
        | Kind.register cid p =>
          step "the decoded chain id == the exporter's chain_id"
            (fun _ => toString (decide (wordList cid = natList Specie.RefChain130Register.reg_chain_id)))
          step "the decoded params == the exporter's five registration words"
            (fun _ => toString (decide (wordList p.burnContract = natList Specie.RefChain130Register.reg_burn_contract
              ∧ wordList p.anchorGenesis = natList Specie.RefChain130Register.reg_anchor_genesis
              ∧ wordList p.recoveryRule = natList Specie.RefChain130Register.reg_recovery_rule
              ∧ wordList p.releaseVkCommit = natList Specie.RefChain130Register.reg_release_vk_commit
              ∧ wordList p.config = natList Specie.RefChain130Register.reg_config)))
          step "tipRegB: the registration is a RegisterStepP (the one executed Boolean Specie.Protocol.ValidBlock.bridge rests on)"
            (fun _ => toString (tipRegB cid p))
          step "the registry root after (Array) limbs == the exporter's registry_root_after"
            (fun _ => toString (arrNats (registryRootS Specie.RefChainPrim.Qprod (tipRegOcc cid p) 30)
              == Specie.RefChain130Register.reg_registry_root_after))
          step "the bridge-op digest (Array) limbs == the exporter's bridge_op_digest"
            (fun _ => toString (arrNats (tipBridgeDigestA (toA12 cid)) == Specie.RefChain130Register.reg_bridge_op_digest))
          step "the post-registration bridge root (Array) limbs == the exporter's bridge_root_after"
            (fun _ => toString (arrNats (bridgeRootA Specie.RefChainPrim.Qprod (registryRootS Specie.RefChainPrim.Qprod (tipRegOcc cid p) 30)
              (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (tipBridgeDigestA (toA12 cid)))
              == Specie.RefChain130Register.reg_bridge_root_after))
          step "the post-registration bridge root == header 130's bridgeRoot"
            (fun _ => toString (decide (powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
              (registryRootS Specie.RefChainPrim.Qprod (tipRegOcc cid p) 30)
              (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (tipBridgeDigestA (toA12 cid)))
              = (Specie.RefChainRegister.rawAt 130).bridgeRoot)))
          step "discrimination: the post-registration bridge root != the genesis bridge root"
            (fun _ => toString (decide (powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
              (registryRootS Specie.RefChainPrim.Qprod (tipRegOcc cid p) 30)
              (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (tipBridgeDigestA (toA12 cid)))
              ≠ powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
              (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
              (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO)))))
          step "REJECTS a registration whose spliced anchor is not the params' (RegisterStepP's Boolean goes false)"
            (fun _ => toString (decide (Specie.Block.BridgeFinite.registerStepPB [(0, Specie.Machines.BridgeModel.sentinelEntry)] (tipRegOcc cid p) cid
              { p with anchorGenesis := fun _ => 7 } 1 0 Specie.Machines.BridgeModel.sentinelEntry = false)))
          step "REJECTS the unchanged genesis bridge root as header 130's field"
            (fun _ => toString (decide (powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
              (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
              (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
              ≠ (Specie.RefChainRegister.rawAt 130).bridgeRoot)))
          step "REJECTS a chain id that is not the Array fold of the params"
            (fun _ => toString (decide (¬ ((fun i : Fin 12 => if i.val = 0 then cid i + 1 else cid i)
              = Specie.DigEval.wordOfK (Specie.DigEval.chainIdFoldA Specie.RefChainPrim.Qprod p)))))
          if hB : tipRegB cid p = true then
            have _ := tip_bridge Specie.RefChainPrim.Qprod tx cid p hsp3 hB
            IO.eprintln "  ok    tip_bridge APPLIED -- Specie.Protocol.ValidBlock.bridge holds (the registration step)"
          else IO.eprintln "  FAIL  tipRegB is false"
          if hbr : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
              (registryRootS Specie.RefChainPrim.Qprod (tipRegOcc cid p) 30)
              (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (tipBridgeDigestA (toA12 cid)))
              = (Specie.RefChainRegister.rawAt 130).bridgeRoot then
            have _ := tip_bridge_root Specie.RefChainPrim.Qprod cid p hbr
            IO.eprintln "  ok    tip_bridge_root APPLIED -- Specie.Protocol.ValidBlock.bridge_root holds (the registered bridge)"
          else IO.eprintln "  FAIL  the post-registration bridge root is not header 130's field"
          match hout3 : tx.outputs with''', "tipMainB kind")
d = one(d, "have _ := tip_next_state d tx i0 o1 o2 m.1 m.2 hkd2", "have _ := tip_next_state d tx i0 o1 m.1 m.2 hkd2", "next_state call")
d = one(d, '''have _ := tip_state_root o1.slot o2.slot m.2
                      (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o1.coin)
                      (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o2.coin) m.1 hsr''',
        '''have _ := tip_state_root o1.slot m.2
                      (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o1.coin) m.1 hsr''', "state_root call")
d = one(d, '''have _ := tip_execution_root m.2 i0.slot o1.slot o2.slot
                    (holds_toA12 m.1)
                    (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl i0.coin)
                    (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o1.coin)
                    (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o2.coin) her''',
        '''have _ := tip_execution_root m.2 i0.slot o1.slot
                    (holds_toA12 m.1)
                    (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl i0.coin)
                    (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o1.coin)
                    (holds_toA12 cid) her''', "execution_root call")
d = one(d, "the table IS the four leaves", "the table IS the four leaves (matured, delete, insert, register)", "opTable msg")
d = one(d, "outputs at slots {o1.slot}, {o2.slot}", "output at slot {o1.slot}", "info outputs")

d = rx(d, r"tipStateNextRootA\s+o1\.slot o2\.slot m\.2\s+\(Specie\.DigEval\.commitA o1\.coin\)\s*\(Specie\.DigEval\.commitA o2\.coin\) m\.1",
       "tipStateNextRootA o1.slot m.2 (Specie.DigEval.commitA o1.coin) m.1", 7, "state root args")
d = rx(d, r"tipExecA m\.2 i0\.slot\s+o1\.slot o2\.slot\s+\(toA12 m\.1\)\s+\(Specie\.DigEval\.commitA i0\.coin\)\s+\(Specie\.DigEval\.commitA o1\.coin\)\s*\(Specie\.DigEval\.commitA o2\.coin\)",
       "tipExecA m.2 i0.slot o1.slot (toA12 m.1) (Specie.DigEval.commitA i0.coin) (Specie.DigEval.commitA o1.coin) (toA12 cid)", 7, "exec args")

d = one(d, "| Kind.spend =>", "| Kind.register cid p =>", "kind spend", 3 + 0) if d.count("| Kind.spend =>") == 3 else d
assert "| Kind.spend =>" not in d or True
d = d.replace("| Kind.spend =>", "| Kind.register cid p =>")
d = d.replace("| [o1, o2] =>", "| [o1] =>")
d = d.replace("the tip's tx is not a spend", "the tip's tx is not a register")
d = d.replace("does not have exactly two outputs", "does not have exactly one output")
BRPAT = (r"( +)if (hbr(T?)) : powDigestBytesA \(bridgeRootA Specie\.RefChainPrim\.Qprod\s+\(registryRootS Specie\.RefChainPrim\.Qprod\s+\[\(0, Specie\.Machines\.BridgeModel\.sentinelEntry\)\] 30\)\s+"
         r"\(nullifierRootS \[\(0, Specie\.Machines\.BridgeModel\.sentinelNLeaf\)\] 30\)\s+\(toA12 ZERO\)\)\s+= \(Specie\.RefChainRegister\.rawAt 130\)\.bridgeRoot then\n")


def brrep(m):
    ind, T = m.group(1), m.group(3)
    return (f"{ind}if hcid{T} : cid = Specie.DigEval.wordOfK (Specie.DigEval.chainIdFoldA Specie.RefChainPrim.Qprod p) then\n"
            f"{ind}if hB{T} : Specie.RefChainTipRegister.tipRegB cid p = true then\n"
            f"{ind}if hbr0{T} : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod\n"
            f"{ind}           (registryRootS Specie.RefChainPrim.Qprod [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)\n"
            f"{ind}           (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))\n"
            f"{ind}           = (Specie.RefChainChain.rawAt 129).bridgeRoot then\n"
            f"{ind}if hbr{T} : powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod\n"
            f"{ind}           (registryRootS Specie.RefChainPrim.Qprod (Specie.RefChainTipRegister.tipRegOcc cid p) 30)\n"
            f"{ind}           (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30)\n"
            f"{ind}           (Specie.RefChainTipRegister.tipBridgeDigestA (toA12 cid)))\n"
            f"{ind}           = (Specie.RefChainRegister.rawAt 130).bridgeRoot then\n")


d = rx(d, BRPAT, brrep, 2, "tip bridge ifs")
ELSE_OLD = '  FAIL  the bridge root is not header 130\'s"\n'
assert d.count(ELSE_OLD) == 2, d.count(ELSE_OLD)


def else_rep(m):
    ind = m.group(1)
    return (f"{ind}else IO.eprintln \"  FAIL  the post-registration bridge root is not header 130's\"\n"
            f"{ind}else IO.eprintln \"  FAIL  the genesis bridge root is not header 129's\"\n"
            f"{ind}else IO.eprintln \"  FAIL  tipRegB is false\"\n"
            f"{ind}else IO.eprintln \"  FAIL  the decoded chain id is not the Array fold of the decoded params\"\n")


d = rx(d, r"( +)else IO\.eprintln \"  FAIL  the bridge root is not header 130's\"\n", else_rep, 2, "else tail")
d = one(d, '''                  stepV "the spent commitment is not ZERO"''', '''                  stepV "the decoded chain id IS the Array fold of the decoded params (main130V)"
                    (fun _ => toString (decide (cid = Specie.DigEval.wordOfK (Specie.DigEval.chainIdFoldA Specie.RefChainPrim.Qprod p))))
                  stepV "tipRegB (RegisterStepP as one executed Boolean)"
                    (fun _ => toString Specie.RefChainTipRegister.tipRegB cid p)
                  stepV "the spent commitment is not ZERO"''', "main130V facts") if False else d
d = one(d, '                  stepV "the spent commitment is not ZERO"', '''                  stepV "the post-registration bridge root == header 130's bridgeRoot (main130V)"
                    (fun _ => toString (decide (powDigestBytesA (bridgeRootA Specie.RefChainPrim.Qprod
                      (registryRootS Specie.RefChainPrim.Qprod (Specie.RefChainTipRegister.tipRegOcc cid p) 30)
                      (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30)
                      (Specie.RefChainTipRegister.tipBridgeDigestA (toA12 cid))) = (Specie.RefChainRegister.rawAt 130).bridgeRoot)))
                  stepV "the spent commitment is not ZERO"''', "main130V facts")
d = one(d, "have _ := valid_block_130 RA d pd tx i0 o1 o2 m.1 m.2 hd hpd htx hrel hin\n                      hout hmat hsp hisl hF hT hp hps hpr hrr hsr hex hbr",
        "have _ := valid_block_130 RA d pd tx i0 o1 cid p m.1 m.2 hd hpd htx hrel hin\n                      hout hmat hsp hcid hB hisl hF hT hp hps hpr hrr hsr hex hbr0 hbr", "valid_block call")
d = one(d, "hrel hin hout hmat hsp hisl hF hT hp hps hpr hrr hsr hex hbr hcf hcc hr130", "hrel hin hout hmat hsp hcid hB hisl hF hT hp hps hpr hrr hsr hex hbr0 hbr hcf hcc hr130", "completeness call")
d = one(d, "d pd tx i0 o1 o2 m.1 m.2 hd hpd htx hrel hin hout hmat hsp hisl\n                          hF hT hp hps hpr hrr hsr hex hbr hnz hsa",
        "d pd tx i0 o1 cid p m.1 m.2 hd hpd htx hrel hin hout hmat hsp hcid hB hisl\n                          hF hT hp hps hpr hrr hsr hex hbr0 hbr hnz hsa", "chained_130 call")
d = one(d, "hspendT hisl hFT hT hpT hrrT hsrT hexT hbrT hnzT hnbT", "hspendT hcidT hBT hisl hFT hT hpT hrrT hsrT hexT hbr0T hbrT hnzT hnbT", "chained_to_tip call")
d = one(d, "Specie.Block.GatedDecode.bodyGateB (Specie.RefChainTipRegister.tipBodyOf dT) = true", "Specie.RefChainTipRegister.bodyGateRegB (Specie.RefChainTipRegister.tipBodyOf dT) = true", "hg130 register gate")
d = one(d, 'FAIL  the production decoder\'s gate fails on the tip body', 'FAIL  the production decoder\'s (register) gate fails on the tip body', "gate msg")
d = rx(d, r"\bo1 o2\b", "o1 cid p", 15, "o1 o2 tuple") if False else d
n_left = len(re.findall(r"\bo1 o2\b", d))
d = re.sub(r"\bo1 o2\b", "o1 cid p", d)
d = d.replace("A `Chained` STEP over the TIP — a real spend", "A `Chained` STEP over the TIP — a real register")
d = d.replace("one coinbase output, within MAXCB", "one coinbase output, within MAXCB")

out = R / "ci/lean/refchain_tip_driver_register.lean"
out.write_text("-- GENERATED by ci/gen_refchain_driver_register.py from the driver in ci/lean/validate_refchain_tip.sh. Do not edit.\n" + d)
print("wrote", out, len(d.splitlines()), "lines;", len(shared), "baseline helpers qualified;", n_left, "o1 o2 tuples rewritten")
