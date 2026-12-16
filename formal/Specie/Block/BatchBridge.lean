import Specie.Block.BatchBurn
import Specie.Block.BatchPayload
import Specie.Block.BridgeBlockExec
import Specie.Block.BlockComposition

/-!
Batched bridge releases at block level. A block's release tail is split into groups, one per
foreign batch witness; each group is screened against the registry left by the transaction
phase (occupied slot, chain identifier, burn contract, key commitment, statement anchor) and
its proof bytes are checked by an abstract foreign verifier. The amount and nullifier fold then
runs on the same registry. Any failing batch rejects the whole block. The theorems show that a
successful run supplies the bridge conjuncts that the normal block-soundness theorem expects.
-/

set_option autoImplicit false

namespace Specie.Block.BatchBridge

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.BridgeModel
open Specie.Block.BridgeFinite Specie.Block.BridgeRegExec Specie.Block.BridgeEnvelope
open Specie.Block.BridgeExec Specie.Block.BridgeBlockExec
open Specie.Machines.BridgeShape (MAX_RELEASE_BATCHES)

/-- Foreign verifier: from key and proof bytes, the used key commitment and the verified statement. -/
abbrev Verify := List Specie.CV2.Byte → List Specie.CV2.Byte → Option (Word × BatchBurn.Statement)

structure Group where
  wire : BatchPayload.BatchWitness
  records : List (Release × StepWitness)
  registrySlot : Nat

def Group.releases (g : Group) : List Release := g.records.map Prod.fst

/-- Assigns consecutive release records to each batch witness; the slot index is only a hint. -/
def groupsOf (slot : BatchPayload.BatchWitness → Nat) (records : List (Release × StepWitness)) :
    List BatchPayload.BatchWitness → List Group
  | [] => []
  | w :: rest => ⟨w, records.take w.count, slot w⟩ :: groupsOf slot (records.drop w.count) rest

theorem groupsOf_wire (slot : BatchPayload.BatchWitness → Nat) :
    ∀ ws records, (groupsOf slot records ws).map Group.wire = ws := by
  intro ws
  induction ws with
  | nil => intro records; rfl
  | cons w ws ih => intro records; simp [groupsOf, ih]

theorem groupsOf_records (slot : BatchPayload.BatchWitness → Nat) :
    ∀ ws (records : List (Release × StepWitness)), records.length = (ws.map BatchPayload.BatchWitness.count).sum →
      (groupsOf slot records ws).flatMap Group.records = records := by
  intro ws
  induction ws with
  | nil =>
    intro records len
    simp at len
    simp [len, groupsOf]
  | cons w ws ih =>
    intro records len
    simp only [List.map_cons, List.sum_cons] at len
    have remaining : (records.drop w.count).length = (ws.map BatchPayload.BatchWitness.count).sum := by
      rw [List.length_drop, len]; omega
    simp [groupsOf, ih _ remaining]

def item (r : Release) : BatchBurn.Item := ⟨amountWord r.gross, r.dest, r.nf⟩

/-- State-dependent batch screen: the occupied slot's registered parameters match the batch. -/
def Screened (Q : Params) (H : Prim) (height : Int) (verify : Verify)
    (reg : RegistryM) (ps : Nat → Option RegParams) (g : Group) : Prop :=
  ∃ (e : Entry) (p : RegParams) (vk : Word) (s : BatchBurn.Statement),
    reg g.registrySlot = some e ∧ ps g.registrySlot = some p ∧ g.registrySlot ≠ 0 ∧
    verify g.wire.witness.vkBytes g.wire.witness.proofBytes = some (vk,s) ∧
    vk = p.releaseVkCommit ∧ g.wire.witness.paramWords.releaseVkCommit = vk ∧
    g.wire.witness.paramWords.burnContract = p.burnContract ∧ s.contract = p.burnContract ∧
    s.anchor = e.anchor ∧ s.chain = e.chainId ∧ chainIdFold Q H g.wire.witness.paramWords = s.chain ∧
    EnvelopeOk launchEnvelope g.wire.witness.paramWords ∧
    0 < s.count ∧ s.count ≤ bridgeOpLimit ∧ s.count = g.wire.count ∧ s.count = g.releases.length ∧
    s.digest = BatchBurn.digest H (g.releases.map item)
      (lo16 Q.netId) (hi16 Q.netId) (lo16 (Q.forkIdAt height)) (hi16 (Q.forkIdAt height)) ∧
    ∀ r ∈ g.releases, r.chain = s.chain ∧ 0 ≤ r.gross ∧ r.gross ≤ Q.A_MAX ∧
      r.gross ≤ Q.MAX_RELEASE_AMOUNT ∧ r.net = r.gross - releaseFee Q H height r.gross ∧ Q.FLOOR ≤ r.net

/-- Decidable local screen for the returned key and statement; proof checking is left to `verify`. -/
def screenB (Q : Params) (H : Prim) (height : Int) (verify : Verify)
    (reg : RegistryM) (ps : Nat → Option RegParams) (g : Group) : Bool :=
  match reg g.registrySlot, ps g.registrySlot, verify g.wire.witness.vkBytes g.wire.witness.proofBytes with
  | some e, some p, some (vk,s) =>
    decide (g.registrySlot ≠ 0) && wEqB vk p.releaseVkCommit &&
    wEqB g.wire.witness.paramWords.releaseVkCommit vk &&
    wEqB g.wire.witness.paramWords.burnContract p.burnContract && wEqB s.contract p.burnContract &&
    wEqB s.anchor e.anchor && wEqB s.chain e.chainId &&
    wEqB (chainIdFold Q H g.wire.witness.paramWords) s.chain && EnvelopeOkB launchEnvelope g.wire.witness.paramWords &&
    decide (0 < s.count ∧ s.count ≤ bridgeOpLimit ∧ s.count = g.wire.count ∧ s.count = g.releases.length) &&
    wEqB s.digest (BatchBurn.digest H (g.releases.map item)
      (lo16 Q.netId) (hi16 Q.netId) (lo16 (Q.forkIdAt height)) (hi16 (Q.forkIdAt height))) &&
    g.releases.all (fun r => wEqB r.chain s.chain && decide (0 ≤ r.gross ∧ r.gross ≤ Q.A_MAX ∧
      r.gross ≤ Q.MAX_RELEASE_AMOUNT ∧ r.net = r.gross - releaseFee Q H height r.gross ∧ Q.FLOOR ≤ r.net))
  | _,_,_ => false

theorem screenB_iff (Q : Params) (H : Prim) (height : Int) (verify : Verify)
    (reg : RegistryM) (ps : Nat → Option RegParams) (g : Group) :
    screenB Q H height verify reg ps g = true ↔ Screened Q H height verify reg ps g := by
  cases he : reg g.registrySlot <;> cases hp : ps g.registrySlot <;>
    cases hv : verify g.wire.witness.vkBytes g.wire.witness.proofBytes <;>
    try simp [screenB, Screened, he, hp, hv]
  rename_i pair
  obtain ⟨vk,s⟩ := pair
  simp [wEqB_iff, envelopeOkB_iff, and_assoc, Prod.mk.injEq]
  intro _ key
  rw [key]
  simp

/-- Per-release receipt for `ValidBlock`: the release is bound to a verified batch statement. -/
def Receipt (H : Prim) (verify : Verify) (_parent : BridgeM) (r : Release) : Prop :=
  ∃ vk anchor contract n0 n1 d0 d1,
    BatchBurn.verifiedMember H (fun key s => ∃ k proof, verify k proof = some (key,s)) vk
      ⟨amountWord r.gross, r.dest, r.nf, r.chain, anchor, contract⟩ n0 n1 d0 d1

theorem receipt_of_screened {Q : Params} {H : Prim} {height : Int} {verify : Verify}
    {reg : RegistryM} {ps : Nat → Option RegParams} {g : Group}
    (pass : Screened Q H height verify reg ps g) (parent : BridgeM) {r : Release} (hr : r ∈ g.releases) :
    Receipt H verify parent r := by
  obtain ⟨e,p,vk,s,_,_,_,ver,_,_,_,_,_,_,_,_,nz,cap,_,len,dig,items⟩ := pass
  exact ⟨vk,s.anchor,s.contract, lo16 Q.netId, hi16 Q.netId, lo16 (Q.forkIdAt height), hi16 (Q.forkIdAt height),
    s,g.releases.map item,⟨_,_,ver⟩,nz,cap,by simpa using len,
    dig,(items r hr).1,rfl,rfl,List.mem_map.mpr ⟨r,hr,rfl⟩⟩

/-- Receipts and release fold all use the registry returned by the same transaction phase. -/
def Step {Sig : Type} (Q : Params) (H : Prim) (height : Int) (verify : Verify)
    (parent : BridgeM) (txs : List (Tx Sig)) (rs : List Release) (after : BridgeM) : Prop :=
  ∃ (reg : RegistryM) (ps : Nat → Option RegParams) (groups : List Group), TxsStep parent.reg parent.params txs reg ps ∧
    groups.length ≤ MAX_RELEASE_BATCHES ∧ rs.length ≤ bridgeOpLimit ∧ groups.flatMap Group.releases = rs ∧
    (∀ g ∈ groups, Screened Q H height verify reg ps g) ∧ ReleaseCover Q reg rs ∧
    ReleasesStep Q H ⟨reg,parent.null,ps,bridgeDigestM H txs rs⟩ rs after

theorem effects_of_step {Sig : Type} {Q : Params} {H : Prim} {height : Int} {verify : Verify}
    {parent after : BridgeM} {txs : List (Tx Sig)} {rs : List Release}
    (h : Step Q H height verify parent txs rs after) : BridgeStepM Q H parent txs rs after := by
  obtain ⟨reg,ps,_,tx,_,_,_,_,cover,run⟩ := h
  exact ⟨reg,ps,tx,cover,run⟩

/-- A successful step supplies the bridge conjuncts at the block-soundness entry point. -/
theorem nativeBridge_of_step {Sig Ring : Type} {Q : Params} {H : Prim} {verify : Verify}
    (ctx : Context Sig Ring BridgeM) (hdr : Header) (body : Body Sig) (after : BridgeM)
    (step : Step Q H hdr.height verify ctx.bridge body.txs body.releases after)
    (root : hdr.bridgeRoot = bridgeRootM Q H after) :
    BlockComposition.NativeBridge (Step Q H hdr.height verify) (bridgeRootM Q H) (Receipt H verify)
      ctx hdr body after := by
  refine ⟨?_, step, root⟩
  obtain ⟨reg,ps,groups,_,_,_,bind,pass,_,_⟩ := step
  intro r hr
  rw [← bind,List.mem_flatMap] at hr
  obtain ⟨g,hg,hr⟩ := hr
  exact receipt_of_screened (pass g hg) ctx.bridge hr

/-- Runs transactions, then screens every batch and folds amounts and nullifiers; any failure rejects. -/
def run {Sig : Type} (Q : Params) (E : EnvelopeParams) (H : Prim) (height : Int)
    (verify : Verify) (tws : List (Tx Sig × TxWitness)) (groups : List Group)
    (regs : List (Nat × Entry))
    (params : List (Nat × RegParams)) (nulls : List (Nat × NLeaf)) :
    Option (List (Nat × Entry) × List (Nat × RegParams) × List (Nat × NLeaf)) :=
  match runTxs Q E tws regs params with
  | none => none
  | some (r,p) =>
    if groups.length ≤ MAX_RELEASE_BATCHES ∧ (groups.flatMap Group.records).length ≤ bridgeOpLimit then
      if groups.all (screenB Q H height verify (regOf r) (paramsOf p)) then
        (runBlockReleases Q (groups.flatMap Group.records) r nulls).map (fun (out,n) => (out,p,n))
      else none
    else none

theorem run_iff {Sig : Type} (Q : Params) (E : EnvelopeParams) (H : Prim) (height : Int)
    (verify : Verify) (tws : List (Tx Sig × TxWitness)) (groups : List Group)
    (regs out : List (Nat × Entry))
    (params ps : List (Nat × RegParams)) (nulls ns : List (Nat × NLeaf)) :
    run Q E H height verify tws groups regs params nulls = some (out,ps,ns) ↔
    ∃ r, runTxs Q E tws regs params = some (r,ps) ∧ (groups.length ≤ MAX_RELEASE_BATCHES ∧ (groups.flatMap Group.records).length ≤ bridgeOpLimit) ∧
      (∀ g ∈ groups, Screened Q H height verify (regOf r) (paramsOf ps) g) ∧
      runBlockReleases Q (groups.flatMap Group.records) r nulls = some (out,ns) := by
  constructor
  · intro ok
    unfold run at ok
    cases ht : runTxs Q E tws regs params with
    | none => simp [ht] at ok
    | some rp =>
      obtain ⟨r,p⟩ := rp
      simp only [ht] at ok
      split at ok
      · rename_i cap
        split at ok
        · rename_i good
          obtain ⟨⟨out',ns'⟩,hr,eq⟩ := Option.map_eq_some_iff.mp ok
          simp only [Prod.mk.injEq] at eq
          obtain ⟨rfl,rfl,rfl⟩ := eq
          exact ⟨r,rfl,cap,fun g hg => (screenB_iff Q H height verify (regOf r) (paramsOf _) g).mp (List.all_eq_true.mp good g hg),hr⟩
        · contradiction
      · contradiction
  · rintro ⟨r, ht, cap, good, hr⟩
    have checks : groups.all (screenB Q H height verify (regOf r) (paramsOf ps)) = true :=
      List.all_eq_true.mpr (fun g hg => (screenB_iff Q H height verify (regOf r) (paramsOf ps) g).mpr (good g hg))
    simp only [run, ht, ite_eq_left cap, checks, ite_true, hr, Option.map_some]

theorem step_of_run {Sig : Type} (Q : Params) (E : EnvelopeParams) (H : Prim) (height : Int)
    (verify : Verify) (tws : List (Tx Sig × TxWitness)) (groups : List Group)
    (regs out : List (Nat × Entry))
    (params ps : List (Nat × RegParams)) (nulls ns : List (Nat × NLeaf)) (previousDigest : Word)
    (keys : ∀ w ∈ groups.flatMap Group.records, w.2.nfk = nfKey Q H w.1.chain w.1.nf)
    (ok : run Q E H height verify tws groups regs params nulls = some (out,ps,ns)) :
    Step Q H height verify ⟨regOf regs,nullOf nulls,paramsOf params,previousDigest⟩
      (tws.map Prod.fst) ((groups.flatMap Group.records).map Prod.fst)
      ⟨regOf out,nullOf ns,paramsOf ps,bridgeDigestM H (tws.map Prod.fst) ((groups.flatMap Group.records).map Prod.fst)⟩ := by
  obtain ⟨r,tx,cap,pass,release⟩ := (run_iff Q E H height verify tws groups regs out params ps nulls ns).mp ok
  have effects := runBlockReleases_sound Q H (paramsOf ps)
    (bridgeDigestM H (tws.map Prod.fst) ((groups.flatMap Group.records).map Prod.fst)) (groups.flatMap Group.records) r out nulls ns keys release
  exact ⟨regOf r,paramsOf ps,groups,txsStep_of_runTxs Q E tws regs r params ps tx,cap.1,by simpa using cap.2,by rw [List.map_flatMap]; rfl,pass,effects⟩

/-- Reads the release tail, checks hinted nullifier keys and runs the batches; returns releases read. -/
def runWire {Sig : Type} (Q : Params) (E : EnvelopeParams) (H : Prim) (height : Int)
    (verify : Verify) (tws : List (Tx Sig × TxWitness)) (bytes : ReleaseWireParse.Bytes)
    (witness : ReleaseWireParse.PlacedRecord → StepWitness) (slot : BatchPayload.BatchWitness → Nat)
    (regs : List (Nat × Entry)) (params : List (Nat × RegParams)) (nulls : List (Nat × NLeaf)) :
    Option (List Release × List (Nat × Entry) × List (Nat × RegParams) × List (Nat × NLeaf)) := do
  let tail ← BatchPayload.parseTail Q bytes
  let records := tail.records.map (fun x => (x.atHeight Q H height, witness x))
  if records.all (fun (r,w) => wEqB w.nfk (nfKey Q H r.chain r.nf)) then
    let out ← run Q E H height verify tws (groupsOf slot records tail.batches) regs params nulls
    return (records.map Prod.fst,out)
  else none

/-- A successful wire run supplies the block theorem's bridge facts for the parsed bytes. -/
theorem nativeBridge_of_wire_run {Sig Ring : Type} (Q : Params) (E : EnvelopeParams)
    (H : Prim) (verify : Verify) (ctx : Context Sig Ring BridgeM) (hdr : Header) (body : Body Sig)
    (bytes : ReleaseWireParse.Bytes) (tws : List (Tx Sig × TxWitness)) (txs : tws.map Prod.fst = body.txs)
    (witness : ReleaseWireParse.PlacedRecord → StepWitness) (slot : BatchPayload.BatchWitness → Nat)
    (regs out : List (Nat × Entry)) (params ps : List (Nat × RegParams)) (nulls ns : List (Nat × NLeaf))
    (previousDigest : Word) (parent : ctx.bridge = ⟨regOf regs,nullOf nulls,paramsOf params,previousDigest⟩)
    (ok : runWire Q E H hdr.height verify tws bytes witness slot regs params nulls =
      some (body.releases,out,ps,ns)) :
    let after : BridgeM := ⟨regOf out,nullOf ns,paramsOf ps,bridgeDigestM H body.txs body.releases⟩
    hdr.bridgeRoot = bridgeRootM Q H after →
    BlockComposition.NativeBridge (Step Q H hdr.height verify) (bridgeRootM Q H) (Receipt H verify)
      ctx hdr body after := by
  intro after root
  cases parsed : BatchPayload.parseTail Q bytes with
  | none => simp [runWire,parsed] at ok
  | some tail =>
    let records := tail.records.map (fun x => (x.atHeight Q H hdr.height, witness x))
    let groups := groupsOf slot records tail.batches
    have count : records.length = (tail.batches.map BatchPayload.BatchWitness.count).sum := by
      simpa [records] using tail.cover
    have flat : groups.flatMap Group.records = records := groupsOf_records _ _ _ count
    simp only [runWire,parsed] at ok
    change (if records.all (fun (r,w) => wEqB w.nfk (nfKey Q H r.chain r.nf)) then
      (run Q E H hdr.height verify tws groups regs params nulls).bind
        (fun out => some (records.map Prod.fst,out)) else none) = some _ at ok
    split at ok
    · rename_i pass
      obtain ⟨outcome,ran,values⟩ := Option.bind_eq_some_iff.mp ok
      simp only [Option.some.injEq,Prod.mk.injEq] at values
      obtain ⟨fields,rfl⟩ := values
      have keys : ∀ w ∈ groups.flatMap Group.records, w.2.nfk = nfKey Q H w.1.chain w.1.nf := by
        rw [flat]
        intro w mem
        exact wEqB_iff.mp (List.all_eq_true.mp pass w mem)
      have step := step_of_run Q E H hdr.height verify tws groups regs out params ps nulls ns previousDigest keys ran
      rw [txs,flat,fields,← parent] at step
      exact nativeBridge_of_step ctx hdr body after step root
    · contradiction

end Specie.Block.BatchBridge
