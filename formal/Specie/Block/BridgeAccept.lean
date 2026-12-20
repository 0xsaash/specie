import Specie.Machines.BridgeModel
import Specie.Block.BridgeEnvelope
import Specie.Block.BridgeFinite
import Mathlib.Tactic

/-!
Bridge release acceptance: the decision procedures and what each one can supply (model level).
The stateless gate (`accept_release_stateless`) is state-independent, so it cannot supply
registration provenance, reserve cover or nullifier freshness; those come from the stateful
application (`apply_releases`) and the node path. The three suppliers are separate structures.
Proves: the stateless procedure `acceptB` is correct in both directions; the stateful procedure
over the finite slot representation is sound; the three together yield `ReleaseAcceptedM`; and
`stateless_insufficient` shows the split is real. Also relates the release gross bound to
stateless acceptance and shows the converse fails. Not proved here: that the Rust and C++ code
execute these procedures. The KAT harnesses show agreement only at exported inputs.
-/

set_option linter.unusedVariables false
set_option autoImplicit false

namespace Specie.Block.BridgeAccept

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.BridgeModel Specie.Block.BridgeEnvelope Specie.Block.BridgeFinite

/-- Everything the three decisions read, with field names following the production names. -/
structure AcceptInputs where
  chain : Word
  gross : Int
  net : Int
  height : Int
  dest : Word
  nf : Word
  params : RegParams
  pi : BurnPI
  witnessVkCommit : Word
  regVkCommit : Word
  regBurnContract : Word
  regAnchor : Word


/-- The facts the stateless gate establishes, step by step; no conjunct mentions bridge state. -/
structure StatelessAccept (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop) (a : AcceptInputs) : Prop where
  amount_range : a.gross ≤ Q.A_MAX
  net_derived : a.net = a.gross - Specie.Protocol.releaseFee Q H a.height a.gross
  gross_cap : 0 ≤ a.gross ∧ a.gross ≤ Q.MAX_RELEASE_AMOUNT
  fold_binds : chainIdFold Q H a.params = a.chain
  param5_is_record : a.params.releaseVkCommit = a.regVkCommit
  param2_is_record : a.params.burnContract = a.regBurnContract
  param3_is_record : a.params.anchorGenesis = a.regAnchor
  vk_is_registered : a.witnessVkCommit = a.regVkCommit
  -- `BV` is the foreign proof system, a parameter that is never derived; it is therefore not part
  -- of `acceptB` and stays a separate hypothesis.
  proof_verifies : BV a.witnessVkCommit a.pi
  pi_chain : a.pi.chain = a.chain
  pi_dest : a.pi.dest = a.dest
  pi_nf : a.pi.nf = a.nf
  pi_amount : a.pi.amount = amountWord a.gross
  pi_anchor : a.pi.anchor = a.regAnchor
  pi_contract : a.pi.contract = a.regBurnContract
  above_floor : Q.FLOOR ≤ a.net


/-- The comparisons the stateless gate makes, as a decision procedure (proof verification excluded). -/
def acceptB (Q : Params) (H : Prim) (a : AcceptInputs) : Bool :=
  decide (a.gross ≤ Q.A_MAX)
  && decide (a.net = a.gross - releaseFee Q H a.height a.gross)
  && decide (0 ≤ a.gross ∧ a.gross ≤ Q.MAX_RELEASE_AMOUNT)
  && wEqB (chainIdFold Q H a.params) a.chain
  && wEqB a.params.releaseVkCommit a.regVkCommit
  && wEqB a.params.burnContract a.regBurnContract
  && wEqB a.params.anchorGenesis a.regAnchor
  && wEqB a.witnessVkCommit a.regVkCommit
  && wEqB a.pi.chain a.chain
  && wEqB a.pi.dest a.dest
  && wEqB a.pi.nf a.nf
  && wEqB a.pi.amount (amountWord a.gross)
  && wEqB a.pi.anchor a.regAnchor
  && wEqB a.pi.contract a.regBurnContract
  && decide (Q.FLOOR ≤ a.net)

/-- `acceptB` plus a verified proof iff `StatelessAccept`, so a refusal means a check failed. -/
theorem statelessAccept_iff_acceptB (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop) (a : AcceptInputs) :
    StatelessAccept Q H BV a ↔ (acceptB Q H a = true ∧ BV a.witnessVkCommit a.pi) := by
  simp only [acceptB, Bool.and_eq_true, decide_eq_true_eq, wEqB_iff, and_assoc]
  constructor
  · intro S
    exact ⟨S.amount_range, S.net_derived, S.gross_cap.1, S.gross_cap.2, S.fold_binds,
      S.param5_is_record, S.param2_is_record, S.param3_is_record, S.vk_is_registered,
      S.pi_chain, S.pi_dest, S.pi_nf, S.pi_amount, S.pi_anchor, S.pi_contract, S.above_floor,
      S.proof_verifies⟩
  · rintro ⟨range, net, lo, hi, fold, vk, contract, anchor, registered,
      pc, pd, pn, pa, panch, pcontract, floor, verified⟩
    exact ⟨range, net, ⟨lo, hi⟩, fold, vk, contract, anchor, registered, verified,
      pc, pd, pn, pa, panch, pcontract, floor⟩


/-- Per-release stateful facts against the registry entering the release phase: slot, cover, fresh nf. -/
structure StatefulAccept (Q : Params) (H : Prim) (b : BridgeM) (a : AcceptInputs) (i : Nat) (e : Entry) : Prop where
  entry : b.reg i = some e
  entry_chain : e.chainId = a.chain
  covered_single : a.gross ≤ e.balance
  nf_fresh : ∀ k l, b.null k = some l → l.v ≠ nfKey Q H a.chain a.nf


/-- Stateful checks for one release against the registry and nullifier set entering the phase. -/
def statefulAcceptB (Q : Params) (rocc : List (Nat × Entry)) (nocc : List (Nat × NLeaf))
    (chain : Word) (gross : Int) (nfk : Word) (i : Nat) : Bool :=
  indexOfB rocc chain i
  && (match regOf rocc i with
      | none => false
      | some e => decide (gross ≤ e.balance))
  && nullAbsentB nocc nfk

/-- Per-step fold check: slot resolves, key absent from current set, current balance covers gross. -/
def debitStepB (Q : Params) (rocc : List (Nat × Entry)) (nocc : List (Nat × NLeaf))
    (chain : Word) (gross : Int) (nfk : Word) (i : Nat) : Bool :=
  indexOfB rocc chain i
  && (match regOf rocc i with
      | none => false
      | some e => decide (gross ≤ e.balance))
  && nullAbsentB nocc nfk

/-- What the per-step procedure supplies for one release inside the release fold. -/
structure ReleaseStepPre (Q : Params) (H : Prim) (b : BridgeM) (chain : Word) (gross : Int) (nf : Word)
    (i : Nat) (e : Entry) : Prop where
  entry : b.reg i = some e
  entry_chain : e.chainId = chain
  covered_single : gross ≤ e.balance
  nf_fresh : ∀ k l, b.null k = some l → l.v ≠ nfKey Q H chain nf

theorem releaseStepPre_of_debitStepB (Q : Params) (H : Prim)
    (rocc : List (Nat × Entry)) (nocc : List (Nat × NLeaf)) (chain : Word) (gross : Int) (nf nfk : Word)
    (i : Nat) (ps : Nat → Option RegParams) (dg : Word)
    (hnfk : nfk = nfKey Q H chain nf)
    (hd : debitStepB Q rocc nocc chain gross nfk i = true) :
    ∃ e, ReleaseStepPre Q H ⟨regOf rocc, nullOf nocc, ps, dg⟩ chain gross nf i e := by
  simp only [debitStepB, Bool.and_eq_true] at hd
  obtain ⟨⟨hidx, hbal⟩, habs⟩ := hd
  obtain ⟨e, hre, hcid, _⟩ := indexOfB_sound hidx
  refine ⟨e, ?_⟩
  rw [hre] at hbal
  simp only [decide_eq_true_eq] at hbal
  exact { entry := hre, entry_chain := hcid, covered_single := hbal,
          nf_fresh := by rw [← hnfk]; exact nullAbsentB_sound habs }

/-- Entering-state acceptance implies the per-step precondition. -/
theorem releaseStepPre_of_statefulAccept (Q : Params) (H : Prim) (b : BridgeM) (a : AcceptInputs)
    (i : Nat) (e : Entry) (T : StatefulAccept Q H b a i e) :
    ReleaseStepPre Q H b a.chain a.gross a.nf i e :=
  { entry := T.entry, entry_chain := T.entry_chain, covered_single := T.covered_single,
    nf_fresh := T.nf_fresh }

/-- Success of `statefulAcceptB` on the represented state supplies `StatefulAccept`. -/
theorem statefulAccept_of_statefulAcceptB (Q : Params) (H : Prim)
    (rocc : List (Nat × Entry)) (nocc : List (Nat × NLeaf)) (a : AcceptInputs) (i : Nat)
    (ps : Nat → Option RegParams) (dg : Word) (nfk : Word)
    (hnfk : nfk = nfKey Q H a.chain a.nf)
    (hd : statefulAcceptB Q rocc nocc a.chain a.gross nfk i = true) :
    ∃ e, StatefulAccept Q H ⟨regOf rocc, nullOf nocc, ps, dg⟩ a i e := by
  simp only [statefulAcceptB, Bool.and_eq_true] at hd
  obtain ⟨⟨hidx, hbal⟩, habs⟩ := hd
  obtain ⟨e, hre, hcid, _⟩ := indexOfB_sound hidx
  refine ⟨e, ?_⟩
  rw [hre] at hbal
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbal
  exact { entry := hre, entry_chain := hcid, covered_single := hbal,
          nf_fresh := by rw [← hnfk]; exact nullAbsentB_sound habs }


/-- Provenance only the node path can give: the gate's registered words come from the slot. -/
structure NodeProvenance (b : BridgeM) (a : AcceptInputs) (i : Nat) (e : Entry) : Prop where
  params_at_slot : b.params i = some a.params
  slot_nonzero : i ≠ 0
  anchor_is_entry : e.anchor = a.regAnchor


/-- The three decisions together supply every conjunct of `ReleaseAcceptedM` (model level). -/
theorem releaseAccepted_of_decisions (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop)
    (b : BridgeM) (a : AcceptInputs) (i : Nat) (e : Entry) (slot : Nat)
    (S : StatelessAccept Q H BV a) (T : StatefulAccept Q H b a i e) (N : NodeProvenance b a i e) :
    ReleaseAcceptedM Q H BV b ⟨a.chain, a.nf, a.net, a.dest, slot, a.gross⟩ := by
  refine ⟨i, e, a.params, a.pi, T.entry, N.slot_nonzero, N.params_at_slot, T.entry_chain, ?_,
    T.covered_single, T.nf_fresh, ?_, S.pi_chain, S.pi_dest, S.pi_nf, S.pi_amount, ?_, ?_, ?_⟩
  ·
    rw [S.fold_binds, T.entry_chain]
  ·
    -- The proof verified under the witnessed VK commit, which equals the params' registered commit.
    rw [S.param5_is_record, ← S.vk_is_registered]; exact S.proof_verifies
  · rw [S.pi_anchor, S.param3_is_record]
  · rw [S.pi_anchor, N.anchor_is_entry]
  · rw [S.pi_contract, S.param2_is_record]

/-- No release is accepted at genesis: only the sentinel is registered, so non-zero slots are empty. -/
theorem releaseAccepted_impossible_at_genesis (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop)
    (r : Release) : ¬ ReleaseAcceptedM Q H BV genesisBridge r := by
  rintro ⟨i, e, p, π, hreg, hi0, -, -, -, -, -, -, -, -, -, -, -, -, -⟩
  have : genesisBridge.reg i = none := by
    simp only [genesisBridge, genesisReg]
    exact if_neg hi0
  rw [this] at hreg
  cases hreg

/-- Conformant gate inputs: each compared value is set to what it is compared against. -/
def witnessInputs (Q : Params) (H : Prim) (p : RegParams) (height gross : Int) (dest nf : Word) : AcceptInputs :=
  { chain := chainIdFold Q H p, height := height, gross := gross, net := gross - releaseFee Q H height gross, dest := dest, nf := nf, params := p,
    pi := { amount := amountWord gross, dest := dest, nf := nf,
            chain := chainIdFold Q H p, anchor := p.anchorGenesis, contract := p.burnContract },
    witnessVkCommit := p.releaseVkCommit, regVkCommit := p.releaseVkCommit,
    regBurnContract := p.burnContract, regAnchor := p.anchorGenesis }

theorem witnessInputs_stateless (Q : Params) (H : Prim) (p : RegParams) (height gross : Int) (dest nf : Word)
    (hmax : gross ≤ Q.A_MAX) (hcap : 0 ≤ gross ∧ gross ≤ Q.MAX_RELEASE_AMOUNT)
    (hfloor : Q.FLOOR ≤ gross - releaseFee Q H height gross) :
    StatelessAccept Q H (fun _ _ => True) (witnessInputs Q H p height gross dest nf) :=
  { amount_range := hmax, net_derived := rfl, gross_cap := hcap, fold_binds := rfl, param5_is_record := rfl, param2_is_record := rfl,
    param3_is_record := rfl, vk_is_registered := rfl, proof_verifies := trivial,
    pi_chain := rfl, pi_dest := rfl, pi_nf := rfl, pi_amount := rfl, pi_anchor := rfl,
    pi_contract := rfl,
    above_floor := hfloor }

/-- Some inputs pass the stateless gate yet fail `ReleaseAcceptedM`: stateless success is not enough. -/
theorem stateless_insufficient (Q : Params) (H : Prim) (p : RegParams) (height gross : Int) (dest nf : Word)
    (hmax : gross ≤ Q.A_MAX) (hcap : 0 ≤ gross ∧ gross ≤ Q.MAX_RELEASE_AMOUNT)
    (hfloor : Q.FLOOR ≤ gross - releaseFee Q H height gross) (slot : Nat) :
    ∃ (a : AcceptInputs) (BV : Word → BurnPI → Prop),
      StatelessAccept Q H BV a ∧
      ¬ ReleaseAcceptedM Q H BV genesisBridge ⟨a.chain, a.nf, a.net, a.dest, slot, a.gross⟩ :=
  ⟨witnessInputs Q H p height gross dest nf, fun _ _ => True,
   witnessInputs_stateless Q H p height gross dest nf hmax hcap hfloor,
   releaseAccepted_impossible_at_genesis _ _ _ _⟩

/-- The per-chain aggregate cover rule implies per-release cover for each member, given gross ≥ 0. -/
theorem covered_of_aggregate (Q : Params) (r : RegistryM) (rels : List Release) (rl : Release)
    (hmem : rl ∈ rels) (hnn : ∀ x ∈ rels, 0 ≤ x.gross) (C : ReleaseCover Q r rels) :
    ∃ i e, r i = some e ∧ e.chainId = rl.chain ∧ rl.gross ≤ e.balance := by
  obtain ⟨i, e, hre, hcid, hsum⟩ := C rl hmem
  refine ⟨i, e, hre, hcid, le_trans ?_ hsum⟩
  refine List.single_le_sum (fun y hy => ?_) _ ?_
  · obtain ⟨x, hxf, rfl⟩ := List.mem_map.mp hy
    exact hnn x (List.mem_of_mem_filter hxf)
  · exact List.mem_map.mpr ⟨rl, List.mem_filter.mpr ⟨hmem, by simp⟩, rfl⟩


/-- Gate input built from a wire release; the witness values are supplied, not provenanced. -/
def acceptInputsOf (height : Int) (r : Release) (p : RegParams) (π : BurnPI) (wvk rvk rbc ra : Word) : AcceptInputs :=
  { chain := r.chain, height := height, gross := r.gross, net := r.net, dest := r.dest, nf := r.nf,
    params := p, pi := π, witnessVkCommit := wvk,
    regVkCommit := rvk, regBurnContract := rbc, regAnchor := ra }

/-- Premise: every release in the body passes the model stateless gate (assumed, not established). -/
def ReleasesStatelessAccepted {Sig : Type} (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop)
    (height : Int) (body : Body Sig) : Prop :=
  ∀ r ∈ body.releases, ∃ (p : RegParams) (π : BurnPI) (wvk rvk rbc ra : Word),
    StatelessAccept Q H BV (acceptInputsOf height r p π wvk rvk rbc ra)

/-- Every release gross is within the amount domain; also supplied by a successful wire parse. -/
def ReleasesGrossBounded {Sig : Type} (Q : Params) (body : Body Sig) : Prop :=
  ∀ r ∈ body.releases, r.gross ≤ Q.A_MAX

/-- Projects the gross bound out of stateless acceptance; it does not discharge the other fields. -/
theorem release_gross_le_amax {Sig : Type} {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop}
    {height : Int} {body : Body Sig} (SA : ReleasesStatelessAccepted Q H BV height body) : ReleasesGrossBounded Q body := by
  intro r hr
  obtain ⟨p, π, wvk, rvk, rbc, ra, S⟩ := SA r hr
  exact S.amount_range

/-- With a verifier that accepts nothing, no body carrying a release is stateless-accepted. -/
theorem statelessAccepted_impossible_of_empty_verifier {Sig : Type} (Q : Params) (H : Prim)
    (height : Int) (body : Body Sig) (hne : body.releases ≠ []) :
    ¬ ReleasesStatelessAccepted Q H (fun _ _ => False) height body := by
  intro SA
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨p, π, wvk, rvk, rbc, ra, S⟩ := SA r hr
  exact S.proof_verifies

/-- A body can satisfy the gross bound without stateless acceptance, so the converse fails. -/
theorem grossBounded_not_imply_statelessAccepted {Sig : Type} (Q : Params) (H : Prim)
    (height : Int) (hfa : Q.F_FEE ≤ Q.A_MAX) :
    ∃ body : Body Sig, ReleasesGrossBounded Q body
      ∧ ¬ ReleasesStatelessAccepted Q H (fun _ _ => False) height body := by
  refine ⟨{ coinbase := [], txs := [],
            releases := [{ chain := ZERO, nf := ZERO, net := 0, gross := Q.F_FEE, dest := ZERO, slot := 0 }],
            matured := [], words := [] }, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    simpa using hfa
  · exact statelessAccepted_impossible_of_empty_verifier Q H height _ (by simp)

/-- The fee floor makes each release's net amount at most its authenticated gross. -/
theorem release_net_le_amax {Sig : Type} {Q : Params} {H : Prim} {height : Int} {body : Body Sig}
    (hfee : 0 ≤ Q.F_FEE) (GB : ReleasesGrossBounded Q body)
    (derived : ∀ r ∈ body.releases, r.net = r.gross - releaseFee Q H height r.gross) :
    ∀ r ∈ body.releases, r.net ≤ Q.A_MAX := by
  intro r hr
  have nonneg : 0 ≤ releaseFee Q H height r.gross := le_trans hfee (le_max_left _ _)
  rw [derived r hr]
  exact le_trans (Int.sub_le_self _ nonneg) (GB r hr)

end Specie.Block.BridgeAccept
