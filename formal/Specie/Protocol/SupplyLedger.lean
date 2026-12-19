
import Specie.Protocol.ValidBlock
import Specie.Machines.BridgeModel
import Specie.Protocol.ExecLink
import Mathlib.Tactic

/-!
The supply ledger: accounting needed to state the supply invariant over commitment-only state.

The operational state stores commitments, not amounts, so the live total is not a function of the
state. A ghost ledger `StateCoins`, tied to `State` by `StateInv` and advanced by operations that
mirror `State.clear` and `State.write`, accounts the amounts. `SpendsAgree` is the only collision
exclusion needed, on deletes; inserts need none. Totals sum over bounded domains (`Q.CAPACITY`,
ring slots, registry capacity). The file proves each carrier's delta, the one-block equation
(total moves by emission minus burned), and the history theorem over a run from genesis.
Control theorems show each premise is load-bearing.
-/

namespace Specie.Protocol.SupplyLedger

open Specie Specie.Protocol
open Specie.Machines.LockAuth (Word ZERO)
open Specie.Machines.BridgeModel (Entry RegistryM BridgeM genesisBridge genesisReg sentinelEntry)

variable {Sig : Type}


/-- Ghost ledger: per slot, the coin the state's commitment opens to, or none. -/
abbrev StateCoins := Nat → Option Coin

/-- Clear a ledger slot, mirroring `State.clear`. -/
def clearL (sc : StateCoins) (k : Nat) : StateCoins := fun j => if j = k then none else sc j

/-- Write a coin to a ledger slot, mirroring `State.write`. -/
def writeL (sc : StateCoins) (k : Nat) (c : Coin) : StateCoins := fun j => if j = k then some c else sc j

/-- Ledger-to-state relation: empty exactly where the state is ZERO, else its commitment. -/
structure StateInv (Q : Params) (H : Prim) (sc : StateCoins) (st : State) : Prop where
  shape : ∀ k, match sc k with
    | none => st k = ZERO
    | some c => st k = commit H c ∧ commit H c ≠ ZERO
  support : ∀ k, Q.CAPACITY ≤ k → sc k = none

theorem StateInv.none_iff_zero {Q H} {sc : StateCoins} {st : State} (inv : StateInv Q H sc st) (k : Nat) :
    sc k = none ↔ st k = ZERO := by
  have hs := inv.shape k
  constructor
  · intro h; rw [h] at hs; exact hs
  · intro h
    cases hc : sc k with
    | none => rfl
    | some c =>
      rw [hc] at hs
      exact absurd (hs.1.symm.trans h) hs.2

theorem StateInv.commit_eq {Q H} {sc : StateCoins} {st : State} (inv : StateInv Q H sc st) {k : Nat} {c : Coin}
    (h : sc k = some c) : st k = commit H c := by
  have hs := inv.shape k; rw [h] at hs; exact hs.1


/-- A spent input's commitment match with the ledger coin implies equal amounts. -/
def SpendsAgree (H : Prim) (sc : StateCoins) (tx : Tx Sig) : Prop :=
  ∀ i ∈ tx.inputs, ∀ c, sc i.slot = some c → commit H c = commit H i.coin → c.amount = i.coin.amount

/-- Injectivity of `commit H` implies `SpendsAgree`. -/
theorem spendsAgree_of_inj {H : Prim} {sc : StateCoins} {tx : Tx Sig}
    (hinj : ∀ c c' : Coin, commit H c = commit H c' → c = c') : SpendsAgree H sc tx :=
  fun _ _ _ _ he => by rw [hinj _ _ he]


/-- The amount a ledger slot accounts, zero where empty. -/
def amountAt (sc : StateCoins) (k : Nat) : Int :=
  match sc k with
  | none => 0
  | some c => c.amount

@[simp] theorem amountAt_none {sc : StateCoins} {k : Nat} (h : sc k = none) : amountAt sc k = 0 := by
  unfold amountAt; rw [h]

@[simp] theorem amountAt_some {sc : StateCoins} {k : Nat} {c : Coin} (h : sc k = some c) :
    amountAt sc k = c.amount := by
  unfold amountAt; rw [h]

/-- Sum of ledger amounts over the bounded slot domain below `CAPACITY`. -/
def liveTotal (Q : Params) (sc : StateCoins) : Int :=
  ∑ k ∈ Finset.range Q.CAPACITY, amountAt sc k


/-- The value a ring slot holds: the amounts of the coins its history pushed there. -/
def ringTotal (slots : Nat) (coins : Nat → List Coin) : Int :=
  ∑ k ∈ Finset.range slots, ((coins k).map Coin.amount).sum

theorem ringTotal_of_empty {slots : Nat} {coins : Nat → List Coin} (h : ∀ k, coins k = []) :
    ringTotal slots coins = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [h k]; simp

def balanceAt (r : RegistryM) (k : Nat) : Int :=
  match r k with
  | none => 0
  | some e => e.balance

/-- Sum of per-chain bridge reserves over the registry's bounded domain. -/
def reserveTotal (cap : Nat) (r : RegistryM) : Int :=
  ∑ k ∈ Finset.range cap, balanceAt r k

/-- Supply left-hand side: live coins, immature coinbase in the ring, and bridge reserves. -/
def supplyTotal (Q : Params) (slots cap : Nat)
    (sc : StateCoins) (coins : Nat → List Coin) (r : RegistryM) : Int :=
  liveTotal Q sc + ringTotal slots coins + reserveTotal cap r


/-- Nothing is occupied in the registry at or beyond the bound. -/
def RegSupport (cap : Nat) (r : RegistryM) : Prop := ∀ k, cap ≤ k → r k = none
def RingSupport (slots : Nat) (coins : Nat → List Coin) : Prop := ∀ k, slots ≤ k → coins k = []

theorem regSupport_genesis {cap : Nat} (hcap : 1 ≤ cap) : RegSupport cap genesisReg := by
  intro k hk
  have hk0 : k ≠ 0 := by omega
  simp [genesisReg, hk0]

theorem regSupport_updateBalance {r : RegistryM} {cap i : Nat} {f : Int → Int}
    (hsup : RegSupport cap r) : RegSupport cap (Specie.Machines.BridgeModel.updateBalance r i f) := by
  intro k hk
  by_cases h : k = i
  · subst h
    rw [Specie.Machines.BridgeModel.updateBalance_at, hsup k hk]
    rfl
  · rw [Specie.Machines.BridgeModel.updateBalance_ne r i k f h]
    exact hsup k hk

theorem regSupport_lockStep {r r' : RegistryM} {cid : Word} {a : Int} {cap : Nat}
    (hsup : RegSupport cap r) (hstep : Specie.Machines.BridgeModel.LockStep r cid a r') : RegSupport cap r' := by
  obtain ⟨i, _, hr'⟩ := hstep
  rw [hr']
  exact regSupport_updateBalance hsup

theorem regSupport_registerStep {r r' : RegistryM} {cid anchor : Word}
    (hsup : RegSupport (2 ^ 30) r) (hstep : Specie.Machines.BridgeModel.RegisterStep r cid anchor r') :
    RegSupport (2 ^ 30) r' := by
  obtain ⟨_, j, low, e, _, hjlt, hlow, hr'⟩ := hstep
  intro k hk
  have hjne : k ≠ j := by intro h; subst h; omega
  have hlowne : k ≠ low := by
    intro h; subst h
    have h1 : r k = some e := hlow.1
    rw [hsup k hk] at h1
    simp at h1
  rw [hr']
  simp only [hjne, hlowne, if_false]
  exact hsup k hk


/-- The genesis ledger: every slot empty. -/
def genesisLedger : StateCoins := fun _ => none

/-- The empty state: every slot ZERO. -/
def emptyState : State := fun _ => ZERO

/-- The empty ledger relates to the empty state. -/
theorem stateInv_genesis (Q : Params) (H : Prim) : StateInv Q H genesisLedger emptyState where
  shape := fun _ => rfl
  support := fun _ _ => rfl

theorem liveTotal_genesis (Q : Params) : liveTotal Q genesisLedger = 0 := by
  unfold liveTotal
  exact Finset.sum_eq_zero fun k _ => amountAt_none (by rfl)

theorem reserveTotal_genesis (cap : Nat) : reserveTotal cap genesisBridge.reg = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : k = 0
  · simp [balanceAt, genesisBridge, genesisReg, h, sentinelEntry]
  · simp [balanceAt, genesisBridge, genesisReg, h]

/-- At genesis the whole supply total is zero. -/
theorem supplyTotal_genesis (Q : Params) (slots cap : Nat) {coins : Nat → List Coin}
    (hring : ∀ k, coins k = []) :
    supplyTotal Q slots cap genesisLedger coins genesisBridge.reg = 0 := by
  rw [supplyTotal, liveTotal_genesis, ringTotal_of_empty hring, reserveTotal_genesis]
  ring


theorem toNat_emod_lt (ht : Int) (m : Nat) (hm : 0 < m) : Int.toNat (ht % (m : Int)) < m := by
  have h0 : (0 : Int) ≤ ht % (m : Int) := Int.emod_nonneg ht (by exact_mod_cast hm.ne')
  have h1 : ht % (m : Int) < (m : Int) := Int.emod_lt_of_pos ht (by exact_mod_cast hm)
  omega

theorem ringSupport_replace {slots k : Nat} {coins : Nat → List Coin} (hsup : RingSupport slots coins)
    (hk : k < slots) (cbs : List Coin) :
    RingSupport slots (fun j => if j = k then cbs else coins j) := by
  intro j hj
  have hjk : j ≠ k := by omega
  simp only [hjk, if_false]
  exact hsup j hj

theorem lt_of_regSupport {cap i : Nat} {r : RegistryM} {e : Entry} (hsup : RegSupport cap r)
    (hocc : r i = some e) : i < cap := by
  by_contra hc
  rw [hsup i (by omega)] at hocc
  cases hocc

theorem regSupport_registerStepP {r r' : RegistryM} {ps ps' : Nat → Option RegParams}
    {cid : Word} {p : RegParams}
    (hsup : RegSupport (2 ^ 30) r) (hstep : Specie.Machines.BridgeModel.RegisterStepP r ps cid p r' ps') :
    RegSupport (2 ^ 30) r' := by
  obtain ⟨_, j, low, e, _, hjlt, hlow, hr', _⟩ := hstep
  intro k hk
  have hjne : k ≠ j := by intro h; subst h; omega
  have hlowne : k ≠ low := by
    intro h; subst h
    have h1 : r k = some e := hlow.1
    rw [hsup k hk] at h1
    simp at h1
  rw [hr']
  simp only [hjne, hlowne, if_false]
  exact hsup k hk

theorem regSupport_releaseApply {Q : Params} {H : Prim} {b b' : BridgeM} {rl : Release} {cap : Nat}
    (hsup : RegSupport cap b.reg) (hstep : Specie.Machines.BridgeModel.ReleaseApply Q H b rl b') :
    RegSupport cap b'.reg := by
  obtain ⟨_, ⟨i, _, _, _, _, hreg⟩, _⟩ := hstep
  rw [hreg]
  exact regSupport_updateBalance hsup

theorem regSupport_releasesStep {Q : Params} {H : Prim} {cap : Nat} (rels : List Release) :
    ∀ {b b' : BridgeM}, RegSupport cap b.reg →
      Specie.Machines.BridgeModel.ReleasesStep Q H b rels b' → RegSupport cap b'.reg := by
  induction rels with
  | nil => intro b b' hsup hstep; rw [hstep]; exact hsup
  | cons rl rest ih =>
    intro b b' hsup hstep
    obtain ⟨b1, h1, h2⟩ := hstep
    exact ih (regSupport_releaseApply hsup h1) h2


theorem liveTotal_bound_irrelevant {Q Q' : Params} {sc : StateCoins}
    (hsup : ∀ k, Q.CAPACITY ≤ k → sc k = none) (hle : Q.CAPACITY ≤ Q'.CAPACITY) :
    liveTotal Q' sc = liveTotal Q sc := by
  rw [liveTotal, liveTotal]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr hle) ?_).symm
  intro j _ hjn
  have hj : Q.CAPACITY ≤ j := by
    by_contra hc
    exact hjn (Finset.mem_range.mpr (by omega))
  simp [amountAt, hsup j hj]

theorem ringTotal_bound_irrelevant {slots slots' : Nat} {coins : Nat → List Coin}
    (hsup : RingSupport slots coins) (hle : slots ≤ slots') :
    ringTotal slots' coins = ringTotal slots coins := by
  rw [ringTotal, ringTotal]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr hle) ?_).symm
  intro j _ hjn
  have hj : slots ≤ j := by
    by_contra hc
    exact hjn (Finset.mem_range.mpr (by omega))
  rw [hsup j hj]; simp

theorem reserveTotal_bound_irrelevant {r : RegistryM} {cap cap' : Nat}
    (hsup : RegSupport cap r) (hle : cap ≤ cap') :
    reserveTotal cap' r = reserveTotal cap r := by
  rw [reserveTotal, reserveTotal]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr hle) ?_).symm
  intro j _ hjn
  have hj : cap ≤ j := by
    by_contra hc
    exact hjn (Finset.mem_range.mpr (by omega))
  simp [balanceAt, hsup j hj]


theorem reserveTotal_single {cap k : Nat} (hk : k < cap) (e : Entry) :
    reserveTotal cap (fun j => if j = k then some e else none) = e.balance := by
  rw [reserveTotal, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)
    (fun j _ hj => by simp [balanceAt, hj])]
  simp [balanceAt]

theorem ringTotal_single {slots k : Nat} (hk : k < slots) (cs : List Coin) :
    ringTotal slots (fun j => if j = k then cs else []) = (cs.map Coin.amount).sum := by
  rw [ringTotal, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)
    (fun j _ hj => by simp [hj])]
  simp


/-- A delete preserves `StateInv`. -/
theorem stateInv_clear {Q H} {sc : StateCoins} {st : State} (inv : StateInv Q H sc st) (k : Nat) :
    StateInv Q H (clearL sc k) (st.clear k) where
  shape := fun j => by
    by_cases h : j = k
    · simp [clearL, State.clear, h]
    · simpa [clearL, State.clear, h] using inv.shape j
  support := fun j hj => by
    by_cases h : j = k
    · simp [clearL, h]
    · simpa [clearL, h] using inv.support j hj

/-- An insert preserves `StateInv`. -/
theorem stateInv_write {Q H} {sc : StateCoins} {st : State} (inv : StateInv Q H sc st) (k : Nat) (c : Coin)
    (hnz : commit H c ≠ ZERO) (hcap : k < Q.CAPACITY) :
    StateInv Q H (writeL sc k c) (st.write k (commit H c)) where
  shape := fun j => by
    by_cases h : j = k
    · simp [writeL, State.write, h, hnz]
    · simpa [writeL, State.write, h] using inv.shape j
  support := fun j hj => by
    by_cases h : j = k
    · subst h; exact absurd hj (by omega)
    · simpa [writeL, h] using inv.support j hj


/-- Clearing an occupied slot lowers the live total by that slot's amount. -/
theorem liveTotal_clear {Q : Params} {sc : StateCoins} {k : Nat} {c : Coin}
    (hocc : sc k = some c) (hk : k < Q.CAPACITY) :
    liveTotal Q (clearL sc k) = liveTotal Q sc - c.amount := by
  have hmem : k ∈ Finset.range Q.CAPACITY := Finset.mem_range.mpr hk
  have hagree : ∀ j ∈ (Finset.range Q.CAPACITY).erase k,
      amountAt (clearL sc k) j = amountAt sc j := by
    intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [amountAt, clearL, hjk]
  rw [liveTotal, liveTotal, ← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem,
    Finset.sum_congr rfl hagree]
  have h1 : amountAt (clearL sc k) k = 0 := by simp [amountAt, clearL]
  have h2 : amountAt sc k = c.amount := by simp [amountAt, hocc]
  rw [h1, h2]; ring

/-- Control: clearing an empty slot leaves the live total unchanged. -/
theorem liveTotal_clear_empty {Q : Params} {sc : StateCoins} {k : Nat} (hemp : sc k = none) :
    liveTotal Q (clearL sc k) = liveTotal Q sc := by
  rw [liveTotal, liveTotal]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = k
  · subst h; simp [amountAt, clearL, hemp]
  · simp [amountAt, clearL, h]

/-- Writing an empty in-domain slot raises the live total by the coin's amount. -/
theorem liveTotal_write {Q : Params} {sc : StateCoins} {k : Nat} {c : Coin}
    (hemp : sc k = none) (hk : k < Q.CAPACITY) :
    liveTotal Q (writeL sc k c) = liveTotal Q sc + c.amount := by
  have hmem : k ∈ Finset.range Q.CAPACITY := Finset.mem_range.mpr hk
  have hagree : ∀ j ∈ (Finset.range Q.CAPACITY).erase k,
      amountAt (writeL sc k c) j = amountAt sc j := by
    intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [amountAt, writeL, hjk]
  rw [liveTotal, liveTotal, ← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem,
    Finset.sum_congr rfl hagree]
  have h1 : amountAt (writeL sc k c) k = c.amount := by simp [amountAt, writeL]
  have h2 : amountAt sc k = 0 := by simp [amountAt, hemp]
  rw [h1, h2]; ring

/-- Control: writing over an occupied slot destroys the old amount. -/
theorem liveTotal_write_occupied {Q : Params} {sc : StateCoins} {k : Nat} {old c : Coin}
    (hocc : sc k = some old) (hk : k < Q.CAPACITY) :
    liveTotal Q (writeL sc k c) = liveTotal Q sc + c.amount - old.amount := by
  have hmem : k ∈ Finset.range Q.CAPACITY := Finset.mem_range.mpr hk
  have hagree : ∀ j ∈ (Finset.range Q.CAPACITY).erase k,
      amountAt (writeL sc k c) j = amountAt sc j := by
    intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [amountAt, writeL, hjk]
  rw [liveTotal, liveTotal, ← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem,
    Finset.sum_congr rfl hagree]
  have h1 : amountAt (writeL sc k c) k = c.amount := by simp [amountAt, writeL]
  have h2 : amountAt sc k = old.amount := by simp [amountAt, hocc]
  rw [h1, h2]; ring


/-- Apply one transaction to the ledger: clear its input slots, write its outputs. -/
def applyTxL (sc : StateCoins) (tx : Tx Sig) : StateCoins :=
  (tx.outputs.foldl (fun s o => writeL s o.slot o.coin)
    (tx.inputs.foldl (fun s i => clearL s i.slot) sc))

/-- The ledger before transaction `k`, folded in block order. -/
def runLedger (sc : StateCoins) (txs : List (Tx Sig)) : Nat → StateCoins
  | 0 => sc
  | k + 1 => match txs[k]? with
    | some tx => applyTxL (runLedger sc txs k) tx
    | none => runLedger sc txs k


theorem liveTotal_clear_list {Q : Params} (is : List (Input Sig)) :
    ∀ (sc : StateCoins), (is.map (·.slot)).Nodup →
      (∀ i ∈ is, ∃ c, sc i.slot = some c ∧ c.amount = i.coin.amount) →
      (∀ i ∈ is, i.slot < Q.CAPACITY) →
      liveTotal Q (is.foldl (fun s i => clearL s i.slot) sc)
        = liveTotal Q sc - (is.map (fun i => i.coin.amount)).sum := by
  induction is with
  | nil => intro sc _ _ _; simp
  | cons a rest ih =>
    intro sc hnd hocc hk
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnotin, hnd'⟩ := hnd
    obtain ⟨c, hc, hca⟩ := hocc a (List.mem_cons_self)
    have hane : ∀ r ∈ rest, r.slot ≠ a.slot := by
      intro r hr he; exact hnotin (by rw [← he]; exact List.mem_map_of_mem hr)
    have hocc' : ∀ r ∈ rest, ∃ c', clearL sc a.slot r.slot = some c' ∧ c'.amount = r.coin.amount := by
      intro r hr
      obtain ⟨c', hc', hca'⟩ := hocc r (List.mem_cons_of_mem _ hr)
      exact ⟨c', by simp [clearL, hane r hr, hc'], hca'⟩
    rw [ih (clearL sc a.slot) hnd' hocc' (fun r hr => hk r (List.mem_cons_of_mem _ hr)),
      liveTotal_clear hc (hk a (List.mem_cons_self)), hca]
    ring

theorem liveTotal_writeBy {Q : Params} {α : Type} (sl : α → Nat) (cn : α → Coin) (os : List α) :
    ∀ (sc : StateCoins), (os.map sl).Nodup →
      (∀ o ∈ os, sc (sl o) = none) →
      (∀ o ∈ os, sl o < Q.CAPACITY) →
      liveTotal Q (os.foldl (fun s o => writeL s (sl o) (cn o)) sc)
        = liveTotal Q sc + (os.map (fun o => (cn o).amount)).sum := by
  induction os with
  | nil => intro sc _ _ _; simp
  | cons a rest ih =>
    intro sc hnd hemp hk
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnotin, hnd'⟩ := hnd
    have hane : ∀ r ∈ rest, sl r ≠ sl a := by
      intro r hr he; exact hnotin (by rw [← he]; exact List.mem_map_of_mem hr)
    have hemp' : ∀ r ∈ rest, writeL sc (sl a) (cn a) (sl r) = none := by
      intro r hr
      simp [writeL, hane r hr, hemp r (List.mem_cons_of_mem _ hr)]
    rw [ih (writeL sc (sl a) (cn a)) hnd' hemp' (fun r hr => hk r (List.mem_cons_of_mem _ hr)),
      liveTotal_write (hemp a (List.mem_cons_self)) (hk a (List.mem_cons_self))]
    ring

theorem liveTotal_write_list {Q : Params} (os : List Output) (sc : StateCoins)
    (hnd : (os.map (·.slot)).Nodup) (hemp : ∀ o ∈ os, sc o.slot = none)
    (hk : ∀ o ∈ os, o.slot < Q.CAPACITY) :
    liveTotal Q (os.foldl (fun s o => writeL s o.slot o.coin) sc)
      = liveTotal Q sc + (os.map (fun o => o.coin.amount)).sum :=
  liveTotal_writeBy (·.slot) (·.coin) os sc hnd hemp hk

theorem clearFold_none {sc : StateCoins} (is : List (Input Sig)) (k : Nat) (h : sc k = none) :
    (is.foldl (fun s i => clearL s i.slot) sc) k = none := by
  induction is generalizing sc with
  | nil => exact h
  | cons a rest ih =>
    refine ih ?_
    by_cases hk : k = a.slot
    · simp [clearL, hk]
    · simp [clearL, hk, h]

/-- One transaction moves the live total by output sum minus input sum. -/
theorem liveTotal_applyTxL {Q : Params} {sc : StateCoins} {tx : Tx Sig}
    (hndin : (tx.inputs.map (·.slot)).Nodup)
    (hndout : (tx.outputs.map (·.slot)).Nodup)
    (hocc : ∀ i ∈ tx.inputs, ∃ c, sc i.slot = some c ∧ c.amount = i.coin.amount)
    (hemp : ∀ o ∈ tx.outputs, sc o.slot = none)
    (hkin : ∀ i ∈ tx.inputs, i.slot < Q.CAPACITY)
    (hkout : ∀ o ∈ tx.outputs, o.slot < Q.CAPACITY) :
    liveTotal Q (applyTxL sc tx) = liveTotal Q sc - sumIn tx + sumOut tx := by
  unfold applyTxL
  rw [liveTotal_write_list tx.outputs _ hndout
        (fun o ho => clearFold_none _ _ (hemp o ho)) hkout,
      liveTotal_clear_list tx.inputs sc hndin hocc hkin]
  unfold sumIn sumOut
  ring


theorem stateInv_clearFold {Q : Params} {H : Prim} (is : List (Input Sig)) :
    ∀ {sc : StateCoins} {st : State}, StateInv Q H sc st →
      StateInv Q H (is.foldl (fun s i => clearL s i.slot) sc)
        (is.foldl (fun s i => s.clear i.slot) st) := by
  induction is with
  | nil => intro sc st inv; exact inv
  | cons a rest ih =>
    intro sc st inv
    simp only [List.foldl_cons]
    exact ih (stateInv_clear inv a.slot)

theorem stateInv_writeFold {Q : Params} {H : Prim} {α : Type} (sl : α → Nat) (cn : α → Coin)
    (xs : List α) :
    ∀ {sc : StateCoins} {st : State}, StateInv Q H sc st →
      (∀ x ∈ xs, commit H (cn x) ≠ ZERO) → (∀ x ∈ xs, sl x < Q.CAPACITY) →
      StateInv Q H (xs.foldl (fun s x => writeL s (sl x) (cn x)) sc)
        (xs.foldl (fun s x => s.write (sl x) (commit H (cn x))) st) := by
  induction xs with
  | nil => intro sc st inv _ _; exact inv
  | cons a rest ih =>
    intro sc st inv hnz hk
    simp only [List.foldl_cons]
    exact ih (stateInv_write inv (sl a) (cn a) (hnz a (List.mem_cons_self))
        (hk a (List.mem_cons_self)))
      (fun x hx => hnz x (List.mem_cons_of_mem _ hx))
      (fun x hx => hk x (List.mem_cons_of_mem _ hx))

/-- One transaction preserves `StateInv`. -/
theorem stateInv_applyTxL {Q : Params} {H : Prim} {sc : StateCoins} {st : State} {tx : Tx Sig}
    (inv : StateInv Q H sc st)
    (hnz : ∀ o ∈ tx.outputs, commit H o.coin ≠ ZERO)
    (hk : ∀ o ∈ tx.outputs, o.slot < Q.CAPACITY) :
    StateInv Q H (applyTxL sc tx) (applyTx H st tx) := by
  unfold applyTxL applyTx
  exact stateInv_writeFold (fun o : Output => o.slot) (fun o : Output => o.coin) tx.outputs
    (stateInv_clearFold tx.inputs inv) hnz hk

/-- `StateInv` holds in front of every transaction of the block. -/
theorem stateInv_runLedger {Q : Params} {H : Prim} {sc : StateCoins} {st : State} {txs : List (Tx Sig)}
    (inv : StateInv Q H sc st)
    (hnz : ∀ k : Nat, ∀ tx ∈ txs[k]?, ∀ o ∈ tx.outputs, commit H o.coin ≠ ZERO)
    (hk : ∀ k : Nat, ∀ tx ∈ txs[k]?, ∀ o ∈ tx.outputs, o.slot < Q.CAPACITY) :
    ∀ n, StateInv Q H (runLedger sc txs n) (runState H st txs n) := by
  intro n
  induction n with
  | zero => exact inv
  | succ n ih =>
    cases htx : txs[n]? with
    | none =>
      have hl : runLedger sc txs (n + 1) = runLedger sc txs n := by simp [runLedger, htx]
      have hs : runState H st txs (n + 1) = runState H st txs n := by simp [runState, htx]
      rw [hl, hs]; exact ih
    | some tx =>
      have hl : runLedger sc txs (n + 1) = applyTxL (runLedger sc txs n) tx := by simp [runLedger, htx]
      have hs : runState H st txs (n + 1) = applyTx H (runState H st txs n) tx := by simp [runState, htx]
      rw [hl, hs]
      exact stateInv_applyTxL ih (hnz n tx htx) (hk n tx htx)


def TxStepOk (Q : Params) (sc : StateCoins) (txs : List (Tx Sig)) (k : Nat) (tx : Tx Sig) : Prop :=
  (tx.inputs.map (·.slot)).Nodup
  ∧ (tx.outputs.map (·.slot)).Nodup
  ∧ (∀ i ∈ tx.inputs, ∃ c, runLedger sc txs k i.slot = some c ∧ c.amount = i.coin.amount)
  ∧ (∀ o ∈ tx.outputs, runLedger sc txs k o.slot = none)
  ∧ (∀ i ∈ tx.inputs, i.slot < Q.CAPACITY)
  ∧ (∀ o ∈ tx.outputs, o.slot < Q.CAPACITY)

/-- The live total moves by total outputs minus total inputs over executed txs. -/
theorem liveTotal_runLedger {Q : Params} {sc : StateCoins} {txs : List (Tx Sig)} (n : Nat)
    (h : ∀ k, k < n → ∀ tx ∈ txs[k]?, TxStepOk Q sc txs k tx) :
    liveTotal Q (runLedger sc txs n)
      = liveTotal Q sc - ((txs.take n).map sumIn).sum + ((txs.take n).map sumOut).sum := by
  induction n with
  | zero => simp [runLedger]
  | succ n ih =>
    have ihn := ih (fun k hk => h k (by omega))
    rw [List.take_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
    cases htx : txs[n]? with
    | none =>
      have hstep : runLedger sc txs (n + 1) = runLedger sc txs n := by simp [runLedger, htx]
      rw [hstep, ihn]
      simp
    | some tx =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h n (by omega) tx htx
      have hstep : runLedger sc txs (n + 1) = applyTxL (runLedger sc txs n) tx := by
        simp [runLedger, htx]
      rw [hstep, liveTotal_applyTxL h1 h2 h3 h4 h5 h6, ihn]
      simp only [Option.toList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring


/-- Replacing a ring slot subtracts its held amounts and adds the pushed amounts. -/
theorem ringTotal_replace {slots k : Nat} (hk : k < slots) (coins : Nat → List Coin) (cbs : List Coin) :
    ringTotal slots (fun j => if j = k then cbs else coins j)
      = ringTotal slots coins - ((coins k).map Coin.amount).sum + (cbs.map Coin.amount).sum := by
  have hmem : k ∈ Finset.range slots := Finset.mem_range.mpr hk
  have hagree : ∀ j ∈ (Finset.range slots).erase k,
      ((if j = k then cbs else coins j).map Coin.amount).sum = ((coins j).map Coin.amount).sum := by
    intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [hjk]
  rw [ringTotal, ringTotal, ← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem,
    Finset.sum_congr rfl hagree]
  simp

theorem reserveTotal_updateBalance {cap i : Nat} {r : RegistryM} {e : Entry} {f : Int → Int}
    (hocc : r i = some e) (hi : i < cap) :
    reserveTotal cap (Specie.Machines.BridgeModel.updateBalance r i f)
      = reserveTotal cap r - e.balance + f e.balance := by
  have hmem : i ∈ Finset.range cap := Finset.mem_range.mpr hi
  have hagree : ∀ j ∈ (Finset.range cap).erase i,
      balanceAt (Specie.Machines.BridgeModel.updateBalance r i f) j = balanceAt r j := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [balanceAt, balanceAt, Specie.Machines.BridgeModel.updateBalance_ne r i j f hji]
  rw [reserveTotal, reserveTotal, ← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem,
    Finset.sum_congr rfl hagree]
  have h1 : balanceAt (Specie.Machines.BridgeModel.updateBalance r i f) i = f e.balance := by
    rw [balanceAt, Specie.Machines.BridgeModel.updateBalance_at, hocc]
    rfl
  have h2 : balanceAt r i = e.balance := by rw [balanceAt, hocc]
  rw [h1, h2]; ring


/-- A lock credits the reserve by the lock amount. -/
theorem reserveTotal_lockStep {r r' : RegistryM} {cid : Word} {a : Int} {cap : Nat}
    (hsup : RegSupport cap r) (hstep : Specie.Machines.BridgeModel.LockStep r cid a r') :
    reserveTotal cap r' = reserveTotal cap r + a := by
  obtain ⟨i, ⟨e, hocc, _⟩, hr'⟩ := hstep
  rw [hr', reserveTotal_updateBalance hocc (lt_of_regSupport hsup hocc)]
  ring

/-- A release debits the reserve by the gross: net plus the fixed fee. -/
theorem reserveTotal_releaseApply {Q : Params} {H : Prim} {b b' : BridgeM} {rl : Release} {cap : Nat}
    (hsup : RegSupport cap b.reg) (hstep : Specie.Machines.BridgeModel.ReleaseApply Q H b rl b') :
    reserveTotal cap b'.reg = reserveTotal cap b.reg - rl.gross := by
  obtain ⟨_, ⟨i, e, hocc, _, _, hreg⟩, _⟩ := hstep
  rw [hreg, reserveTotal_updateBalance hocc (lt_of_regSupport hsup hocc)]
  ring

/-- Registration leaves the reserve total unchanged. -/
theorem reserveTotal_registerStepP {cap : Nat} {r r' : RegistryM} {ps ps' : Nat → Option RegParams}
    {cid : Word} {p : RegParams}
    (hstep : Specie.Machines.BridgeModel.RegisterStepP r ps cid p r' ps') :
    reserveTotal cap r' = reserveTotal cap r := by
  obtain ⟨_, j, low, e, hfresh, _, hlow, hr', _⟩ := hstep
  rw [reserveTotal, reserveTotal]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hr']
  by_cases hkj : k = j
  · subst hkj
    simp [balanceAt, hfresh.1]
  · by_cases hkl : k = low
    · subst hkl
      simp [balanceAt, hlow.1, hkj]
    · simp [balanceAt, hkj, hkl]


theorem ringSlot_lt_model (d : Nat) (ht : Int) : Int.toNat (ht % (2 ^ d : Int)) < 2 ^ d :=
  toNat_emod_lt ht (2 ^ d) (pow_pos (by norm_num) d)


/-- The part of a tx's version tail the registry receives: a lock's amount. -/
def lockCredit (tx : Tx Sig) : Int :=
  match tx.kind with
  | .lock a _ _ => a
  | _ => 0

/-- The tail the registry does not receive is the registration fee. -/
theorem tail_sub_lockCredit (Q : Params) (tx : Tx Sig) :
    tail Q tx - lockCredit tx
      = (match tx.kind with | .register _ _ => Q.REGISTRATION_FEE | _ => 0) := by
  unfold tail lockCredit
  cases tx.kind <;> simp

theorem txStep_reserve {r r' : RegistryM} {ps ps' : Nat → Option RegParams} {tx : Tx Sig}
    (hsup : RegSupport (2 ^ 30) r) (hstep : Specie.Machines.BridgeModel.TxStep r ps tx r' ps') :
    RegSupport (2 ^ 30) r'
      ∧ reserveTotal (2 ^ 30) r' = reserveTotal (2 ^ 30) r + lockCredit tx := by
  unfold Specie.Machines.BridgeModel.TxStep at hstep
  cases hk : tx.kind with
  | spend =>
    rw [hk] at hstep
    obtain ⟨hr, _⟩ := hstep
    subst hr
    exact ⟨hsup, by simp [lockCredit, hk]⟩
  | lock a o mc =>
    rw [hk] at hstep
    obtain ⟨hlock, _⟩ := hstep
    refine ⟨regSupport_lockStep hsup hlock, ?_⟩
    rw [reserveTotal_lockStep hsup hlock]
    simp [lockCredit, hk]
  | register cid p =>
    rw [hk] at hstep
    refine ⟨regSupport_registerStepP hsup hstep, ?_⟩
    rw [reserveTotal_registerStepP hstep]
    simp [lockCredit, hk]

theorem txsStep_reserve (txs : List (Tx Sig)) :
    ∀ {r r' : RegistryM} {ps ps' : Nat → Option RegParams},
      RegSupport (2 ^ 30) r → Specie.Machines.BridgeModel.TxsStep r ps txs r' ps' →
      RegSupport (2 ^ 30) r'
        ∧ reserveTotal (2 ^ 30) r' = reserveTotal (2 ^ 30) r + (txs.map lockCredit).sum := by
  induction txs with
  | nil =>
    intro r r' ps ps' hsup hstep
    obtain ⟨hr, _⟩ := hstep
    subst hr
    exact ⟨hsup, by simp⟩
  | cons tx rest ih =>
    intro r r' ps ps' hsup hstep
    obtain ⟨r1, ps1, h1, h2⟩ := hstep
    obtain ⟨hsup1, hd1⟩ := txStep_reserve hsup h1
    obtain ⟨hsup', hd'⟩ := ih hsup1 h2
    refine ⟨hsup', ?_⟩
    rw [hd', hd1]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem releasesStep_reserve {Q : Params} {H : Prim} (rels : List Release) :
    ∀ {b b' : BridgeM}, RegSupport (2 ^ 30) b.reg →
      Specie.Machines.BridgeModel.ReleasesStep Q H b rels b' →
      RegSupport (2 ^ 30) b'.reg
        ∧ reserveTotal (2 ^ 30) b'.reg
            = reserveTotal (2 ^ 30) b.reg - (rels.map Release.gross).sum := by
  induction rels with
  | nil =>
    intro b b' hsup hstep
    rw [hstep]
    exact ⟨hsup, by simp⟩
  | cons rl rest ih =>
    intro b b' hsup hstep
    obtain ⟨b1, h1, h2⟩ := hstep
    have hsup1 := regSupport_releaseApply hsup h1
    have hd1 := reserveTotal_releaseApply hsup h1
    obtain ⟨hsup', hd'⟩ := ih hsup1 h2
    refine ⟨hsup', ?_⟩
    rw [hd', hd1]
    simp only [List.map_cons, List.sum_cons]
    ring

/-- The bridge step keeps support; reserve moves by locks credited minus gross released. -/
theorem bridgeStep_reserve {Q : Params} {H : Prim} {b b' : BridgeM}
    {txs : List (Tx Sig)} {rels : List Release}
    (hsup : RegSupport (2 ^ 30) b.reg)
    (hstep : Specie.Machines.BridgeModel.BridgeStepM Q H b txs rels b') :
    RegSupport (2 ^ 30) b'.reg
      ∧ reserveTotal (2 ^ 30) b'.reg
          = reserveTotal (2 ^ 30) b.reg + (txs.map lockCredit).sum
              - (rels.map Release.gross).sum := by
  obtain ⟨r1, ps1, htxs, _, hrels⟩ := hstep
  obtain ⟨hsup1, hd1⟩ := txsStep_reserve txs hsup htxs
  obtain ⟨hsup', hd'⟩ := releasesStep_reserve rels (b := ⟨r1, b.null, ps1, _⟩) hsup1 hrels
  refine ⟨hsup', ?_⟩
  rw [hd', hd1]


theorem sum_conservation {Q : Params} {H : Prim} (bf hh : Int) (txs : List (Tx Sig))
    (hcons : ∀ tx ∈ txs, sumIn tx - sumOut tx - tail Q tx
      = H.realizedFee bf (H.vsize tx.kind.version tx.inputs.length tx.outputs.length)
        + H.secFee hh (sumIn tx)) :
    (txs.map sumIn).sum - (txs.map sumOut).sum - (txs.map (tail Q)).sum
      = (txs.map (fun tx =>
          H.realizedFee bf (H.vsize tx.kind.version tx.inputs.length tx.outputs.length))).sum
        + (txs.map (fun tx => H.secFee hh (sumIn tx))).sum := by
  induction txs with
  | nil => simp
  | cons tx rest ih =>
    have hhead := hcons tx (List.mem_cons_self)
    have htail := ih (fun t ht => hcons t (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons, List.sum_cons]
    linarith [hhead, htail]

theorem sum_tail_sub_lockCredit (Q : Params) (txs : List (Tx Sig)) :
    (txs.map (tail Q)).sum - (txs.map lockCredit).sum
      = (txs.map (fun tx =>
          match tx.kind with | .register _ _ => Q.REGISTRATION_FEE | _ => 0)).sum := by
  induction txs with
  | nil => simp
  | cons tx rest ih =>
    have hhead := tail_sub_lockCredit Q tx
    simp only [List.map_cons, List.sum_cons]
    linarith [hhead, ih]

theorem sum_gross (Q : Params) (H : Prim) (hh : Int) (rels : List Release)
    (hnet : ∀ r ∈ rels, r.net = r.gross - releaseFee Q H hh r.gross) :
    (rels.map Release.gross).sum = (rels.map Release.net).sum
      + (rels.map (fun r => releaseFee Q H hh r.gross)).sum := by
  induction rels with
  | nil => simp
  | cons r rest ih =>
    have head := hnet r (by simp)
    have tail := ih (fun x hx => hnet x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]
    linarith


/-- Total burned in a block: realized fees plus one registration fee per version-3 tx. -/
def blockBurned (Q : Params) (H : Prim) (bf : Int) (txs : List (Tx Sig)) (rels : List Release) : Int :=
  (txs.map (fun tx =>
    H.realizedFee bf (H.vsize tx.kind.version tx.inputs.length tx.outputs.length))).sum
  + (txs.map (fun tx => match tx.kind with | .register _ _ => Q.REGISTRATION_FEE | _ => 0)).sum

/-- One-block equation: the combined total moves by emission minus burned. -/
theorem block_supply_delta (Q : Params) (H : Prim) (bf hh : Int)
    (txs : List (Tx Sig)) (rels : List Release) (cbs : List Coin)
    (live live' rng rng' res res' matAmt : Int)
    (hlive : live' = live - (txs.map sumIn).sum + (txs.map sumOut).sum
                      + matAmt + (rels.map (fun r => r.net)).sum)
    (hring : rng' = rng - matAmt + (cbs.map Coin.amount).sum)
    (hres : res' = res + (txs.map lockCredit).sum - (rels.map Release.gross).sum)
    (hcons : ∀ tx ∈ txs, sumIn tx - sumOut tx - tail Q tx
              = H.realizedFee bf (H.vsize tx.kind.version tx.inputs.length tx.outputs.length)
                + H.secFee hh (sumIn tx))
    (hnet : ∀ r ∈ rels, r.net = r.gross - releaseFee Q H hh r.gross)
    (hcb : (cbs.map Coin.amount).sum
            = H.emission hh + (txs.map (fun tx => H.secFee hh (sumIn tx))).sum
              + (rels.map (fun r => releaseFee Q H hh r.gross)).sum) :
    live' + rng' + res' = (live + rng + res) + H.emission hh - blockBurned Q H bf txs rels := by
  have hw := sum_conservation (Q := Q) (H := H) bf hh txs hcons
  have ht := sum_tail_sub_lockCredit Q txs
  have hg := sum_gross Q H hh rels hnet
  rw [hlive, hring, hres, blockBurned, hcb, hg]
  linarith [hw, ht]


/-- Control: crediting matured coins without debiting the ring raises the total. -/
theorem maturation_without_ring_debit_excess (Q : Params) (H : Prim) (bf hh : Int)
    (txs : List (Tx Sig)) (rels : List Release) (cbs : List Coin)
    (live live' rng rngBad res res' matAmt : Int)
    (hlive : live' = live - (txs.map sumIn).sum + (txs.map sumOut).sum
                      + matAmt + (rels.map (fun r => r.net)).sum)
    (hringBad : rngBad = rng + (cbs.map Coin.amount).sum)
    (hres : res' = res + (txs.map lockCredit).sum - (rels.map Release.gross).sum)
    (hcons : ∀ tx ∈ txs, sumIn tx - sumOut tx - tail Q tx
              = H.realizedFee bf (H.vsize tx.kind.version tx.inputs.length tx.outputs.length)
                + H.secFee hh (sumIn tx))
    (hnet : ∀ r ∈ rels, r.net = r.gross - releaseFee Q H hh r.gross)
    (hcb : (cbs.map Coin.amount).sum
            = H.emission hh + (txs.map (fun tx => H.secFee hh (sumIn tx))).sum
              + (rels.map (fun r => releaseFee Q H hh r.gross)).sum) :
    live' + rngBad + res'
        = (live + rng + res) + H.emission hh - blockBurned Q H bf txs rels + matAmt
      ∧ (matAmt ≠ 0 →
          live' + rngBad + res'
            ≠ (live + rng + res) + H.emission hh - blockBurned Q H bf txs rels) := by
  have h := block_supply_delta Q H bf hh txs rels cbs live live' rng
    (rng - matAmt + (cbs.map Coin.amount).sum) res res' matAmt hlive rfl hres hcons hnet hcb
  have hexc : live' + rngBad + res'
      = (live + rng + res) + H.emission hh - blockBurned Q H bf txs rels + matAmt := by
    rw [hringBad]; linarith [h]
  refine ⟨hexc, ?_⟩
  intro hne heq
  exact hne (by linarith [hexc, heq])

/-- Control: counting security fees as burned would change the equation by their sum. -/
theorem secFee_cancellation_is_real (Q : Params) (H : Prim) (bf hh : Int)
    (txs : List (Tx Sig)) (rels : List Release) (cbs : List Coin)
    (live live' rng rng' res res' matAmt : Int)
    (hlive : live' = live - (txs.map sumIn).sum + (txs.map sumOut).sum
                      + matAmt + (rels.map (fun r => r.net)).sum)
    (hring : rng' = rng - matAmt + (cbs.map Coin.amount).sum)
    (hres : res' = res + (txs.map lockCredit).sum - (rels.map Release.gross).sum)
    (hcons : ∀ tx ∈ txs, sumIn tx - sumOut tx - tail Q tx
              = H.realizedFee bf (H.vsize tx.kind.version tx.inputs.length tx.outputs.length)
                + H.secFee hh (sumIn tx))
    (hnet : ∀ r ∈ rels, r.net = r.gross - releaseFee Q H hh r.gross)
    (hcb : (cbs.map Coin.amount).sum
            = H.emission hh + (txs.map (fun tx => H.secFee hh (sumIn tx))).sum
              + (rels.map (fun r => releaseFee Q H hh r.gross)).sum)
    (hsec : (txs.map (fun tx => H.secFee hh (sumIn tx))).sum ≠ 0) :
    live' + rng' + res'
      ≠ (live + rng + res) + H.emission hh
          - (blockBurned Q H bf txs rels + (txs.map (fun tx => H.secFee hh (sumIn tx))).sum) := by
  have h := block_supply_delta Q H bf hh txs rels cbs live live' rng rng' res res' matAmt
    hlive hring hres hcons hnet hcb
  intro heq
  apply hsec
  linarith [h, heq]


/-- The matured credit as coin/slot pairs from the ring's recorded coins. -/
def maturedPairs (cs : List Coin) (sl : List Nat) : List (Coin × Nat) := cs.zip sl

theorem maturedPairs_fst {cs : List Coin} {sl : List Nat} (h : cs.length ≤ sl.length) :
    (maturedPairs cs sl).map Prod.fst = cs :=
  List.map_fst_zip h

theorem maturedPairs_snd {cs : List Coin} {sl : List Nat} (h : sl.length ≤ cs.length) :
    (maturedPairs cs sl).map Prod.snd = sl :=
  List.map_snd_zip h

/-- The credited amount equals the ring's amount sum. -/
theorem maturedPairs_amounts {cs : List Coin} {sl : List Nat} (h : cs.length ≤ sl.length) :
    ((maturedPairs cs sl).map (fun p => p.1.amount)).sum = (cs.map Coin.amount).sum := by
  have : (maturedPairs cs sl).map (fun p => p.1.amount)
      = ((maturedPairs cs sl).map Prod.fst).map Coin.amount := by
    simp [List.map_map, Function.comp]
  rw [this, maturedPairs_fst h]

theorem maturedPairs_commits {H : Prim} {cs : List Coin} {sl : List Nat} {ws : List Word}
    (hlen : cs.length ≤ sl.length) (hws : ws = cs.map (commit H)) :
    (maturedPairs cs sl).map (fun p => commit H p.1) = ws := by
  have : (maturedPairs cs sl).map (fun p => commit H p.1)
      = ((maturedPairs cs sl).map Prod.fst).map (commit H) := by
    simp [List.map_map, Function.comp]
  rw [this, maturedPairs_fst hlen, hws]


theorem txStepOk_of_rules {Q : Params} {H : Prim} {sc : StateCoins} {st : State}
    {txs : List (Tx Sig)} {k : Nat} {tx : Tx Sig}
    (invk : StateInv Q H (runLedger sc txs k) (runState H st txs k))
    (hsa : SpendsAgree H (runLedger sc txs k) tx)
    (hin_state : ∀ i ∈ tx.inputs, runState H st txs k i.slot = commit H i.coin)
    (hinz : ∀ i ∈ tx.inputs, commit H i.coin ≠ ZERO)
    (hout_state : ∀ o ∈ tx.outputs, runState H st txs k o.slot = ZERO)
    (hndin : (tx.inputs.map (·.slot)).Nodup)
    (hndout : (tx.outputs.map (·.slot)).Nodup)
    (hkin : ∀ i ∈ tx.inputs, i.slot < Q.CAPACITY)
    (hkout : ∀ o ∈ tx.outputs, o.slot < Q.CAPACITY) :
    TxStepOk Q sc txs k tx := by
  refine ⟨hndin, hndout, ?_, ?_, hkin, hkout⟩
  · intro i hi
    cases hc : runLedger sc txs k i.slot with
    | none =>
      have hz := (invk.none_iff_zero i.slot).mp hc
      exact absurd ((hin_state i hi).symm.trans hz) (hinz i hi)
    | some c =>
      refine ⟨c, rfl, ?_⟩
      exact hsa i hi c hc ((invk.commit_eq hc).symm.trans (hin_state i hi))
  · intro o ho
    exact (invk.none_iff_zero o.slot).mpr (hout_state o ho)


theorem inputs_disjoint_across (b : Body Sig) (hnodup : (consumedSlots b).Nodup)
    (j k : Nat) (hjk : j < k) (tx tx' : Tx Sig)
    (htx : b.txs[j]? = some tx) (htx' : b.txs[k]? = some tx')
    (i : Input Sig) (hi : i ∈ tx.inputs) (i' : Input Sig) (hi' : i' ∈ tx'.inputs) :
    i.slot ≠ i'.slot := by
  have h1 : (b.txs.flatMap (fun t => t.inputs.map (·.slot))).Nodup := hnodup
  have hp := (List.nodup_flatMap.mp h1).2
  rw [List.pairwise_iff_getElem] at hp
  have hklt : k < b.txs.length := (List.getElem?_eq_some_iff.mp htx').1
  have hd := hp j k (by omega) hklt hjk
  have hj' : b.txs[j] = tx := by have := (List.getElem?_eq_some_iff.mp htx).2; simpa using this
  have hk' : b.txs[k] = tx' := by have := (List.getElem?_eq_some_iff.mp htx').2; simpa using this
  rw [hj', hk'] at hd
  intro heq
  exact List.disjoint_left.mp hd (List.mem_map.mpr ⟨i, hi, rfl⟩) (List.mem_map.mpr ⟨i', hi', heq.symm⟩)

theorem inputs_exist_run {H : Prim} {st : State} {b : Body Sig} {k : Nat} {tx : Tx Sig}
    (hnodup : (consumedSlots b).Nodup)
    (htx : b.txs[k]? = some tx)
    (hparent : ∀ i ∈ tx.inputs, st i.slot = commit H i.coin)
    (hinz : ∀ i ∈ tx.inputs, commit H i.coin ≠ ZERO)
    (hearlier_out : ∀ j : Nat, j < k → ∀ t ∈ b.txs[j]?, ∀ o ∈ t.outputs, st o.slot = ZERO) :
    ∀ i ∈ tx.inputs, runState H st b.txs k i.slot = commit H i.coin := by
  intro i hi
  have hin : ∀ j, j < k → ∀ t ∈ b.txs[j]?, ∀ inp ∈ t.inputs, inp.slot ≠ i.slot := by
    intro j hj t ht inp hinp
    exact inputs_disjoint_across b hnodup j k hj t tx ht htx inp hinp i hi
  have hout : ∀ j, j < k → ∀ t ∈ b.txs[j]?, ∀ o ∈ t.outputs, o.slot ≠ i.slot := by
    intro j hj t ht o ho heq
    have h1 : st o.slot = ZERO := hearlier_out j hj t ht o ho
    rw [heq] at h1
    exact hinz i hi ((hparent i hi).symm.trans h1)
  rw [Specie.Protocol.ExecLink.runState_untouched H st b.txs k i.slot hin hout]
  exact hparent i hi


theorem release_not_output (b : Body Sig) (hnodup : (writtenSlots b).Nodup) (r : Release)
    (hr : r ∈ b.releases) (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx)
    (o : Output) (ho : o ∈ tx.outputs) : o.slot ≠ r.slot := by
  simp only [writtenSlots, List.append_assoc] at hnodup
  have hd := List.disjoint_of_nodup_append hnodup
  intro heq
  apply hd (List.mem_flatMap.mpr ⟨tx, List.mem_of_getElem? htx, List.mem_map.mpr ⟨o, ho, rfl⟩⟩)
  exact List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, heq.symm⟩)

theorem insert_empty_run {H : Prim} {st : State} {b : Body Sig} {k : Nat}
    (hnc : k ∉ consumedSlots b)
    (hnotout : ∀ j : Nat, ∀ t ∈ b.txs[j]?, ∀ o ∈ t.outputs, o.slot ≠ k)
    (hparent : st k = ZERO) (n : Nat) :
    runState H st b.txs n k = ZERO := by
  rw [Specie.Protocol.ExecLink.runState_untouched H st b.txs n k
    (fun j _ t ht inp hinp => Specie.Protocol.ExecLink.not_consumed_iff b k hnc j t ht inp hinp)
    (fun j _ t ht o ho => hnotout j t ht o ho)]
  exact hparent

theorem insert_none_runLedger {Q : Params} {H : Prim} {sc : StateCoins} {st : State} {b : Body Sig}
    {k n : Nat}
    (invn : StateInv Q H (runLedger sc b.txs n) (runState H st b.txs n))
    (hnc : k ∉ consumedSlots b)
    (hnotout : ∀ j : Nat, ∀ t ∈ b.txs[j]?, ∀ o ∈ t.outputs, o.slot ≠ k)
    (hparent : st k = ZERO) :
    runLedger sc b.txs n k = none :=
  (invn.none_iff_zero k).mpr (insert_empty_run hnc hnotout hparent n)


theorem matured_not_release (b : Body Sig) (hnodup : (writtenSlots b).Nodup)
    (m : Word × Nat) (hm : m ∈ b.matured) (r : Release) (hr : r ∈ b.releases) : m.2 ≠ r.slot := by
  simp only [writtenSlots, List.append_assoc] at hnodup
  have h2 := hnodup.of_append_right
  have hd := List.disjoint_of_nodup_append h2
  intro heq
  exact hd (List.mem_map.mpr ⟨m, hm, rfl⟩) (List.mem_map.mpr ⟨r, hr, heq.symm⟩)

theorem maturedFold_none {sc : StateCoins} (mps : List (Coin × Nat)) (k : Nat)
    (hne : ∀ m ∈ mps, m.2 ≠ k) (h : sc k = none) :
    (mps.foldl (fun s m => writeL s m.2 m.1) sc) k = none := by
  induction mps generalizing sc with
  | nil => exact h
  | cons a rest ih =>
    refine ih (fun m hm => hne m (List.mem_cons_of_mem _ hm)) ?_
    simp [writeL, (hne a (List.mem_cons_self)).symm, h]

theorem foldl_write_map {H : Prim} (mps : List (Coin × Nat)) : ∀ s : State,
    (mps.map (fun p => (commit H p.1, p.2))).foldl (fun s m => s.write m.2 m.1) s
      = mps.foldl (fun s p => s.write p.2 (commit H p.1)) s := by
  induction mps with
  | nil => intro s; rfl
  | cons a rest ih => intro s; simp only [List.map_cons, List.foldl_cons]; exact ih _


/-- The ledger after a block. -/
def nextLedger (H : Prim) (sc : StateCoins) (b : Body Sig) (mps : List (Coin × Nat)) : StateCoins :=
  b.releases.foldl (fun s r => writeL s r.slot (releaseCoin H r))
    (mps.foldl (fun s m => writeL s m.2 m.1)
      (runLedger sc b.txs b.txs.length))

/-- The live total moves by tx surplus, matured credits and released nets. -/
theorem liveTotal_nextLedger {Q : Params} {H : Prim} {sc : StateCoins} {b : Body Sig}
    {mps : List (Coin × Nat)}
    (hsteps : ∀ k : Nat, k < b.txs.length → ∀ tx ∈ b.txs[k]?, TxStepOk Q sc b.txs k tx)
    (hmnd : (mps.map Prod.snd).Nodup)
    (hmemp : ∀ m ∈ mps, runLedger sc b.txs b.txs.length m.2 = none)
    (hmcap : ∀ m ∈ mps, m.2 < Q.CAPACITY)
    (hrnd : (b.releases.map (·.slot)).Nodup)
    (hremp : ∀ r ∈ b.releases,
      (mps.foldl (fun s m => writeL s m.2 m.1) (runLedger sc b.txs b.txs.length)) r.slot = none)
    (hrcap : ∀ r ∈ b.releases, r.slot < Q.CAPACITY) :
    liveTotal Q (nextLedger H sc b mps)
      = liveTotal Q sc - (b.txs.map sumIn).sum + (b.txs.map sumOut).sum
        + (mps.map (fun p => p.1.amount)).sum + (b.releases.map (fun r => r.net)).sum := by
  unfold nextLedger
  rw [liveTotal_writeBy (fun r : Release => r.slot) (fun r : Release => releaseCoin H r)
        b.releases _ hrnd hremp hrcap,
      liveTotal_writeBy Prod.snd Prod.fst mps _ hmnd hmemp hmcap,
      liveTotal_runLedger b.txs.length hsteps, List.take_length]
  simp only [releaseCoin]

/-- The post-block ledger relates to the state `next_state` produces. -/
theorem stateInv_nextLedger {Q : Params} {H : Prim} {sc : StateCoins} {st : State} {b : Body Sig}
    {mps : List (Coin × Nat)}
    (inv : StateInv Q H sc st)
    (hnz : ∀ k : Nat, ∀ tx ∈ b.txs[k]?, ∀ o ∈ tx.outputs, commit H o.coin ≠ ZERO)
    (hkout : ∀ k : Nat, ∀ tx ∈ b.txs[k]?, ∀ o ∈ tx.outputs, o.slot < Q.CAPACITY)
    (hmat : b.matured = mps.map (fun p => (commit H p.1, p.2)))
    (hmnz : ∀ m ∈ mps, commit H m.1 ≠ ZERO)
    (hmcap : ∀ m ∈ mps, m.2 < Q.CAPACITY)
    (hrnz : ∀ r ∈ b.releases, commit H (releaseCoin H r) ≠ ZERO)
    (hrcap : ∀ r ∈ b.releases, r.slot < Q.CAPACITY) :
    StateInv Q H (nextLedger H sc b mps)
      (b.releases.foldl (fun s r => s.write r.slot (commit H (releaseCoin H r)))
        (b.matured.foldl (fun s m => s.write m.2 m.1)
          (runState H st b.txs b.txs.length))) := by
  unfold nextLedger
  rw [hmat, foldl_write_map]
  exact stateInv_writeFold (fun r : Release => r.slot) (fun r : Release => releaseCoin H r) b.releases
    (stateInv_writeFold Prod.snd Prod.fst mps
      (stateInv_runLedger inv hnz hkout b.txs.length) hmnz hmcap) hrnz hrcap


/-- The ring loses the matured credit and gains the coinbase. -/
theorem ringTotal_blockStep {slots k : Nat} (hk : k < slots) (coins : Nat → List Coin)
    (cbs : List Coin) (mps : List (Coin × Nat))
    (hmps : (mps.map (fun p => p.1.amount)).sum = ((coins k).map Coin.amount).sum) :
    ringTotal slots (fun j => if j = k then cbs else coins j)
      = ringTotal slots coins - (mps.map (fun p => p.1.amount)).sum + (cbs.map Coin.amount).sum := by
  rw [ringTotal_replace hk coins cbs, hmps]


/-- The one-block supply equation, derived from the transitions. -/
theorem block_supply {Q : Params} {H : Prim} {bf hh : Int} {slots rk : Nat}
    {sc : StateCoins} {b : Body Sig} {mps : List (Coin × Nat)}
    {coins : Nat → List Coin} {br br' : BridgeM}
    (hsteps : ∀ k : Nat, k < b.txs.length → ∀ tx ∈ b.txs[k]?, TxStepOk Q sc b.txs k tx)
    (hmnd : (mps.map Prod.snd).Nodup)
    (hmemp : ∀ m ∈ mps, runLedger sc b.txs b.txs.length m.2 = none)
    (hmcap : ∀ m ∈ mps, m.2 < Q.CAPACITY)
    (hrnd : (b.releases.map (·.slot)).Nodup)
    (hremp : ∀ r ∈ b.releases,
      (mps.foldl (fun s m => writeL s m.2 m.1) (runLedger sc b.txs b.txs.length)) r.slot = none)
    (hrcap : ∀ r ∈ b.releases, r.slot < Q.CAPACITY)
    (hrk : rk < slots)
    (hmps : (mps.map (fun p => p.1.amount)).sum = ((coins rk).map Coin.amount).sum)
    (hsup : RegSupport (2 ^ 30) br.reg)
    (hbridge : Specie.Machines.BridgeModel.BridgeStepM Q H br b.txs b.releases br')
    (hcons : ∀ tx ∈ b.txs, sumIn tx - sumOut tx - tail Q tx
              = H.realizedFee bf (H.vsize tx.kind.version tx.inputs.length tx.outputs.length)
                + H.secFee hh (sumIn tx))
    (hnet : ∀ r ∈ b.releases, r.net = r.gross - releaseFee Q H hh r.gross)
    (hcb : (b.coinbase.map Coin.amount).sum
            = H.emission hh + (b.txs.map (fun tx => H.secFee hh (sumIn tx))).sum
              + (b.releases.map (fun r => releaseFee Q H hh r.gross)).sum) :
    supplyTotal Q slots (2 ^ 30) (nextLedger H sc b mps)
        (fun j => if j = rk then b.coinbase else coins j) br'.reg
      = supplyTotal Q slots (2 ^ 30) sc coins br.reg
          + H.emission hh - blockBurned Q H bf b.txs b.releases := by
  have hlive := liveTotal_nextLedger (H := H) hsteps hmnd hmemp hmcap hrnd hremp hrcap
  have hring := ringTotal_blockStep hrk coins b.coinbase mps hmps
  have hres := (bridgeStep_reserve hsup hbridge).2
  unfold supplyTotal
  exact block_supply_delta Q H bf hh b.txs b.releases b.coinbase
    (liveTotal Q sc) (liveTotal Q (nextLedger H sc b mps))
    (ringTotal slots coins) (ringTotal slots (fun j => if j = rk then b.coinbase else coins j))
    (reserveTotal (2 ^ 30) br.reg) (reserveTotal (2 ^ 30) br'.reg)
    (mps.map (fun p => p.1.amount)).sum
    (by linarith [hlive]) (by linarith [hring]) (by linarith [hres]) hcons hnet hcb


/-- One block's supply step: the total moves by `net`. -/
def BlockDelta (Q : Params) (slots cap : Nat)
    (sc : StateCoins) (coins : Nat → List Coin) (r : RegistryM)
    (sc' : StateCoins) (coins' : Nat → List Coin) (r' : RegistryM) (net : Int) : Prop :=
  supplyTotal Q slots cap sc' coins' r' = supplyTotal Q slots cap sc coins r + net

/-- A linked run of blocks, accumulating the net supply change. -/
inductive Run (Q : Params) (slots cap : Nat) :
    StateCoins → (Nat → List Coin) → RegistryM →
    StateCoins → (Nat → List Coin) → RegistryM → Int → Prop
  | nil (sc : StateCoins) (coins : Nat → List Coin) (r : RegistryM) :
      Run Q slots cap sc coins r sc coins r 0
  | cons {sc coins r sc1 coins1 r1 sc' coins' r' net1 net} :
      BlockDelta Q slots cap sc coins r sc1 coins1 r1 net1 →
      Run Q slots cap sc1 coins1 r1 sc' coins' r' net →
      Run Q slots cap sc coins r sc' coins' r' (net1 + net)

/-- History theorem: over a linked run the supply total moves by the accumulated net. -/
theorem run_supply {Q : Params} {slots cap : Nat}
    {sc coins r sc' coins' r' net}
    (R : Run Q slots cap sc coins r sc' coins' r' net) :
    supplyTotal Q slots cap sc' coins' r' = supplyTotal Q slots cap sc coins r + net := by
  induction R with
  | nil => simp
  | cons hstep _ ih =>
    rw [ih, hstep]
    ring

/-- The supply invariant over a history from genesis. -/
theorem run_from_genesis {Q : Params} {slots cap : Nat}
    {coins : Nat → List Coin} {sc' coins' r' net}
    (hring : ∀ k, coins k = [])
    (R : Run Q slots cap genesisLedger coins genesisBridge.reg sc' coins' r' net) :
    supplyTotal Q slots cap sc' coins' r' = net := by
  rw [run_supply R, supplyTotal_genesis Q slots cap hring]
  ring

/-- A one-block run, for extending by composition. -/
theorem Run.single {Q : Params} {slots cap : Nat}
    {sc coins r sc' coins' r' net}
    (h : BlockDelta Q slots cap sc coins r sc' coins' r' net) :
    Run Q slots cap sc coins r sc' coins' r' net := by
  have := Run.cons h (Run.nil sc' coins' r')
  simpa using this


def degenerateH : Prim where
  P := fun _ _ => ZERO
  txMessage := fun _ => ZERO
  emission := fun _ => 0
  realizedFee := fun _ _ => 0
  secFee := fun _ _ => 0
  vsize := fun _ _ _ => 0
  baseFeeNext := fun _ _ _ => 0
  blockLoad := fun _ _ _ _ _ _ => 0
  blockCapacityLoad := fun _ _ _ _ _ _ _ => 0
  asertNbits := fun _ _ _ => 0
  treeRoot := fun _ => ZERO
  coinbaseSalt := fun _ _ => ZERO
  releaseSalt := fun _ => ZERO
  payloadRoot := fun _ => ZERO
  payloadLen := fun _ => 0
  payloadBytes := fun _ => 0

theorem degenerateH_commit (c : Coin) : commit degenerateH c = ZERO := rfl

def WeakShape (H : Prim) (sc : StateCoins) (st : State) : Prop :=
  ∀ k, match sc k with
    | none => st k = ZERO
    | some c => st k = commit H c

/-- Control: without the non-ZERO conjunct the ledger can account phantom supply. -/
theorem nz_load_bearing (Q : Params) (c : Coin) (k : Nat) (hk : k < Q.CAPACITY) :
    WeakShape degenerateH (writeL genesisLedger k c) emptyState
      ∧ liveTotal Q (writeL genesisLedger k c) = c.amount
      ∧ ¬ StateInv Q degenerateH (writeL genesisLedger k c) emptyState := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    by_cases h : j = k
    · simp [writeL, h, emptyState, degenerateH_commit]
    · simp [writeL, h, emptyState, genesisLedger]
  · have hsum : ∑ j ∈ Finset.range Q.CAPACITY, amountAt (writeL genesisLedger k c) j
        = amountAt (writeL genesisLedger k c) k :=
      Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)
        (fun j _ hj => by simp [amountAt, writeL, hj, genesisLedger])
    rw [liveTotal, hsum]
    simp [amountAt, writeL]
  · intro inv
    have hs := inv.shape k
    simp only [writeL, if_pos rfl] at hs
    exact hs.2 (degenerateH_commit c)

theorem spendsAgree_not_inj (c : Coin) (s : Sig) :
    ∃ (sc : StateCoins) (tx : Tx Sig),
      tx.inputs = [⟨c, 0, s⟩] ∧ sc 0 = some c
      ∧ SpendsAgree degenerateH sc tx
      ∧ ¬ (∀ c₁ c₂ : Coin, commit degenerateH c₁ = commit degenerateH c₂ → c₁ = c₂) := by
  refine ⟨writeL genesisLedger 0 c, ⟨.spend, [⟨c, 0, s⟩], [], 0, 0⟩, rfl, by simp [writeL], ?_, ?_⟩
  · intro i hi c' hc' _
    simp only [List.mem_singleton] at hi
    subst hi
    simp [writeL] at hc'
    subst hc'
    rfl
  · intro hinj
    have hco := hinj ⟨0, ZERO, ZERO⟩ ⟨1, ZERO, ZERO⟩ rfl
    have hamt := congrArg Coin.amount hco
    simp at hamt

theorem no_reuse_alone_insufficient (H : Prim) (c₀ c₁ : Coin) (k : Nat) (sig : Sig) :
    let tx₀ : Tx Sig := ⟨.spend, [], [⟨c₀, k⟩], 0, 0⟩
    let tx₁ : Tx Sig := ⟨.spend, [⟨c₁, k, sig⟩], [], 0, 0⟩
    let b : Body Sig := ⟨[], [tx₀, tx₁], [], [], []⟩
    (consumedSlots b).Nodup
      ∧ runState H emptyState b.txs 1 k = commit H c₀
      ∧ (commit H c₀ ≠ commit H c₁ → runState H emptyState b.txs 1 k ≠ commit H c₁) := by
  intro tx₀ tx₁ b
  refine ⟨by simp [consumedSlots, b, tx₀, tx₁], ?_, ?_⟩
  · simp [runState, b, tx₀, applyTx, State.write]
  · intro hne heq
    rw [show runState H emptyState b.txs 1 k = commit H c₀ by
      simp [runState, b, tx₀, applyTx, State.write]] at heq
    exact hne heq

theorem commitList_does_not_fix_amounts (c₁ c₂ : Coin) (h : c₁.amount ≠ c₂.amount) :
    [c₁].map (commit degenerateH) = [c₂].map (commit degenerateH)
      ∧ ([c₁].map Coin.amount).sum ≠ ([c₂].map Coin.amount).sum := by
  refine ⟨by simp [degenerateH_commit], ?_⟩
  simpa using h

theorem write_nodup_load_bearing (Q : Params) (c₁ c₂ : Coin) (k : Nat) (hk : k < Q.CAPACITY) :
    liveTotal Q ([(⟨c₁, k⟩ : Output), ⟨c₂, k⟩].foldl (fun s o => writeL s o.slot o.coin) genesisLedger)
        = c₂.amount
      ∧ ([(⟨c₁, k⟩ : Output), ⟨c₂, k⟩].map (fun o => o.coin.amount)).sum = c₁.amount + c₂.amount := by
  constructor
  · simp only [List.foldl_cons, List.foldl_nil]
    rw [liveTotal, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)
      (fun j _ hj => by simp [amountAt, writeL, hj, genesisLedger])]
    simp [amountAt, writeL]
  · simp

/-- Control: without `support`, value at or above `CAPACITY` goes uncounted. -/
theorem support_load_bearing (Q : Params) (c : Coin) :
    liveTotal Q (writeL genesisLedger Q.CAPACITY c) = 0
      ∧ amountAt (writeL genesisLedger Q.CAPACITY c) Q.CAPACITY = c.amount := by
  constructor
  · rw [liveTotal]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hne : j ≠ Q.CAPACITY := by have := Finset.mem_range.mp hj; omega
    simp [amountAt, writeL, hne, genesisLedger]
  · simp [amountAt, writeL]

end Specie.Protocol.SupplyLedger
