import Specie.Block.GatedDecode

/-!
Checks that the wire-word decoder gate is satisfiable and field-sensitive for every tx kind.

The reference chain only exercises a coinbase, a spend and a matured coin. The gate also covers
fields it never carries: a second coinbase output, a lock's three words, a register's four words
and two config limbs, and a release's three words and net cap.
For each kind this module gives a concrete body that passes the gate, then for every limb of every
gated word the same body with that limb set to p (not a field element), which the gate rejects.
A clause that did not read its field could not reject, so this is the mutation control.
It does not build a valid block of any kind; it only shows the gate premise is satisfiable and
field-sensitive.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.GateCoverage

open Specie.Protocol Specie.Machines.LockAuth Specie.Block.GatedDecode Specie.Block.DecodeGate Specie.Machines.DecodeRefinement Specie.Machines.SelCanon.CommitRows

/-- A canonical word. -/
def wOk : Word := fun _ => 1

/-- The canonical word with limb j set to p, which is not a field element. -/
def wBad (j : Fin 12) : Word := fun i => if i = j then 2130706433 else 1

theorem wOk_canon : WCanon wOk := by intro i; simp [wOk]

theorem wBad_not_canon (j : Fin 12) : ¬ WCanon (wBad j) := by
  intro h
  have := (h j).2
  simp [wBad] at this

def coinOf (owner : Word) : Coin := { amount := 100000, owner := owner, salt := wOk }

def outOf (owner : Word) : Output := { coin := coinOf owner, slot := 5 }

def inOf : Input Unit := { coin := coinOf wOk, slot := 3, sig := () }

def bodyOf (cb : List Coin) (txs : List (Tx Unit)) (rel : List Release) : Body Unit :=
  { coinbase := cb, txs := txs, releases := rel, matured := [], words := [] }


def twoCb (o1 o2 : Word) : Body Unit := bodyOf [coinOf o1, coinOf o2] [] []

theorem twoCb_gate : Gate (projOf (twoCb wOk wOk)) := gate_of_bodyGateB (by decide)

theorem twoCb_rejects_first (j : Fin 12) : ¬ Gate (projOf (twoCb (wBad j) wOk)) := by
  intro h
  exact wBad_not_canon j (h.2.1 (100000, wBad j) (by simp [projOf, twoCb, bodyOf, coinOf]))

theorem twoCb_rejects_second (j : Fin 12) : ¬ Gate (projOf (twoCb wOk (wBad j))) := by
  intro h
  exact wBad_not_canon j (h.2.1 (100000, wBad j) (by simp [projOf, twoCb, bodyOf, coinOf]))


def lockTx (cid dest nonce : Word) : Tx Unit :=
  { kind := .lock 50000 { chainId := cid, mintSelector := 7, dest := dest, nonce := nonce } wOk,
    inputs := [inOf], outputs := [outOf wOk], feeMax := 10, expiry := 100 }

def lockBody (cid dest nonce : Word) : Body Unit := bodyOf [] [lockTx cid dest nonce] []

theorem lock_gate : Gate (projOf (lockBody wOk wOk wOk)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro tx htx
    simp only [projOf, lockBody, bodyOf, List.mem_singleton] at htx
    subst htx
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [lockTx, inOf, coinOf, List.mem_singleton] at hi
      subst hi
      refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, by norm_num⟩ <;> intro j <;> simp [wOk, Specie.Machines.FieldCollision.Canon]
    · intro o ho
      simp only [lockTx, outOf, coinOf, List.mem_singleton] at ho
      subst ho
      refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, by norm_num⟩ <;> intro j <;> simp [wOk, Specie.Machines.FieldCollision.Canon]
  · intro s hs; simp [projOf, lockBody, bodyOf] at hs
  · intro r hr; simp [projOf, lockBody, bodyOf] at hr
  · simp [projOf, lockBody, bodyOf]
  · intro p hp; simp [projOf, lockBody, bodyOf] at hp
  · intro tx htx
    simp only [projOf, lockBody, bodyOf, List.mem_singleton] at htx
    subst htx
    refine ⟨?_, ?_⟩
    · intro a o mc hk
      simp only [lockTx, Kind.lock.injEq] at hk
      obtain ⟨-, rfl, -⟩ := hk
      exact ⟨wOk_canon, wOk_canon, wOk_canon⟩
    · intro cid p hk; simp [lockTx] at hk
  · intro r hr; simp [projOf, lockBody, bodyOf] at hr

theorem lock_rejects_chainId (j : Fin 12) : ¬ Gate (projOf (lockBody (wBad j) wOk wOk)) := by
  intro h
  have := (h.2.2.1 (lockTx (wBad j) wOk wOk) (by simp [projOf, lockBody, bodyOf])).1 _ _ _ rfl
  exact wBad_not_canon j this.1

theorem lock_rejects_dest (j : Fin 12) : ¬ Gate (projOf (lockBody wOk (wBad j) wOk)) := by
  intro h
  have := (h.2.2.1 (lockTx wOk (wBad j) wOk) (by simp [projOf, lockBody, bodyOf])).1 _ _ _ rfl
  exact wBad_not_canon j this.2.1

theorem lock_rejects_nonce (j : Fin 12) : ¬ Gate (projOf (lockBody wOk wOk (wBad j))) := by
  intro h
  have := (h.2.2.1 (lockTx wOk wOk (wBad j)) (by simp [projOf, lockBody, bodyOf])).1 _ _ _ rfl
  exact wBad_not_canon j this.2.2


def regParams (bc ag rr rv : Word) (c0 c1 : Int) : RegParams :=
  { burnContract := bc, anchorGenesis := ag, recoveryRule := rr, releaseVkCommit := rv,
    config := fun i => if i.val = 0 then c0 else if i.val = 1 then c1 else 0 }

def regTx (bc ag rr rv : Word) (c0 c1 : Int) : Tx Unit :=
  { kind := .register wOk (regParams bc ag rr rv c0 c1), inputs := [inOf], outputs := [outOf wOk], feeMax := 10, expiry := 100 }

def regBody (bc ag rr rv : Word) (c0 c1 : Int) : Body Unit := bodyOf [] [regTx bc ag rr rv c0 c1] []

theorem reg_wire (bc ag rr rv : Word) (c0 c1 : Int) :
    WireWords (projOf (regBody bc ag rr rv c0 c1)).1 (projOf (regBody bc ag rr rv c0 c1)).2.2.1
      (projOf (regBody bc ag rr rv c0 c1)).2.2.2
    ↔ WCanon bc ∧ WCanon ag ∧ WCanon rr ∧ WCanon rv ∧ Specie.Machines.FieldCollision.Canon c0 ∧ Specie.Machines.FieldCollision.Canon c1 := by
  constructor
  · intro h
    have := (h.2.1 (regTx bc ag rr rv c0 c1) (by simp [projOf, regBody, bodyOf])).2 _ _ rfl
    simpa [regParams] using this
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro p hp; simp [projOf, regBody, bodyOf] at hp
    · intro tx htx
      simp only [projOf, regBody, bodyOf, List.mem_singleton] at htx
      subst htx
      refine ⟨?_, ?_⟩
      · intro a o mc hk; simp [regTx] at hk
      · intro cid p hk
        simp only [regTx, Kind.register.injEq] at hk
        obtain ⟨-, rfl⟩ := hk
        simpa [regParams] using h
    · intro r hr; simp [projOf, regBody, bodyOf] at hr

theorem reg_gate_ok : WireWords (projOf (regBody wOk wOk wOk wOk 1 1)).1 (projOf (regBody wOk wOk wOk wOk 1 1)).2.2.1
    (projOf (regBody wOk wOk wOk wOk 1 1)).2.2.2 :=
  (reg_wire _ _ _ _ _ _).2 ⟨wOk_canon, wOk_canon, wOk_canon, wOk_canon, by simp [Specie.Machines.FieldCollision.Canon],
    by simp [Specie.Machines.FieldCollision.Canon]⟩

theorem reg_rejects_word (j : Fin 12) (k : Fin 4) :
    ¬ WireWords (projOf (regBody (if k = 0 then wBad j else wOk) (if k = 1 then wBad j else wOk)
        (if k = 2 then wBad j else wOk) (if k = 3 then wBad j else wOk) 1 1)).1
      (projOf (regBody (if k = 0 then wBad j else wOk) (if k = 1 then wBad j else wOk)
        (if k = 2 then wBad j else wOk) (if k = 3 then wBad j else wOk) 1 1)).2.2.1
      (projOf (regBody (if k = 0 then wBad j else wOk) (if k = 1 then wBad j else wOk)
        (if k = 2 then wBad j else wOk) (if k = 3 then wBad j else wOk) 1 1)).2.2.2 := by
  intro h
  obtain ⟨h0, h1, h2, h3, -, -⟩ := (reg_wire _ _ _ _ _ _).1 h
  fin_cases k
  · exact wBad_not_canon j (by simpa using h0)
  · exact wBad_not_canon j (by simpa using h1)
  · exact wBad_not_canon j (by simpa using h2)
  · exact wBad_not_canon j (by simpa using h3)

theorem reg_rejects_config0 :
    ¬ WireWords (projOf (regBody wOk wOk wOk wOk 2130706433 1)).1 (projOf (regBody wOk wOk wOk wOk 2130706433 1)).2.2.1
      (projOf (regBody wOk wOk wOk wOk 2130706433 1)).2.2.2 := by
  intro h
  have := ((reg_wire _ _ _ _ _ _).1 h).2.2.2.2.1
  simp [Specie.Machines.FieldCollision.Canon] at this

theorem reg_rejects_config1 :
    ¬ WireWords (projOf (regBody wOk wOk wOk wOk 1 2130706433)).1 (projOf (regBody wOk wOk wOk wOk 1 2130706433)).2.2.1
      (projOf (regBody wOk wOk wOk wOk 1 2130706433)).2.2.2 := by
  intro h
  have := ((reg_wire _ _ _ _ _ _).1 h).2.2.2.2.2
  simp [Specie.Machines.FieldCollision.Canon] at this


def relOf (chain nf dest : Word) (net gross : Int) : Release :=
  { chain := chain, nf := nf, net := net, dest := dest, slot := 9, gross := gross }

def relBody (chain nf dest : Word) (net : Int) : Body Unit := bodyOf [] [] [relOf chain nf dest net (net + 2)]

theorem rel_wire (chain nf dest : Word) (net : Int) :
    WireWords (projOf (relBody chain nf dest net)).1 (projOf (relBody chain nf dest net)).2.2.1
      (projOf (relBody chain nf dest net)).2.2.2
    ↔ WCanon chain ∧ WCanon nf ∧ WCanon dest ∧ 0 ≤ net ∧ net ≤ 4294967295 - 2 := by
  constructor
  · intro h
    have := h.2.2 (relOf chain nf dest net (net + 2)) (by simp [projOf, relBody, bodyOf])
    simpa [relOf] using this
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro p hp; simp [projOf, relBody, bodyOf] at hp
    · intro tx htx; simp [projOf, relBody, bodyOf] at htx
    · intro r hr
      simp only [projOf, relBody, bodyOf, List.mem_singleton] at hr
      subst hr
      simpa [relOf] using h

theorem rel_gate_ok : WireWords (projOf (relBody wOk wOk wOk 1000)).1 (projOf (relBody wOk wOk wOk 1000)).2.2.1
    (projOf (relBody wOk wOk wOk 1000)).2.2.2 :=
  (rel_wire _ _ _ _).2 ⟨wOk_canon, wOk_canon, wOk_canon, by norm_num, by norm_num⟩

theorem rel_rejects_chain (j : Fin 12) : ¬ WireWords (projOf (relBody (wBad j) wOk wOk 1000)).1
    (projOf (relBody (wBad j) wOk wOk 1000)).2.2.1 (projOf (relBody (wBad j) wOk wOk 1000)).2.2.2 :=
  fun h => wBad_not_canon j ((rel_wire _ _ _ _).1 h).1

theorem rel_rejects_nf (j : Fin 12) : ¬ WireWords (projOf (relBody wOk (wBad j) wOk 1000)).1
    (projOf (relBody wOk (wBad j) wOk 1000)).2.2.1 (projOf (relBody wOk (wBad j) wOk 1000)).2.2.2 :=
  fun h => wBad_not_canon j ((rel_wire _ _ _ _).1 h).2.1

theorem rel_rejects_dest (j : Fin 12) : ¬ WireWords (projOf (relBody wOk wOk (wBad j) 1000)).1
    (projOf (relBody wOk wOk (wBad j) 1000)).2.2.1 (projOf (relBody wOk wOk (wBad j) 1000)).2.2.2 :=
  fun h => wBad_not_canon j ((rel_wire _ _ _ _).1 h).2.2.1

/-- A net one above the cap is rejected. -/
theorem rel_rejects_net_high : ¬ WireWords (projOf (relBody wOk wOk wOk 4294967294)).1
    (projOf (relBody wOk wOk wOk 4294967294)).2.2.1 (projOf (relBody wOk wOk wOk 4294967294)).2.2.2 :=
  fun h => by have := ((rel_wire _ _ _ _).1 h).2.2.2.2; norm_num at this

theorem rel_rejects_net_neg : ¬ WireWords (projOf (relBody wOk wOk wOk (-1))).1
    (projOf (relBody wOk wOk wOk (-1))).2.2.1 (projOf (relBody wOk wOk wOk (-1))).2.2.2 :=
  fun h => by have := ((rel_wire _ _ _ _).1 h).2.2.2.1; norm_num at this

end Specie.Block.GateCoverage
