import Specie.Gen.ExtractedMint
import Specie.Machines.TraceSemantics
import Specie.Machines.LiftCore
import Specie.Machines.LockAuth
import Specie.Protocol.ValidBlock
import Mathlib.Tactic

/-!
Mint commitment output of the `mint_commitment24` AIR.
The AIR's public output C is `mintCommit` of the opening carried by its public inputs:
C = h2(h2(h2([DOM_BRIDGE_MINT, token id, 0^10] ‖ chain_id) ‖ dest) ‖ nonce).
Derived from the 49 extracted public-input tie gates under `Sat`, with the AIR's three
permutation blocks as the named premise `MintPermFaithful`. The mint AIR is a one-row table
repeated to height, so every gate holds on row 0, which is all the derivation reads.
Column map: 0..11 chain id, 12 token id, 13..24 dest, 25..36 nonce; permutation blocks start at
37 / 252 / 467 with outputs at 228 (token word), 443 (inner), 658 (C); pub 37..48 = C.
-/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace Specie.Machines.MintCommit24
open Specie.Trace Specie.Machines.LockAuth Specie.Protocol Specie.Extracted.Mint

/-- Every gate of the mint AIR; all are public-input ties with no row selector. -/
def mintGates : List Gate :=
  [ogc0, ogc1, ogc2, ogc3, ogc4, ogc5, ogc6, ogc7, ogc8, ogc9, ogc10, ogc11, ogc12, ogc13, ogc14, ogc15, ogc16, ogc17, ogc18, ogc19, ogc20,
   ogc21, ogc22, ogc23, ogc24, ogc25, ogc26, ogc27, ogc28, ogc29, ogc30, ogc31, ogc32, ogc33, ogc34, ogc35, ogc36, ogc37, ogc38, ogc39, ogc40,
   ogc41, ogc42, ogc43, ogc44, ogc45, ogc46, ogc47, ogc48]

/-- The mint trace satisfies its extracted gates over the integers. -/
def MintSat (m : Trace) : Prop := SatAll m mintGates
/-- The 49 tie gates vanish modulo p on canonical cells, as a verified STARK gives. -/
def MintSatModP (m : Trace) : Prop := Specie.Machines.LiftCore.SatAllModP m mintGates

/-- A tie gate `cell - PI` that vanishes mod p vanishes over the integers on canonical cells. -/
theorem pi_tie_lift {m : Trace} (K : Specie.Machines.LiftCore.CanonCells m) (c i : Nat)
    (h : Specie.Machines.LiftCore.SatModP m (fun l n lp np pub_ FIRST LAST TRANS => ((l c) - (pub_ i)))) :
    Sat m (fun l n lp np pub_ FIRST LAST TRANS => ((l c) - (pub_ i))) := by
  intro r hr
  have hm := h r hr
  simp only at hm ⊢
  have h1 := K.main r c; have h2 := K.pub i
  exact Specie.Machines.LiftCore.lift1 K.prime hm (by omega)

/-- Field lift of the mint component: canonical cells make modular satisfaction integral. -/
theorem mint_sat_of_modp {m : Trace} (K : Specie.Machines.LiftCore.CanonCells m) (h : MintSatModP m) : MintSat m := by
  intro g hg
  simp only [mintGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pi_tie_lift K 0 0 (h ogc0 (by simp [mintGates]))
  · exact pi_tie_lift K 10 10 (h ogc1 (by simp [mintGates]))
  · exact pi_tie_lift K 11 11 (h ogc2 (by simp [mintGates]))
  · exact pi_tie_lift K 12 12 (h ogc3 (by simp [mintGates]))
  · exact pi_tie_lift K 13 13 (h ogc4 (by simp [mintGates]))
  · exact pi_tie_lift K 14 14 (h ogc5 (by simp [mintGates]))
  · exact pi_tie_lift K 15 15 (h ogc6 (by simp [mintGates]))
  · exact pi_tie_lift K 16 16 (h ogc7 (by simp [mintGates]))
  · exact pi_tie_lift K 17 17 (h ogc8 (by simp [mintGates]))
  · exact pi_tie_lift K 18 18 (h ogc9 (by simp [mintGates]))
  · exact pi_tie_lift K 19 19 (h ogc10 (by simp [mintGates]))
  · exact pi_tie_lift K 1 1 (h ogc11 (by simp [mintGates]))
  · exact pi_tie_lift K 20 20 (h ogc12 (by simp [mintGates]))
  · exact pi_tie_lift K 21 21 (h ogc13 (by simp [mintGates]))
  · exact pi_tie_lift K 22 22 (h ogc14 (by simp [mintGates]))
  · exact pi_tie_lift K 23 23 (h ogc15 (by simp [mintGates]))
  · exact pi_tie_lift K 24 24 (h ogc16 (by simp [mintGates]))
  · exact pi_tie_lift K 25 25 (h ogc17 (by simp [mintGates]))
  · exact pi_tie_lift K 26 26 (h ogc18 (by simp [mintGates]))
  · exact pi_tie_lift K 27 27 (h ogc19 (by simp [mintGates]))
  · exact pi_tie_lift K 28 28 (h ogc20 (by simp [mintGates]))
  · exact pi_tie_lift K 29 29 (h ogc21 (by simp [mintGates]))
  · exact pi_tie_lift K 2 2 (h ogc22 (by simp [mintGates]))
  · exact pi_tie_lift K 30 30 (h ogc23 (by simp [mintGates]))
  · exact pi_tie_lift K 31 31 (h ogc24 (by simp [mintGates]))
  · exact pi_tie_lift K 32 32 (h ogc25 (by simp [mintGates]))
  · exact pi_tie_lift K 33 33 (h ogc26 (by simp [mintGates]))
  · exact pi_tie_lift K 34 34 (h ogc27 (by simp [mintGates]))
  · exact pi_tie_lift K 35 35 (h ogc28 (by simp [mintGates]))
  · exact pi_tie_lift K 36 36 (h ogc29 (by simp [mintGates]))
  · exact pi_tie_lift K 3 3 (h ogc30 (by simp [mintGates]))
  · exact pi_tie_lift K 4 4 (h ogc31 (by simp [mintGates]))
  · exact pi_tie_lift K 5 5 (h ogc32 (by simp [mintGates]))
  · exact pi_tie_lift K 658 37 (h ogc33 (by simp [mintGates]))
  · exact pi_tie_lift K 659 38 (h ogc34 (by simp [mintGates]))
  · exact pi_tie_lift K 660 39 (h ogc35 (by simp [mintGates]))
  · exact pi_tie_lift K 661 40 (h ogc36 (by simp [mintGates]))
  · exact pi_tie_lift K 662 41 (h ogc37 (by simp [mintGates]))
  · exact pi_tie_lift K 663 42 (h ogc38 (by simp [mintGates]))
  · exact pi_tie_lift K 664 43 (h ogc39 (by simp [mintGates]))
  · exact pi_tie_lift K 665 44 (h ogc40 (by simp [mintGates]))
  · exact pi_tie_lift K 666 45 (h ogc41 (by simp [mintGates]))
  · exact pi_tie_lift K 667 46 (h ogc42 (by simp [mintGates]))
  · exact pi_tie_lift K 668 47 (h ogc43 (by simp [mintGates]))
  · exact pi_tie_lift K 669 48 (h ogc44 (by simp [mintGates]))
  · exact pi_tie_lift K 6 6 (h ogc45 (by simp [mintGates]))
  · exact pi_tie_lift K 7 7 (h ogc46 (by simp [mintGates]))
  · exact pi_tie_lift K 8 8 (h ogc47 (by simp [mintGates]))
  · exact pi_tie_lift K 9 9 (h ogc48 (by simp [mintGates]))

/-- The token-struct word wired into the first permutation: [dom, tid, 0^10]. -/
def domWord (dom tid : Int) : Word := fun i => if i.val = 0 then dom else if i.val = 1 then tid else 0

/-- Premise: the three permutation blocks compute the compression P on their wired inputs. -/
structure MintPermFaithful (m : Trace) (P : Word → Word → Word) : Prop where
  tw : ∀ r, r < m.T → word m r 228 = P (domWord 1112362580 (m.main r 12)) (word m r 0)
  inner : ∀ r, r < m.T → word m r 443 = P (word m r 228) (word m r 13)
  outer : ∀ r, r < m.T → word m r 658 = P (word m r 443) (word m r 25)

/-- A 12-limb window of the public inputs starting at c. -/
def pubWord (m : Trace) (c : Nat) : Word := fun i => m.pub_ (c + i)
/-- The opening carried by the public inputs: chain id, token id, dest, nonce. -/
def pubOpening (m : Trace) : MintOpening := ⟨pubWord m 0, m.pub_ 12, pubWord m 13, pubWord m 25⟩

variable {m : Trace} {P : Word → Word → Word}

theorem tie (hs : MintSat m) (hT : 0 < m.T) (g : Gate) (hg : g ∈ mintGates) :
    g (m.main 0) (m.main (nextRow m.T 0)) (m.pp 0) (m.pp (nextRow m.T 0)) m.pub_ (first 0) (last m.T 0) (trans m.T 0) = 0 :=
  (hs g hg).row 0 hT

theorem cid_tie (hs : MintSat m) (hT : 0 < m.T) : word m 0 0 = pubWord m 0 := by
  funext i; simp only [word, pubWord]; fin_cases i
  · have h := tie hs hT ogc0 (by simp [mintGates]); simp only [ogc0] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc11 (by simp [mintGates]); simp only [ogc11] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc22 (by simp [mintGates]); simp only [ogc22] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc30 (by simp [mintGates]); simp only [ogc30] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc31 (by simp [mintGates]); simp only [ogc31] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc32 (by simp [mintGates]); simp only [ogc32] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc45 (by simp [mintGates]); simp only [ogc45] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc46 (by simp [mintGates]); simp only [ogc46] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc47 (by simp [mintGates]); simp only [ogc47] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc48 (by simp [mintGates]); simp only [ogc48] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc1 (by simp [mintGates]); simp only [ogc1] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc2 (by simp [mintGates]); simp only [ogc2] at h; simp at h ⊢; linarith

theorem tid_tie (hs : MintSat m) (hT : 0 < m.T) : m.main 0 12 = m.pub_ 12 := by
  have h := tie hs hT ogc3 (by simp [mintGates]); simp only [ogc3] at h; linarith

theorem dest_tie (hs : MintSat m) (hT : 0 < m.T) : word m 0 13 = pubWord m 13 := by
  funext i; simp only [word, pubWord]; fin_cases i
  · have h := tie hs hT ogc4 (by simp [mintGates]); simp only [ogc4] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc5 (by simp [mintGates]); simp only [ogc5] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc6 (by simp [mintGates]); simp only [ogc6] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc7 (by simp [mintGates]); simp only [ogc7] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc8 (by simp [mintGates]); simp only [ogc8] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc9 (by simp [mintGates]); simp only [ogc9] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc10 (by simp [mintGates]); simp only [ogc10] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc12 (by simp [mintGates]); simp only [ogc12] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc13 (by simp [mintGates]); simp only [ogc13] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc14 (by simp [mintGates]); simp only [ogc14] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc15 (by simp [mintGates]); simp only [ogc15] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc16 (by simp [mintGates]); simp only [ogc16] at h; simp at h ⊢; linarith

theorem nonce_tie (hs : MintSat m) (hT : 0 < m.T) : word m 0 25 = pubWord m 25 := by
  funext i; simp only [word, pubWord]; fin_cases i
  · have h := tie hs hT ogc17 (by simp [mintGates]); simp only [ogc17] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc18 (by simp [mintGates]); simp only [ogc18] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc19 (by simp [mintGates]); simp only [ogc19] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc20 (by simp [mintGates]); simp only [ogc20] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc21 (by simp [mintGates]); simp only [ogc21] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc23 (by simp [mintGates]); simp only [ogc23] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc24 (by simp [mintGates]); simp only [ogc24] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc25 (by simp [mintGates]); simp only [ogc25] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc26 (by simp [mintGates]); simp only [ogc26] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc27 (by simp [mintGates]); simp only [ogc27] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc28 (by simp [mintGates]); simp only [ogc28] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc29 (by simp [mintGates]); simp only [ogc29] at h; simp at h ⊢; linarith

theorem out_tie (hs : MintSat m) (hT : 0 < m.T) : word m 0 658 = pubWord m 37 := by
  funext i; simp only [word, pubWord]; fin_cases i
  · have h := tie hs hT ogc33 (by simp [mintGates]); simp only [ogc33] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc34 (by simp [mintGates]); simp only [ogc34] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc35 (by simp [mintGates]); simp only [ogc35] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc36 (by simp [mintGates]); simp only [ogc36] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc37 (by simp [mintGates]); simp only [ogc37] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc38 (by simp [mintGates]); simp only [ogc38] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc39 (by simp [mintGates]); simp only [ogc39] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc40 (by simp [mintGates]); simp only [ogc40] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc41 (by simp [mintGates]); simp only [ogc41] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc42 (by simp [mintGates]); simp only [ogc42] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc43 (by simp [mintGates]); simp only [ogc43] at h; simp at h ⊢; linarith
  · have h := tie hs hT ogc44 (by simp [mintGates]); simp only [ogc44] at h; simp at h ⊢; linarith

theorem tokenStruct_eq_domWord (Q : Params) (hdom : Q.DOM_BRIDGE_MINT = 1112362580) (tid : Int) :
    tokenStruct Q tid = domWord 1112362580 tid := by
  funext i; simp only [tokenStruct, w, domWord, hdom]

/-- The AIR's public output equals `mintCommit` of its public opening. -/
theorem mint_pis (Q : Params) (H : Prim) (hP : H.P = P) (hdom : Q.DOM_BRIDGE_MINT = 1112362580)
    (hs : MintSat m) (F : MintPermFaithful m P) (hT : 0 < m.T) :
    pubWord m 37 = mintCommit Q H (pubOpening m) := by
  rw [← out_tie hs hT, F.outer 0 hT, F.inner 0 hT, F.tw 0 hT, cid_tie hs hT, tid_tie hs hT, dest_tie hs hT,
    nonce_tie hs hT]
  simp only [mintCommit, tokenWord, pubOpening, hP, tokenStruct_eq_domWord Q hdom]

end Specie.Machines.MintCommit24
