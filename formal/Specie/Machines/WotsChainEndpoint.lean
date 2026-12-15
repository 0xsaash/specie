import Specie.Machines.WotsEndsFold
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Proves that each WOTS endpoint is the addressed hash chain run on its signature element.
Checking only that supplied endpoints fold to the public key is not WOTS verification: a forger
could supply any endpoints reaching the target key. This module derives from the AIR that each
endpoint is obtained by running the chain from the message digit up to, not including, L = 3, so
the signature predicate can be stated over the signature and digits with endpoints computed.
The key pair is derived constant across a group's chain rows, so every chain is addressed by one
seed; that the chain index in the tweak is the group-local row is a preprocessed-layout premise.
The specification definitions mention no trace and mirror the native WOTS chain and tweak code.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.WotsChainEndpoint

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Extracted.Wots Specie.Machines.LockAuth Specie.Poseidon2


/-- The chain tweak `[DOM_CHAIN, i, j, kp(5), 0^4]`. -/
def chainTweakOf (kp : Fin 5 → Int) (chainIdx step : Int) : Word := fun i =>
  if i.val = 0 then Specie.Machines.WotsPermLiftRaw.DOM_CHAIN
  else if i.val = 1 then chainIdx
  else if i.val = 2 then step
  else if h : 3 ≤ i.val ∧ i.val ≤ 7 then kp ⟨i.val - 3, by omega⟩ else 0

/-- The public-key compression tweak `[DOM_PK, kp(5), 0^6]`. -/
def pkTweakOf (kp : Fin 5 → Int) : Word := fun i =>
  if i.val = 0 then Specie.Machines.WotsPermLiftRaw.DOM_PK
  else if h : 1 ≤ i.val ∧ i.val ≤ 5 then kp ⟨i.val - 1, by omega⟩ else 0

/-- The WOTS chain: apply the addressed steps from `d` up to but not including L = 3. -/
def chainFrom (P : Word → Word → Word) (tw : Int → Word) (d : Int) (x : Word) : Word :=
  if d = 0 then P (P (P x (tw 0)) (tw 1)) (tw 2)
  else if d = 1 then P (P x (tw 1)) (tw 2)
  else if d = 2 then P x (tw 2)
  else x


/-- The hold gate of the k-th key-pair limb, by stable alias. -/
def kpwHoldGate : Nat → Gate
  | 0 => wotsKpwHold0 | 1 => wotsKpwHold1 | 2 => wotsKpwHold2 | 3 => wotsKpwHold3 | _ => wotsKpwHold4

theorem kpwHoldGate_eq (k : Nat) (hk : k < 5) (l n lp np pub_ : Specie.Extracted.Wots.Row)
    (FIRST LAST TRANS : Int) :
    kpwHoldGate k l n lp np pub_ FIRST LAST TRANS
      = TRANS * ((lp 44 + lp 45) * (n (6886 + k) - l (6886 + k))) := by
  interval_cases k <;> rfl

variable {t : Trace}

/-- What the verified proof gives for the key-pair region, mod p on every row. -/
structure KpwMod (t : Trace) : Prop where
  hold : ∀ k, k < 5 → Specie.Machines.MsgLane.SatMod t (kpwHoldGate k)

/-- The key pair on every chain row equals its value on the group's first row. -/
theorem kpw_const (C : Specie.Machines.MsgLaneLift.LaneCanon t) (S : KpwMod t) {base : Nat}
    (L : Specie.Machines.WotsChecksum.GroupLayout t base) :
    ∀ i, i ≤ 132 → ∀ k, k < 5 → t.main (base + i) (6886 + k) = t.main base (6886 + k) := by
  have hrows := L.rows; simp only [Specie.Machines.WotsChecksum.LAST_CHAIN] at hrows
  intro i
  induction i with
  | zero => intro _ k hk; rfl
  | succ i ih =>
    intro hi k hk
    rw [← ih (by omega) k hk]
    have h := S.hold k hk (base + i) (by omega)
    rw [kpwHoldGate_eq k hk] at h
    rw [show nextRow t.T (base + i) = base + i + 1 from Nat.mod_eq_of_lt (by omega)] at h
    have htr : Specie.Trace.trans t.T (base + i) = 1 := by
      simp only [Specie.Trace.trans, if_pos (show base + i + 1 < t.T by omega)]
    have hsel : t.pp (base + i) 44 + t.pp (base + i) 45 = 1 := by
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp only [Nat.add_zero]; rw [L.first, L.adv0]; norm_num
      · rw [L.nfirst i hpos (by simp only [Specie.Machines.WotsChecksum.LAST_CHAIN]; omega),
            L.adv i hpos (by simp only [Specie.Machines.WotsChecksum.LAST_CHAIN]; omega)]
        norm_num
    rw [htr, one_mul, hsel, one_mul] at h
    rw [show base + (i + 1) = base + i + 1 from by omega]
    exact Specie.Machines.WotsEndpoint.eq_of_dvd_diff (by simpa using C.main (base + i + 1) (6886 + k))
      (by simpa using C.main (base + i) (6886 + k)) (Int.dvd_of_emod_eq_zero (by simpa [Specie.Machines.MsgLane.KOALA_P] using h))

/-- The group's single key-pair seed, read on its first row. -/
def kpOf (t : Trace) (base : Nat) : Fin 5 → Int := fun k => t.main base (6886 + k.val)

/-- The trace's per-row tweak is the specification's tweak for that chain index and step. -/
theorem chainTweak_eq (C : Specie.Machines.MsgLaneLift.LaneCanon t) (S : KpwMod t) {base : Nat}
    (L : Specie.Machines.WotsChecksum.GroupLayout t base) (hchidx : ∀ i, i ≤ 132 → t.pp (base + i) 43 = (i : Int))
    (i : Nat) (hi : i ≤ 132) (step : Int) :
    Specie.Machines.WotsPermLiftRaw.chainTweak t (base + i) step = chainTweakOf (kpOf t base) (i : Int) step := by
  funext m
  simp only [Specie.Machines.WotsPermLiftRaw.chainTweak, chainTweakOf, Specie.Machines.WotsPermLiftRaw.kpw, kpOf, hchidx i hi]
  split_ifs with h1 h2 h3 h4
  · rfl
  · rfl
  · rfl
  · exact kpw_const C S L i hi (m.val - 3) (by omega)
  · rfl

/-- Likewise for the public-key compression tweak on the group's last chain row. -/
theorem pkTweak_eq (C : Specie.Machines.MsgLaneLift.LaneCanon t) (S : KpwMod t) {base : Nat}
    (L : Specie.Machines.WotsChecksum.GroupLayout t base) :
    Specie.Machines.WotsPermLiftRaw.pkTweak t (base + 132) = pkTweakOf (kpOf t base) := by
  funext m
  simp only [Specie.Machines.WotsPermLiftRaw.pkTweak, pkTweakOf, Specie.Machines.WotsPermLiftRaw.kpw, kpOf]
  split_ifs with h1 h2
  · rfl
  · exact kpw_const C S L 132 (by norm_num) (m.val - 1) (by omega)
  · rfl

/-- The endpoint selector at word level, one lemma per digit. -/
theorem endpoint_d0 (hp : Nat.Prime 2130706433) (C : Specie.Machines.MsgLaneLift.LaneCanon t)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (r : Nat) (hr : r < t.T)
    (h0 : t.main r c_MB_D0 = 0) (h1 : t.main r c_MB_D1 = 0) : word t r 6862 = word t r 6836 := by
  funext k
  have h := Specie.Machines.WotsEndpoint.endpoint_limb hp C ME r hr k.val k.isLt
  rw [h0, h1] at h; norm_num at h; simpa [word] using h

theorem endpoint_d1 (hp : Nat.Prime 2130706433) (C : Specie.Machines.MsgLaneLift.LaneCanon t)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (r : Nat) (hr : r < t.T)
    (h0 : t.main r c_MB_D0 = 1) (h1 : t.main r c_MB_D1 = 0) : word t r 6862 = word t r 6621 := by
  funext k
  have h := Specie.Machines.WotsEndpoint.endpoint_limb hp C ME r hr k.val k.isLt
  rw [h0, h1] at h; norm_num at h; simpa [word] using h

theorem endpoint_d2 (hp : Nat.Prime 2130706433) (C : Specie.Machines.MsgLaneLift.LaneCanon t)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (r : Nat) (hr : r < t.T)
    (h0 : t.main r c_MB_D0 = 0) (h1 : t.main r c_MB_D1 = 1) : word t r 6862 = word t r 6406 := by
  funext k
  have h := Specie.Machines.WotsEndpoint.endpoint_limb hp C ME r hr k.val k.isLt
  rw [h0, h1] at h; norm_num at h; simpa [word] using h

theorem endpoint_d3 (hp : Nat.Prime 2130706433) (C : Specie.Machines.MsgLaneLift.LaneCanon t)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (r : Nat) (hr : r < t.T)
    (h0 : t.main r c_MB_D0 = 1) (h1 : t.main r c_MB_D1 = 1) : word t r 6862 = word t r 6203 := by
  funext k
  have h := Specie.Machines.WotsEndpoint.endpoint_limb hp C ME r hr k.val k.isLt
  rw [h0, h1] at h; norm_num at h; simpa [word] using h

/-- On every chain row the endpoint is `chainFrom` on that row's signature element and digit. -/
theorem endpoint_is_chain (hp : Nat.Prime 2130706433) (Cc : Specie.Machines.LiftCore.CanonCells t)
    (C : Specie.Machines.MsgLaneLift.LaneCanon t) (ME : Specie.Machines.WotsEndpoint.EndpointMod t)
    (B : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t) (r : Nat) (hr : r < t.T) :
    word t r 6862
      = chainFrom PZ (Specie.Machines.WotsPermLiftRaw.chainTweak t r) (Specie.Machines.WotsPermLiftRaw.digit t r) (word t r 6203) := by
  obtain ⟨c0, c1, c2⟩ := Specie.Machines.WotsPermLiftRaw.chain_words Cc B r hr
  obtain ⟨hb0, hb1⟩ := Specie.Machines.WotsEndpoint.bits01 hp C ME r hr
  rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1
  ·
    rw [endpoint_d0 hp C ME r hr h0 h1]
    simp only [chainFrom, Specie.Machines.WotsPermLiftRaw.digit, h0, h1]
    norm_num
    rw [c2, c1, c0]
    simp only [Specie.Machines.WotsPermLiftRaw.digit, h0, h1]
    norm_num
  ·
    rw [endpoint_d2 hp C ME r hr h0 h1]
    simp only [chainFrom, Specie.Machines.WotsPermLiftRaw.digit, h0, h1]
    norm_num
    rw [c0]
    simp only [Specie.Machines.WotsPermLiftRaw.digit, h0, h1]
    norm_num
  ·
    rw [endpoint_d1 hp C ME r hr h0 h1]
    simp only [chainFrom, Specie.Machines.WotsPermLiftRaw.digit, h0, h1]
    norm_num
    rw [c1, c0]
    simp only [Specie.Machines.WotsPermLiftRaw.digit, h0, h1]
    norm_num
  ·
    rw [endpoint_d3 hp C ME r hr h0 h1]
    simp only [chainFrom, Specie.Machines.WotsPermLiftRaw.digit, h0, h1]
    norm_num

end Specie.Machines.WotsChainEndpoint
