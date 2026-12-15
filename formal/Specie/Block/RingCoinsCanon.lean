import Specie.Block.BlockComposition
import Specie.Block.CbConversion
import Specie.Machines.CommitConversion
import Mathlib.Tactic

/-!
The historical-coin invariant: every coin stored in the ring history has canonical owner and salt
limbs and an amount in [0, 2^32-1].
Three of the maturation hash-event disjuncts compare a popped slot's coin fields to trace words,
so those coins must be canonical for the conversion to field events.
CoinsCanon is an invariant, not a derived fact: genesis satisfies it, the coinsNext step preserves
it, and a chain from genesis inherits it by induction. For a single block it stays a premise;
that a caller's coins are the m-th history of such a chain is not proved here. This is plain
finite induction, not a claim about recursive proof verification.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option autoImplicit false

namespace Specie.Block.RingCoinsCanon

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.FieldCollision Specie.Protocol
open Specie.Block.BlockComposition


/-- The bounds one coin must meet: canonical owner and salt limbs, amount in [0, 4294967295]. -/
def CoinBounds (c : Coin) : Prop :=
  (∀ i, Canon (c.owner i)) ∧ (∀ i, Canon (c.salt i)) ∧ (0 ≤ c.amount ∧ c.amount ≤ 4294967295)

/-- Every coin in every slot of the ring history satisfies CoinBounds. -/
def CoinsCanon (coins : RingCoins) : Prop := ∀ k, ∀ c ∈ coins k, CoinBounds c

/-- Every coin of the current block's coinbase list satisfies CoinBounds. -/
def CbBounds (cbs : List Coin) : Prop := ∀ c ∈ cbs, CoinBounds c

/-- Bounded coin amounts give canonical amount words. -/
theorem amountWord_canon_of_bounds {c : Coin} (h : CoinBounds c) :
    ∀ i, Canon (amountWord c.amount i) :=
  Specie.Machines.CommitConversion.amountWord_canon h.2.2.1 h.2.2.2


/-- The genesis history satisfies the invariant, since every slot is empty. -/
theorem coinsCanon_genesis : CoinsCanon genesisCoins := by
  intro k c hc; simp [genesisCoins] at hc

/-- coinsNext preserves the invariant when the current coinbase is bounded. -/
theorem coinsCanon_coinsNext {coins : RingCoins} {ht : Int} {cbs : List Coin}
    (h : CoinsCanon coins) (d : Nat) (hcb : CbBounds cbs) : CoinsCanon (coinsNext d coins ht cbs) := by
  intro k c hc
  simp only [coinsNext] at hc
  split at hc
  · exact hcb c hc
  · exact h k c hc

/-- Every coin in the slot a block pops is bounded. -/
theorem popped_bounds {coins : RingCoins} (h : CoinsCanon coins) (d : Nat) (ht : Int) :
    ∀ c ∈ coins (RingModel.slotOf d ht), CoinBounds c := h _


/-- Decoded-body ranges bound the coinbase; the salt bound there is a retained premise. -/
theorem cbBounds_of_cbRanges {Sig : Type} {b : Body Sig} (R : Specie.Block.CbConversion.CbRanges b) :
    CbBounds b.coinbase := by
  intro c hc
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hc
  exact ⟨R.cb_owner k c hk, R.cb_salt k c hk, R.cb_amount k c hk⟩


/-- A finite chain of ring histories linked by coinsNext, starting at genesis. -/
def CoinsChain (d : Nat) (hs : Nat → RingCoins) (hts : Nat → Int) (cbss : Nat → List Coin) (n : Nat) : Prop :=
  hs 0 = genesisCoins ∧ ∀ m, m < n → hs (m + 1) = coinsNext d (hs m) (hts m) (cbss m)

/-- With bounded coinbases per block, every history in a chain from genesis is canonical. -/
theorem coinsCanon_of_chain {hs : Nat → RingCoins} {hts : Nat → Int} {cbss : Nat → List Coin} {n : Nat}
    (d : Nat) (hch : CoinsChain d hs hts cbss n) (hcb : ∀ m, m < n → CbBounds (cbss m)) :
    ∀ m, m ≤ n → CoinsCanon (hs m) := by
  obtain ⟨h0, hstep⟩ := hch
  intro m
  induction m with
  | zero => intro _; rw [h0]; exact coinsCanon_genesis
  | succ k ih =>
    intro hk
    rw [hstep k (by omega)]
    exact coinsCanon_coinsNext (ih (by omega)) d (hcb k (by omega))

end Specie.Block.RingCoinsCanon
