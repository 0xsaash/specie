import Specie.Block.TweakedPath

/-!
The signature's authentication path, carried by the tweaked Merkle tree.
The soundness direction (`AuthPathFold`) reads a trace and says what it computed: the fold of the
auth-path columns is `xnode` over the siblings, direction bits and indices. This module supplies the
other direction. The predicate `ApCarries` says the auth-path columns hold the constructed tweaked
path for a leaf map at a leaf index: siblings at `A_SIB`, direction bits at `A_BIT`, and parent
indices at `A_PIDX`, the column the AIR's own index gates constrain. Then the fold's root is the
tweaked tree's root with no further hypothesis.
The tree height is a parameter `D`, so no spec constant is transcribed here.
-/

set_option linter.unusedVariables false

namespace Specie.Block.AuthPathWitness

open Specie.Trace Specie.Machines.LockAuth Specie.Machines.SigState
open Specie.Machines.MerklePath Specie.Block.TweakedPath

variable {t : Trace} {P : Word → Word → Word} {kp : Fin 4 → Int} {st : Nat → Word} {a i : Nat}


theorem xnode_congr (P : Word → Word → Word) (kp : Fin 4 → Int) (leaf : Word)
    (s1 s2 : Nat → Word) (b1 b2 x1 x2 : Nat → Int) :
    ∀ D, (∀ k, k < D → s1 k = s2 k) → (∀ k, k < D → b1 k = b2 k) → (∀ k, k < D → x1 k = x2 k) →
    xnode P kp leaf s1 b1 x1 D = xnode P kp leaf s2 b2 x2 D
  | 0, _, _, _ => rfl
  | D + 1, hs, hb, hx => by
      have ih := xnode_congr P kp leaf s1 s2 b1 b2 x1 x2 D
        (fun k hk => hs k (by omega)) (fun k hk => hb k (by omega)) (fun k hk => hx k (by omega))
      simp only [xnode, ih, hs D (by omega), hb D (by omega), hx D (by omega)]

/-- The auth-path columns hold the constructed tweaked path at leaf `i`, for every level below `D`. -/
def ApCarries (t : Trace) (P : Word → Word → Word) (kp : Fin 4 → Int) (st : Nat → Word)
    (a i D : Nat) : Prop :=
  (∀ k, k < D → apSibs t a k = xsibsOf P kp st i k)
  ∧ (∀ k, k < D → apBits t a k = bitsOf i k)
  ∧ (∀ k, k < D → apIdx t a k = xidxOf i k)
  ∧ word t (a - 1) 7203 = st i

/-- If the columns carry the tweaked path, the fold reaches the tweaked tree's root. -/
theorem ap_root_of_carried {D : Nat} (hc : ApCarries t P kp st a i D) (hi : i < 2 ^ D) :
    xnode P kp (word t (a - 1) 7203) (apSibs t a) (apBits t a) (apIdx t a) D
      = xroot P kp st D := by
  obtain ⟨hs, hb, hx, hl⟩ := hc
  rw [hl, xnode_congr P kp (st i) (apSibs t a) (xsibsOf P kp st i) (apBits t a) (bitsOf i)
      (apIdx t a) (xidxOf i) D hs hb hx]
  exact xnode_xroot P kp st D i hi

/-- Carried columns satisfy the AIR's index gates: `gidx = 2*pidx + bit` and the ascent. -/
theorem ap_index_gates {D : Nat} (hc : ApCarries t P kp st a i D) (k : Nat) (hk : k < D) :
    gidxOf i k = 2 * apIdx t a k + apBits t a k
  ∧ gidxOf i (k + 1) = apIdx t a k := by
  obtain ⟨-, hb, hx, -⟩ := hc
  rw [hb k hk, hx k hk]
  exact ⟨gidx_gate i k, pidx_ascends i k⟩

end Specie.Block.AuthPathWitness
