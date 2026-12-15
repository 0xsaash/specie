import Specie.Gen.GenPermConnect
import Specie.Machines.AuthPathFold
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
The six Poseidon2 compressions the WOTS verification chain is built from, stated as the equations
the production AIR exports for a compression block and carried to the specification's shape.
Every base and input lane is recovered from the composed WOTS AIR by a prover test and compared
lane by lane against the extracted wiring list; none is transcribed by reading Rust.
The chain is addressed: each step's tweak carries the domain tag, the chain index and the
key-pair seed, with only the step advancing, and `compress_pk` uses the same seed.
This module does not say which outputs the endpoint selection picks, nor that the resulting
public key is the leaf the authentication path consumes; it supplies the hash equations.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.WotsPermLiftRaw

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.PermFaithful Specie.Gen.GenPerm

/-- Chain domain tag "WOCH"; a CI script compares it against the production constant. -/
def DOM_CHAIN : Int := 1464812360
/-- Public-key compression domain tag "WOPK". -/
def DOM_PK : Int := 1464815691

/-- Limb `i` of the five-limb key-pair seed on row `r`. -/
def kpw (t : Trace) (r : Nat) (i : Nat) : Int := t.main r (6886 + i)
/-- The WOTS digit on row `r`, from two boolean bits: `d0 + 2 d1`. -/
def digit (t : Trace) (r : Nat) : Int := t.main r c_MB_D0 + 2 * t.main r c_MB_D1

/-- Addressed chain tweak for a step: domain tag, chain index, step, key-pair seed, zeros. -/
def chainTweak (t : Trace) (r : Nat) (step : Int) : Word := fun i =>
  if i.val = 0 then DOM_CHAIN else if i.val = 1 then t.pp r 43 else if i.val = 2 then step
  else if h : 3 ≤ i.val ∧ i.val ≤ 7 then kpw t r (i.val - 3) else 0

/-- Tweak of `compress_pk`: the public-key domain tag, the key-pair seed, then zeros. -/
def pkTweak (t : Trace) (r : Nat) : Word := fun i =>
  if i.val = 0 then DOM_PK
  else if h : 1 ≤ i.val ∧ i.val ≤ 5 then kpw t r (i.val - 1) else 0

/-- The word absorbed by the message sponge, followed by eleven zeros. -/
def wordW (t : Trace) (r : Nat) : Word := fun i => if i.val = 0 then t.main r c_MB_WORD else 0

/-- The composed AIR's compression-block equations for all six WOTS compressions on every row. -/
structure WotsPermBlocks (t : Trace) : Prop where
  chain0 : ∀ r, r < t.T →
    Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 6215
      (packW (ofWord (word t r 6203)) (ofWord (chainTweak t r (digit t r))))
  chain1 : ∀ r, r < t.T →
    Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 6430
      (packW (ofWord (word t r 6406)) (ofWord (chainTweak t r (digit t r + 1))))
  chain2 : ∀ r, r < t.T →
    Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 6645
      (packW (ofWord (word t r 6621)) (ofWord (chainTweak t r (digit t r + 2))))
  ends : ∀ r, r < t.T →
    Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 6891 (packW (ofWord (word t r 6874)) (ofWord (word t r 6862)))
  sponge : ∀ r, r < t.T →
    Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 7348 (packW (ofWord (word t r 7336)) (ofWord (wordW t r)))
  pk : ∀ r, r < t.T →
    Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 7790 (packW (ofWord (word t r 7082)) (ofWord (pkTweak t r)))

/-- Each chain step's output is the compression of its input with that step's addressed tweak. -/
theorem chain_words {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) (B : WotsPermBlocks t) (r : Nat) (hr : r < t.T) :
    word t r 6406 = PZ (word t r 6203) (chainTweak t r (digit t r))
    ∧ word t r 6621 = PZ (word t r 6406) (chainTweak t r (digit t r + 1))
    ∧ word t r 6836 = PZ (word t r 6621) (chainTweak t r (digit t r + 2)) :=
  ⟨by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.chain0 r hr)),
   by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.chain1 r hr)),
   by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.chain2 r hr))⟩

/-- The ends fold output is `P LEFT E`. -/
theorem ends_word {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) (B : WotsPermBlocks t) (r : Nat) (hr : r < t.T) :
    word t r 7082 = PZ (word t r 6874) (word t r 6862) := by
  simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.ends r hr))

/-- The message sponge output is `P MACC [WORD, 0^11]`. -/
theorem sponge_word {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) (B : WotsPermBlocks t) (r : Nat) (hr : r < t.T) :
    word t r 7539 = PZ (word t r 7336) (wordW t r) := by
  simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.sponge r hr))

/-- The leaf public key is the compression of the ends fold with the public-key tweak. -/
theorem pk_word {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) (B : WotsPermBlocks t) (r : Nat) (hr : r < t.T) :
    word t r 7981 = PZ (word t r 7082) (pkTweak t r) := by
  simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.pk r hr))

end Specie.Machines.WotsPermLiftRaw
