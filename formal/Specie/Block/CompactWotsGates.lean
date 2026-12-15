import Specie.Protocol.SigVerifyInst
import Specie.Block.CompactSignatureGates

namespace Specie.Block.CompactWotsGates
open Specie.Poseidon2 CompactSoundness CompactSignature CompactSignatureGates
open Specie.Machines.WotsEndpoint Specie.Machines.WotsChecksum Specie.Machines.WotsPacking
open Specie.Machines.WotsSponge Specie.Machines.WotsEndsFold Specie.Machines.WotsChainEndpoint
variable {a fixed : Matrix T} {pi : Nat → K}
local notation "bt" => batchTrace a fixed pi

set_option maxRecDepth 8192
local macro "one_gate" h:ident k:num : tactic => `(tactic|
  exact mod_of_pattern $h (signature_formulas% $k 0 1)[0]! $k (by decide +kernel))
local macro "gate_family" h:ident k:num step:num n:num : tactic => `(tactic|
  (apply family (count:=$n) $h (signature_formulas% $k $step $n) $k $step _
   · decide +kernel
   · intro i; fin_cases i <;> rfl))

theorem endpoint (h : CompactSat a fixed pi) : EndpointMod bt where
  d0bool := by one_gate h 3283
  d1bool := by one_gate h 3284
  esel := by gate_family h 3285 1 12

theorem checksum (h : CompactSat a fixed pi) : ChecksumMod bt where
  reset := by one_gate h 4442
  advance := by one_gate h 4443
  total := by one_gate h 4444

theorem packing (h : CompactSat a fixed pi) : PackingMod bt where
  reset := by one_gate h 4440
  advance := by one_gate h 4441
  wordEnd := by one_gate h 4009

theorem sponge (h : CompactSat a fixed pi) : SpongeMod bt where
  reset := by gate_family h 4445 7 12
  hold := by gate_family h 4447 7 12
  absorb := by gate_family h 4446 7 12

theorem ends (h : CompactSat a fixed pi) : EndsFoldMod bt where
  seed := by gate_family h 3949 5 12
  adv := by gate_family h 3950 5 12

theorem key (h : CompactSat a fixed pi) : KpwMod bt where
  hold := by gate_family h 3944 1 5

end Specie.Block.CompactWotsGates
