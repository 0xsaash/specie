import Specie.Block.CompactPermProjection

namespace Specie.Block.CompactPermProjection
open Specie.Poseidon2 CompactSoundness CompactRetainedProgram

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem chain0Block (e : Inputs) (h : Window e (OwnerSite.chain0.slot)) :
    Specie.Gen.GenPermRaw.RawPermBlock (cell e) (OwnerSite.chain0.base) (OwnerSite.chain0.state e) := by
  project_owner_site e h chain0

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem chain1Block (e : Inputs) (h : Window e (OwnerSite.chain1.slot)) :
    Specie.Gen.GenPermRaw.RawPermBlock (cell e) (OwnerSite.chain1.base) (OwnerSite.chain1.state e) := by
  project_owner_site e h chain1

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem chain2Block (e : Inputs) (h : Window e (OwnerSite.chain2.slot)) :
    Specie.Gen.GenPermRaw.RawPermBlock (cell e) (OwnerSite.chain2.base) (OwnerSite.chain2.state e) := by
  project_owner_site e h chain2

end Specie.Block.CompactPermProjection
