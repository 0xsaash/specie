import Specie.Block.CompactPermProjection

namespace Specie.Block.CompactPermProjection
open Specie.Poseidon2 CompactSoundness CompactRetainedProgram

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem endsBlock (e : Inputs) (h : Window e (OwnerSite.ends.slot)) :
    Specie.Gen.GenPermRaw.RawPermBlock (cell e) (OwnerSite.ends.base) (OwnerSite.ends.state e) := by
  project_owner_site e h ends

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem pkBlock (e : Inputs) (h : Window e (OwnerSite.pk.slot)) :
    Specie.Gen.GenPermRaw.RawPermBlock (cell e) (OwnerSite.pk.base) (OwnerSite.pk.state e) := by
  project_owner_site e h pk

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem innerBlock (e : Inputs) (h : Window e (OwnerSite.inner.slot)) :
    Specie.Gen.GenPermRaw.RawPermBlock (cell e) (OwnerSite.inner.base) (OwnerSite.inner.state e) := by
  project_owner_site e h inner

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem outerBlock (e : Inputs) (h : Window e (OwnerSite.outer.slot)) :
    Specie.Gen.GenPermRaw.RawPermBlock (cell e) (OwnerSite.outer.base) (OwnerSite.outer.state e) := by
  project_owner_site e h outer

end Specie.Block.CompactPermProjection
