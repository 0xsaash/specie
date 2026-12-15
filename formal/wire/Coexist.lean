import Aeneas
import Specie.Block.BodyWireDecode

/-!
Smoke test that one file can import both the Aeneas library and the model body decoder.
The decoder-to-Rust correspondence statement needs both in scope; the #checks confirm the names.
-/
#check @Specie.Block.BodyWireDecode.DecodeCorrespondsToRust
#check @Specie.Block.BodyWireDecode.decodeBody
#check @Specie.Block.BodyWireDecode.emission_redundant_of_rust_decode
#check @Aeneas.Std.Slice
