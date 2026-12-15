import FullV2W.LeBridge
/-!
Prints the axioms used by the little-endian bridge lemmas in FullV2W.LeBridge.
Run to confirm they add nothing beyond the expected set.
-/

#print axioms Specie.AeneasWire.leNatU8_8_lt
#print axioms Specie.AeneasWire.toLEBytes_leNatU8_8
#print axioms Specie.AeneasWire.fromLEBytes_toNat_8
