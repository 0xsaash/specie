import FullV2W.Coinbase
/-!
Prints the axioms used by the coinbase parsing lemmas in FullV2W.Coinbase.
Run to confirm they add nothing beyond the expected set.
-/

#print axioms Specie.AeneasWire.parse_coinbase_items_zero
#print axioms Specie.AeneasWire.parse_coinbase_rejects_large_amount
#print axioms Specie.AeneasWire.coinbase_grows
