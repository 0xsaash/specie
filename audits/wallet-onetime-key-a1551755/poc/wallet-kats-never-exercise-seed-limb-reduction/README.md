# PoC: wallet KATs never exercise the mod-p reduction of BIP39 seed limbs

Static check only. This container has no compiler, so it does not run the shipped C++.

## Reproduce
    python3 -I check_kat_limbs.py ../../../../targets/specie/specie/conformance/wallet_kats.json

## What it shows (output.txt)
- `wallet_kats.json` pins exactly one BIP39 seed (`0x11` x 64, used by both `vector` and `recovery`).
  All 16 LE32 limbs are `0x11111111 < p`, so `fld()` is the identity on every pinned input.
- An ingestion that uses a single conditional subtraction or a 31-bit mask matches `mod p` on the
  pinned seed. On random seeds it differs 11.8% of the time (csub) and 100% of the time (mask).
- So the vectors cannot tell a correct `fld` from a wrong one. Only about 1.3e-5 of real seeds have
  all limbs below p.

## Confirming on real code (needs a toolchain)
Add a vector with a seed whose limbs include values in [p, 2p) and [2p, 2^32), e.g. `ff` x 64 and
`0x7f000001` / `0xfe000002` patterns. Generate the expected values with `gen_conformance`
(Rust, `F::new` reduces), then check that `check_wallet_kats.cpp`, `wallet_kat_conformance_test`,
`walletd_vault_test` and `walletd_kdf_derive_test` all pass. Fault injection: change
`bip39_half_to_field_word` in `node/consensus/wots_wallet.hpp` to `v & 0x7FFFFFFF` (or `v >= P ? v - P : v`)
and confirm that today's suite still passes, then that the new vector fails.
