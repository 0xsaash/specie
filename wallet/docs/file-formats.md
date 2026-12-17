# Wallet file formats

These are local C++ wallet files. The [wallet specification](../../docs/spec/specie-wallet-spec.tex)
defines signing and recovery behavior; the byte layouts below describe the
current implementation, not a cross-wallet interchange format.

| File | Eight-byte magic | Current contents |
|---|---|---|
| `bindings.dat` | `SPCBINDF` | Seed fingerprint, immutable signing records, frozen branches and addresses from vault conflicts (usually empty) and seed-keyed MAC. |
| XMSS tree cursor | `SPCTREEF` | Seed fingerprint, AEAD-sealed tree state and seed-keyed MAC. The seal binds the address path as associated data. |
| `keychain` | `SPCKEYCH` | Seed fingerprint, owner roots, active indices and seed-keyed MAC. |
| `keys/highwater` | `SPCHWTR1` | Wallet birthday, last scanned height and hash, per-address leaf floors and seed-keyed MAC. |
| Vault plaintext | `SPCVLTPF` | Bindings, pending allocations and leaf-range records. |
| Vault sealed container | `SPCVAULF` | XChaCha20-Poly1305 authenticated encryption of the plaintext. |

The first three files carry a 32-byte seed fingerprint as well as a keyed
MAC. `keys/highwater` uses the keyed MAC without a separate fingerprint. The
loaders reject a wrong magic, bad authentication or malformed records. A MAC
cannot distinguish a current file from an older authentic copy; the wallet
specification defines the signing and restore obligations across rollback.

The vault plaintext has exactly one layout: bindings, pending allocations, then
the leaf-range section as a count followed by records. The count is always
written (zero when no device is enrolled) and the parser requires it: a
plaintext that ends after the pending allocations is refused as malformed, as
the wallet specification's distinct safety-critical section requires. "No ranges
enrolled" therefore has a single encoding.

The files are unversioned. A different magic is refused rather than migrated,
and there is no compatibility path within the current magic.
