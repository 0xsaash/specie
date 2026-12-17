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
| `keys/ranges.dat` | `SPCRNGE1` | Range claims and the highest sequence issued or observed for each vault writer, protected by a seed-keyed MAC. |
| Installation seed record | `SPCINST1` | Network, bootstrap state, installation salt and primary ticket ID. A reclaimed record appends the range owner's ID so existing signing records remain usable. Reclaim rotates the salt. The seed-keyed MAC and filename use account zero. |
| `keys/device.ticket` | `SPCDEVC1` | Network, bootstrap eligibility, placement hash, random device ID and seed-keyed MAC. `keys/device_id` is the readable ID used for enrolment. |
| Vault plaintext | `SPCVLTW1` | Writer checkpoint followed by bindings, pending allocations and leaf-range records. |
| Vault sealed container | `SPCVAULF` | XChaCha20-Poly1305 authenticated encryption of the plaintext. |

The first three files carry a 32-byte seed fingerprint as well as a keyed
MAC. `keys/highwater` uses the keyed MAC without a separate fingerprint. The
loaders reject a wrong magic, bad authentication or malformed records. A MAC
cannot distinguish a current file from an older authentic copy; the wallet
specification defines the signing and restore obligations across rollback.

The vault writer checkpoint contains a length-prefixed device ID, a nonzero
64-bit sequence, a 64-bit last scanned height and its 48-byte block hash.
Integers use little-endian encoding. An unknown scan position uses the maximum
unsigned height and an all-zero hash. The writer reserves its sequence in
`keys/ranges.dat` before publishing a snapshot, so gaps are valid. The records
that follow always include the range count, even when it is zero.

The wallet also reads the earlier `SPCVLTPF` plaintext, which starts directly
with the records. Import preserves its signing records and ranges. Recovery
authorization requires a newer sequence from another writer and a verified
scan checkpoint. Within the `SPCRNGE1` frame, the current payload starts with
`SPCVLTL1`, a count of writer entries and their ID/sequence pairs, followed by
the range claims in the earlier record layout. Earlier range-only payloads
supply claims with no observed sequences.

A receiver can recognize a superseded sequence after a restart if its local
record survives. A new receiver has no history for its first observation of a
writer. Rolling back all copies of the local record and vault together can
likewise erase evidence that a newer snapshot existed.
