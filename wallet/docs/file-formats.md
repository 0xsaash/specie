# Wallet file formats

These are local C++ wallet files. The [wallet specification](../../docs/spec/specie-wallet-spec.tex)
defines signing and recovery behavior; the byte layouts below describe the
current implementation, not a cross-wallet interchange format.

| File | Eight-byte magic | Current contents |
|---|---|---|
| `bindings.dat` | `SPCBINDE` | Seed fingerprint, AEAD-sealed journal of payment bindings, frozen paths and observed recovery indices, and seed-keyed MAC. |
| XMSS tree cursor | `SPCTREEF` | Seed fingerprint, AEAD-sealed tree state and seed-keyed MAC. The seal binds the address path as associated data. |
| `keychain` | `SPCKEYCH` | Seed fingerprint, owner roots, active indices and seed-keyed MAC. |
| `keys/highwater` | `SPCHWTR1` | Wallet birthday, last scanned height and hash, per-address leaf floors and seed-keyed MAC. |
| `keys/ranges.dat` | `SPCRNGE2` | Network, backup directory selection, range claims and the highest sequence issued or observed for each vault writer, protected by a seed-keyed MAC. |
| Installation seed record | `SPCINST2` | A length-prefixed identity (network, bootstrap state, installation salt and primary ticket ID), a history-complete flag and sorted pairs of account number and signing ticket ID. A prepared receiver appends its 32-byte placement hash. A reclaimed record appends the range owner's ID so existing signing records remain usable. Reclaim rotates the salt. A retired record retains its placement salt and primary ticket and pins the destination ID and the staged package's SHA-256 digest. The seed-keyed MAC and filename use account zero. Opening an assigned `SPCINST1` record preserves ordinary signing and marks its earlier account history unknown. |
| `keys/device.ticket` | `SPCDEVC1` | Network, bootstrap or awaiting-handoff role, placement hash, random device ID and seed-keyed MAC. `keys/device_id` is the readable ID identifying the local writer. |
| Recovery installation journal head | `SPCRECHD` | Seed-keyed MAC over the ticket-scoped filename, fixed destination, optional SHA-256 of the encrypted local journal and optional digest of its covered disaster reservations. |
| `handoff.stage` | `SPCHNDST` or `SPCHNDRS` | Encrypted account snapshot. The authenticated context includes the seed fingerprint, network, account and both installation IDs. The package carries no activation authority. |
| Vault plaintext | `SPCVLTW3` | Writer checkpoint followed by bindings, pending allocations, leaf-range claims, signing freezes and known recovery leaves. |
| Vault sealed container | `SPCVAUL2` | A 24-byte random nonce and 16-byte scope tag followed by XChaCha20-Poly1305 ciphertext. The entire header is associated data. |

The local journal and tree cursor files use the wallet's XChaCha20-Poly1305
seal. They share the `SPCTREEK` key derivation label. Each uses its own
eight-byte file magic and 32-byte seed fingerprint as associated data. Tree
files append the branch and address index to that data. A fresh 24-byte nonce
precedes the ciphertext and authentication tag. The outer seed-keyed MAC lets
mnemonic import identify the file before opening the journal. Previous
plaintext development journals are refused and preserved.

Both the local journal and writer snapshots store original input placement alongside each
portable replay blob. The low six bits of the placement byte give the number of ledger slots, followed by their
little-endian 32-bit indices in transaction input order. A nonzero count must match
the number of replay inputs. Zero indicates that placement was unavailable when
the binding was made. Reconstructing the original wire requires the recorded slots for
every input. A binding without slots can still be replayed from its saved wire. When the high bit is set,
two 32-byte SHA-256 digests follow the slots. They identify the caller's payment ID
and authorized send parameters. Bit 6 marks a delegated payment and requires
the payment ID flag. Two little-endian 64-bit unsigned integers then give
the amount charged in base units and the reservation time in Unix seconds.
The amount includes the maximum signed fee. Records without bit 6 have no
delegated charge. These fields commit with the input reservations and
travel with the binding in an authenticated backup or handoff.

Both stores encode signing freezes as a 32-bit count followed by branch numbers,
then a 32-bit count followed by branch and address-index pairs. Each number is
an unsigned little-endian 32-bit integer. Vault import preserves the union of
local and imported freezes even when the original conflicting record is absent.

The local binding journal and writer snapshot can end with recovery-leaf records.
Each record has a little-endian 32-bit branch, a little-endian 32-bit address
index, and a 2,048-byte bitmap. Bit zero of the first byte represents leaf
49,152. A set bit preserves known use on that address. An absent bit or record
cannot establish that another installation has never used the leaf. An observation
alone carries no replay intent or signing authority. A pending address allocation
identifies a branch and address index for discovery. Its leaf field must be zero.
A nonzero leaf makes the record ambiguous and causes the snapshot to be refused.

The first three files carry a 32-byte seed fingerprint as well as a keyed
MAC. `keys/highwater` uses the keyed MAC without a separate fingerprint. The
loaders reject a wrong magic, bad authentication or malformed records. A MAC
cannot distinguish a current file from an older authentic copy; the wallet
specification defines the signing and restore obligations across rollback.

A prepared receiver's passphrase-encrypted `seed.enc` payload starts with `H`
and contains its canonical recovery phrase. Ordinary wallet unlock refuses this
role, including when a backup contains only the sealed file.

A disaster recovery wallet uses `R` followed by its canonical phrase. Its
installation record holds the 48-byte fixed destination for the seed and an
account inventory whose entries identify recovery directory placements. Its
recovery ticket binds the network, placement and account. Unlock requires the
matching installation record and ticket. This role grants no ordinary leaves.

The separate `keys/seed.fp` used during mnemonic import is SHA-256 of the nine ASCII
bytes `SPCSEEDFP` followed by all 64 BIP39 seed bytes. Wallet unlock refreshes the
file after authenticating the signing state. Import also checks the authenticated range and binding stores.

The vault writer checkpoint contains a length-prefixed device ID, a nonzero
64-bit sequence, a 64-bit last scanned height and its 48-byte block hash.
Integers use little-endian encoding. An unknown scan position uses the maximum
unsigned height and an all-zero hash. The writer reserves its sequence in
`keys/ranges.dat` before publishing a snapshot, so gaps are valid. The records
that follow always include the range count, even when it is zero.

Only writer-stamped, scoped vaults are accepted. Recovery authorization requires
a newer sequence from another writer and a verified scan checkpoint. The
`SPCRNGE2` payload starts with the network byte and a directory-selection byte,
then a NUL-terminated directory. A zero selection uses the private default. A selected
empty directory means a writer-specific file inside the data directory. After the directory,
the range payload starts with `SPCVLTL1`, a count of writer entries and their
ID/sequence pairs, followed by the range claims.

A receiver can recognize a superseded sequence after a restart if its local
record survives. A new receiver has no history for its first observation of a
writer. Rolling back all copies of the local record and vault together can
likewise erase evidence that a newer snapshot existed.


A selected directory holds `vault-<scope>-<writer>.bin` for each writer. The scope is a
MAC derived from the wallet account and network. The writer suffix is the SHA-256 digest
of its device identity. Each file uses the sealed vault format above. The wallet leaves
other wallets’ replicas in place when selecting a folder or replacing the seed.
A directory may also contain a live writer's default `vault.bin`. The wallet checks
it on selection, save and reload. The container's scope tag is BLAKE2b-128 keyed
with the vault key over the container magic, nonce, full seed fingerprint, network byte and
little-endian account number. A matching tag selects a candidate whose ciphertext must authenticate
before any records are merged. An older unscoped `SPCVAULF` default blocks the
operation because its account and network cannot be established.

Recovery height, applied fence, fresh origin and vault checkpoints use version-2 marker
frames. The MAC covers the marker type, the network byte and the payload. On unlock,
older unscoped markers cannot establish provenance or authorize a recovery checkpoint.


## Recovery journal publication

A recovery installation writes the complete encrypted journal to
`bindings.dat.next`. It then durably replaces its per-ticket head in the
installation directory before promoting the candidate to `bindings.dat`.
A stable per-head lock serializes publication. On restart, the head selects
the exact bytes of the committed reservation. A mismatch prevents fresh
signing. An authenticated passive import contributes exclusions and replay
records without extending verified coverage.

A recovery handoff authenticates its distinct package magic, fixed output
address and whether the source has begun signing. The receiver can inherit
coverage only from the retirement that pins this exact package. Receiving
the package again after activation preserves subsequent reservations.

## Public watch-only manifest

The public manifest identifies its network and wallet account. Each root in
the current layout (version 2) includes a one-byte branch, a little-endian
32-bit address index and a 48-byte owner. Branch 0 receives payments and
branch 1 receives change. The active index selects a receiving address.
A locked reader checks the scope and the checksum before loading the roots.
Unlock the originating wallet to regenerate an older development manifest.
