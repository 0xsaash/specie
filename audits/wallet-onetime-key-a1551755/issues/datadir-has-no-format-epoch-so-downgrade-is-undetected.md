# The data directory has no format epoch, so an older release cannot detect state written by a newer one (downgrade verification gap)

**Severity**: Info
**Impact**: No current exploit. This release has no data-directory format epoch or required-feature marker. When a later release stores a safety record (a leaf floor, freeze, retirement or reservation) in a file or record type this release predates, this release will open that directory and sign while ignoring the record. Leaf reuse would then follow from a routine software downgrade.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/main.cpp` (datadir open, lines 262-300), `wallet/walletd/src/wallet_signer_setup.cpp:216-221` (the only legacy-file refusal), `wallet/walletd/src/wallet_unlock.cpp` (`wallet_unlock`), `wallet/walletd/src/wallet_recovery_markers.cpp` (`datadir_in_creation_state`, `datadir_has_history_excluding_creation`), all per-file loaders (`binding_store.cpp:423-458`, `key_manager_store.cpp:49-97`, `highwater.cpp:76-133`, `wallet_state_files.cpp:115-143`, `installation_record.cpp:38-80`)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 207 (Upgrade and format migration preserve signing state)
**Violates security property:** `security-properties.md#upgrade-and-format-migration-preserve-signing-state/downgrade-fails-closed`
**In scope of audit?** Yes. The property paragraph lists "upgrade or downgrade of the wallet software (including an older release opening a data directory, vault or package written by a newer one)".

## Description
This is a forward-compatibility verification gap, filed at Info because no older or newer release exists to demonstrate it. The project is at version 0.1.0 (`CMakeLists.txt:10`).

For every file this release already knows, the positive argument for "downgrade fails closed" holds:
- Each loader compares an eight-byte magic and a seed-keyed MAC.
- A present file whose magic or version it does not recognise is refused, not treated as absent:
  - `bindings.dat`: "corrupt binding store (magic/size)"
  - tree cursor files: "unstamped, foreign, or corrupt"
  - `keys/highwater`: throws on parse failure
  - `ranges.dat`: "invalid signing-range record"
  - installation record: "malformed wallet installation identity" for anything but `SPCINST1`/`SPCINST2`
  - `vault.synced`: "invalid vault.synced record"
  - unrecognised `recovered.marker` and `origin.fresh` fall to `provenance_unknown`
  - unrecognised `fence.applied` leaves the restore fence pending
  - own vault replica: `read_own_vault` throws

The argument stops at files and record types this release does not know exist. Nothing in the data directory, the keys directory or the installation directory says which format generation wrote the directory, or which features a reader must understand before signing. The only check of this kind is hard-coded to one past file: `wallet_signer_setup.cpp:220` refuses an "unsupported vault.location file". That shows the pattern the authors use for files from an earlier release, but nothing covers files from a later one.

The codebase has already added safety state as new files or out-of-directory records several times:
- `ranges.dat` (`SPCRNGE2`)
- the per-OS-user installation directory holding retirement and handoff state
- the recovery journal head and `bindings.dat.next`
- version-2 marker frames
- `restore.pending` / `created.pending` sentinels

A release that predates any one of these, opening a directory that relies on it, cannot know to check it. The same will hold for this release when the next one adds a file.

## Attack Scenario and Steps
This needs a future release N+1, so it is a hint, not a current exploit.
1. Release N+1 adds a new safety record in a new file, for example a durable per-address chain floor `keys/floors2`, or a retirement mirror inside the data directory. Under N+1 that record is what rules leaves out.
2. The user runs N+1, signs, and the new file now carries the only record of some consumed leaf or of retirement.
3. The user (or a package manager rollback, or an attacker who can influence which binary runs, such as a stale AppImage or older installer) starts release N, this one, on the same data directory.
4. Release N finds every file it knows authentic and current, ignores the new file, computes `next_leaf_for` from the records it knows, and signs.

**Attack Requirements and Assumptions:**
- A future release must put leaf-relevant state where this release does not look. That is speculative today. The history above shows it is the normal way this codebase has evolved.
- Downgrade is a user action the property explicitly puts in scope; no attacker privilege is needed beyond that.

## Impact on Users
None today. After the next format change, a downgrade could reuse a one-time leaf and disclose the key of every coin at that address. The fix has to ship in the older release, this one, to protect anyone later, which is why it is worth recording now.

## Technical Details / Code Analysis
`wallet/walletd/src/wallet_signer_setup.cpp:216-221`:
```cpp
  const std::string idp = w.keys_dir.empty() ? std::string() : w.keys_dir + "/device_id";
  if (has_state_file(idp) && !has_state_file(range_store_path(w)))
    throw std::runtime_error("local signing-range and vault writer record is missing");
  if (has_state_file(w.vault_location_path))
    throw std::runtime_error("unsupported vault.location file");
```
These are the only presence-based compatibility checks. A static search of `wallet/walletd/src` and `wallet/core/src` for a format version, epoch or required-feature marker (`format_version`, `FORMAT_EPOCH`, `min_version`, "written by a newer") finds none.

Per-file loaders reject an unknown magic only when the file sits at a path they read. For example `binding_store.cpp:439-440`:
```cpp
  if (raw.size() < 8 + 32 + 4 || std::memcmp(raw.data(), MAGIC, 8) != 0)
    throw std::runtime_error("BindOnceSigner: corrupt binding store (magic/size)");
```
Tree cursor paths are derived from the address alone (`key_manager_store.cpp:44-47`, `tree<change>[_<index>]`). If a later release moves or re-keys tree files, this release sees ENOENT and `KeyManager::load_tree` builds a fresh tree at leaf 0 (`key_manager.cpp:65-72`). Leaf selection is then bounded only by `bindings.dat` and `keys/highwater`.

The signing journal body (`decode_signing_journal`, `binding_store.cpp:361-396`) has no inner version. Its trailing recovery-leaf section is the only extension point, so new record types also need a new outer magic to be refused rather than misparsed.

## Reproduction
None. The scenario needs a second release. A test that confirms the current behaviour: create a datadir with this release, add an unknown file `keys/feature.N+1` (or a `FORMAT` file naming a higher epoch), and check that `walletunlock` and `send` still succeed.

## Recommendations
- Write a small authenticated `FORMAT` record (MAC'd like the markers) in the data directory, and a matching field in the installation record, holding a monotonically increasing format epoch and a set of required-feature identifiers.
- At unlock, refuse to build a signer when the epoch is higher than this release supports or a required feature is unknown.
- Have every release that adds leaf-relevant state bump the epoch before writing it.
- State the rule in `wallet/docs/file-formats.md` and the operator guide (downgrade is refused; use the newer release or a recovery scan).

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
