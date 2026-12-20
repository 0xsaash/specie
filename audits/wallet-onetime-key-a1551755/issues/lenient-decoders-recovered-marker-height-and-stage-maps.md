# Two persisted-record decoders resolve ambiguity permissively: `recovered.marker` accepts a negative height that skips every provenance fallback, and the handoff stage body silently keeps the first of duplicate floor entries (verification gap, no current attack)

**Severity**: Info
**Impact**: No current exploit. Both decoders read content that is authenticated under the seed, and no shipped writer produces the ambiguous input. If any writer, migration or future format ever emits such input, though, the wallet acts on it permissively rather than refusing it:
- A `recovered.marker` holding `-1` makes a restored wallet load as Tier 0. It skips the `restore.pending` and `origin.fresh` checks that the absent-marker path performs.
- A stage package with a duplicated address floor keeps the first, possibly lower, floor.

The sub-property requires every decoder to reject such input.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_recovery_markers.cpp:330-371` (`load_recovered`), `wallet/walletd/src/handoff_stage.cpp:64-93` (`open_staged_handoff`), `node/src/bitcoin_shell/serialize.h:968-979` (`Unserialize(std::map)`)
**Found by agent:** sub-property-auditor, batch = security-properties.md "Integrity and provenance of on-disk signing state" children (label D, "Persisted-record decoders are strict and canonical")
**Violates security property:** `security-properties.md#integrity-and-provenance-of-on-disk-signing-state/persisted-record-decoders-are-strict-and-canonical`
**In scope of audit?** Yes (hint-quality: a safety rule that today holds only because every writer is well-behaved).

## Description

**1. `recovered.marker` height.** The authenticated payload is parsed with `std::stoll`. That function accepts leading whitespace, a sign and trailing text, and it accepts negative values:

```cpp
// wallet/walletd/src/wallet_recovery_markers.cpp:336-361
  const bool have_marker = specie::wallet::read_file(w.recovered_path, raw) && !raw.empty();
  if (w.km) {
    if (have_marker) {
      auto payload = read_network_marker(w, raw, RCVR_MAGIC);
      if (payload) {
        const std::string s(payload->begin(), payload->end());
        try {
          w.recovered_height = std::stoll(s);
          return;                                   // any value, including negative
        } catch (...) {
          w.recovered_height = -1;
        }
      }
      ...
    }
    if (std::error_code ec; std::filesystem::exists(restore_pending_path(w), ec)) {
      w.provenance_unknown = true;                  // skipped by the early return above
      ...
    }
    resolve_no_restore_marker(w);                   // skipped by the early return above
```

`recovered_height < 0` means "not a restored wallet" everywhere it is used: `restore_tier` returns 0 (`:30-34`), `coin_pre_recovery` is false (`wallet_coins.cpp:45`), and `wallet_spend.cpp:30` does not demand the fence. A marker carrying `-1` therefore yields exactly the state of a wallet that was never restored. It also skips the two checks the absent-marker path relies on: the `restore.pending` sentinel and the bound `origin.fresh` record. Those checks are what turn a removed or missing marker into `provenance_unknown`. The decoder resolves an out-of-range value to the most permissive state. The other marker readers are strict on shape: `vault.synced` uses `from_chars` and requires the whole string to be consumed, `fence.applied` requires exactly `'1'`, and `origin.fresh` requires an exact size.

No shipped writer emits a negative value. `persist_recovered` writes `std::to_string(w.recovered_height)`, and its callers set the value from a non-negative tip (`wallet_restore.cpp:321-324`, `wallet_scan.cpp:205-207`, `handoff_activation.cpp:159-160`).

**2. Handoff stage body.** The stage and package body is decoded with the inherited Bitcoin serializers:

```cpp
// wallet/walletd/src/handoff_stage.cpp:88-91
  in >> s.active_receive >> s.active_change >> s.roots[0] >> s.roots[1] >> s.floors.birthday >>
      s.floors.last_scanned_height >> s.floors.last_scanned_hash >> s.floors.hw >> s.used_coins >> s.pending_spends >>
      s.paid_invoices >> s.cached_wires;
```

```cpp
// node/src/bitcoin_shell/serialize.h:968-979
void Unserialize(Stream& is, std::map<K, T, Pred, A>& m)
{
    m.clear();
    unsigned int nSize = ReadCompactSize(is);
    ...
        mi = m.insert(mi, item);      // a duplicate key is silently dropped; the first entry wins
```

A duplicated `(change, index)` key in `floors.hw` keeps whichever floor came first. The same applies to duplicated `roots`, `cached_wires` and the sets. The receiver uses `floors.hw` directly as a cursor fence (`handoff_activation.cpp:104-110`, `km.apply_leaf_fence`). On this path the decoder is the only check that the transferred floor set is unambiguous. The signing-journal tail of the same body is decoded strictly: `decode_signing_journal` rejects duplicate paths and requires exact length.

The body is AEAD-sealed under the seed with the scope in the AAD, so only a seed holder can author it. Today it is produced only by `Serialize` of a `std::map`, which cannot contain duplicates.

## Attack Scenario and Steps

No attack under the current writers. The scenarios that would make either case live:
1. A future release, migration tool or alternate implementation writes `recovered.marker` with a sentinel such as `-1` to mean "cleared", instead of deleting the file. An older or current release then loads that wallet as Tier 0 even when `restore.pending` is present.
2. A future source release or a third-party tool emits a stage body with a duplicated floor key, for example from a merge of two floor sets. The receiver fences the address at the first, possibly lower, value. Only the journal bindings and the chain scan then stand between the receiver and a reused leaf.

**Attack Requirements and Assumptions:**
- Authoring either input requires the seed (MAC or AEAD key), or a wallet bug.
- This is filed as a verification gap, not as a reachable exploit.

## Impact on Users

None today. The finding records that two decoders in the batch's scope do not meet "rejects ... duplicate entries and out-of-range or ambiguous fields rather than acting on them". In both cases the ambiguity resolves toward the less safe state.

## Technical Details / Code Analysis

See the excerpts above. Related leniencies found in the same pass, all inside authenticated content and with no permissive effect, so not part of this issue:
- `load_vault_fresh` uses `strtoll` and ignores trailing text (`wallet_recovery_markers.cpp:139-145`).
- `Bds::load` does not range-check `treehash[i].height`, `next_idx`, stack node heights, or the `completed` byte (any non-zero value is true) (`node/consensus/xmss_w24.hpp:509-544`). A wrong value would produce a wrong authentication path, which verify-before-release catches.
- Vault `parse_content` accepts duplicate `pending_allocs` and duplicate range records (`vault.cpp:174-205`). Merge and the sole-owner checks deduplicate them.
- CRTD and BKUP marker payloads are not compared to `'1'` (`wallet_recovery_markers.cpp:160, 296-297`).

## Reproduction

None run (no compiler in this container). Suggested unit tests:
1. Write `recovered.marker` with `write_network_marker(w, path, RCVR_MAGIC, "-1")`, create `recovered.marker.pending`, call `load_recovered`, and assert `provenance_unknown == true`. Today it is `false` and `restore_tier(w) == 0`.
2. Build a stage body with `floors.hw` serialized as a vector containing `{(0,0)->5}` then `{(0,0)->100}`, seal it with `scope_header`, call `open_staged_handoff`, and assert it throws. Today it returns `hw[(0,0)] == 5`.

## Recommendations

- In `load_recovered`, parse with `std::from_chars`. Require full consumption and a value `>= 0`. Throw on anything else (an authenticated but malformed marker is tampering), as `load_vault_synced` already does.
- Decode the stage body's maps and sets with a strict reader that rejects duplicate keys and requires sorted order, as `decode_signing_journal` and `read_installation_record` already do. Alternatively, re-serialize the decoded state and require byte equality with the input.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
