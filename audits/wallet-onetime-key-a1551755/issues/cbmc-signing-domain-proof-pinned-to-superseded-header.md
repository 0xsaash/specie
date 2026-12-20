# The CBMC signing-domain proof is pinned to a superseded `signing_domain.hpp`, so its recorded result does not describe the header the wallet signs through

**Severity**: Info
**Impact**: No wrong digest is shown. The only machine-checked result claimed for C++ that the wallet actually executes (the signing-domain limbs and fork schedule that every wallet transaction digest is bound to) describes an earlier version of the header. Its harness refuses to run on the shipped source, and no CI lane would notice.
**Validation Status**: Plausible
**Location**: `formal/cbmc/verify.sh:39-56` (SHA-256 pins), `formal/cbmc/README.md:11-20, 39-46` ("9/9 proofs verified"), `formal/cbmc/cbmc_signing_domain.cpp`, `node/consensus/signing_domain.hpp`; wallet users `wallet/walletd/src/node_tx.cpp:135-147` (`prospective_signing_domain`, `stamp_signing_domain`), `:100-107` (`height_where_fork_applies`), `:150-171` (`node_digest`); `ci/test_map.txt:43` (`formal/ none`); related wording `formal/verus/xmss_wots/README.md:11`
**Found by agent:** sub-property-auditor, batch = `security-properties.md` "Formal and bounded models match the shipped code" › "Machine-checked proofs cover the code the wallet runs" (line 224)
**Violates security property:** `security-properties.md#formal-and-bounded-models-match-the-shipped-code/machine-checked-proofs-cover-the-code-the-wallet-runs` (verification gap)
**In scope of audit?** Yes. The scope names "wallet harnesses under `formal/verus/` and `formal/cbmc/` (including `cbmc_signing_domain.cpp`) ... including whether they model the code that ships", and the signing domain is listed in scope.

## Description

`formal/cbmc/README.md` reports that `proof_signing_domain` proves, for the unmodified `node/consensus/signing_domain.hpp`, that there is no UB, that `domain_limbs` is a lossless 16-bit split, that it is injective across (network, fork), and that `fork_id_at_in` is deterministic at activation boundaries. This is the one formal artefact in `formal/` that targets C++ the wallet runs. `walletd` stamps every transaction with `specie_core::fork_id_at(net, tip+1)` (`node_tx.cpp:135-140`), and `node_digest` → `specie::tx::Txid` binds the digest to `domain_limbs(network_id, height)` before the leaf is bound and signed.

The harness binds itself to the source with a SHA-256 pin, which no longer matches the shipped header:

| File | Pinned in `verify.sh` | Actual at a1551755 (Python `read_text().encode()`, as the script computes it) |
|---|---|---|
| `node/consensus/signing_domain.hpp` | `7496782a7aa8bb13…` | `8eba4b65b227c7d5…` |
| `node/consensus/ledger.hpp` | `3c170953615adc80…` | `90d47e91b6f04d95…` |

`verify.sh` (lines 52-54) exits with `ERROR: ... SHA-256 drifted` before any proof runs. So the "9/9 proofs verified / 73 properties in `cbmc_signing_domain.cpp`" result in the README is about a header that no longer ships. Nothing reruns it: CBMC is not referenced by any `ci/` script or `RELEASING.md`, and `ci/test_map.txt:43` routes `formal/` changes to `none`. A change to `signing_domain.hpp` routes only to the unit suites.

The current header still has every symbol the harness uses (`domain_limbs`, `fork_id_at`, `fork_id_at_in`, `FORK_SCHEDULE_TEST_ACTIVATION`), and by inspection the properties still hold. The gap is that this holds by manual review, not by the cited proof. The proof also never covers what the wallet adds on top of the header: `height_where_fork_applies` (the wallet's inverse lookup used to re-digest stored bindings) and `domain_limbs_for`, which looks like an addition since the pin.

A related misstatement sits on the Verus side. `formal/verus/xmss_wots/README.md:11` describes the verified Rust code as the "Rust signature codec used by wallet". The wallet does not use it: it signs through the C++ `specie_signer` (`node/consensus/xmss_w24.hpp`, `wots_wallet.hpp`), and the only link to the Rust models is the shared KAT files (`conformance/wallet_kats.json`, `xmss_signature_kats.json`). `docs/papers/specie-security.tex:615-636` does state correctly that the Verus suite "covers Rust code and models only". So the Verus gap is explicit at the project level, and only that one README line is wrong.

The repository's own earlier consensus audit (`audits/native-circuit-a41fdb65/issues/verus-cbmc-differential-evidence-stale-pins-and-never-gated.md`, made at a41fdb65) recorded the same stale CBMC pins from the consensus side. The pins are still stale at a1551755, and this audit had no issue for the wallet's dependence on them.

## Attack Scenario and Steps

There is no direct attack. The concern is the change-control path:
1. A maintainer edits `signing_domain.hpp`, for example adding a fork entry, changing `fork_schedule_of`'s `default:` branch, or changing the limb split in `domain_limbs_for`.
2. No lane runs CBMC. If someone does run `formal/cbmc/verify.sh`, it already fails on the pin for unrelated reasons, so a new failure would look like the old drift.
3. If the edit made two (network, fork) pairs share limbs, a wallet digest would no longer be bound to its domain. Leaf accounting already spans domains (sibling sub-property), so this is not leaf reuse, but the signature would become replayable across domains, which is the property the proof was cited for.

**Attack Requirements and Assumptions:**
- No attacker capability. This is an assurance gap: a cited proof is presented as covering shipped C++ but is pinned to older source.

## Impact on Users

None today. Reviewers and users who rely on the README's CBMC result as evidence about the signing domain bound into every wallet signature are relying on a result for a superseded file.

## Technical Details / Code Analysis

`formal/cbmc/verify.sh:39-54`:
```python
expected_shas = {
    "node/consensus/ledger.hpp":
        "3c170953615adc80f4742370dccb60303815eb9cb084e80b7c14ab5b36de59ba",
    "node/consensus/signing_domain.hpp":
        "7496782a7aa8bb1301c34185d4014e91348b9cf127bbdcb34ade34cb4f8ab635",
    ...
}
for rel, want in expected_shas.items():
    txt = (root / rel).read_text()
    got = hashlib.sha256(txt.encode()).hexdigest()
    if got != want:
        raise SystemExit(f"ERROR: {rel} SHA-256 drifted: got {got}, expected {want}")
```

The wallet path that depends on the header, `wallet/walletd/src/node_tx.cpp:135-147`:
```cpp
SigningDomain prospective_signing_domain(specie::wallet::Network net, uint64_t tip) {
  SigningDomain d;
  d.network_id = signing_network_id(net);
  d.fork_id = specie_core::fork_id_at(d.network_id, tip + 1);
  return d;
}
```
and `node_digest` (`:150-171`) maps the stored `fork_id` back to a height with `height_where_fork_applies` and calls `specie::tx::Txid(nt, tx.network_id, *h, d)`.

By contrast, the Verus pins for the wallet-relevant Rust files (`wallet_kdf.rs`, `digest_w24.rs`, `wots_w24.rs`, `xmss_w24.rs`, `sig.rs`, `xmss_sig.rs`) all match at a1551755 (recomputed the same way). Those suites are current, but they are about the Rust code.

## Reproduction

Static: `python3 -I -c "import hashlib,pathlib;print(hashlib.sha256(pathlib.Path('node/consensus/signing_domain.hpp').read_text().encode()).hexdigest())"` in `targets/specie/specie` prints `8eba4b65…`, not the pinned `7496782a…`. To confirm dynamically, run `CBMC=/path/to/cbmc bash formal/cbmc/verify.sh`; it should stop at step 1 with "SHA-256 drifted". No CBMC toolchain is available in this container.

## Recommendations

Re-run `cbmc_signing_domain.cpp` against the current header, update the pin and the README result, and gate it. Add `node/consensus/signing_domain.hpp` → CBMC in `ci/test_map.txt`, or at least make the pin check part of `check-fast`. Extend the harness to `domain_limbs_for` and to the wallet's `height_where_fork_applies` ∘ `fork_id_at` round trip. Change `formal/verus/xmss_wots/README.md:11` so it no longer says the wallet uses the Rust codec.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
