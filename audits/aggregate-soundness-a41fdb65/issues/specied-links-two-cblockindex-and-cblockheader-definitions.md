# specied links two different global `CBlockIndex` and `CBlockHeader` classes; the aggregate expected-value path is correct only by layout coincidence and link-order behaviour

**Severity**: Info
**Impact**: The binary that compares aggregates against node-derived values contains translation units compiled against Bitcoin's 80-byte `CBlockHeader` and Bitcoin's `CBlockIndex` layout (where `nChainWork`, `nBits` and the header fields sit at different offsets), and those units operate on Specie's objects at run time. No comparison input is miscomputed today. That rests on undocumented facts: the shared prefix fields happen to sit at the same offsets, both strong `CBlockHeader::GetHash` definitions cannot be linked together, and no shell unit odr-uses an inline that the comparison path also uses. This is a One Definition Rule violation (undefined behaviour) in a consensus binary.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/chain.h:6-7,59-157` and `node/src/bitcoin_shell/chain.h:6-7,93-160` (both `class CBlockIndex` under include guard `BITCOIN_CHAIN_H`); `node/src/chainstate/block.hpp:33` and `node/src/bitcoin_shell/primitives/block.h:26` (both global `class CBlockHeader`); `node/src/chainstate/block.cpp:33` and `node/src/bitcoin_shell/primitives/block.cpp:14` (both out-of-line `CBlockHeader::GetHash() const`); `cmake/BitcoinShell.cmake:117-216` (`validationinterface.cpp`, `kernel/chainparams.cpp`, `consensus/merkle.cpp`, `primitives/block.cpp` in `bitcoin_shell`, include path `node/src/bitcoin_shell` only); `node/src/node/peer_stack.cpp:70,106-117` (native objects passed to shell `ValidationSignals`); `node/src/bitcoin_shell/validationinterface.cpp:179-277`
**Found by agent:** sub-property-auditor, batch = security-properties.md#verifier-input-handling/external-aggregate-verifier-binding/native-expected-value-fidelity
**Violates security property:** `security-properties.md#verifier-input-handling/external-aggregate-verifier-binding/native-expected-value-fidelity` ("with no shadowing copy of the same type or function linked into the binary")
**In scope of audit?** Yes. This is the exact condition the sub-property excludes. No false-acceptance path was found, so it is filed as Info.

## Description

**Two class definitions.** `node/src/chainstate/chain.h` (Specie) and `node/src/bitcoin_shell/chain.h` (Bitcoin Core v32.1) both define a global `class CBlockIndex` under the same guard `BITCOIN_CHAIN_H`. Specie's has `unsigned int nDataPos/nUndoPos`, so `nChainWork` sits at offset 40, followed by `payloadRoot`, `stateRoot`, `rulesVersion`, the roots and `baseFee`. Bitcoin's has `uint64_t nDataPos/nUndoPos`, so `nChainWork` sits at offset 48, followed by `hashMerkleRoot` and no Specie fields. Likewise `node/src/chainstate/block.hpp` (292-byte header) and `node/src/bitcoin_shell/primitives/block.h` (80-byte header) both define global `class CBlockHeader`, and each has an out-of-line `uint256 CBlockHeader::GetHash() const` with the same mangled name (`noexcept` is not mangled).

**Which units see which.** Include order decides, per CMake target:
- `specie_chainstate`, `specie_node`, `specie_rpc`, `specie_net`, `specie_peerstack` and `specied` put `node/src/chainstate` before `node/src/bitcoin_shell`, so they see the Specie types. This covers every aggregate verify site (`node_context.cpp` `DeriveAggVerifyInputs`, `VerifyAggregateForAncestor`), `block_manager.cpp` (`nChainWork`) and `chain.cpp` (`GetBitsProof`).
- `specie_consensus`, `specie_storage`, `specie_ledger`, `specie_tx`, `specie_sync`, `specie_mempool` and `specie_anchor` lack `node/src/chainstate` but include neither `chain.h` nor `primitives/block.h`. Checked by grep over their sources.
- The `bitcoin_shell` library has only `node/src/bitcoin_shell` on its path. Its units `validationinterface.cpp` and `rpc/util.cpp` include the shell `chain.h`. `validationinterface.cpp`, `kernel/chainparams.cpp`, `consensus/merkle.cpp` and `primitives/block.cpp` include the shell `primitives/block.h`. (`rpc/util.cpp`'s only `CBlockIndex` use, `GetTarget`, is `#if 0`.)

**Live cross-definition use.** `peer_stack.cpp:70` creates the shell `ValidationSignals`, and `:106-117` calls `signals.BlockConnected(…, pblock, &index)`, `BlockDisconnected` and `UpdatedBlockTip` with Specie objects. `validationinterface.cpp`, compiled against the Bitcoin types, then reads `pindex->nHeight` and `pindexNew->GetBlockHash()`, and calls `pblock->GetHash()` on what it believes is a Bitcoin `CBlock`. This works only because:
- `phashBlock` (offset 0) and `nHeight` (offset 24) sit at the same offsets in both layouts;
- the `GetHash` call binds by name to whichever `CBlockHeader::GetHash` definition was linked, which must be Specie's: `chainstate/block.o` is always loaded, for `Serialize`/`Deserialize`, and if `primitives/block.o` were also loaded the link would fail with a duplicate strong symbol. That holds under GNU ld and lld without `--allow-multiple-definition`.

**Why the comparison path is unaffected today.** Each value passed to `specie_verify_aggregate` was traced:
- Header bytes: `CBlockIndex::GetBlockHeader()` (inline, Specie) default-constructs a `CBlockHeader` and then assigns every field. Even if the linker picked a shell COMDAT copy of `CBlockHeader::CBlockHeader()` (only `kernel/chainparams.cpp`/`consensus/merkle.cpp` could emit one), the only conditionally assigned field, `hashPrevBlock`, sits at offset 4 in both layouts and is zeroed by both constructors. `Serialize()` is out-of-line and Specie-only (the shell's is a template with a different mangled name).
- Height and cumulative work: direct member reads in Specie-compiled `node_context.cpp`. `nChainWork` is written only by `BlockManager::AddToBlockIndex` (Specie-compiled), using `GetBitsProof` (single definition, `chainstate/chain.cpp:112`) and `arith_uint256::SetCompact` (single definition, `bitcoin_shell/arith_uint256.cpp:182`).
- Header identifier and genesis id: `CBlockHeader::GetHash` resolves to `PowHash` (single definition). The genesis id is `GetAncestor(0)->GetBlockHash()` (out-of-line `GetAncestor` defined only in `chainstate/chain.cpp`). The Rust side recomputes the tip id with `specie_prover::header::pow_hash` inside the cdylib, whose symbols are local.
- Genesis root: `RGenesisStateRootBytes()` (single header) from `R_GENESIS_HEX` (single definition, `consensus_constants.h:54`).
- Chain params: Specie's `CMainParams`/`CTestNetParams`/`CRegTestParams` are in `namespace specie::chainstate` and do not collide with the shell's global classes of the same names.

Every step above is a fact about today's link and code, not a guarantee. Examples of changes that would break it silently:
- A shell unit that starts odr-using `CBlockIndex::GetBlockHeader()`, `CBlockHeader::SetNull()` or an inline the comparison path also uses can have its COMDAT copy selected for Specie call sites that are not inlined (at `-O0`, or under sanitizers).
- An object pulled for `CBlock::ToString` would bring in `primitives/block.o`. That fails loudly at link time, unless a linker flag tolerates duplicates.
- LTO, which merges types by name, can miscompile with two layouts of the same class. No build sets `-flto` today, and nothing forbids it.

## Attack Scenario and Steps

No attack today. This is a hint-quality finding about an invariant that the code relies on but nothing enforces.

**Attack Requirements and Assumptions:**
- A future source or build change of the kinds listed above. Remote attackers have no influence.

## Impact on Users

None today. If an inline on the comparison path were shadowed, the node would pass wrong header bytes, cumulative work or genesis id to the verifier. The most likely outcome is that every valid aggregate is rejected (rc 5), a liveness failure. False acceptance would need the wrong value to equal what a forged aggregate proves, which is not attacker-controlled.

## Technical Details / Code Analysis

`node/src/chainstate/chain.h:6-7,58-76` vs `node/src/bitcoin_shell/chain.h:6-7,93-118`:
```cpp
#ifndef BITCOIN_CHAIN_H            // both files
class CBlockIndex {                // Specie
    const uint256* phashBlock; CBlockIndex* pprev; CBlockIndex* pskip; int nHeight; int nFile;
    unsigned int nDataPos; unsigned int nUndoPos; arith_uint256 nChainWork; ...
class CBlockIndex {                // Bitcoin shell
    const uint256* phashBlock; CBlockIndex* pprev; CBlockIndex* pskip; int nHeight; int nFile;
    uint64_t nDataPos; uint64_t nUndoPos; arith_uint256 nChainWork; ...
```
`node/src/bitcoin_shell/primitives/block.cpp:14-17` and `node/src/chainstate/block.cpp:33`:
```cpp
uint256 CBlockHeader::GetHash() const { return (HashWriter{} << *this).GetHash(); }   // Bitcoin double-SHA256, 80-byte layout
uint256 CBlockHeader::GetHash() const noexcept { ... }                                 // Specie PowHash, 292-byte layout
```
`node/src/node/peer_stack.cpp:106`, a Specie object handed to a shell-compiled unit:
```cpp
    signals.BlockConnected(kernel::ChainstateRole{}, pblock, &index);
```
`node/src/bitcoin_shell/validationinterface.cpp:222-226`, the shell-typed reads:
```cpp
void ValidationSignals::BlockConnected(const ChainstateRole& role, std::shared_ptr<const CBlock> pblock, const CBlockIndex* pindex)
{
    LOG_EVENT("%s: block hash=%s block height=%d", __func__,
                          pblock->GetHash().ToString(),
                          pindex->nHeight);
```

## Reproduction

None executed (no toolchain). To confirm:
1. Build `specied` with `-flto -Wodr` (GCC). GCC reports ODR type mismatches for `CBlockIndex` and `CBlockHeader` across `validationinterface.cpp` and the Specie units.
2. Run `nm -C specied | grep 'CBlockHeader::GetHash'` and `nm -C libbitcoin_shell.a | grep 'CBlockHeader::GetHash'`. That shows two strong definitions in the archives and one in the binary.
3. As a negative control, add a call to `CBlockIndex::GetBlockHeader()` in a shell unit, build at `-O0` with the shell archive first on the link line, and compare `DeriveAggVerifyInputs(...).header` with `A->GetBlockHeader().Serialize()` from a Specie unit.

## Recommendations

- Give the Specie types their own include guard and, ideally, a namespace (or rename them, for example `specie::CBlockIndex`). Remove `bitcoin_shell/chain.h` and `bitcoin_shell/primitives/block.h` from the shell library build, or compile `validationinterface.cpp` against the Specie headers (put `node/src/chainstate` and the p2p shim first on `bitcoin_shell`'s include path for that file).
- Drop `primitives/block.cpp`, `consensus/merkle.cpp` and `kernel/chainparams.cpp` from `BITCOIN_SHELL_SOURCES` if they are unused, or make the build fail if any of them is linked into `specied`.
- Add a CI build with `-flto -Wodr -Werror=odr`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
