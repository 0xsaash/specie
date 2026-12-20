# Two strong definitions of ::CBlockHeader::GetHash (SHA256d vs Specie PoW id) and two same-guard chain.h layouts; the block id is correct only because of static-archive link resolution

**Severity**: Info
**Impact**: The block identifier used everywhere (index keys, snapshot keys, aggregate keys, p2p inventory) depends on which of two identically mangled `CBlockHeader::GetHash() const` definitions the linker pulls from two static archives. A build-system change such as LTO, a shared-library split, `--whole-archive`, a reordered link line, or a new reference that pulls the vendored object could select Bitcoin's SHA256d over an 80-byte layout, or fail the link. Nothing in the build or tests guards this assumption.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/block.cpp:33-38`; `node/src/bitcoin_shell/primitives/block.cpp:14-17` (compiled into `bitcoin_shell`, `cmake/BitcoinShell.cmake:177`); `node/src/p2p/shim/primitives/block.h:1-8`; `node/src/chainstate/chain.h:6-7` and `node/src/bitcoin_shell/chain.h:6-7`; `node/src/bitcoin_shell/validationinterface.cpp:233-240`
**Found by agent:** sub-property-auditor, batch = security-properties.md#vendored-bitcoin-shell-integration (B)
**Violates security property:** `security-properties.md#vendored-bitcoin-shell-integration/single-layout-per-shared-type`
**In scope of audit?** Yes

## Description
The sub-property requires every type shared between the vendored shell and Specie code to have one definition and one layout. Static reading finds two definitions for both the type and its central method:

1. `::CBlockHeader` is defined twice. Specie's 292-byte header is in `chainstate/block.hpp:33`. Bitcoin's 80-byte header is in `bitcoin_shell/primitives/block.h:26`. Specie code and net_processing see Specie's, through the shim `p2p/shim/primitives/block.h` placed earlier on the include path. The `bitcoin_shell` library is compiled only with `node/src/bitcoin_shell` on its include path (`cmake/BitcoinShell.cmake:212-215`), so its objects (`validationinterface.cpp`, `consensus/merkle.cpp`, `kernel/chainparams.cpp`, `rpc/util.cpp`, `primitives/block.cpp`) are compiled against the 80-byte layout.
2. `uint256 CBlockHeader::GetHash() const` is defined in both `chainstate/block.cpp:33` (Specie PoW id, `noexcept`; noexcept is not part of the Itanium mangled name) and `bitcoin_shell/primitives/block.cpp:14` (SHA256d of the 80-byte serialization). Both are strong symbols with the same mangled name `_ZNK12CBlockHeader7GetHashEv`, in two different static archives.
3. `chainstate/chain.h` and `bitcoin_shell/chain.h` use the same include guard `BITCOIN_CHAIN_H`. Which `CBlockIndex` a translation unit sees depends on include-path order (`node/CMakeLists.txt` places `node/src/chainstate` before `bitcoin_shell`).

The shim header asserts: "The 80-byte bitcoin_shell object is never linked, so the two definitions cannot clash." This holds only because no unresolved symbol at link time is defined solely in `bitcoin_shell/primitives/block.cpp`, and because Specie's `chainstate/block.cpp` object is pulled first. If any linked object references a symbol that only the vendored `primitives/block.cpp` defines (for example upstream `CBlock::ToString()`), that object is pulled. The result is then a multiple-definition error at best. Under link modes that tolerate duplicates (LTO partitioning, `-Wl,--allow-multiple-definition`, shared objects with symbol interposition), the result is a silent choice of the wrong hash.

The shell objects that are linked already embed the 80-byte layout. For example, `validationinterface.cpp:233-240` reads `block->vtx.size()` at the upstream offset (byte 80). In Specie's `CBlock`, `vtx` follows the 292-byte header. This one path is only reached through `MempoolTransactionsRemovedForBlock`, which Specie does not call (verified by grep), so it is not currently live. It shows that layout-dependent inline access to the shared type exists in linked shell objects.

## Attack Scenario and Steps
No remote attack exists today. The failure is a build-configuration hazard:
1. A maintainer enables LTO or switches `bitcoin_shell` to a shared library, or adds a call into a shell helper that pulls `bitcoin_shell/primitives/block.cpp`.
2. The linker selects the SHA256d `GetHash`, or interposes it at runtime. Every `GetHash()` call then computes SHA256d over the first 80 bytes of a 292-byte Specie header.
3. Block ids no longer match peers. Index, snapshot and aggregate keys diverge from the network. Header PoW checks in `CheckBlockHeader` would likely fail, so the node is unlikely to accept a wrong chain, but it would fail to sync. This is a fail-stop that is not caught at build time.

**Attack Requirements and Assumptions:**
- Requires a toolchain or build change, not an attacker.
- Realistic because nothing in CMake or tests asserts which definition is linked. The existing comment is the only safeguard.

## Impact on Users
None in the current build, as far as static reading can tell. A future build could produce a node whose block ids are wrong. Because PoW validation uses the same id, this most likely shows up as a fail-to-sync node rather than a consensus split.

## Technical Details / Code Analysis
`node/src/chainstate/block.cpp:33-38`:
```cpp
uint256 CBlockHeader::GetHash() const noexcept {
    // spec: def:hdrid
    ...
    return specie::crypto::PowHash(*this).value_or(uint256());
}
```
`node/src/bitcoin_shell/primitives/block.cpp:14-17`:
```cpp
uint256 CBlockHeader::GetHash() const
{
    return (HashWriter{} << *this).GetHash();
}
```
`cmake/BitcoinShell.cmake:177` lists `node/src/bitcoin_shell/primitives/block.cpp` in the `bitcoin_shell` sources. `cmake/BitcoinShell.cmake:212-215` gives `bitcoin_shell` only its own include directory, so the shim header is not on its path.

`node/src/p2p/shim/primitives/block.h:4-8`:
```
// The vendored shell's primitives/block.h defines Bitcoin's 80-byte CBlockHeader and CBlock, but
// net_processing must speak the chain's canonical ::CBlockHeader (chainstate/block.hpp).
// This shim sits before bitcoin_shell on the include path, so <primitives/block.h> resolves to the
// 292-byte header plus a CBlock that is header followed by an opaque body. The 80-byte bitcoin_shell
// object is never linked, so the two definitions cannot clash.
```
`node/src/bitcoin_shell/validationinterface.cpp:233-240` (compiled against the 80-byte layout):
```cpp
void ValidationSignals::MempoolTransactionsRemovedForBlock(std::shared_ptr<const CBlock> block, ...)
{
    ...
                           block->vtx.size());
```
`node/src/bitcoin_shell/kernel/chainparams.cpp:165-166` (`genesis.GetHash()` plus a Bitcoin genesis assertion) is in the archive. Specie installs caller-built params (`bitcoin_shell/chainparams.h:31`), so it was not shown to be reached, but if it were linked and called it would run Specie's `PowHash` over an 80-byte-layout object.

## Reproduction
None (no build tools in this container). To confirm or rule out:
- `nm -C build/bin/specied | grep 'CBlockHeader::GetHash'` should show exactly one definition. `objdump -d` of that symbol should call `specie::crypto::PowHash`.
- Link with `-Wl,--trace-symbol=_ZNK12CBlockHeader7GetHashEv` and confirm that the defining object is `chainstate/block.cpp.o`.
- `-Wl,--trace=` or `-Wl,-Map` shows whether `bitcoin_shell/primitives/block.cpp.o` is pulled at all.
- Build with `-flto` and with `BUILD_SHARED_LIBS=ON`, and run the functional suite to see whether either changes the result.

## Recommendations
Remove `node/src/bitcoin_shell/primitives/block.cpp` (and other 80-byte-layout objects not needed) from the `bitcoin_shell` source list, or rename the vendored class into a namespace. Give the two `chain.h` files distinct include guards. Add a CI step that runs `nm` on the final binary and fails if `CBlockHeader::GetHash` is not Specie's, or a static_assert/unit test that `sizeof(CBlockHeader) == 292` in every TU that links against the shell.

## Validation Information

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
