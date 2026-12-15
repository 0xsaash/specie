# Storage durability

A node survives a crash or power cut only if its storage keeps what it was told to keep. When the
node commits a block, its coin state or its tip pointer, it calls `fsync` and assumes the data is on
stable media once that returns. The recovery design in
[`specs/CSM-STATE-MACHINE.md`](specs/CSM-STATE-MACHINE.md) (§6, §7) depends on it. The code cannot
enforce this; the machine running the node has to.

## What the storage must do

A successful `fsync` must mean the data has reached the disk or a cache protected against power
loss. Any volatile write cache in between must be flushed, or the writes marked force-unit-access.
If data acknowledged by `fsync` can still be lost or reordered by a power cut, recovery may start
from a damaged state.

- **ext4:** do not mount with `nobarrier` or `barrier=0`
  ([kernel docs](https://docs.kernel.org/admin-guide/ext4.html)).
- **XFS:** these mount options were removed in Linux 4.19
  ([kernel docs](https://docs.kernel.org/admin-guide/xfs.html)); check the device's flush behaviour
  instead.
- **Disks and controllers:** use hardware whose flush behaviour is documented; prefer drives with
  power-loss protection.
- **Virtual machines and network volumes:** the hypervisor must pass flushes through to durable
  storage. QEMU `cache=unsafe` discards them; the other cache modes keep them, but the backing
  storage must still honour them ([QEMU docs](https://www.qemu.org/docs/master/system/qemu-manpage.html)).
- **macOS:** LevelDB uses `F_FULLFSYNC`, but the block store uses plain `fsync`, which does not
  flush the drive cache
  ([Apple docs](https://developer.apple.com/library/archive/documentation/System/Conceptual/ManPages_iPhoneOS/man2/fsync.2.html)).
  Use macOS for development and testing only.
- **No `fsync` shims:** tools that turn `fsync` into a no-op, such as `libeatmydata`, must not be
  present on a production node.

## Startup checks

On every start with an existing data directory, the node runs a quick check of the coin state. It
runs a full check, which re-derives every node of the state tree, when recovery had to repair the
state, or when started with `-checkstatedb` (or with `SPECIE_CHECKSTATEDB` set in the environment).
If either check fails, the node refuses to start and asks for the derived stores to be rebuilt and
the chain resynced.

The quick check does not catch every kind of damage, and a power cut can leave the state looking
consistent enough to skip the full check. After a power cut on storage you are unsure of, start
with `-checkstatedb`. The checks lower the risk of running on damaged state; they do not replace
storage that keeps its promises.
