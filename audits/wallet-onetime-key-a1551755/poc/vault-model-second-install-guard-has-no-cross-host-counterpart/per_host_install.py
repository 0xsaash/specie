"""Replace the vault model's global second-install oracle with walletd's per-OS-account check.

walletd refuses a second install only through the installation record in
~/.specie-wallet-installation (installation_directory.cpp:9-14), i.e. per OS account/host.
The model's fresh_install refuses if ANY device folder exists anywhere (vault_state_model.py:200-202).
Here device B is placed on a different host than A, so the per-host check does not see A.
Usage: python3 -I per_host_install.py <path-to-wallet/model>
"""
import sys
from dataclasses import replace

sys.path.insert(0, sys.argv[1])
import vault_state_model as vsm  # noqa: E402

HOST = {"A": "h1", "B": "h2", "C": "h1"}


class PerHostModel(vsm.Model):
    def fresh_install(self, w, d):
        if w.folder(d).exists:
            return w, "EXISTS"
        if any(w.folder(o).exists and HOST[o] == HOST[d] for o in vsm.DEVICES if o != d):
            return replace(w, forbidden_installs=w.forbidden_installs + 1), "REFUSED_INSTALL"
        f = vsm.Folder(exists=True)
        m = vsm.Mem(unlocked=True)
        w = w.with_folder(d, f).with_mem(d, m)
        return self._ensure_sole_owner(w, d), "CREATED"


m = PerHostModel()
w = vsm.World()
trace = [("install", "A"), ("pay", "A"), ("install", "B"), ("pay", "B")]
for a in trace:
    w, out, note = m.step(w, a)
    print(f"{'/'.join(a):12s} -> {out:16s} {' '.join(note)}")
print("violations reported by the model:", m.violations or "none")
reuse = {}
for (br, leaf, tag) in w.signed:
    reuse.setdefault((br, leaf), set()).add(tag)
print("World.signed:", sorted(w.signed))
print("leaves signed by more than one device:", {k: sorted(v) for k, v in reuse.items() if len(v) > 1} or "none")

print("\nFull bounded exploration with the per-host guard:")
seen, found = vsm.explore(PerHostModel(), 4, 100000, 1, 500, 9)
print(f"{len(seen)} states; invariant violations: {sorted(v[0] for v in found) or 'none'}")
