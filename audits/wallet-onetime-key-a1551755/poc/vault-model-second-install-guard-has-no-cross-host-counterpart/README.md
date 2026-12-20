# PoC: the vault model's second-install refusal is a global oracle

This PoC runs the model itself (`wallet/model/vault_state_model.py`), not walletd.

`per_host_install.py` subclasses `vault_state_model.Model` and changes one thing: `fresh_install` now refuses a second install only when another device is on the same host. That matches walletd's real check, the installation record under `~/.specie-wallet-installation` (`wallet/walletd/src/installation_directory.cpp:9-14`). Device B is placed on a different host from A. Everything else is the unmodified model.

## Run

```
python3 -I per_host_install.py /workspace/targets/specie/specie/wallet/model
```

## Output (`output.txt`)

```
install/A    -> CREATED
pay/A        -> OK               leaf=0 iv=0,4
install/B    -> CREATED
pay/B        -> OK               leaf=0 iv=0,4
violations reported by the model: none
World.signed: [(0, 0, 'A@10#0'), (0, 0, 'B@10#0')]
leaves signed by more than one device: {(0, 0): ['A@10#0', 'B@10#0']}

Full bounded exploration with the per-host guard:
188 states; invariant violations: none
```

Once the guard matches walletd's per-OS-account scope, two devices both sign branch 0, leaf 0. The model's bounded checker reports no violation. Two things combine here:

- The model's no-second-signer result depends entirely on the global `any(f.exists for f in w.folders)` check, which no single walletd can evaluate.
- No invariant reads `World.signed`. That second point is already filed as `vault-state-model-never-checks-cross-device-leaf-reuse`.

The baseline selftest (`python3 -I vault_state_model.py --selftest --depth 4 --walks 500`) passes all six knobs and reports 0 violations without knobs.
