import { FRESHNESS_WINDOW_W, INFO_POLL_MS } from "../app/consts";
import { useAsync } from "../app/useAsync";
import { wallet } from "../app/wallet";

// Vault-health chip shown on every screen.
// It is green, yellow or red by how old the backup vault is relative to the freshness window W.
// A new binding (payment) is refused once the backup is more than W blocks old (see §vault).
// The red state names that consequence. Tapping the chip opens the vault view.
/** Renders the vault-health chip, polling node info; renders nothing while locked or unloaded. */
export function VaultChip({ onOpen }: { onOpen: () => void }) {
  const info = useAsync(() => wallet.getinfo(), [], INFO_POLL_MS);
  const d = info.data;
  if (!d || d.locked) return null;

  const W = FRESHNESS_WINDOW_W;
  const tier = d.restore_tier ?? 0;
  const synced = d.vault_synced ?? false;
  const h = d.vault_sync_height ?? -1;
  const age = h >= 0 ? Math.max(0, (d.tip ?? 0) - h) : -1;

  let cls: "ok" | "warn" | "err" = "ok";
  let label = "Vault ✓ synced";
  let note = "Your backup vault is current.";
  if (tier === 2 && !synced) {
    cls = "warn";
    label = "Vault ⚠ not imported";
    note = "Recovered without a backup vault — some coins stay under a cool-down. Import your backup vault to lift it.";
  } else if (age < 0) {
    label = "Vault ✓ ready";
  } else if (age < W / 2) {
    label = "Vault ✓ synced";
  } else if (age < W) {
    cls = "warn";
    label = "Vault ⚠ sync aging";
    note = "The backup vault is getting old. Save a fresh copy soon to keep new payments flowing.";
  } else {
    cls = "err";
    label = "Vault ✕ stale";
    note = "New payments are paused until the vault syncs. Existing payments are unaffected.";
  }

  return (
    <button className={`vault-chip ${cls}`} onClick={onOpen} title={note} aria-label={label + " — " + note}>
      <span className="vault-dot" />
      {label}
      {age >= 0 && <span className="vault-age"> · {age.toLocaleString()} blk</span>}
    </button>
  );
}
