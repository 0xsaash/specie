import { FRESHNESS_WINDOW_W, INFO_POLL_MS } from "../app/consts";
import { useAsync } from "../app/useAsync";
import { wallet } from "../app/wallet";

// Backup-health alert chip shown only when attention is needed (cool-down after seed-only restore,
// aging backup, or stale backup pausing new sends). Silent when healthy.
export function VaultChip({ onOpen }: { onOpen: () => void }) {
  const info = useAsync(() => wallet.getinfo(), [], INFO_POLL_MS);
  const d = info.data;
  if (!d || d.locked) return null;

  const W = FRESHNESS_WINDOW_W;
  const tier = d.restore_tier ?? 0;
  const synced = d.vault_synced ?? false;
  const h = d.vault_sync_height ?? -1;
  const age = h >= 0 ? Math.max(0, (d.tip ?? 0) - h) : -1;

  let cls: "warn" | "err" | null = null;
  let label = "";
  let note = "";
  if (tier === 2 && !synced) {
    cls = "warn";
    label = "Restore cool-down";
    note = "Restored without a backup file — existing coins are in a short cool-down. Open Settings → Backup.";
  } else if (age >= W) {
    cls = "err";
    label = "Backup out of date";
    note = "New payments are paused until automatic backup updates. Open Settings → Backup.";
  } else if (age >= W / 2) {
    cls = "warn";
    label = "Backup aging";
    note = "Automatic backup has not updated recently. Check your backup folder in Settings → Backup.";
  }

  if (!cls) return null;

  return (
    <button className={`vault-chip ${cls}`} onClick={onOpen} title={note} aria-label={label + " — " + note}>
      <span className="vault-dot" />
      {label}
      {age >= W / 2 && <span className="vault-age"> · {age.toLocaleString()} blk</span>}
    </button>
  );
}
