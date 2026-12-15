// Wallet UI constants mirrored from consensus.
// Values come from the wallet core consts.h and the consensus constants file, so screens share
// one definition instead of hardcoding their own copies.

export const COINBASE_MATURITY = 128;

/** Consensus fan-in cap: the most inputs one transaction may spend. */
export const MAX_INPUTS = 32;

/** Blocks of vault staleness after which a new key binding is refused. */
export const FRESHNESS_WINDOW_W = 2016;

/** Interval at which status views re-poll walletd getinfo, in milliseconds. */
export const INFO_POLL_MS = 8000;
// Only real input events count as presence; background polls never extend the session.
/** Maximum rate of presence pings that keep the daemon idle auto-lock from firing. */
export const ACTIVITY_PING_MS = 30_000;
