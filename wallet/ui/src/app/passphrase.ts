// Shared at-rest passphrase policy.
// One source of truth for every screen that sets the passphrase sealing the wallet seed file (the
// root secret). Onboarding (createwallet) and Restore (importmnemonic) both use it, so restore can
// never seal the root secret under a weaker rule than onboarding enforces.
/** Minimum number of characters a sealing passphrase must have. */
export const MIN_PASSPHRASE_LENGTH = 8;

/** True iff the passphrase meets the minimum length; confirmation is checked by the caller. */
export function passphraseOk(pw: string): boolean {
  return pw.length >= MIN_PASSPHRASE_LENGTH;
}

/** Inline too-short hint, or undefined when acceptable or still empty. */
export function passphraseHint(pw: string): string | undefined {
  return pw.length > 0 && !passphraseOk(pw) ? `at least ${MIN_PASSPHRASE_LENGTH} characters` : undefined;
}
