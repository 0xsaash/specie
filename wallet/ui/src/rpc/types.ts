// TypeScript types for the specie-walletd JSON-RPC contract.
// The first group mirrors the C++ wallet service exactly; the rest describe methods that screens
// need. The UI knows only these shapes, never how the backend produces them.

export interface AddressResult {
  address: string;
  address_index: number;
  owner_root_hex: string;
  at_reserve?: boolean; // Reported by getaddress.
}

export interface BalanceResult {
  confirmed_units: number;
  available_units?: number;
  unlocking_units?: number;
  unlocking_soonest_blocks?: number;
  immature_units: number;
  pending_out_units?: number;
  confirmed: string;
  tip: number;
}

export interface CoinEntry {
  amount_units: number;
  commitment: string;
  coinbase: boolean;
  height: number;
  maturity?: number;
  pre_recovery?: boolean;
  coinId: string;
  value: string;
  address: string;
  label?: string;
  confirmations: number;
  status: "spendable" | "maturing" | "settling" | "frozen" | "in_flight" | "unlocking";
  maturesAt?: number;
  settlesAt?: number;
}

export interface FeeEstimate {
  vsize: number;
  feeRate: number;
  fee: string;
}

export interface TxInputPreview {
  coinId: string;
  value: string;
}
export interface TxOutputPreview {
  address: string;
  amount: string;
  kind: "payment" | "change";
}

export interface TxPreview {
  invoice_commitment?: string;
  inputs: TxInputPreview[];
  outputs: TxOutputPreview[];
  selectedTotal: string;
  amount: string;
  fee: string;
  change: string;
  vsize: number;
  txidPreview: string;
  expiry_height?: number;
  expiry_window_blocks?: number;
  rawHex: string;
  warnings: string[];
  recovery_warning?: string;
}

export type CoinControlError =
  | "LOCKED"
  | "INSUFFICIENT_SELECTION"
  | "COIN_NOT_SPENDABLE"
  | "COIN_ALREADY_SPENT"
  | "DUST_CHANGE"
  | "INVALID_ADDRESS";

export interface InvoiceResult {
  address: string;
  amount_units: number;
  salt: string;
  commitment: string;
  uri: string;
}

export interface SendResult {
  txid: string;
  fee_units: number;
  inputs: number;
  outputs: number;
  signatures: number;
  status: string;
}

export interface BridgeResult {
  txid: string;
  mint_commitment: string;
  locked_units: number;
  chain_id: string;
  fee_units: number;
  inputs: number;
  outputs: number;
  status: string;
}

export interface BridgePreview {
  preview: true;
  mint_commitment: string;
  locked_units: number;
  chain_id: string;
  mint_selector: number;
  fee_units: number;
  change_units: number;
  inputs: number;
  outputs: number;
  nonce: string;
  recovery_warning?: string;
}


export interface MnemonicResult {
  mnemonic: string;
  words: number;
  note: string;
}

export interface RescanResult {
  spendable_coins: number;
  balance_units: number;
  balance: string;
  immature_units: number;
  highest_receive_index: number;
  highest_change_index: number;
  tip: number;
  recovered_marker?: number;
  quarantined_coins?: number;
}

export interface MaturingEntry {
  amount_units: number;
  maturity: number;
  blocks_remaining: number;
}

export type PaymentStatus =
  | "pending" | "dropped" | "confirming" | "settled" | "expired" | "replaced" | "unknown" | "maturing";
export interface HistoryEntry {
  txid: string;
  direction: "in" | "out";
  amount_units: number;
  height: number;
  time: number;
  counterparty: string;
  status?: PaymentStatus;
  kind?: "send" | "bridge";
  depth?: number;
  expiry_height?: number;
  release_height?: number;
  in_mempool?: boolean;
  resendable?: boolean;
}

export interface Receipt {
  txid: string;
  vout: number;
  amount_units: number;
  owner: string;
  salt: string;
  commitment: string;
}

export interface ConsolidationStatus {
  coin_count: number;
  rounds: number;
  txs: number;
  total_fee_units: number;
  projected_coin_count: number;
}

export interface WalletInfo {
  network: string;
  node_endpoint: string;
  tip: number;
  backend: string;
  locked?: boolean;
  lockable?: boolean;
  needs_setup?: boolean;
  backup_pending?: boolean;
  restore_tier?: number;
  recovery_scan_pending?: boolean;
  vault_synced?: boolean;
  vault_sync_height?: number;
  scanned_height?: number;
  syncing?: boolean;
  node?: NodeInfo;
}

export interface NodeInfo {
  endpoint: string;
  loopback: boolean;
  known: boolean;
  ibd: boolean;
  blocks: number;
  headers: number;
  connections: number;
  min_peers: number;
  network_synced: boolean;
  trust: string;
  chain?: string;
  expected_chain?: string;
  chain_mismatch?: boolean;
}

export interface VaultStatus {
  bindings: number;
  vault_key_ready: boolean;
  vault_key_fp: string;
  autosaved: boolean;
}

export interface VaultExport {
  bindings: number;
  blob_bytes: number;
  blob_hex: string;
}

export interface VaultConflict {
  change: number;
  index: number;
  local_dig: string;
  incoming_dig: string;
}

export interface VaultImport {
  added: number;
  bindings: number;
  conflicts: VaultConflict[];
  restore_tier: number;
  tier1_enabled?: boolean;
  note?: string;
}

export interface VaultLocationCandidate {
  label: string;
  dir: string;
  current: boolean;
}

export interface VaultLocation {
  dir: string;
  path: string;
  autosaved: boolean;
  candidates: VaultLocationCandidate[];
}

export interface UnlockResult {
  unlocked: boolean;
  address: string;
}

export interface WatchOnlyExport {
  network: string;
  account: number;
  active_index: number;
  range_lo: number;
  range_hi: number;
  roots: { change: number; index: number; owner: string }[];
  manifest_hex: string;
}

export interface CreateWalletResult {
  mnemonic: string;
  words: number;
  address: string;
}

export interface MineResult {
  height: number;
  owner: string;
  blocks: string[];
}

export interface ImportMnemonicResult {
  restored?: boolean;
  address?: string;
  status?: "awaiting_handoff" | "recovery_only";
  destination_id?: string;
  recovery_destination?: string;
  account?: number;
  receiver_request?: string;
  network?: string;
  warning?: string;
}

export interface HandoffAddressFloor {
  branch: number;
  index: number;
  cursor_floor: number;
}

export interface HandoffPreview {
  network: string;
  account: number;
  source_id: string;
  destination_id: string;
  receiver_verified: boolean;
  recovery_destination?: string;
  receive_addresses: number;
  change_addresses: number;
  address_floors: HandoffAddressFloor[];
  bound_leaves: number;
  frozen_branches: number;
  frozen_addresses: number;
  cached_payments: number;
  paid_invoices: number;
}

export interface HandoffStageResult {
  status: "staged";
  source_id: string;
  destination_id: string;
  transfer_id: string;
  blob_hex: string;
}

export interface RetiredHandoffPackage {
  source_id: string;
  destination_id: string;
  transfer_id: string;
  blob_hex: string;
  authority_hex: string;
}

export interface ActivateHandoffResult {
  status: "activated" | "already_active";
}

export interface RecoverySweepOutput {
  address: string;
  minimum_units: number;
}

export interface RecoveryRecordedPayment {
  leaf: number;
  txid: string;
  destinations: string[];
  expiry_height: number;
  status: string;
}

export interface RecoverySweepQuote {
  network: string;
  account: number;
  source: string;
  tip: number;
  tip_hash: string;
  expiry_height?: number;
  quote_id?: string;
  input_slots?: number[];
  inputs: string[];
  outputs: RecoverySweepOutput[];
  fee_ceiling_units: number;
  remaining_inputs: number;
  pending_inputs: number;
  known_recovery_leaves: number;
  account_recovery_observed: boolean;
  recorded_payments: RecoveryRecordedPayment[];
}
