// WalletClient: the only surface UI screens use to talk to walletd.
//
// Typed wrappers over transport.call() with no protocol logic, fixtures or transport knowledge.
// Method names and param/result shapes are the walletd JSON-RPC contract.

import type { RpcTransport } from "./transport";
import type {
  ActivateHandoffResult,
  AddressResult,
  BalanceResult,
  BridgePreview,
  BridgeResult,
  CoinEntry,
  CreateWalletResult,
  ConsolidationStatus,
  FeeEstimate,
  HandoffPreview,
  HandoffStageResult,
  HistoryEntry,
  ImportMnemonicResult,
  InvoiceResult,
  MaturingEntry,
  MineResult,
  MnemonicResult,
  Receipt,
  RecoverySweepQuote,
  RescanResult,
  RetiredHandoffPackage,
  SendResult,
  TxPreview,
  UnlockResult,
  VaultExport,
  VaultImport,
  VaultLocation,
  VaultStatus,
  WalletInfo,
  WatchOnlyExport,
} from "./types";

const U32_MAX = 0xffffffff;
const KB_P = 0x7f000001;
/** Encodes a uint32 chain id as a 48-byte little-endian Word in hex; throws if out of range. */
function chainIdToWord(id: number): string {
  if (!Number.isInteger(id) || id < 0 || id > U32_MAX)
    throw new Error(`chain id out of range (0..${U32_MAX}): ${id}`);
  const b = new Uint8Array(48);
  let v = id >>> 0;
  for (let i = 0; i < 4; i++) { b[i] = v & 0xff; v >>>= 8; }
  return Array.from(b, (x) => x.toString(16).padStart(2, "0")).join("");
}

/** Optional coin control, fee pinning, invoice salt and review pins for buildtx and send. */
export interface SpendOpts {
  salt?: string;
  coins?: string[];
  fee?: number;
  feeRate?: number;
  allowRecoveryRisk?: boolean;
  expectedTxid?: string;
}

/** Typed JSON-RPC client for walletd over an injected transport. */
export class WalletClient {
  constructor(private t: RpcTransport) {}

  get backendLabel(): string {
    return this.t.label;
  }
  get backendIsReal(): boolean {
    return this.t.isReal;
  }

  getaddress() {
    return this.t.call<AddressResult>("getaddress");
  }
  getnewaddress() {
    return this.t.call<AddressResult>("getnewaddress");
  }
  rotateaddress() {
    return this.t.call<AddressResult>("rotateaddress");
  }
  getbalance() {
    return this.t.call<BalanceResult>("getbalance");
  }
  listcoins() {
    return this.t.call<CoinEntry[]>("listcoins");
  }
  listmaturing() {
    return this.t.call<MaturingEntry[]>("listmaturing");
  }
  createinvoice(amount_units: number) {
    return this.t.call<InvoiceResult>("createinvoice", { amount: amount_units });
  }
  send(address: string, amount_units: number, opts: SpendOpts = {}) {
    const params: Record<string, unknown> = { address, amount: amount_units };
    if (opts.coins) params.coins = opts.coins;
    if (opts.fee != null) params.fee = opts.fee;
    if (opts.allowRecoveryRisk) params.allow_recovery_risk = true;
    if (opts.expectedTxid) params.expected_txid = opts.expectedTxid;
    if (opts.salt) params.salt = opts.salt;
    return this.t.call<SendResult>("send", params);
  }
  bridgelock(a_lock_units: number, chain_id: number, mint_selector: number, dest: string,
             opts: { changeTo?: string; preview?: boolean; expectedMintCommitment?: string } = {}) {
    // mint_selector is a canonical KoalaBear field element (< KB_P) encoded as u32 on the wire.
    if (!Number.isInteger(mint_selector) || mint_selector < 0 || mint_selector >= KB_P)
      throw new Error(`mint selector out of range (0..${KB_P - 1}): ${mint_selector}`);
    const params: Record<string, unknown> = {
      a_lock: a_lock_units,
      chain_id: chainIdToWord(chain_id),
      mint_selector,
      dest,
    };
    if (opts.changeTo) params.change_to = opts.changeTo;
    if (opts.preview) params.preview = true;
    if (opts.expectedMintCommitment) params.expected_mint_commitment = opts.expectedMintCommitment;
    return this.t.call<BridgeResult | BridgePreview>("bridgelock", params);
  }
  buildtx(address: string, amount_units: number, opts: SpendOpts = {}) {
    const params: Record<string, unknown> = { address, amount: amount_units };
    if (opts.coins) params.coins = opts.coins;
    if (opts.fee != null) params.fee = opts.fee;
    if (opts.feeRate != null) params.feeRate = opts.feeRate;
    if (opts.salt) params.salt = opts.salt;
    return this.t.call<TxPreview>("buildtx", params);
  }
  estimatefee(inputCount: number, outputCount: number, feeRate?: number) {
    const params: Record<string, unknown> = { inputCount, outputCount };
    if (feeRate != null) params.feeRate = feeRate;
    return this.t.call<FeeEstimate>("estimatefee", params);
  }

  generatemnemonic() {
    return this.t.call<MnemonicResult>("generatemnemonic");
  }
  rescan(restore = false) {
    return this.t.call<RescanResult>("rescan", restore ? { restore: true } : undefined);
  }
  decodeinvoice(uri: string) {
    return this.t.call<{ address: string; amount_units: number; salt: string }>("decodeinvoice", { uri });
  }
  listpending() {
    return this.t.call<{ txid: string; wire_bytes: number }[]>("listpending");
  }
  rebroadcast(txid?: string) {
    return this.t.call<{ txid: string; status: "resent" | "confirmed" | "pending" | "abandoned" | "expired" | "failed"; wire_bytes: number; error?: string }[]>(
      "rebroadcast",
      txid ? { txid } : undefined,
    );
  }
  gethistory() {
    return this.t.call<HistoryEntry[]>("gethistory");
  }
  getreceipt(txid: string) {
    return this.t.call<Receipt>("getreceipt", { txid });
  }
  consolidationstatus() {
    return this.t.call<ConsolidationStatus>("consolidationstatus");
  }
  consolidate() {
    return this.t.call<ConsolidationStatus>("consolidate");
  }
  getinfo() {
    return this.t.call<WalletInfo>("getinfo");
  }
  minetowallet(nblocks = 1) {
    return this.t.call<MineResult>("minetowallet", { nblocks });
  }
  walletunlock(passphrase: string) {
    return this.t.call<UnlockResult>("walletunlock", { passphrase });
  }
  walletlock() {
    return this.t.call<{ locked: boolean }>("walletlock");
  }
  exportwatchonly() {
    return this.t.call<WatchOnlyExport>("exportwatchonly");
  }
  createwallet(passphrase: string, words: 12 | 24 = 24) {
    return this.t.call<CreateWalletResult>("createwallet", { passphrase, words });
  }
  importmnemonic(
    mnemonic: string,
    passphrase: string,
    overwrite = false,
    soleDevice = false,
    opts?: { prepareHandoff?: boolean; recoveryDestination?: string },
  ) {
    const params: Record<string, unknown> = { mnemonic, passphrase };
    if (overwrite) params.overwrite = true;
    if (soleDevice) params.sole_device = true;
    if (opts?.prepareHandoff) params.prepare_handoff = true;
    if (opts?.recoveryDestination) params.recovery_destination = opts.recoveryDestination;
    return this.t.call<ImportMnemonicResult>("importmnemonic", params);
  }
  previewhandoff(destination_id: string, receiver_request?: string) {
    const params: Record<string, unknown> = { destination_id };
    if (receiver_request) params.receiver_request = receiver_request;
    return this.t.call<HandoffPreview>("previewhandoff", params);
  }
  stagehandoff(destination_id: string, receiver_request: string, transfer_id?: string) {
    const params: Record<string, unknown> = { destination_id, receiver_request };
    if (transfer_id) params.transfer_id = transfer_id;
    return this.t.call<HandoffStageResult>("stagehandoff", params);
  }
  retirehandoff(passphrase: string, destination_id: string, receiver_request: string, transfer_id: string) {
    return this.t.call<RetiredHandoffPackage>("retirehandoff", {
      passphrase,
      destination_id,
      receiver_request,
      transfer_id,
    });
  }
  activatehandoff(passphrase: string, handoff: RetiredHandoffPackage) {
    return this.t.call<ActivateHandoffResult>("activatehandoff", { passphrase, handoff });
  }
  previewrecoverysweep(source: string, destination: string, expected_quote_id?: string) {
    const params: Record<string, unknown> = { source, destination };
    if (expected_quote_id) params.expected_quote_id = expected_quote_id;
    return this.t.call<RecoverySweepQuote>("previewrecoverysweep", params);
  }
  noteactivity() {
    return this.t.call<{ locked: boolean; extended: boolean }>("noteactivity");
  }
  markbackupdone() {
    return this.t.call<{ backup_pending: boolean }>("markbackupdone");
  }
  exportmnemonic(passphrase: string) {
    return this.t.call<{ mnemonic: string; words: number }>("exportmnemonic", { passphrase });
  }

  vaultstatus() {
    return this.t.call<VaultStatus>("vaultstatus");
  }
  vaultexport() {
    return this.t.call<VaultExport>("vaultexport");
  }
  vaultimport(blob_hex: string) {
    return this.t.call<VaultImport>("vaultimport", { blob_hex });
  }
  vaultlocation() {
    return this.t.call<VaultLocation>("vaultlocation");
  }
  vaultsetlocation(dir: string, passphrase?: string) {
    return this.t.call<{ path: string; bindings: number }>("vaultsetlocation", { dir, passphrase });
  }
}
