// Fixture walletd: the dev backend behind DevTransport.
// It fabricates contract-shaped RPC responses so the UI runs standalone, with no node, no Tauri
// and no real cryptography. All data is fake and the UI badges it DEV. It is stateful: sending
// moves coins, history grows and addresses rotate. Method names and result shapes follow the
// real contract (wallet/walletd/src/wallet_rpc.cpp and rpc/types.ts).

import { feeFor, vsizeFor } from "../app/coinControlSend";

const UNITS = 1_000_000;
const FEE = 2;
const FLOOR = 100;
const MATURITY = 128;
const MAX_INPUTS = 4;

type Err = { __rpc_error: { code: number; message: string } };
const err = (code: number, message: string): Err => ({ __rpc_error: { code, message } });

let nonce = 0x1234_5678;
function fakeHex(n = 64): string {
  const c = "0123456789abcdef";
  let s = "";
  for (let i = 0; i < n; i++) {
    nonce = (nonce * 1103515245 + 12345) & 0x7fffffff;
    s += c[(nonce >> 16) & 15];
  }
  return s;
}

function stableTxid(s: string): string {
  const out: number[] = [];
  for (let k = 0; k < 32; k++) {
    let h = 0x811c9dc5 >>> 0;
    for (let i = 0; i < s.length; i++) { h = (h ^ (s.charCodeAt(i) + k)) >>> 0; h = (h * 0x01000193) >>> 0; }
    out.push(h & 0xff);
  }
  return out.map((b) => b.toString(16).padStart(2, "0")).join("");
}
function fakeBech(hrp: string): string {
  const cs = "qpzry9x8gf2tvdw0s3jn54khce6mua7l";
  let s = hrp + "1";
  for (let i = 0; i < 58; i++) {
    nonce = (nonce * 1103515245 + 12345) & 0x7fffffff;
    s += cs[(nonce >> 16) % cs.length];
  }
  return s;
}
function coinsStr(units: number): string {
  const whole = Math.floor(units / UNITS);
  const frac = units % UNITS;
  if (!frac) return String(whole);
  return `${whole}.${String(frac).padStart(6, "0").replace(/0+$/, "")}`;
}

const NETWORK = "regtest";
let tip = 128_400;

interface FCoin {
  amount: number;
  coinbase: boolean;
  height: number;
  commitment: string;
  spent: boolean;
  frozen?: boolean;
}

const ADDR = fakeBech("rspc");
const OWNER_ROOT = fakeHex(64);
let devAddr = ADDR;
let devAddrIndex = 0;
let vaultSynced = false;
let vaultDir = "~/.specie-demo-wallet";
// Guarded by import.meta.env.DEV so production bundles constant-fold the phrase away;
// a real-looking recovery phrase must not ship even as dead code.
/** Placeholder recovery phrase, present only in dev builds so it is not shipped in production. */
export const DEV_MNEMONIC = import.meta.env.DEV
  ? "ridge salute pioneer custom obey aware lecture stove gospel " +
    "ozone vivid lunar tribe abstract grant ocean velvet pioneer " +
    "axis rhythm canyon shrug method anchor"
  : "";

let coins: FCoin[] = [
  { amount: 50 * UNITS, coinbase: true, height: tip - 300, commitment: fakeHex(), spent: false },
  { amount: 50 * UNITS, coinbase: true, height: tip - 40, commitment: fakeHex(), spent: false },
  { amount: 12 * UNITS + 500_000, coinbase: false, height: tip - 900, commitment: fakeHex(), spent: false },
  { amount: 3 * UNITS, coinbase: false, height: tip - 12, commitment: fakeHex(), spent: false },
];

interface FHist {
  txid: string;
  direction: "in" | "out";
  amount_units: number;
  height: number;
  time: number;
  counterparty: string;
  receipt?: { vout: number; owner: string; salt: string; commitment: string };
  status?: string; kind?: string; depth?: number; expiry_height?: number; release_height?: number; in_mempool?: boolean; resendable?: boolean;
}
const DROPPED_TXID = fakeHex();
const history: FHist[] = [
  { txid: DROPPED_TXID, direction: "out", kind: "send", amount_units: 2 * UNITS, height: 0, time: 1_735_000_000, counterparty: fakeBech("rspc"),
    status: "dropped", expiry_height: tip + 1900, in_mempool: false, resendable: true },
  { txid: fakeHex(), direction: "out", kind: "send", amount_units: 3 * UNITS, height: tip - 40, time: 1_734_950_000, counterparty: fakeBech("rspc"),
    status: "settled", depth: 40, expiry_height: tip + 1800, resendable: false },
  { txid: fakeHex(), direction: "in", amount_units: 50 * UNITS, height: tip - 300, time: 1_734_900_000, counterparty: "coinbase", status: "settled", depth: 300 },
  { txid: fakeHex(), direction: "in", amount_units: 12 * UNITS + 500_000, height: tip - 900, time: 1_734_100_000, counterparty: fakeBech("rspc"), status: "settled", depth: 900 },
];
const pending = new Map<string, { amount: number; fee: number; to: string }>();

const mature = (c: FCoin) => !c.coinbase || tip - c.height >= MATURITY;
const unspentMature = () => coins.filter((c) => !c.spent && mature(c));
const unspentImmature = () => coins.filter((c) => !c.spent && !mature(c));

const errCode = (code: string, message: string): Err => err(-32010, `${code}: ${message}`);
const isErr = (x: unknown): x is Err => typeof x === "object" && x !== null && "__rpc_error" in x;
const validAddr = (to: string) => to.startsWith("rspc1") || to.startsWith("spc1") || to.startsWith("tspc1");

interface Plan {
  selected: FCoin[];
  total: number;
  fee: number;
  change: number;
  outputs: { address: string; amount: string; kind: "payment" | "change" }[];
  vsize: number;
  warnings: string[];
}
// Dev-only divergence: this folds sub-FLOOR change into the fee, while the real buildtx/send
// reject sub-FLOOR change.
function planSpend(params: Record<string, unknown>): Plan | Err {
  const to = String(params.address || "");
  if (!validAddr(to)) return errCode("INVALID_ADDRESS", "recipient malformed");
  const amount = Number(params.amount);
  if (!(amount >= FLOOR)) return err(-32602, "amount below FLOOR");

  let selected: FCoin[];
  if (Array.isArray(params.coins) && (params.coins as unknown[]).length) {
    selected = [];
    for (const id of params.coins as string[]) {
      const c = coins.find((x) => x.commitment === id);
      if (!c || c.spent) return errCode("COIN_ALREADY_SPENT", `coin not known/unspent: ${String(id).slice(0, 12)}…`);
      if (c.frozen || !mature(c)) return errCode("COIN_NOT_SPENDABLE", `coin maturing/frozen: ${String(id).slice(0, 12)}…`);
      selected.push(c);
    }
  } else {
    const avail = unspentMature().sort((a, b) => b.amount - a.amount);
    selected = [];
    let sum = 0;
    for (const c of avail) {
      selected.push(c);
      sum += c.amount;
      if (selected.length > MAX_INPUTS) break;
      if (sum >= amount + feeFor(selected.length, 2)) break;
    }
  }
  if (selected.length > MAX_INPUTS) return err(-32602, `selection exceeds MAX_INPUTS=${MAX_INPUTS}; consolidate first`);

  const total = selected.reduce((s, c) => s + c.amount, 0);
  let fee = params.fee != null ? Number(params.fee) : feeFor(selected.length, 2, params.feeRate != null ? Number(params.feeRate) : undefined);
  if (total < amount + fee) return errCode("INSUFFICIENT_SELECTION", `selected ${total} < amount+fee ${amount + fee} (short ${amount + fee - total})`);

  let change = total - amount - fee;
  const warnings: string[] = [];
  const outputs: Plan["outputs"] = [{ address: to, amount: String(amount), kind: "payment" }];
  if (change > 0 && change < FLOOR) {
    warnings.push("DUST_CHANGE");
    fee += change;
    change = 0;
  }
  if (change > 0) outputs.push({ address: ADDR, amount: String(change), kind: "change" });
  if (selected.length >= 3) warnings.push("MANY_INPUTS");
  return { selected, total, fee, change, outputs, vsize: vsizeFor(selected.length, outputs.length), warnings };
}

/** Handles one walletd RPC method against the fixture state, returning a result or an error object. */
export function fixtureCall(method: string, params: Record<string, unknown>): unknown {
  switch (method) {
    case "getinfo":
      return { network: NETWORK, node_endpoint: "127.0.0.1:18645 (DEV)", tip, backend: "DEV fixture", needs_setup: false, restore_tier: 0, vault_synced: vaultSynced,
               scanned_height: tip, syncing: false,
               node: { endpoint: "127.0.0.1:18645 (DEV)", loopback: true, known: true, ibd: false, blocks: tip, headers: tip, connections: 0, min_peers: 0, network_synced: true, chain: "regtest", expected_chain: "regtest", chain_mismatch: false,
                       trust: "Confirmations are reported by your node; this wallet verifies no proof-of-work. Treat a received payment as final only if the node is your own, fully synced and peered, or you have verified it independently (an explorer, or the reserve-verification page)." } };

    case "getaddress":
      return { address: devAddr, address_index: devAddrIndex, owner_root_hex: OWNER_ROOT, at_reserve: false };

    case "getnewaddress":
      return { address: devAddr, address_index: devAddrIndex, owner_root_hex: OWNER_ROOT };

    case "rotateaddress":
      devAddrIndex += 1;
      devAddr = fakeBech("rspc");
      return { address: devAddr, address_index: devAddrIndex, owner_root_hex: fakeHex(64) };

    case "exportwatchonly":
      return {
        network: NETWORK,
        account: 0,
        active_index: 0,
        range_lo: 0,
        range_hi: 65536,
        roots: [{ change: 0, index: 0, owner: OWNER_ROOT }],
        manifest_hex: fakeHex(160),
      };

    case "getbalance": {
      const confirmed = unspentMature().reduce((s, c) => s + c.amount, 0);
      const immature = unspentImmature().reduce((s, c) => s + c.amount, 0);
      return { confirmed_units: confirmed, available_units: confirmed, unlocking_units: 0, immature_units: immature, pending_out_units: 0, confirmed: coinsStr(confirmed), tip };
    }

    case "listcoins":
      return coins
        .filter((c) => !c.spent)
        .map((c) => {
          const status = c.frozen ? "in_flight" : mature(c) ? "spendable" : "maturing";
          return {
            amount_units: c.amount,
            commitment: c.commitment,
            coinbase: c.coinbase,
            height: c.height,
            maturity: c.coinbase ? Math.min(MATURITY, tip - c.height) : MATURITY,
            coinId: c.commitment,
            value: String(c.amount),
            address: ADDR,
            confirmations: Math.max(0, tip - c.height + 1),
            status,
            maturesAt: status === "maturing" ? c.height + MATURITY : undefined,
          };
        });

    case "estimatefee": {
      const inputCount = Number(params.inputCount) || 0;
      const outputCount = params.outputCount != null ? Number(params.outputCount) : 2;
      const feeRate = params.feeRate != null ? Number(params.feeRate) : undefined;
      return { vsize: vsizeFor(inputCount, outputCount), feeRate: feeRate ?? 1, fee: String(feeFor(inputCount, outputCount, feeRate)) };
    }

    case "buildtx": {
      const p = planSpend(params);
      if (isErr(p)) return p;
      return {
        inputs: p.selected.map((c) => ({ coinId: c.commitment, value: String(c.amount) })),
        outputs: p.outputs,
        selectedTotal: String(p.total),
        amount: String(Number(params.amount)),
        fee: String(p.fee),
        change: String(p.change),
        vsize: p.vsize,
        txidPreview: stableTxid(p.selected.map((c) => c.commitment).join(",") + "|" + Number(params.amount) + "|" + p.fee),
        rawHex: fakeHex(320),
        warnings: p.warnings,
      };
    }

    case "listmaturing":
      return unspentImmature().map((c) => ({
        amount_units: c.amount,
        maturity: tip - c.height,
        blocks_remaining: MATURITY - (tip - c.height),
      }));

    case "generatemnemonic":
      return {
        mnemonic: DEV_MNEMONIC,
        words: 24,
        note: "DEV-ONLY placeholder mnemonic — NOT secure, never use with real funds",
      };

    case "createwallet":
      return { mnemonic: DEV_MNEMONIC, words: Number(params.words) === 12 ? 12 : 24, address: ADDR };

    case "importmnemonic": {
      const m = String(params.mnemonic || "").trim().split(/\s+/);
      if (m.length !== 12 && m.length !== 24) return err(-8, "invalid recovery phrase (word count)");
      if (params.prepare_handoff) {
        if (params.overwrite || params.sole_device)
          return err(-8, "handoff preparation excludes overwrite and sole_device");
        return {
          status: "awaiting_handoff",
          destination_id: "dst-" + fakeHex(8),
          account: 0,
          receiver_request: fakeHex(64),
          network: "regtest",
        };
      }
      if (params.recovery_destination) {
        if (params.overwrite || params.sole_device || params.prepare_handoff)
          return err(-8, "disaster recovery excludes overwrite, sole_device and prepare_handoff");
        return {
          status: "recovery_only",
          recovery_destination: String(params.recovery_destination),
          account: 0,
          network: "regtest",
        };
      }
      const differentSeed = m.join(" ") !== DEV_MNEMONIC;
      if (differentSeed) {
        const parts: string[] = [];
        if (!params.overwrite)
          parts.push("IMPORT_OVERWRITE_NOT_ARMED: a different wallet already exists (DEV) — pass overwrite=true to replace it.");
        if (!params.sole_device)
          parts.push("SECOND_DEVICE_UNCONFIRMED: this would claim the whole signing tree — pass sole_device=true if this is your only device.");
        if (parts.length) return err(-32010, parts.join(" "));
      }
      return { restored: true, address: ADDR };
    }

    case "exportmnemonic":
      return { mnemonic: DEV_MNEMONIC, words: 24 };

    case "markbackupdone":
      return { backup_pending: false };

    case "walletunlock":
      return { unlocked: true };

    case "walletlock":
      return { locked: true };

    case "noteactivity":
      return { ok: true };

    case "vaultstatus": {
      const bound = coins.filter((c) => c.spent).length;
      return { bindings: bound, vault_key_ready: true, vault_key_fp: fakeHex(4), autosaved: true };
    }
    case "vaultexport": {
      const bound = coins.filter((c) => c.spent).length;
      const blob = fakeHex(120 + bound * 220);
      return { bindings: bound, blob_bytes: blob.length / 2, blob_hex: blob };
    }
    case "vaultimport": {
      const hex = String(params.blob_hex || "");
      if (!/^[0-9a-fA-F]*$/.test(hex) || hex.length < 2) return err(-8, "vault open failed (malformed blob)");
      vaultSynced = true;
      return { added: 0, bindings: coins.filter((c) => c.spent).length, conflicts: [], restore_tier: 1 };
    }
    case "vaultlocation":
      return {
        dir: vaultDir,
        path: `${vaultDir}/vault.bin`,
        autosaved: true,
        candidates: [
          { label: "iCloud Drive", dir: "~/Library/Mobile Documents/com~apple~CloudDocs", current: vaultDir === "~/Library/Mobile Documents/com~apple~CloudDocs" },
          { label: "Google Drive", dir: "~/Library/CloudStorage/GoogleDrive-you", current: vaultDir === "~/Library/CloudStorage/GoogleDrive-you" },
        ],
      };
    case "vaultsetlocation": {
      const dir = String(params.dir || "").trim();
      if (!dir) return err(-8, "not a directory");
      vaultDir = dir;
      return { path: `${dir}/vault.bin`, bindings: coins.filter((c) => c.spent).length };
    }

    case "previewhandoff": {
      const dest = String(params.destination_id || "").trim();
      if (!dest) return err(-8, "destination_id required");
      const req = params.receiver_request ? String(params.receiver_request).trim() : "";
      const bound = coins.filter((c) => c.spent).length;
      return {
        network: "regtest",
        account: 0,
        source_id: "src-dev-device",
        destination_id: dest,
        receiver_verified: req.length > 0,
        receive_addresses: 2,
        change_addresses: 1,
        address_floors: [{ branch: 0, index: 0, cursor_floor: bound }],
        bound_leaves: bound,
        frozen_branches: 0,
        frozen_addresses: 0,
        cached_payments: 0,
        paid_invoices: 0,
      };
    }
    case "stagehandoff": {
      const dest = String(params.destination_id || "").trim();
      const req = String(params.receiver_request || "").trim();
      if (!dest || !req) return err(-8, "destination_id and receiver_request required");
      return {
        status: "staged",
        source_id: "src-dev-device",
        destination_id: dest,
        transfer_id: params.transfer_id ? String(params.transfer_id) : fakeHex(64),
        blob_hex: fakeHex(128),
      };
    }
    case "retirehandoff": {
      const pw = String(params.passphrase || "");
      const dest = String(params.destination_id || "").trim();
      const tid = String(params.transfer_id || "").trim();
      if (!pw) return err(-14, "cannot authenticate the sealed wallet");
      if (!dest || !tid) return err(-8, "destination_id and transfer_id required");
      return {
        source_id: "src-dev-device",
        destination_id: dest,
        transfer_id: tid,
        blob_hex: fakeHex(128),
        authority_hex: fakeHex(64),
      };
    }
    case "activatehandoff": {
      const pw = String(params.passphrase || "");
      const h = params.handoff as Record<string, unknown> | undefined;
      if (!pw) return err(-14, "cannot authenticate the sealed wallet");
      if (!h || !h.transfer_id || !h.blob_hex || !h.authority_hex)
        return err(-8, "invalid handoff package");
      return { status: "activated" };
    }
    case "previewrecoverysweep": {
      const source = String(params.source || "").trim();
      const destination = String(params.destination || "").trim();
      if (!source || !destination) return err(-8, "Supply a wallet source address and a destination on this network");
      if (source === destination)
        return err(-8, "RECOVERY_DESTINATION_OWNED: choose a destination independent of the recovered seed");
      const live = unspentMature();
      const batch = live.slice(0, 4);
      const total = batch.reduce((s, c) => s + c.amount, 0);
      const fee = batch.length ? FEE : 0;
      const outAmt = Math.max(0, total - fee);
      return {
        network: "regtest",
        account: 0,
        source,
        tip,
        tip_hash: fakeHex(64),
        ...(batch.length ? { expiry_height: tip + 2016, quote_id: fakeHex(64), input_slots: batch.map((_, i) => i) } : {}),
        inputs: batch.map((c) => c.commitment),
        outputs: outAmt > 0 ? [{ address: destination, minimum_units: outAmt }] : [],
        fee_ceiling_units: fee,
        remaining_inputs: Math.max(0, live.length - batch.length),
        pending_inputs: 0,
        known_recovery_leaves: 0,
        account_recovery_observed: false,
        recorded_payments: [],
      };
    }

    case "rescan": {
      const MAT = 128;
      let bal = 0, imm = 0, n = 0;
      for (const c of coins) {
        if (c.spent) continue;
        const mature = !c.coinbase || tip - c.height >= MAT;
        if (mature) { bal += c.amount; n++; } else imm += c.amount;
      }
      return {
        spendable_coins: n,
        balance_units: bal,
        balance: (bal / UNITS).toString(),
        immature_units: imm,
        highest_receive_index: n > 0 ? 1 : -1,
        highest_change_index: -1,
        tip,
      };
    }

    case "createinvoice": {
      const amount = Number(params.amount);
      if (!(amount >= FLOOR)) return err(-32602, "amount below FLOOR");
      const salt = fakeHex(64);
      const commitment = fakeHex(64);
      const uri = `specie:${ADDR}?amount=${coinsStr(amount)}&salt=${salt}`;
      return { address: ADDR, amount_units: amount, salt, commitment, uri };
    }

    case "decodeinvoice": {
      const uri = String(params.uri || "");
      const m = uri.match(/^specie:([a-z0-9]+)(?:\?(.*))?$/i);
      if (!m) return err(-32602, "not a specie: URI");
      const q = new URLSearchParams(m[2] || "");
      const amtCoins = q.get("amount");
      return {
        address: m[1],
        amount_units: amtCoins ? Math.round(parseFloat(amtCoins) * UNITS) : 0,
        salt: q.get("salt") || "",
      };
    }

    case "send": {
      const p = planSpend(params);
      if (isErr(p)) return p;
      const amount = Number(params.amount);
      const to = String(params.address);
      if (params.expected_txid != null) {
        const got = stableTxid(p.selected.map((c) => c.commitment).join(",") + "|" + amount + "|" + p.fee);
        if (String(params.expected_txid) !== got)
          return errCode("TX_PREVIEW_MISMATCH", "wallet/chain state changed since review — re-review the payment");
      }
      p.selected.forEach((c) => (c.spent = true));
      if (p.change > 0) coins.push({ amount: p.change, coinbase: false, height: tip, commitment: fakeHex(), spent: false });
      const txid = fakeHex(64);
      pending.set(txid, { amount, fee: p.fee, to });
      history.unshift({ txid, direction: "out", amount_units: amount, height: tip, time: 1_735_500_000, counterparty: to, receipt: { vout: 0, owner: to, salt: fakeHex(64), commitment: fakeHex(64) } });
      return { txid, fee_units: p.fee, inputs: p.selected.length, outputs: p.outputs.length, signatures: p.selected.length, status: "accepted" };
    }

    case "bridgelock": {
      const aLock = Number(params.a_lock);
      const fee = 6626;
      const mcOf = (p: Record<string, unknown>) => {
        const base = `${p.chain_id ?? ""}:${p.mint_selector ?? ""}:${p.dest ?? ""}`.toLowerCase();
        let h = 2166136261 >>> 0, out = "";
        for (let i = 0; i < 96; i++) { h ^= base.charCodeAt(i % Math.max(1, base.length)) || i + 1; h = Math.imul(h, 16777619) >>> 0; out += (h & 15).toString(16); }
        return out;
      };
      const mc = mcOf(params);
      const c = coins.find((x) => !x.spent && x.amount >= aLock + fee);
      if (!c) return err(-6, "INSUFFICIENT_FUNDS: no single coin covers the lock + fee");
      const change = c.amount - aLock - fee;
      if (params.preview) {
        return { preview: true, mint_commitment: mc, locked_units: aLock, chain_id: String(params.chain_id ?? ""), mint_selector: Number(params.mint_selector ?? 0), fee_units: fee, change_units: change, inputs: 1, outputs: change > 0 ? 1 : 0, nonce: fakeHex(96) };
      }
      if (params.expected_mint_commitment && String(params.expected_mint_commitment).toLowerCase() !== mc)
        return err(-8, "BRIDGE_PREVIEW_MISMATCH: the lock's mint_commitment changed since review — re-review before locking");
      c.spent = true;
      if (change > 0) coins.push({ amount: change, coinbase: false, height: tip, commitment: fakeHex(), spent: false });
      const txid = fakeHex(64);
      history.unshift({ txid, direction: "out", amount_units: aLock, height: tip, time: 1_735_500_000, counterparty: "bridge lock" });
      return { txid, mint_commitment: mc, locked_units: aLock, chain_id: String(params.chain_id ?? ""), fee_units: fee, inputs: 1, outputs: change > 0 ? 1 : 0, status: "broadcast to node (DEV)" };
    }

    case "bumpfee":
      return err(-32601, "bumpfee is disabled: RBF would disclose a one-time key (theft); CPFP is unsupported (non-chaining mempool). Use rebroadcast to replay unchanged.");

    case "gethistory":
      return history.map((h) => ({ txid: h.txid, direction: h.direction, amount_units: h.amount_units, height: h.height, time: h.time, counterparty: h.counterparty,
        status: h.status, kind: h.kind, depth: h.depth, expiry_height: h.expiry_height, release_height: h.release_height, in_mempool: h.in_mempool, resendable: h.resendable }));

    case "getreceipt": {
      const txid = String(params.txid || "");
      const h = history.find((x) => x.txid === txid);
      if (!h || !h.receipt) return err(-32602, "no receipt for txid (received/coinbase have no opening to export)");
      return { txid, vout: h.receipt.vout, amount_units: h.amount_units, owner: h.receipt.owner, salt: h.receipt.salt, commitment: h.receipt.commitment };
    }

    case "consolidationstatus":
    case "consolidate": {
      let live = unspentMature();
      let n = live.length;
      let rounds = 0;
      let txs = 0;
      while (n > 1) {
        const batches = Math.floor(n / 4) + (n % 4 >= 2 ? 1 : 0);
        const carried = n % 4 === 1 ? 1 : 0;
        txs += batches;
        n = batches + carried;
        rounds++;
        if (rounds > 12) break;
      }
      if (method === "consolidate" && live.length > 1) {
        const sum = live.reduce((s, c) => s + c.amount, 0) - txs * FEE;
        live.forEach((c) => (c.spent = true));
        coins.push({ amount: sum, coinbase: false, height: tip, commitment: fakeHex(), spent: false });
      }
      return { coin_count: unspentMature().length, rounds, txs, total_fee_units: txs * FEE, projected_coin_count: 1 };
    }

    case "listpending":
      return history.filter((h) => h.direction === "out" && h.resendable).map((h) => ({ txid: h.txid, wire_bytes: 7527 }));
    case "rebroadcast": {
      const want = params.txid ? String(params.txid) : undefined;
      const rows = history.filter((h) => h.direction === "out" && h.resendable && (!want || h.txid === want));
      for (const h of rows) { h.status = "pending"; h.in_mempool = true; }
      return rows.map((h) => ({ txid: h.txid, status: "resent", wire_bytes: 7527 }));
    }

    default:
      return err(-32601, `method not found: ${method}`);
  }
}
