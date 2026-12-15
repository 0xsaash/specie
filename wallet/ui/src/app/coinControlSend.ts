// Shared fee model and pure, RPC-free selection math behind manual coin control on Send.
// The C++ estimatefee/buildtx use the same constants (fee_model.h), so the client estimate matches
// the server. Fee tracks transaction size, and the ~7 KB signature dominates each input, so the fee
// scales with input count, not value.
//
//   vsize = baseVbytes + inputCount*inputVbytes + outputCount*outputVbytes
//   fee   = max(feeFloor, ceil(vsize * feeRate))
//
// All amounts are integer specie units (1 coin = 1e6 units).

export const FEE_MODEL = {
  baseVbytes: 19,
  inputVbytes: 7300,
  outputVbytes: 104,
  feeRate: 1,
  feeFloor: 2,
  dust: 21000,
} as const;

export const SEC_FEE_BPS_BY_EPOCH = [4, 4, 4, 4, 4, 4, 4, 12, 16, 18, 19] as const;
export const SEC_FEE_BPS_TERMINAL = 20;
export const HALVING_INTERVAL_BLOCKS = 210000;

/** Security-fee rate in basis points for an epoch; epochs past the table use the terminal rate. */
export function secFeeBps(epoch: number): number {
  return epoch > 10 ? SEC_FEE_BPS_TERMINAL : SEC_FEE_BPS_BY_EPOCH[epoch];
}
/** Maps a block height to its halving epoch. */
export function epochForHeight(height: number): number {
  return Math.floor(height / HALVING_INTERVAL_BLOCKS);
}
/** Security fee in units: floor(bps * total input value / 10000). */
export function secFeeUnits(sumIn: number, epoch: number): number {
  return Math.floor((secFeeBps(epoch) * sumIn) / 10000);
}
/** Security fee in units for the epoch containing the given height. */
export function secFeeAtHeight(sumIn: number, height: number): number {
  return secFeeUnits(sumIn, epochForHeight(height));
}

/** Estimated transaction size in virtual bytes for the given input and output counts. */
export function vsizeFor(inputCount: number, outputCount: number): number {
  return FEE_MODEL.baseVbytes + inputCount * FEE_MODEL.inputVbytes + outputCount * FEE_MODEL.outputVbytes;
}

/** Fee in units: the larger of the fee floor and the size times the fee rate, rounded up. */
export function feeFor(inputCount: number, outputCount: number, feeRate: number = FEE_MODEL.feeRate): number {
  return Math.max(FEE_MODEL.feeFloor, Math.ceil(vsizeFor(inputCount, outputCount) * feeRate));
}

/** Instant summary of a coin selection: totals, fee, security fee, change and coverage. */
export interface SelectionSummary {
  count: number;
  total: number;
  amount: number;
  fee: number;
  covers: boolean;
  change: number;
  secFee: number;
  dustChange: boolean;
  vsize: number;
}

/** Computes a SelectionSummary for the selected coins and target amount, assuming two outputs. */
export function selectionSummary(
  selected: { value: string }[],
  amountUnits: number,
  feeRate: number = FEE_MODEL.feeRate,
  tipHeight: number = 0,
): SelectionSummary {
  const count = selected.length;
  const total = selected.reduce((s, c) => s + Number(c.value), 0);
  const fee = feeFor(count, 2, feeRate);
  const secFee = secFeeAtHeight(total, tipHeight);
  const change = total - amountUnits - fee;
  return {
    count,
    total,
    amount: amountUnits,
    fee,
    secFee,
    covers: count > 0 && total >= amountUnits + fee + secFee,
    change,
    // Sub-floor change is rejected by buildtx rather than folded into the fee, so this flags a send
    // that will fail: add inputs or lower the amount.
    dustChange: change > 0 && change < FEE_MODEL.dust + secFee,
    vsize: vsizeFor(count, 2),
  };
}

const CODES = ["LOCKED", "INSUFFICIENT_SELECTION", "INSUFFICIENT_FUNDS", "COIN_NOT_SPENDABLE", "COIN_ALREADY_SPENT",
  "DUST_CHANGE", "INVALID_ADDRESS", "COIN_FROZEN", "COIN_SETTLING", "COIN_QUARANTINED", "RECOVERY_RISK_NOT_ARMED",
  "OWNER_EXHAUSTED", "NOTHING_TO_SWEEP"] as const;
/** Extracts a known coin-control error code from an RPC error message, if present. */
export function errorCode(message: string): (typeof CODES)[number] | undefined {
  return CODES.find((c) => message.includes(c));
}
