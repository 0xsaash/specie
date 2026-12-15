// Parity guard between the C++ fee model and its TypeScript mirror.
// The UI's FEE_MODEL must match the consensus fee model, or the composer under- or over-quotes
// fees. This test reads fee_model.h and consts.h and asserts every scalar constant and the
// security-fee schedule equal the values exported by coinControlSend.ts.
import { describe, expect, it } from "vitest";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import {
  FEE_MODEL,
  HALVING_INTERVAL_BLOCKS,
  SEC_FEE_BPS_BY_EPOCH,
  SEC_FEE_BPS_TERMINAL,
} from "./coinControlSend";

const read = (rel: string) => readFileSync(fileURLToPath(new URL(rel, import.meta.url)), "utf8");
const feeH = read("../../../core/include/specie/wallet/fee_model.h");
const constsH = read("../../../core/include/specie/wallet/consts.h");

function cppInt(src: string, name: string): number {
  const m = src.match(new RegExp(`${name}\\s*=\\s*(\\d+)`));
  if (!m) throw new Error(`could not parse C++ constant ${name}`);
  return Number(m[1]);
}
function cppArray(src: string, name: string): number[] {
  const m = src.match(new RegExp(`${name}\\[\\]\\s*=\\s*\\{([^}]*)\\}`));
  if (!m) throw new Error(`could not parse C++ array ${name}`);
  return m[1].split(",").map((s) => Number(s.trim())).filter((n) => !Number.isNaN(n));
}

describe("fee-model C++<->TS parity (UI fee-mirror drift guard)", () => {
  it("scalar constants match fee_model.h / consts.h", () => {
    expect(FEE_MODEL.baseVbytes).toBe(cppInt(feeH, "FEE_BASE_VBYTES"));
    expect(FEE_MODEL.inputVbytes).toBe(cppInt(feeH, "FEE_INPUT_VBYTES"));
    expect(FEE_MODEL.outputVbytes).toBe(cppInt(feeH, "FEE_OUTPUT_VBYTES"));
    expect(FEE_MODEL.feeRate).toBe(cppInt(feeH, "FEE_RATE_DEFAULT"));
    expect(FEE_MODEL.feeFloor).toBe(cppInt(constsH, "F_FEE_UNITS"));
    expect(FEE_MODEL.dust).toBe(cppInt(constsH, "FLOOR_UNITS"));
    expect(HALVING_INTERVAL_BLOCKS).toBe(cppInt(feeH, "HALVING_INTERVAL_BLOCKS"));
  });

  it("the security-fee schedule matches", () => {
    expect([...SEC_FEE_BPS_BY_EPOCH]).toEqual(cppArray(feeH, "SEC_FEE_BPS_BY_EPOCH"));
    expect(SEC_FEE_BPS_TERMINAL).toBe(cppInt(feeH, "SEC_FEE_BPS_TERMINAL"));
  });
});
