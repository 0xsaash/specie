#!/usr/bin/env python3
"""Emit Probe1.lean: time one `dig` on the smallest vector to get the per-digest cost.

Kept separate from gen_digkat.py because it is a measurement, not part of the result.
"""
import json
import pathlib

_CONF = json.loads((pathlib.Path(__file__).resolve().parents[2] / 'conformance' / 'consensus_constants.json').read_text())
REGFEE = _CONF['registration']['registration_fee_units']

HERE = pathlib.Path(__file__).resolve().parent
F = json.loads((HERE / "tx_fields.json").read_text())
def strip(name):
    return "\n".join(l for l in (HERE / name).read_text().split("\n")
                      if not l.startswith("import "))
PERMEVAL = strip("PermEval.lean") + "\n" + strip("DigEval.lean")

v = min((x for x in F["vectors"] if x["version"] == 1),
        key=lambda x: len(x["inputs"]) + len(x["outputs"]))

def wlit(limbs):
    return "(mkW [" + ", ".join(str(x) for x in limbs) + "])"

def coin(c):
    return "{{ amount := {}, owner := {}, salt := {} }}".format(c["amount"], wlit(c["owner"]), wlit(c["salt"]))

ins = ",\n    ".join("{{ coin := {}, slot := {}, sig := () }}".format(coin(x), x["idx"]) for x in v["inputs"])
outs = ",\n    ".join("{{ coin := {}, slot := {} }}".format(coin(x), x["idx"]) for x in v["outputs"])

parts = []

assert 'forkSchedule := [(0, 0)]'.count("(") == 1

parts.append("import Specie.Protocol.ValidBlock")
parts.append("import Specie.Machines.Poseidon2Spec")
parts.append("import Specie.Machines.FieldCollision")
parts.append("import Mathlib.Tactic")
parts.append(PERMEVAL)
parts.append("open Specie.Protocol Specie.Poseidon2 Specie.Machines.LockAuth Specie.PermEval Specie.DigEval")
parts.append("namespace Specie.Probe1")
parts.append("def mkW (xs : List Int) : Word := w (fun k => xs.getD k 0)")
parts.append("def limbs (x : Word) : List Int := [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11]")
parts.append("def Qk : Params := {")
parts.append("  DOM_DIGEST := {}, DOM_LAST_OUTPUT := 1279349588, DOM_BRIDGE_MINT := {}, DOM_CHAIN_ID := {},".format(
    F["dom_digest"], F["dom_bridge_mint"], F["dom_chain_id"]))
parts.append("""  netId := 1, forkSchedule := [(0, 0)], FLOOR := 21000, A_MAX := 4294967295, MAX_INPUTS := 32, MAX_OUTPUTS := 32, MAXCB := 2,
  CAPACITY := 1073741824, AGG_LAG := 0, REGISTRATION_FEE := """ + str(REGFEE) + """,
  DOM_REGISTRY := 0, DOM_NULLIFIER := 0, DOM_BRIDGE_ROOT := 0, DOM_BRIDGE_SALT := 0,
  F_FEE := 0, MAX_BLOCK_LOAD := 0, MAX_PAYLOAD := 0,
  FORMAT_VERSION := 1, ACCEPTED_RULES := [1], MAX_TARGET_NBITS := 0, FUTURE_BOUND := 0 }""")
parts.append("""def Hk : Prim := {
  P := PZM, txMessage := fun x => x,
  emission := fun _ => 0, realizedFee := fun _ _ => 0, secFee := fun _ _ => 0,
  vsize := fun _ _ _ => 0, baseFeeNext := fun _ _ _ => 0,
  blockLoad := fun _ _ _ _ _ _ => 0, blockCapacityLoad := fun _ _ _ _ _ _ _ => 0,
  asertNbits := fun _ _ _ => 0,
  treeRoot := fun _ => mkW [], coinbaseSalt := fun _ _ => mkW [], releaseSalt := fun _ => mkW [],
  payloadRoot := fun _ => mkW [], payloadLen := fun _ => 0, payloadBytes := fun _ => 0 }""")
parts.append("def tx : Tx Unit := {{\n  kind := Kind.spend,\n  feeMax := {},\n  expiry := {},\n  inputs := [\n    {}\n  ],\n  outputs := [\n    {}\n  ] }}".format(
    v["fee_max"], v["expiry_height"], ins, outs))
parts.append("""
def main : IO Unit := do
  let out ← IO.getStdout
  let t0 ← IO.monoMsNow
  IO.println "start"
  out.flush
  let got := digLimbs Qk 0 tx
  let t1 ← IO.monoMsNow
  IO.println s!"digA        +{t1 - t0}ms"
  IO.println s!"got  {got}"
  IO.println s!"want {WANT}"
  IO.println (if got == WANT then "ok    MATCH" else "FAIL  MISMATCH")
  out.flush

end Specie.Probe1

def main : IO Unit := Specie.Probe1.main
""".replace("WANT", "[" + ", ".join(str(x) for x in v["txid_limbs"]) + "]"))

(HERE / "Probe1.lean").write_text("\n".join(parts) + "\n")
print("wrote Probe1.lean for vector {} ({} in / {} out)".format(
    v["name"], len(v["inputs"]), len(v["outputs"])))
