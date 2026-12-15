#!/usr/bin/env python3
"""Generate formal/instances/RefChainChain130.lean from formal/kat/chain130_vectors.json.

The 131-block chain is DATA, so it is generated, exactly as `RefChainChainFixture.lean` and `RefChainTxSigData.lean`
are. One hand-transcribed header would be a transcription error nobody would see, and there are 131.

**NO ENCODING IS TRANSCRIBED HERE, AND THAT IS THE POINT.** Every byte field goes out as a `List Nat` of
BYTES and Lean builds the model header with `Specie.Block.PowHeaderRel.modelOfRaw`, which applies the corpus's OWN
`digestWord` (32-byte digests) and `wordOfRoot` (48-byte roots). A generator that packed limbs itself would
be a second, unchecked copy of those encodings — the shape that left `DOM_TREE` wrong for 101 commits.
Limbs appear only where production already works in field elements: the spend's owner, salt and digest.

Writes definitions only: no theorem, no claim. What the data MEANS is stated by whatever consumes it, so
this file cannot drift into asserting something.
"""
import json
import os
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
# the input is overridable so the SMOKE refusal below can actually be EXERCISED; without that the guard
# would only ever be asserted, and a guard nobody has seen fire is not a guard.
SRC = pathlib.Path(os.environ.get("CHAIN130_VECTORS", HERE / "chain130_vectors.json"))
# The emitted module namespace. The mainnet fixture is Specie.RefChainChain130; the regtest
# twin (depth 3, tip at 10) is Specie.RefChainRegtestChain — one generator, two chains,
# the same discipline as the F-variant generators.
NS = os.environ.get("CHAIN130_NS", "Specie.RefChainChain130")
V = json.loads(SRC.read_text())

# **A SMOKE FIXTURE MINES AGAINST A TRIVIAL TARGET: ITS WORK IS FAKE.** The producer writes one to its own
# path, which keeps the two apart as long as nobody copies one over the other. This refusal reads the
# fixture's own `smoke` FIELD instead, so the guard survives a rename.
if V.get("smoke") is not False:
    raise SystemExit(
        f"REFUSING {SRC}: smoke={V.get('smoke')!r}. Lean would be given headers whose proof of work is "
        "fake. Re-run prover/validity/tests/tier1_chain_produce.rs without SPECIE_FIXTURE_SMOKE."
    )
# the output is overridable too, so a CONTROL can generate a deliberately corrupted fixture to a
# temporary path without touching the one the lanes consume.
OUT = pathlib.Path(os.environ.get("CHAIN130_OUT", HERE.parent / "instances" / "RefChainChain130.lean"))


def nats(xs):
    return "[" + ", ".join(str(int(x)) for x in xs) + "]"


def hexbytes(h):
    """a hex string as a Lean `List Nat` of bytes — the length is NOT asserted here; `HeaderWF` is what
    says each field has its deployed length, and it is checked on the Lean side where it is consumed."""
    b = bytes.fromhex(h)
    return "[" + ", ".join(str(x) for x in b) + "]"


def raw_header(h):
    """one `Specie.Machines.PowSpec.RawHeader`, field for field in the structure's own order.

    **THE CONTINUATION LINES ARE INDENTED PAST THE FIRST FIELD, AND MUST BE.** Lean 4 parses a structure
    instance under `withPosition`: a field at a column LEFT of the first field ENDS the instance, and the
    next identifier is then reported as "unexpected; expected '}'". The corpus's own `rawOfBytes` literal
    aligns its fields, which is why that one compiles. Six spaces clears the `{ ` prefix of both the first
    record (after "  [ ") and every later one (after "    ").
    """
    i = "\n      "
    return (
        "{ nVersion := %d,%s"
        "hashPrev := %s,%s"
        "payloadRoot := %s,%s"
        "nTime := %d, nBits := %d, nNonce := %d,%s"
        "stateRoot := %s,%s"
        "rulesVersion := %d,%s"
        "extraNonce := %d,%s"
        "ringRoot := %s,%s"
        "executionRoot := %s,%s"
        "bridgeRoot := %s,%s"
        "baseFee := %d }"
        % (
            h["n_version"], i,
            hexbytes(h["hash_prev"]), i,
            hexbytes(h["payload_root"]), i,
            h["n_time"], h["n_bits"], h["n_nonce"], i,
            hexbytes(h["state_root"]), i,
            h["rules_version"], i,
            h["extra_nonce"], i,
            hexbytes(h["ring_root"]), i,
            hexbytes(h["execution_root"]), i,
            hexbytes(h["bridge_root"]), i,
            h["base_fee"],
        )
    )


# the witness must be over the tip's own digest and authorize the input's owner — the producer asserts
# both, and checking again here means a hand-edited JSON cannot reach Lean.
_wit = V["witness"]
assert _wit["seed"] == V["spend"]["digest"], "the witness is not over the tip's digest"
assert _wit["owner_root"] == V["spend"]["in_owner"], "the witness root is not the input's owner"
assert len(_wit["sigma"]) == 133 and len(_wit["auth"]) == 16, "unexpected signature shape"

HDRS = V["headers"]
TIP = int(V["tip_height"])
SP = V["spend"]

# the chain must be what it claims to be before a line of Lean is written: consecutive heights from 0, and
# each header's `hash_prev` the previous header's exported id. The producer asserts this too; checking it
# again here means a hand-edited JSON cannot reach Lean.
assert len(HDRS) == TIP + 1, f"expected {TIP + 1} headers, got {len(HDRS)}"
for i, h in enumerate(HDRS):
    assert int(h["height"]) == i, f"header {i} carries height {h['height']}"
assert HDRS[0]["hash_prev"] == "00" * 32, "genesis must link to the zero id"
for i in range(1, len(HDRS)):
    assert HDRS[i]["hash_prev"] == HDRS[i - 1]["id"], (
        f"header {i}'s hash_prev is not header {i - 1}'s id"
    )

L = []
w = L.append
w("/-")
w("**AUTO-GENERATED by formal/kat/gen_chain130.py from formal/kat/chain130_vectors.json — DO NOT EDIT.**")
w("")
w(f"A REAL chain of {len(HDRS)} blocks, heights 0 to {TIP}, every one mined at the ASERT anchor's")
w("difficulty and every transition executed, written by `prover/validity/tests/tier1_chain_produce.rs`.")
w("")
w("**WHY 131 AND NOT 3.** `RingModel.slotOf 7 ht = ht % 128` with `ringStepM` overwriting the slot it")
w("popped, so a coinbase deposited at height `h` is popped at `h + 128`; the block that pops it INSERTS")
w("it, while `ValidTx.inputs_exist` reads the state ENTERING the block. Block 1's coinbase therefore")
w(f"matures at height 129 and the earliest height that can SPEND it is {TIP}.")
w("")
w("**THE HEADERS ARE RAW, DELIBERATELY.** Each is a `Specie.Machines.PowSpec.RawHeader` of BYTES. The model header comes")
w("from `Specie.Block.PowHeaderRel.modelOfRaw`, which applies the corpus's own `digestWord` and `wordOfRoot` — so the")
w("limb encodings are never transcribed into a generator. `HeaderWF` says each field has its deployed")
w("length, and is discharged where this data is consumed, not asserted here.")
w("-/")
w("import Specie.Machines.PowSpec")
w("import Specie.Block.PowHeaderRel")
w("")
w("namespace " + NS)
w("")
w(f"/-- the tip: the height whose block carries the transaction -/")
w(f"def tipHeight : Int := {TIP}")
w(f"/-- how many headers this fixture carries, genesis included -/")
w(f"def chainLen : Nat := {len(HDRS)}")
w("")
w("/-! ### the raw headers, genesis first")
w("")
w("Indexed by HEIGHT: `rawAt i` is the header at height `i`. The list is built lowest-first and the")
w("`Chain` predicate wants newest-first, so whatever consumes this reverses it — stated there, where the")
w("direction is visible, rather than baked in here. -/")
w("")
w("def rawList : List Specie.Machines.PowSpec.RawHeader :=")
w("  [ " + ",\n    ".join(raw_header(h) for h in HDRS))
w("  ]")
w("")
w("/-- each header's exported identifier, at the same index — for comparing against `headerIdOf`, which")
w("    the corpus computes itself. These are PRODUCTION's values; the agreement is a claim made where")
w("    this is consumed. -/")
w("def idBytes : List (List Nat) :=")
w("  [ " + ",\n    ".join(hexbytes(h["id"]) for h in HDRS))
w("  ]")
w("")
w("/-! ### the three bodies that are read")
w("")
w("`ValidBlock` reads the PARENT's body (through `parent_body`, `parent_parses` and `base_fee`) and the")
w("block's own. ONE instance therefore needs two bodies; the instance at the tip's PARENT, which is what")
w("makes the tip's entering state DERIVED rather than asserted, needs its parent's as well — so three.")
w("No other ancestor's body is read by anything, so no other is here. -/")
w("")
# TIER 3 wants a `ValidBlock` at every height, and each one reads its own body and its parent's — so every
# body goes out, indexed by height. Genesis's is 17 bytes and carries NO coinbase output at all; it is the
# ANCHOR, never validated, reached only through height 1's `parent_*` fields.
assert len(V["bodies"]) == TIP + 1, f"expected {TIP + 1} bodies, got {len(V['bodies'])}"
assert V["bodies"][TIP - 2] == V["grandparent_body"], "bodies[128] is not the exported grandparent body"
assert V["bodies"][TIP - 1] == V["parent_body"], "bodies[129] is not the exported parent body"
assert V["bodies"][TIP] == V["tip_body"], "bodies[130] is not the exported tip body"
w("")
w("/-! ### EVERY body, by height — Tier 3 reads one per block plus its parent's -/")
w("")
w(f"/-- the {TIP + 1} bodies, indexed by height. Height 0's is the empty-body ANCHOR. -/")
w("def bodyBytesAt : Nat → List Nat")
for i, b in enumerate(V["bodies"]):
    w(f"  | {i} => " + hexbytes(b))
w("  | _ => []")
w("")
w("/-! ### the coinbase COMMITMENT of every height, so a per-height ring needs no `PZ` computation")
w("")
w("Index `h - 1` is height `h`; genesis has no coinbase and no entry. The producer ASSERTS that each of")
w("these is what the ring entering the tip holds at that height's slot, so the height-to-slot map is")
w("checked in Rust rather than reconstructed here. -/")
w("")
w("def cbCommitLimbsAt : Nat → List Nat")
for i, cw in enumerate(V["cb_commits"]):
    w(f"  | {i + 1} => " + nats(cw))
w("  | _ => []")
w("")
w(f"/-- the body at height {TIP - 2}, which the height-{TIP - 1} instance's `parent_*` fields read -/")
w("def grandparentBodyBytes : List Nat := " + hexbytes(V["grandparent_body"]))
w("")
w(f"/-- the body at height {TIP - 1}: its coinbase and its ONE matured insert -/")
w("def parentBodyBytes : List Nat := " + hexbytes(V["parent_body"]))
w("")
w(f"/-- the body at height {TIP}: its coinbase, its matured insert, and the transaction -/")
w("def tipBodyBytes : List Nat := " + hexbytes(V["tip_body"]))
w("")
w("/-! ### the coin the transaction spends, and the transaction's shape -/")
w("")
w(f"def inSlot : Nat := {int(SP['in_slot'])}")
w(f"def inAmount : Int := {int(SP['in_amount'])}")
w("def inOwnerLimbs : List Nat := " + nats(SP["in_owner"]))
w("def inSaltLimbs : List Nat := " + nats(SP["in_salt"]))
w("/-- the BURNED congestion fee, floor(b*vsize/VSIZE_REF), which at this 1-in/2-out shape is b -/")
w(f"def spendFee : Int := {int(SP['fee'])}")
w("/-- the security fee on the GROSS input, PAID TO THIS BLOCK'S COINBASE -/")
w(f"def spendSecFee : Int := {int(SP['sec_fee'])}")
w("/-- the signed ceiling, which production requires to cover BOTH fees -/")
w(f"def spendFeeMax : Int := {int(SP['fee_max'])}")
w(f"def spendExpiry : Int := {int(SP['expiry'])}")
w(f"def spendLeafIndex : Int := {int(SP['leaf_index'])}")
w("/-- production's own `tx_wire::dig` over the tip's transaction -/")
w("def spendDigestLimbs : List Nat := " + nats(SP["digest"]))
w("")
for k, o in enumerate(SP["outputs"]):
    w(f"def out{k}Amount : Int := {int(o['amount'])}")
    w(f"def out{k}OwnerLimbs : List Nat := " + nats(o["owner"]))
    w(f"def out{k}SaltLimbs : List Nat := " + nats(o["salt"]))
w("")
w("/-! ### the SIGNATURE WITNESS over the tip's transaction")
w("")
w("The components `Specie.Protocol.SigVerifyInst.SigWitness` needs that the WIRE carries: sigma, the key-pair seeds, the")
w("authentication path and the leaf index. `words` and `digits` are the MESSAGE expansion and are derived")
w("in Lean, not carried here. Written by `lean_txsig_export.rs`'s own shape, so `authorized` is discharged")
w("at the tip the same way it is for the reference transactions. -/")
w("")
_w = V["witness"]
w("def wOwnerRoot : List Nat := " + nats(_w["owner_root"]))
w("def wSeed : List Nat := " + nats(_w["seed"]))
w("def wLeaf : List Nat := " + nats(_w["leaf"]))
w(f"def wLeafIndex : Int := {int(_w['leaf_index'])}")
w("def wKp : List Nat := " + nats(_w["kp"]))
w("def wKpTree : List Nat := " + nats(_w["kp_tree"]))
w("def wDigits : List Int := " + nats(_w["digits"]))
w("def wWords : List Int := " + nats(_w["expansion_words"]))
w("def wSigma : List (List Nat) :=")
w("  [ " + ",\n    ".join(nats(x) for x in _w["sigma"]) + " ]")
w("def wAuth : List (List Nat) :=")
w("  [ " + ",\n    ".join(nats(x) for x in _w["auth"]) + " ]")
w("")
w("/-! ### the ring and the state ENTERING the tip")
w("")
w("The ring is all 128 slots, each the list of coinbase commitments that slot holds — after a full cycle")
w("every slot is occupied. The state holds exactly one coin: the one that matured at height 129. -/")
w("")
w("def ringSlots : List (List (List Nat)) :=")
w(
    "  [ "
    + ",\n    ".join(
        "[" + ", ".join(nats(c) for c in slot) + "]" for slot in V["ring_entering_tip"]
    )
)
w("  ]")
w("")
w("def stateEntering : List (Nat × List Nat) :=")
w(
    "  [ "
    + ",\n    ".join(f"({int(s)}, {nats(c)})" for s, c in V["state_entering_tip"])
    + " ]"
)
w("")
w("end " + NS)
w("")
OUT.write_text("\n".join(L))
print(f"wrote {OUT} ({len(HDRS)} raw headers, tip at height {TIP})")
