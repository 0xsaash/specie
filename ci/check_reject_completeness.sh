#!/usr/bin/env bash
# Checks that every reject reason in the spec is classified by enforcement layer.
# A manifest maps each reject name in the spec section on reasons to a layer: native transaction
# or block validator, fold, node bridge state, registry, anchor, reserved or external.
# Native transaction and block rejects must also appear in conformance/consensus_constants.json,
# and every exported reject must be classified as such. Negative controls confirm the check
# fires on each defect class, so it cannot pass vacuously.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

python3 - "$ROOT" <<'PY'
import json, re, sys, os
root = sys.argv[1]
spec_path = os.path.join(root, "docs/spec/specie-data-structures-spec.tex")
cc_path   = os.path.join(root, "conformance/consensus_constants.json")

# ---- classification MANIFEST: every reject name -> enforcement layer (the single source of intent) ----
MANIFEST = {
    # EXPORTED_TX — native per-tx value validator (state_machine.rs REJECT_REASONS / consensus_constants.reject_reasons)
    **{n: "EXPORTED_TX" for n in [
        "MalformedNoInputs", "MalformedNoOutputs", "MalformedDuplicateInput", "BelowFloor", "UnknownInput",
        "ChainedSpendNotAllowed", "DoubleSpendInBatch", "DuplicateNewCommitment", "BadConservation",
        "AmountOverflow", "TooManyInputs", "TooManyOutputs", "FeeBelowMinimum", "FeeCeilingExceeded",
        "BadSignature", "CommitmentIsEmpty", "BridgeLockInvalidOutputs", "BridgeLockAmountOutOfRange",
        "BridgeLockChainIdMismatch", "BridgeLockReserveMismatch", "BridgeLockFieldsInV1",
        "BridgeLockMalformedCommitment", "UnsupportedTxVersion", "ExpiredTx", "BridgeRegisterInvalidOutputs",
        "BridgeLockUnregisteredChain",
        # A53 explicit placement (P1–P3)
        "IndexOutOfRange", "InputSlotMismatch", "InputSlotConsumed", "OutputSlotOccupied",
    ]},
    # EXPORTED_BLOCK — native block-level validator (BlockReject / consensus_constants.block_rejects)
    **{n: "EXPORTED_BLOCK" for n in [
        "CoinbaseWrongEmission", "CoinbaseBelowFloor", "CoinbaseDuplicateCommitment", "InputReusedInBlock",
        "TxInvalid", "CoinbaseBadSalt", "BaseFeeWrong", "ReleaseBeforeAggLag", "ReleaseAtRampHeight",
        # A53 explicit placement — body/placement rules
        "MaturedCountMismatch", "ExecRootMismatch", "BodyMalformed",
        "BridgeTxNotLast",
    ]},
    # FOLD — recursive aggregate / bridge-in release staging (verified in the proof, not a native reject enum)
    **{n: "FOLD" for n in [
        "AggregateInvalid", "AggregatePiMismatch", "AggregateTooLarge", "MissingAggregate", "BlockClassInvalid",
        "BridgeProofsOverLimit", "BridgeReleaseBadProof", "BridgeReleaseUnboundPI",
        "BridgeReleaseReplayedNullifier", "BridgeReleaseReserveUnderflow", "BridgeReleaseMalformed",
        "BridgeReleaseAmountOverflow", "BridgeReleaseAmountLimitExceeded", "BridgeReleaseBelowFee",
        "BridgeReleaseBadDerivedCoin", "BridgeReleaseInactivePool", "ParamMismatch", "Unregistered",
    ]},
    # NODE_BRIDGE_STATE — live registration lookup in the node's lock/release state transition.
    # The fold screen calls the corresponding diagnostic Unregistered; the spec maps it to NotRegistered.
    **{n: "NODE_BRIDGE_STATE" for n in ["NotRegistered"]},
    # REGISTRY — the op-5 registry-apply layer (apply_registrations / registration_kats)
    **{n: "REGISTRY" for n in [
        "BridgeRegisterMalformed", "BridgeRegisterEnvelopeViolation", "BridgeRegisterDuplicate",
        "BridgeRegisterFeeInsufficient",
    ]},
    # ANCHOR — anchor-advance / anchor-recovery layer
    **{n: "ANCHOR" for n in ["AnchorAdvanceInvalid", "BridgeAnchorRecoveryUnauthorized"]},
    # RESERVED — spec-reserved, unreachable (ordinal kept)
    **{n: "RESERVED" for n in ["BridgeChainIdOutOfRange"]},
    # EXTERNAL — node header validation, outside the vendored value validator. (BaseFeeWrong GRADUATED to
    # EXPORTED_BLOCK in B1ii: it is now a first-class block_rejects code, though still enforced node-connect-side.)
    **{n: "EXTERNAL" for n in []},
}

# ---- extract the spec reasons reject names (items and separate-diagnostic table) ----
lines = open(spec_path, encoding="utf-8").read().splitlines()
start = next(i for i, l in enumerate(lines) if r"\label{sec:reasons}" in l)
end = next((i for i in range(start + 1, len(lines)) if re.search(r"\\section\{", lines[i])), len(lines))
spec = set()
for l in lines[start:end]:
    s = l.strip()
    # Reserved separate diagnostics are in a table rather than an \item. Omitting that route made the
    # BridgeChainIdOutOfRange manifest row look phantom even though the spec lists it explicitly.
    table_name = re.search(r"Separate diagnostic\s*&\s*\\texttt\{([A-Za-z0-9]+)\}", s)
    if table_name:
        spec.add(table_name.group(1))
    if not s.startswith(r"\item"):
        continue
    head = s.split(":", 1)[0]  # subject part, before the description colon
    for m in re.findall(r"\\texttt\{([A-Za-z0-9]+)\}", head):
        if re.match(r"^[A-Z][a-z]", m):  # CamelCase reject shape (excludes ALL_CAPS constants)
            spec.add(m)
# BlockReject::None is ordinal zero / success, documented alongside the rejects but not itself a reject.
spec.discard("None")

cc = json.load(open(cc_path))
export_tx = {r["name"] for r in cc["reject_reasons"]} - {"None"}
export_blk = {r["name"] for r in cc["block_rejects"]} - {"None"}

def check(manifest, spec, export_tx, export_blk):
    fails = []
    # (1) every spec reject is classified
    for n in sorted(spec):
        if n not in manifest:
            fails.append(f"(1) spec reasons reject '{n}' is UNCLASSIFIED — add it to the MANIFEST with its enforcement layer")
    # (2) every manifest reject is documented in reasons
    for n in sorted(manifest):
        if n not in spec:
            fails.append(f"(2) manifest reject '{n}' ({manifest[n]}) is NOT in spec reasons — add it to the spec, or drop the phantom manifest entry")
    # (3) EXPORTED_TX/BLOCK rejects are actually in the export
    for n in sorted(manifest):
        if manifest[n] == "EXPORTED_TX" and n not in export_tx:
            fails.append(f"(3) '{n}' is classified EXPORTED_TX but MISSING from consensus_constants.reject_reasons")
        if manifest[n] == "EXPORTED_BLOCK" and n not in export_blk:
            fails.append(f"(3) '{n}' is classified EXPORTED_BLOCK but MISSING from consensus_constants.block_rejects")
    # (4) every export reject is classified EXPORTED in the manifest
    for n in sorted(export_tx):
        if manifest.get(n) != "EXPORTED_TX":
            fails.append(f"(4) export reject_reasons has '{n}' but the manifest does not classify it EXPORTED_TX")
    for n in sorted(export_blk):
        if manifest.get(n) != "EXPORTED_BLOCK":
            fails.append(f"(4) export block_rejects has '{n}' but the manifest does not classify it EXPORTED_BLOCK")
    return fails

fails = check(MANIFEST, spec, export_tx, export_blk)

# ---- NEGATIVE CONTROLS: the gate must FIRE on each defect class (else it is vacuous) ----
def must_fire(desc, mutate):
    m, sp, tx, bk = dict(MANIFEST), set(spec), set(export_tx), set(export_blk)
    m, sp, tx, bk = mutate(m, sp, tx, bk)
    if not check(m, sp, tx, bk):
        print(f"  NEGATIVE-CONTROL VACUOUS: {desc} did not trip the gate")
        return False
    return True

nc = True
# (1) an unclassified spec reject
nc &= must_fire("unclassified spec reject", lambda m, sp, tx, bk: (m, sp | {"ZZFakeReject"}, tx, bk))
# (3) an EXPORTED_TX reject removed from the export (the BridgeLockUnregisteredChain class)
nc &= must_fire("EXPORTED_TX reject dropped from reject_reasons",
                lambda m, sp, tx, bk: (m, sp, tx - {"BridgeLockUnregisteredChain"}, bk))
# (2) a manifest reject that vanished from the spec
nc &= must_fire("manifest reject not in reasons",
                lambda m, sp, tx, bk: (dict(m, ZZPhantom="FOLD"), sp, tx, bk))

if fails or not nc:
    print("REJECT-COMPLETENESS FAILED:")
    for f in fails:
        print("  " + f)
    if not nc:
        print("  (a negative control did not fire — the gate is vacuous; fix the check)")
    sys.exit(1)

by_class = {}
for n, c in MANIFEST.items():
    by_class.setdefault(c, 0)
    by_class[c] += 1
print("REJECT-COMPLETENESS: every spec reasons reject is classified; every native reject is exported ✓")
print("  spec reasons: %d rejects | classes: %s" % (
    len(spec), ", ".join(f"{k}={v}" for k, v in sorted(by_class.items()))))
print("  export: reject_reasons=%d, block_rejects=%d (all classified EXPORTED and documented in reasons)" % (
    len(export_tx), len(export_blk)))
print("  negative controls: all 3 defect classes tripped the gate ✓")
PY
