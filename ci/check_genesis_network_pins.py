#!/usr/bin/env python3
"""Check that the fold circuit's genesis pins agree with the node's chain parameters.

For testnet and regtest, the genesis hash in the node's chainparams (display byte order) must be the
byte-reverse of the genesis ID pinned in the fold network pins, and the fold network table must
reference that pin. Mainnet must still be unlaunched (no pin). Unless --source-only is given, the
baked aggregate KAT vectors must also carry the same live genesis ID.

Usage: check_genesis_network_pins.py [--source-only]
"""


from pathlib import Path
import json
import re
import sys


ROOT = Path(__file__).resolve().parent.parent
NODE = ROOT / "node/src/chainstate/chainparams.cpp"
FOLD = ROOT / "prover/fold/specie-fold/src/network_pins.rs"


def one(pattern: str, source: str, label: str) -> str:
    """Returns the single regex match in source, or raises if there are zero or several."""
    hits = re.findall(pattern, source, flags=re.MULTILINE)
    if len(hits) != 1:
        raise ValueError(f"{label}: expected one source definition, found {len(hits)}")
    return hits[0]


def check(source_only: bool = False) -> None:
    """Verifies node, fold source and (unless source_only) baked KAT genesis pins agree."""
    node = NODE.read_text()
    fold = FOLD.read_text()
    table = one(
        r'pub fn genesis_network_table\(\) -> Vec<\(Network, Option<&\x27static str>\)>\s*\{\s*vec!\[(?s:(.*?))\]\s*\}',
        fold,
        "fold genesis-network table",
    )
    pins: dict[str, str] = {}
    for network in ("TESTNET", "REGTEST"):
        display = one(
            rf'^static constexpr uint256 {network}_GENESIS_HASH\{{\s*"([0-9a-f]{{64}})"\s*\}};',
            node,
            f"node {network} genesis",
        )
        pin = one(
            rf'^pub const {network}_GENESIS_ID_HEX: &str = "([0-9a-f]{{64}})";',
            fold,
            f"fold {network} genesis pin",
        )
        expected = bytes.fromhex(display)[::-1].hex()
        if pin != expected:
            raise ValueError(
                f"{network}: fold pins {pin}, but node chainparams require {expected} "
                f"(reverse of display hash {display})"
            )
        table_row = rf'\(Network::{network.title()},\s*Some\({network}_GENESIS_ID_HEX\)\)'
        one(table_row, table, f"fold {network} table row")
        pins[network] = pin
        print(f"  {network.lower()}: node genesis == fold base-step pin {pin[:16]}…")
    one(r'\(Network::Mainnet,\s*None\)', table, "unlaunched mainnet table row")
    if source_only:
        print("genesis network pins: source-only GREEN (artifact comparison omitted)")
        return
    for network, rel in (
        ("TESTNET", "conformance/mainnet/aggregate_kats/vectors.json"),
        ("REGTEST", "conformance/regtest/aggregate_kats/vectors.json"),
    ):
        vector = json.loads((ROOT / rel).read_text())
        if vector.get("live_genesis_id_hex") != pins[network]:
            raise ValueError(
                f"{rel}: live_genesis_id_hex does not match the {network.lower()} "
                "fold source/node genesis; regenerate the VK and aggregate KATs"
            )
        if vector.get("genesis_id_hex") != pins["REGTEST"]:
            raise ValueError(f"{rel}: base fixture genesis ID does not match the regtest pin")
        print(f"  {network.lower()}: aggregate KAT genesis matches the live pin")
    print("genesis network pins: GREEN (node, fold circuit source, and baked fixtures agree)")


if __name__ == "__main__":
    try:
        if sys.argv[1:] not in ([], ["--source-only"]):
            raise ValueError("usage: check_genesis_network_pins.py [--source-only]")
        check(source_only=sys.argv[1:] == ["--source-only"])
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        print(f"genesis network pins: FAILED: {exc}", file=sys.stderr)
        raise SystemExit(1)
