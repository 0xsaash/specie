# Producer-body transaction count is capped at 0xFFFF by the C++ parsers but uncapped by the fold's Rust parser

**Severity**: Info
**Impact**: The node and the prover accept different sets of producer bodies: the Rust parser accepts bodies with more than 65,535 transactions and the C++ parsers reject them. Today the other validity rules make such bodies unreachable, so no block verdict differs; the agreement holds only because of those rules.
**Validation Status**: Plausible
**Location**: `node/src/node/producer_body.hpp:140-143`, `node/src/tx/transaction.cpp:653-657`, `prover/validity/src/tx_wire.rs:849-851` (`deserialize_producer_body_batch_v2`), `prover/validity/src/tx_wire.rs:419-423`
**Found by agent:** sub-property-auditor, batch = security-properties.md "Block body interpretation agreement" children (lines 53-56)
**Violates security property:** `security-properties.md#block-body-interpretation-agreement/exact-canonical-body-parse` (line 53): "both sides accept exactly the same producer bodies (... counts, bounds ...)"
**In scope of audit?** Yes

## Description
The C++ relayed-body parser (`DeserializeBlockBody`) and the C++ producer-body parser (`DeserializeProducerBody`) both reject `n_tx > 0xFFFF`. The node spec `BLOCK-BODY-WIRE-FORMAT.md` lists the same bound (`n_tx <= 0xFFFF`). The Rust producer-body decoder the fold runs (`deserialize_producer_body_batch_v2`) reads `n_tx` as a `u32` and loops with no bound, so the two accept sets differ.

Today no verdict can differ:
- Natively, every valid transaction has at least one input (`validate_inner` returns `MalformedNoInputs`, `node/consensus/ledger.hpp:342-343`). Every input carries a 7,192-byte signature that must verify.
- In the fold, `parse_block_body` limits real signatures to `n_real <= load_class <= 512` (`prove.rs:369-372`).
- Producer bodies reach the fold only as `SerializeProducerBody` of a body the node already parsed (`node_context.cpp:3831`).
- A 0-input, 0-output v1 transaction is 19 bytes, so 65,536 of them is about 1.25 MB, under `MAX_PAYLOAD` (33,488,896). The byte limit does not mask the difference. Only the tx-shape and validity rules do.

So the parse-level difference is masked by rules further downstream. The consensus spec (`def:bodygrammar`) names no `n_tx` bound. The node spec adds one, and only the C++ side enforces it.

## Attack Scenario and Steps
There is no attack on the current code. A fragile scenario:
1. A prover hands the fold a producer body with more than 65,535 empty transactions (`n_in = n_out = 0`). The fold parses it, and the empty transactions add no segments.
2. The node's parsers reject the same body, and so would its relayed equivalent. The node also rejects the empty transactions under `rule:validtx`.
3. If a later change accepted zero-input transactions on either side, or let the fold run without the node's parse in front of it (for example a daemon fed bodies by a third party), the two sides would disagree on whether the body is well-formed.

**Attack Requirements and Assumptions:**
- Requires the downstream masking rules to change, or a path where the fold parses bodies the node has not parsed. Neither exists today.

## Impact on Users
None today. Recorded as a hint-quality observation: sub-property A's claim that both sides accept the same producer bodies holds only through the tx-shape rules, not through the parsers themselves.

## Technical Details / Code Analysis
`node/src/node/producer_body.hpp` lines 138-150:
```cpp
  if (!need(4))
    return false;
  const uint32_t n_tx = get_u32(body.data() + off);
  off += 4;
  if (n_tx > 0xFFFF)
    return false;
```
`node/src/tx/transaction.cpp` lines 653-657:
```cpp
  uint32_t n = 0;
  if (!r.u32(n))
    return false;
  if (n > 0xFFFF)
    return false;
```
`prover/validity/src/tx_wire.rs` lines 849-851 (fold decoder, no bound):
```rust
    let n_tx = c.u32().ok()? as usize;
    let mut txs = Vec::new();
    for _ in 0..n_tx { txs.push(parse_tx(&mut c).ok()?); }
```

## Reproduction
None (no toolchain). Suggested unit test: build a producer body with `n_cb = 1`, `emission = amount`, `n_matured = 0`, `n_tx = 65,536` empty v1 transactions and no release section. Check that `specie::node::DeserializeProducerBody` returns false and `tx_wire::deserialize_producer_body_batch_v2` returns `Some`.

## Recommendations
Add `if n_tx > 0xFFFF { return None; }` to `deserialize_producer_body_batch_v2` (and to the legacy decoders), or state in the consensus spec that no `n_tx` bound exists and drop it from the C++ parsers. Add the boundary case to `conformance/parse_boundary_kats.json` so both codecs are pinned to the same answer.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
