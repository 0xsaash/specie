# Relayed block-body format

This document describes the byte format accepted by the node's [relayed-body codec](../src/tx/transaction.cpp) and the items used to compute `payloadRoot`. The [consensus specification](../../docs/spec/specie-data-structures-spec.tex) defines block validity, placement, release sections and the payload commitment. The [producer body](../src/node/producer_body.hpp) sent to the fold is a different framing: it begins with an emission value and uses self-delimiting transactions.

## Byte layout

`u32` and `u64` values are little-endian. A Word is 48 bytes: 12 canonical KoalaBear limbs, each encoded as a little-endian `u32`.

```text
u8  n_cb                               1..MAX_OUTPUTS at parse (1..MAXCB at connect)
n_cb × (u64 amount | Word owner)       coinbase outputs; salts are derived
u32 n_matured                          mandatory, including when zero (<= MAXCB)
n_matured × u32 slot                   destination slots for popped coinbase outputs (< CAPACITY)
u32 n_tx                               (<= 0xFFFF)
n_tx × (u32 tx_len | tx_len bytes)     exact canonical transaction wire bytes
if releases are present:
    u32 n_releases                     1..=MAX_BRIDGE_PROOFS (32)
    n_releases × (Word chain_id | u64 gross | Word dest_owner | Word nf | u32 slot)
    u32 n_batches                      1..=MAX_RELEASE_BATCHES (4)
    n_batches × (u32 b_cnt | u32 proof_len | proof | u32 vk_len | vk | 5 × Word params)
                                       with 1 <= b_cnt <= 32 and sum(b_cnt) == n_releases
```

Every body starts with its coinbase. The matured-slot section follows the coinbase and precedes the transaction count. Input and output placement slots are inline inside each transaction's wire bytes; the release slot follows its statement fields. Release and batch-witness sections are both absent when there is no release. A present zero-count release section, a missing or empty batch-witness section, `n_batches > 4`, `b_cnt == 0`, or `sum(b_cnt) != n_releases` fails decoding. The body has no trailing bytes.

Genesis has no body. It is installed as a fixed anchor and identified by its hard-coded hash; its body is an empty byte buffer, and the rules in this document do not apply to it.

## Decode and validity boundaries

The codec parses 1–32 (`MAX_OUTPUTS`) coinbase outputs, checks each amount against `A_MAX` and each owner Word for canonical form (`< P`). Block validity further limits coinbase outputs to `MAXCB = 2`.

At parse time, `n_matured <= MAXCB`, each slot is below `CAPACITY`, `n_tx <= 0xFFFF`, each transaction length fits the remaining bytes and each transaction decodes at exactly that length. The matured count must also equal the count popped from the parent ring at connect time. For releases, `1 <= n_releases <= MAX_BRIDGE_PROOFS (32)`, each `gross <= MAX_RELEASE_AMOUNT (1,000,000,000)`, each slot is below `CAPACITY`, `1 <= n_batches <= MAX_RELEASE_BATCHES (4)`, each `1 <= b_cnt <= 32`, `sum(b_cnt) == n_releases`, and each batch proof (`<= 512 KiB`) and verifier key (`<= 256 KiB`) is length-bounded before allocation. Word canonicality is checked on all decoded fields. These checks are implemented in [`DeserializeBlockBody`](../src/tx/transaction.cpp); parent-relative validity and state application happen later.

## `payloadRoot` item projection

[`ComputePayloadRoot`](../src/ledger/payload_root.cpp) applies the specification's RFC 6962 Merkle Tree Hash to these items, in wire order:

1. The coinbase item: `n_cb` followed by its output records.
2. The matured item: the matured-slot section's exact bytes, `n_matured` followed by each slot, all little-endian `u32`. It is always present; an empty section gives the 4-byte item `00000000`.
3. Each transaction's full canonical wire bytes. Its outer `tx_len` prefix is excluded.
4. Each release item: its 156-byte statement (`chain_id | gross | dest_owner | nf | slot`), followed by `SHA256` of the encoding of the batch witness that covers it (`b_cnt | proof_len | proof | vk_len | vk | 5 × Word params`). Each release item is 188 bytes; the releases of one batch carry the same digest.

The matured section is one item, so its count and its slots are bound together: a body with an altered matured section has a different `payloadRoot` and therefore a different block hash. The transaction count, the release and batch-witness section counts and the outer transaction length prefixes are not items; they still affect parsing and validity. With no items, as for genesis, the payload root is `SHA256` of the empty byte string. The header's `payloadRoot` must equal the root recomputed from the decoded body.

## Checks

The node has decode cases in [`body_parse_boundary_tests.cpp`](../test/unit/tx/body_parse_boundary_tests.cpp) and [`block_release_codec_tests.cpp`](../test/unit/tx/block_release_codec_tests.cpp). [`payload_body_vector_tests.cpp`](../test/unit/consensus/payload_body_vector_tests.cpp) checks the payload items against the shared payload vectors, and [`check_payload.cpp`](../test/consensus/reference/check_payload.cpp) checks the C++ payload computation.
