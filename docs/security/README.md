# Security

- [Security Properties](SECURITY-PROPERTIES.md) states the invariants and security assumptions implied by the consensus specification.
- [Reject reason channels](REJECT-REASON-CHANNELS.md) maps every consensus reject code to its enforcement point (`AIR`, `fold`, proof verification, `VK shape`, or `native`).
- [Bridge-in trust record](bridge-in-trust-record.md) documents the foreign-burn statement, naming trust boundary, verifier failure posture, and pinned acceptance vectors.
- [Anchor-conflict runbook](anchor-conflict-runbook.md) gives the operator procedure for investigating and resolving a Bitcoin-anchor conflict alert.
- [Soundness calculator](soundness-calc.py) reproduces the classical and post-quantum component soundness exponents for each proof layer.

For proof-verification designations, see the [verifier profile](../spec/verifier-profile.json). For formal-verification coverage, see the [ValidBlock field map](../../formal/docs/validblock-field-map.md) and [reject coverage record](../../formal/docs/reject-coverage.md). For KAT vector consumers, see the [KAT consumer map](../../conformance/KAT-CONSUMERS.md).
