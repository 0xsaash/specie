# Formal documentation

The Lean model and proofs are in [`formal/Specie`](../Specie); [`../ARCHITECTURE.md`](../ARCHITECTURE.md)
describes their layout.

- [ValidBlock field map](validblock-field-map.md): what supplies each field of block and transaction
  validity in the top-level theorem, and what that theorem takes as input.
- [`ModPremises`](modpremises.md): the assumption that the circuit's gates hold, and the steps from a
  verified proof to it.
- [Reject coverage](reject-coverage.md): where each reject rule is enforced and what evidence supports it.
- [Bridge fold bindings](bridge-fold-bindings.md): the bridge conditions enforced by the fold rather
  than the AIR, with their checks and tests.
- [Circuit-change runbook](circuit-change-runbook.md): the checks to run, in order, after changing the
  circuit or the model.
- [NativeChecks inventory](nativechecks-inventory.md): each native assumption of the top-level theorem,
  where production enforces it, and its evidence.
- [Raw-witness inventory](raw-witness-inventory.md): which witness cells of the block AIR are
  constrained, and how the inventory test checks it.
- [INO lane map](ino-lane-map.md): which gates constrain each of the first 24 columns of the block AIR
  (generated).
