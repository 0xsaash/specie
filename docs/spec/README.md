# Specifications

- [Consensus specification](specie-data-structures-spec.pdf) ([TeX source](specie-data-structures-spec.tex))
- [Wallet specification](specie-wallet-spec.pdf) ([TeX source](specie-wallet-spec.tex))
- [Specification companion](SPEC-COMPANION.md): design rationale and a guide to verifying bridge releases on a destination chain (non-normative)
- [Style guide](SPEC-STYLE-GUIDE.md): editing conventions for the specifications

The consensus specification names its normative profiles and artifact bundle. The profile JSON files, generated TeX constants, and scripts that check them are kept here with the specifications. Run `ci/spec_lint.sh` and `ci/wallet_spec_lint.sh` from the repository root after changing them.
