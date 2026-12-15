# Security policy

## Reporting a vulnerability

Do not report security problems in public issues, pull requests or discussions.

Report them privately through GitHub: open the repository's **Security** tab and choose **Report a
vulnerability**. Include what is affected, how to reproduce it, and the impact you expect.

You will get an acknowledgement, and we will work with you on a fix and on the timing of any
disclosure.

## Scope

Reports are especially welcome for:

- consensus rules: anything that lets an invalid block or transaction be accepted, a valid one be
  rejected, or two nodes disagree;
- the proof system: anything that lets a proof verify for an invalid state, or breaks the soundness
  assumptions in [the soundness analysis](docs/papers/specie-soundness-analysis.pdf);
- one-time signatures: anything that can make the wallet sign two messages with the same leaf;
- the bridge: anything that lets value be minted or released without a matching lock;
- remote denial of service against the node.
