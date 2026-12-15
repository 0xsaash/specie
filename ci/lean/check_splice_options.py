#!/usr/bin/env python3
"""Check option compatibility when a RefChain lane splices Lean files into one assembly.

The first source sets the assembly options. Every later source's numeric option must be no higher
than the first source's value; other options must match exactly or have a named entry in
ACKNOWLEDGED. Imports are moved to the assembly head.

Usage: check_splice_options.py [lane.sh ...] [--selftest]
"""

import glob
import pathlib
import re
import sys

OPT_RE = re.compile(r"^set_option\s+(\S+)\s+(\S+)", re.M)
SOURCES_RE = re.compile(r"^SOURCES=\((.*?)^\)", re.M | re.S)

ACKNOWLEDGED = {
    ("validate_refchain_tip.sh", "autoImplicit"): (
        "The five formal/kat evaluators set `autoImplicit false`; the tip assembly runs with Lean's "
        "default instead, so an unbound identifier in a signature auto-binds here where it is an error "
        "in validate_refchain_tx. Removing this entry means adding the option to the head, which has never "
        "elaborated under it — do that behind an elaboration-only run, not inside a 7-hour lane."),
    ("validate_refchain_tip_two_coinbase_outputs.sh", "autoImplicit"): (
        "The same assembly as validate_refchain_tip.sh: this lane splices the baseline SOURCES verbatim (it asserts "
        "the two SOURCES arrays are identical), so it inherits the same dropped `autoImplicit false`. The two-coinbase-outputs variant "
        "files are spliced after them under the same default. Whatever resolves the baseline entry resolves this one."),
    ("validate_refchain_tip_three_output_spend.sh", "autoImplicit"): (
        "The same assembly as validate_refchain_tip.sh, exactly as for validate_refchain_tip_two_coinbase_outputs.sh: this lane splices the baseline SOURCES verbatim (it asserts "
        "the two SOURCES arrays are identical), so it inherits the same dropped `autoImplicit false`. The three-output-spend files are spliced after them under "
        "the same default. Whatever resolves the baseline entry resolves this one."),
    ("validate_refchain_tip_register.sh", "autoImplicit"): (
        "The same assembly as validate_refchain_tip.sh: this lane splices the baseline SOURCES verbatim (it asserts "
        "the two SOURCES arrays are identical), so it inherits the same dropped autoImplicit option. The register variant "
        "files are spliced after them under the same default. Whatever resolves the baseline entry resolves this one."),
    ("validate_refchain_tip_two_matured_coins.sh", "autoImplicit"): (
        "The same assembly as validate_refchain_tip.sh, exactly as for validate_refchain_tip_two_coinbase_outputs.sh, except that the prefix-dependent baseline files are replaced by their two-matured-coins twins "
        "(this lane asserts that its SOURCES array is the baseline lane's with exactly those replacements), so it inherits the same dropped autoImplicit option from the "
        "kat evaluators it splices verbatim. Whatever resolves the baseline entry resolves this one."),
    ("validate_refchain_tip_lock.sh", "autoImplicit"): (
        "The same assembly as validate_refchain_tip.sh: this lane splices the baseline SOURCES verbatim (it asserts "
        "the two SOURCES arrays are identical), so it inherits the same dropped autoImplicit option. The lock variant "
        "files are spliced after them under the same default. Whatever resolves the baseline entry resolves this one."),
    ("validate_refchain_tip_release.sh", "autoImplicit"): (
        "The same assembly as validate_refchain_tip.sh: this lane splices the baseline SOURCES verbatim (it asserts "
        "the two SOURCES arrays are identical), so it inherits the same dropped autoImplicit option. The release variant "
        "files are spliced after them under the same default. Whatever resolves the baseline entry resolves this one."),
}


def options(path):
    """Return {name: value} for the top-level `set_option` lines of a Lean file, or None if unreadable."""
    try:
        text = pathlib.Path(path).read_text(encoding="utf-8", errors="replace")
    except OSError:
        return None
    return dict(OPT_RE.findall(text))


def implied(head, name, value):
    """Tell whether the head's setting makes the source's setting redundant."""
    hv = head.get(name)
    if hv is None:
        return False
    if value.isdigit() and hv.isdigit():
        return int(hv) >= int(value)
    return hv == value


def check(lane):
    """Return (option rows, failures) for one lane script."""
    base = pathlib.Path(lane).name
    text = pathlib.Path(lane).read_text(encoding="utf-8", errors="replace")
    m = SOURCES_RE.search(text)
    if not m:
        return [], [f"{base}: no SOURCES=( … ) array — this check cannot see what it splices"]

    srcs = [w for w in m.group(1).split() if w.endswith(".lean")]
    if not srcs:
        return [], [f"{base}: SOURCES is empty"]

    if "cat \"$f\" > \"$out\"" not in text:
        return [], [f"{base}: the head no longer appears to be spliced whole — re-read build_splice, "
                    f"because this check's premise is that SOURCES[0]'s options govern the assembly"]

    head_opts = options(srcs[0])
    if head_opts is None:
        return [], [f"{base}: head source {srcs[0]} cannot be read"]

    rows, failures = [], []
    for s in srcs[1:]:
        o = options(s)
        if o is None:
            failures.append(f"{base}: spliced source {s} cannot be read")
            continue
        for name, value in o.items():
            if implied(head_opts, name, value):
                rows.append((s, name, value, "implied by the head"))
            elif (base, name) in ACKNOWLEDGED:
                rows.append((s, name, value, "ACKNOWLEDGED"))
            else:
                failures.append(
                    f"{base}: {s} sets `{name} {value}`, the head does not imply it "
                    f"(head: {head_opts.get(name, 'unset')}), and it is not acknowledged — the strip "
                    f"would change how the assembly elaborates with no record")
    return rows, failures


def main() -> int:
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    lanes = args or sorted(glob.glob("ci/lean/validate_refchain_tip*.sh"))
    if not lanes:
        print("FAIL  no lane scripts given or found — run from the repository root")
        return 1

    all_fail, nimpl, nack = [], 0, 0
    for lane in lanes:
        rows, failures = check(lane)
        all_fail += failures
        base = pathlib.Path(lane).name
        print(f"  {base}: {len(rows)} option(s) on spliced sources")
        for s, name, value, why in rows:
            if why == "ACKNOWLEDGED":
                nack += 1
                print(f"    ACK  {pathlib.Path(s).stem:16} {name} {value}")
            else:
                nimpl += 1
        print(f"    {nimpl} implied by the head, {nack} acknowledged")
        for key, reason in ACKNOWLEDGED.items():
            if key[0] == base:
                print(f"    why {key[1]}: {' '.join(reason.split())[:96]}…")

    if "--selftest" in sys.argv:
        print()
        head = {"maxHeartbeats": "4000000", "linter.unusedVariables": "false"}
        cases = [("maxHeartbeats", "1000000", True), ("maxHeartbeats", "8000000", False),
                 ("linter.unusedVariables", "false", True), ("linter.unusedVariables", "true", False),
                 ("autoImplicit", "false", False)]
        for name, value, want in cases:
            got = implied(head, name, value)
            if got != want:
                print(f"  FAIL  selftest: implied({name} {value}) = {got}, expected {want}")
                return 1
        print(f"  ok    selftest: {len(cases)} implication cases, both directions")
        if not ACKNOWLEDGED:
            print("  FAIL  selftest: nothing acknowledged, so the acknowledgement arm never runs")
            return 1
        print("  ok    selftest: the acknowledgement arm is exercised by a live entry")

    if all_fail:
        print()
        for f in all_fail:
            print(f"  FAIL  {f}")
        print(f"\n==== splice options: RED — {len(all_fail)} problem(s) ====")
        return 1
    print("\n==== splice options: GREEN — every source's options are implied by the head or acknowledged ====")
    return 0


if __name__ == "__main__":
    sys.exit(main())
