#!/usr/bin/env python3
"""Record CTest partitions, then verify and merge their JUnit reports.

Record: --record --shard k/N --out PLAN.json [--tier standard|full] [--gate-tier fast|full]
  [--build DIR] writes the zero-based shard plan (the tests this shard must run) and checks that
  CTest's own index selection (-I) agrees with it.
Merge: --manifests PLAN.json... --commit SHA --parts N --out MERGED.xml reads each plan and the
  ctest-results.xml beside it, then fails unless every partition ran exactly its planned tests,
  nothing ran twice, nothing failed, and no test was skipped beyond the allowed list.
Without manifests: --selected COUNT --out MERGED.xml JUNIT_FILES... merges reports directly.
--release allows no skipped tests at all.
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import xml.etree.ElementTree as ET


def names(tests: list[str]) -> list[str]:
    """Returns the list unchanged after checking it is non-empty, all strings, and duplicate-free."""
    if not isinstance(tests, list) or not tests or any(not isinstance(t, str) or not t for t in tests):
        raise ValueError("empty or invalid CTest list")
    if len(set(tests)) != len(tests):
        raise ValueError("duplicate test names in CTest list")
    return tests


def partition(all_tests: list[str], selected: list[str], shard: int, parts: int) -> list[str]:
    """Returns the tests of one round-robin shard of the selected tests, in CTest order."""
    names(all_tests)
    names(selected)
    if type(shard) is not int or type(parts) is not int or not 0 <= shard < parts:
        raise ValueError("partition needs 0 <= shard < parts")
    selected_set = set(selected)
    if [t for t in all_tests if t in selected_set] != selected:
        raise ValueError("selected tests differ from the ordered CTest list")
    return names(selected[shard::parts])


def record(args: argparse.Namespace) -> int:
    """Writes the partition plan for one shard after cross-checking it against CTest's index selection."""
    shard, parts = map(int, args.shard.split("/"))
    if args.gate_tier == "fast":
        filters = ["--label-exclude", "slow|acceptance"]
    elif args.tier == "standard":
        filters = ["--label-exclude", "nightly|release"]
    else:
        filters = ["--label-exclude", "release"]

    def listing(extra: list[str]) -> list[str]:
        output = subprocess.check_output(
            ["ctest", "--test-dir", args.build, "--show-only=json-v1", *extra], text=True)
        return names([t["name"] for t in json.loads(output)["tests"]])

    all_tests = listing([])
    selected = listing(filters)
    expected = partition(all_tests, selected, shard, parts)
    actual = listing([*filters, "-I", f"{shard + 1},,{parts}"])
    if actual != expected:
        raise ValueError("CTest index selection differs from the partition plan")
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    plan = dict(schema=1, commit=commit, tier=args.tier, gate_tier=args.gate_tier,
                shard=shard, parts=parts, all_tests=all_tests, selected_tests=selected,
                tests=expected)
    Path(args.out).write_text(json.dumps(plan, indent=2) + "\n")
    print(f"CTest partition {shard}/{parts}: {len(expected)} of {len(selected)} tests -> {args.out}")
    return 0


def reports(args: argparse.Namespace) -> tuple[list[tuple[Path, list[str] | None]], int]:
    if not args.manifests:
        if args.selected is None or not args.junit:
            raise ValueError("provide partition manifests, or --selected and JUnit reports")
        return [(Path(p), None) for p in args.junit], args.selected
    if not args.commit or not args.parts or args.junit:
        raise ValueError("manifest merge requires --commit and --parts, without separate JUnit paths")
    if len(args.manifests) != args.parts:
        raise ValueError(f"expected {args.parts} partition manifests, found {len(args.manifests)}")
    plans = [json.loads(Path(p).read_text()) for p in args.manifests]
    base = plans[0]
    seen = set()
    result = []
    for filename, plan in zip(args.manifests, plans):
        for field, expected in (("schema", 1), ("commit", args.commit), ("parts", args.parts),
                                ("tier", args.tier), ("gate_tier", args.gate_tier),
                                ("all_tests", base["all_tests"]),
                                ("selected_tests", base["selected_tests"])):
            if plan.get(field) != expected:
                raise ValueError(f"{filename}: mismatched {field}")
        shard = plan["shard"]
        expected = partition(plan["all_tests"], plan["selected_tests"], shard, args.parts)
        if shard in seen:
            raise ValueError(f"duplicate partition {shard}")
        seen.add(shard)
        if plan.get("tests") != expected:
            raise ValueError(f"{filename}: tests differ from the partition plan")
        result.append((Path(filename).with_name("ctest-results.xml"), expected))
    if seen != set(range(args.parts)):
        raise ValueError("missing partition indices")
    selected = len(base["selected_tests"])
    if args.selected is not None and args.selected != selected:
        raise ValueError("selected count differs from the partition manifests")
    return result, selected


def merge(args: argparse.Namespace) -> int:
    """Verifies all partition reports against their plans and writes one merged JUnit file."""
    inputs, selected = reports(args)
    by_name: dict[str, ET.Element] = {}
    for path, expected in inputs:
        cases = ET.parse(path).getroot().findall("testcase")
        actual = [case.attrib["name"] for case in cases]
        names(actual)
        if expected is not None and set(actual) != set(expected):
            raise ValueError(f"{path}: JUnit tests differ from the partition plan")
        for case in cases:
            name = case.attrib["name"]
            if name in by_name:
                raise ValueError(f"test ran in more than one partition: {name}")
            by_name[name] = case
    if len(by_name) != selected:
        raise ValueError(f"partitions recorded {len(by_name)} tests but CTest selected {selected}")
    allowed = set()
    skipped = {n for n, c in by_name.items() if c.find("skipped") is not None}
    if skipped - allowed:
        raise ValueError(f"unexpected skipped CTests: {sorted(skipped - allowed)}")
    failed = sorted(n for n, c in by_name.items()
                    if c.find("failure") is not None or c.find("error") is not None)
    if failed:
        raise ValueError(f"tests failed across partitions: {failed}")
    suite = ET.Element("testsuite", name="merged-ctest-shards", tests=str(len(by_name)),
                       failures="0", errors="0", skipped=str(len(skipped)))
    for name in sorted(by_name):
        suite.append(by_name[name])
    ET.ElementTree(suite).write(args.out, encoding="utf-8", xml_declaration=True)
    print(f"MERGED CTest JUnit: {len(by_name)} results across {len(inputs)} partitions, "
          f"{len(skipped)} classified skips -> {args.out}")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", required=True)
    ap.add_argument("--tier", choices=("standard", "full"), default="full")
    ap.add_argument("--gate-tier", choices=("fast", "full"), default="full")
    ap.add_argument("--record", action="store_true", help="record a partition before CTest runs")
    ap.add_argument("--build", default="build")
    ap.add_argument("--shard", help="zero-based k/N partition to record")
    ap.add_argument("--manifests", nargs="+", help="partition plans beside their JUnit reports")
    ap.add_argument("--commit", help="required source commit for manifest merge")
    ap.add_argument("--parts", type=int, help="required number of partitions")
    ap.add_argument("--selected", type=int, help="expected selected count without manifests")
    ap.add_argument("--release", action="store_true", help="allow no skipped tests")
    ap.add_argument("junit", nargs="*")
    args = ap.parse_args()
    try:
        if args.record:
            if not args.shard:
                raise ValueError("--record requires --shard k/N")
            return record(args)
        return merge(args)
    except (ValueError, OSError, KeyError, TypeError, ET.ParseError, subprocess.CalledProcessError) as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
