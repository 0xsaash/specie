#!/usr/bin/env python3
"""Check conformance file, vector-block, and node/build consumer coverage.

Usage: kat_consumers.py (--prover | --node [--list] | --selftest)
  --prover    every conformance/*.json is read by some source, and every block of derived hex
              values in it is read by key or transcribed value (or has a justified exemption)
  --node      every file under conformance/ is read by node or build code
  --list      with --node, list consumers and exemptions without failing
  --selftest  run the checker's own controls against a temporary tree
Exit status is 1 when a file or vector block has no consumer, or an exemption is stale.
"""

import argparse
import contextlib
import io
import json
import re
import subprocess
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
CONFORMANCE = ROOT / "conformance"
PROVER_SOURCES = (
    "prover/validity/src", "prover/validity/tests",
    "prover/fold/specie-fold/src", "prover/fold/specie-fold/tests",
    "node/consensus", "node/test/consensus/reference", "ci",
)
FILE_SOURCES = PROVER_SOURCES + ("node/test", "node/src", "wallet")
EXCLUDED_DIRS = {"target", "vendor", "vendor-p3", "third_party", "__pycache__"}
SOURCE_SUFFIXES = {".rs", ".cpp", ".hpp", ".py"}
READ = re.compile(r"conf\(|load_kat\(|include_str!|include_bytes!|read_to_string|fs::read|File::open|ifstream|open\(")
NODE_READ = re.compile(r"ifstream|fopen|std::fopen|open\(|ReadFile|slurp")
HEX = re.compile(r"[0-9a-fA-F]{32,}")

# Blocks read positionally, without naming their parent key or transcribing derived hex.
# Each entry names the reader to review.
VECTOR_EXEMPTIONS = {
    "state_kats.json#coinbase_maturity": "node/test/consensus/reference/check_state_kats.cpp reads inner fields and recomputes apply_root",
}
NODE_EXEMPTIONS = {
    f"{network}/aggregate_kats/live_aggregate.bin":
        "fold_aggregate_kat_test consumes this capture outside the fold-off node build"
    for network in ("mainnet", "regtest")
}


def source_files(directories, suffixes=None):
    """Yield each source file once, skipping generated producers and this checker."""
    seen = set()
    for directory in directories:
        base = ROOT / directory
        if not base.exists():
            continue
        candidates = (base,) if base.is_file() else base.rglob("*")
        for path in candidates:
            if not path.is_file() or path in seen or EXCLUDED_DIRS.intersection(path.parts):
                continue
            seen.add(path)
            if suffixes is not None and path.suffix not in suffixes:
                continue
            rel = path.relative_to(ROOT).as_posix()
            if path == Path(__file__).resolve() or "prover/validity/src/bin/gen_" in rel:
                continue
            if "gen_conformance" in rel or rel.endswith("/lean_txsig_export.rs"):
                continue
            yield path


def read_text(path):
    try:
        data = path.read_bytes()
    except OSError:
        return ""
    return "" if b"\0" in data else data.decode("utf-8", errors="replace")


def uncommented(text, suffix):
    text = re.sub(r"/\*.*?\*/", " ", text, flags=re.S)
    token = "#" if suffix == ".py" else "//"
    return "\n".join(line.split(token, 1)[0] for line in text.splitlines())


def file_read(name, lines):
    for line in lines:
        if name not in line or re.match(r"\s*(?://|#|\*)", line):
            continue
        match = READ.search(line)
        if match and name in line[match.end():]:
            return True
    return False


def hex_values(value, out):
    if isinstance(value, str) and HEX.fullmatch(value):
        out.add(value.lower())
    elif isinstance(value, dict):
        for item in value.values():
            hex_values(item, out)
    elif isinstance(value, list):
        for item in value:
            hex_values(item, out)


def key_read(key, corpus):
    return any(m.group(1) != ":" for m in re.finditer(
        r'\\?"' + re.escape(key) + r'\\?"\s*(.?)', corpus))


def vector_read(key, values, corpus, corpus_lower):
    return key_read(key, corpus) or any(value in corpus_lower for value in values)


def prover_check():
    """Check that every conformance JSON file and derived-value block has a reader; returns exit status."""
    sources = {path: read_text(path) for path in source_files(FILE_SOURCES, SOURCE_SUFFIXES)}
    file_lines = [line for text in sources.values() for line in text.splitlines()]
    vector_sources = [uncommented(text, path.suffix) for path, text in sources.items()]
    vector_corpus = "\n".join(vector_sources)
    corpus_lower = vector_corpus.lower()
    failures = []
    files = sorted(CONFORMANCE.glob("*.json"))
    if not files:
        failures.append("EMPTY conformance JSON surface")
    file_reads = 0
    for path in files:
        if file_read(path.name, file_lines):
            file_reads += 1
        else:
            failures.append(f"INERT FILE conformance/{path.name}: no source reader")

    in_scope = consumed = 0
    used_exemptions = set()
    present = set()
    for path in files:
        fixture_corpus = "\n".join(text for text in vector_sources if path.name in text)
        try:
            data = json.loads(path.read_text())
        except (OSError, json.JSONDecodeError) as error:
            failures.append(f"PARSE conformance/{path.name}: {error}")
            continue
        if not isinstance(data, dict):
            continue
        present.update(f"{path.name}#{key}" for key in data)
        if path.name in {"fold_vk.json", "consensus_constants.json"}:
            continue
        for key, value in data.items():
            if key.startswith("_") or not isinstance(value, (dict, list)):
                continue
            values = set()
            hex_values(value, values)
            if not values:
                continue
            in_scope += 1
            label = f"{path.name}#{key}"
            if vector_read(key, values, fixture_corpus, corpus_lower):
                consumed += 1
                if label in VECTOR_EXEMPTIONS:
                    failures.append(f"STALE EXEMPTION {label}: a reader now exists")
            elif label in VECTOR_EXEMPTIONS:
                used_exemptions.add(label)
            else:
                failures.append(f"INERT VECTOR conformance/{label}: no key read or value transcription")

    for label in VECTOR_EXEMPTIONS:
        if label not in present:
            failures.append(f"PHANTOM EXEMPTION {label}: key is absent")
    if not in_scope:
        failures.append("EMPTY derived-value block surface")
    for failure in failures:
        print(f"  {failure}")
    print(f"KAT file consumers: {file_reads}/{len(files)} read")
    print(f"KAT vector consumers: {consumed}/{in_scope} derived-value blocks read; "
          f"{len(used_exemptions)} justified exemptions")
    return int(bool(failures))


def node_read(key, source_lines, build_lines):
    quoted = re.compile(r'"conformance/[a-z0-9_/]*' + re.escape(key))
    build = re.compile(r"conformance/[a-z/]*" + re.escape(key))
    for line in source_lines:
        if key in line and not re.match(r"\s*(?://|#|\*)", line):
            if NODE_READ.search(line) or quoted.search(line):
                return True
    return any(key in line and not re.match(r"\s*#", line) and build.search(line)
               for line in build_lines)


def node_check(list_only=False, paths=None):
    """Check that every conformance file has a node or build reader; returns the exit status."""
    if paths is None:
        paths = subprocess.check_output(
            ["git", "ls-files", "--cached", "--others", "--exclude-standard", "--", "conformance"],
            cwd=ROOT, text=True).splitlines()
    source_lines = [line for path in source_files(("node/src", "node/test", "wallet"))
                    for line in read_text(path).splitlines()]
    build_lines = [line for path in source_files(("cmake", "CMakeLists.txt", "node", "wallet"))
                   if path.name == "CMakeLists.txt" or path.suffix == ".cmake"
                   for line in read_text(path).splitlines()]
    failures = []
    checked = 0
    for name in sorted(set(paths)):
        path = ROOT / name
        if not path.is_file() or (path.suffix == ".md" or path.name == "VERSION"):
            continue
        checked += 1
        rel = path.relative_to(CONFORMANCE).as_posix()
        key = path.name if "/" not in rel else rel
        if node_read(key, source_lines, build_lines):
            if list_only:
                print(f"  consumed {rel}")
        elif rel in NODE_EXEMPTIONS:
            if list_only:
                print(f"  EXEMPT   {rel}: {NODE_EXEMPTIONS[rel]}")
        else:
            failures.append(rel)
            print(f"  INERT    {rel}: no node or build reader")
    for rel in NODE_EXEMPTIONS:
        if not (CONFORMANCE / rel).is_file():
            failures.append(rel)
            print(f"  PHANTOM EXEMPTION {rel}: file is absent")
    if not checked:
        failures.append("empty conformance file surface")
    print(f"KAT node/build consumers: {checked} conformance files checked; "
          f"{len(failures)} unconsumed or stale")
    return 0 if list_only else int(bool(failures))


def selftest():
    """Exercise the checker on a temporary tree, including its failure modes."""
    global ROOT, CONFORMANCE, VECTOR_EXEMPTIONS, NODE_EXEMPTIONS
    assert file_read("header_kats.json", ['auto x = load_kat("header_kats.json");'])
    assert not file_read("header_kats.json", ['// load_kat("header_kats.json")'])
    assert not file_read("header_kats.json", ['raise("cannot open conformance/header_kats.json")'])
    assert not key_read("lock", '"lock": {"root": "00"}')
    assert key_read("lock", 'js["lock"]')
    main = ['auto x = ReadFile("conformance/mainnet/aggregate_kats/vk.bin");']
    assert node_read("mainnet/aggregate_kats/vk.bin", main, [])
    assert not node_read("regtest/aggregate_kats/vk.bin", main, [])
    assert node_read("regtest/aggregate_kats/vk.bin", [],
                     ['conformance/regtest/aggregate_kats/vk.bin'])
    saved = ROOT, CONFORMANCE, VECTOR_EXEMPTIONS, NODE_EXEMPTIONS
    try:
        with tempfile.TemporaryDirectory(prefix="kat-consumer-selftest-") as directory:
            ROOT = Path(directory)
            CONFORMANCE = ROOT / "conformance"
            CONFORMANCE.mkdir()
            VECTOR_EXEMPTIONS = {}
            NODE_EXEMPTIONS = {}
            consumer = ROOT / "prover/validity/tests/consumer.rs"
            consumer.parent.mkdir(parents=True)
            fixture = CONFORMANCE / "sample.json"
            fixture.write_text(json.dumps({"block": {"digest": "a" * 64}}))
            consumer.write_text('let d = load_kat("sample.json"); let x = d["block"];')
            with contextlib.redirect_stdout(io.StringIO()):
                assert prover_check() == 0
                consumer.write_text('let d = load_kat("sample.json");')
                assert prover_check() == 1
                unrelated = consumer.with_name("unrelated.rs")
                unrelated.write_text('let cache = File::open("block");')
                assert prover_check() == 1
                VECTOR_EXEMPTIONS = {"sample.json#block": "positional reader"}
                assert prover_check() == 0
                consumer.write_text('let d = load_kat("sample.json"); let x = d["block"];')
                assert prover_check() == 1
                consumer.write_text("// no reader")
                assert prover_check() == 1
                VECTOR_EXEMPTIONS = {"missing.json#block": "stale"}
                assert prover_check() == 1
                VECTOR_EXEMPTIONS = {}
                unit_reader = ROOT / "node/test/unit/consumer.cpp"
                unit_reader.parent.mkdir(parents=True)
                unit_reader.write_text('std::ifstream f("conformance/sample.json"); auto x = j["block"];')
                assert prover_check() == 0

                main_pin = CONFORMANCE / "mainnet/vk.bin"
                reg_pin = CONFORMANCE / "regtest/vk.bin"
                main_pin.parent.mkdir(); reg_pin.parent.mkdir()
                main_pin.write_bytes(b"main"); reg_pin.write_bytes(b"reg")
                node_reader = ROOT / "node/test/reader.cpp"
                node_reader.parent.mkdir(parents=True, exist_ok=True)
                node_reader.write_text('ReadFile("conformance/mainnet/vk.bin");')
                paths = ["conformance/mainnet/vk.bin", "conformance/regtest/vk.bin"]
                assert node_check(paths=paths) == 1
                node_reader.write_text('ReadFile("conformance/mainnet/vk.bin");\n'
                                       'ReadFile("conformance/regtest/vk.bin");')
                assert node_check(paths=paths) == 0
    finally:
        ROOT, CONFORMANCE, VECTOR_EXEMPTIONS, NODE_EXEMPTIONS = saved
    print("KAT consumer selftest: file, block, exemption, and network-path controls pass")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--prover", action="store_true", help="check file and derived-block readers")
    mode.add_argument("--node", action="store_true", help="check node/build readers of every vector file")
    mode.add_argument("--selftest", action="store_true")
    parser.add_argument("--list", action="store_true", help="list node/build consumers without failing")
    args = parser.parse_args()
    if args.list and not args.node:
        parser.error("--list requires --node")
    if args.selftest:
        return selftest()
    return prover_check() if args.prover else node_check(args.list)


if __name__ == "__main__":
    raise SystemExit(main())
