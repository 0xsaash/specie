#!/usr/bin/env python3
"""Rejects production paths that can activate test-only seams.
A seam is a function or RAII guard (names like `*_for_test`, `*_forge`, `impl XForge`) that turns on
forged behaviour in the prover and fold crates. The check has two halves: every seam must sit behind
a test-only cfg (so a production build cannot name it), and no non-test code may call one.
Readers that only observe state are not seams. Exits 1 on an escape, 2 if the seam patterns
match too few items (a pattern that stopped matching must not read as a pass).
Usage: check_test_seams.py [--list]
"""

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
CRATE_SRC = ["prover/validity/src", "prover/fold/specie-fold/src"]
SCAN = ["prover/validity", "prover/fold", "node/consensus", "ci"]
EXCLUDE = ("/vendor/", "/target/", "/.lake/", "/archive/")

SEAM_DEF = re.compile(
    r"^\s*pub fn ((?:set_|build_|forge_|refold_|reencode_|refill_|repair_|restore_|snapshot_)"
    r"[a-z0-9_]*(?:_for_test|_forge)[a-z0-9_]*|[a-z0-9_]*_forge(?:_[a-z0-9_]*)?)\s*[(<]",
    re.M)
GUARD_DEF = re.compile(r"^\s*impl\s+([A-Za-z0-9_]*Forge)\s*\{", re.M)


def rel(p: pathlib.Path) -> str:
    return p.relative_to(ROOT).as_posix()


def rust_files(dirs: list[str]) -> list[pathlib.Path]:
    out = []
    for d in dirs:
        base = ROOT / d
        if not base.is_dir():
            continue
        for p in base.rglob("*.rs"):
            if not any(x in "/" + rel(p) for x in EXCLUDE):
                out.append(p)
    return sorted(out)


TEST_FEATURES = {"test-fixtures", "fault-injection", "test-seams"}
CFG_ATTR = re.compile(r"#\[cfg\(")


def _split_top(s: str) -> list[str]:
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if ch == "," and depth == 0:
            out.append(cur); cur = ""
            continue
        cur += ch
    if cur.strip():
        out.append(cur)
    return [x.strip() for x in out]


def cfg_is_test_only(pred: str) -> bool:
    """Says whether a cfg predicate can only be satisfied in a test build."""
    pred = pred.strip()
    if pred == "test":
        return True
    m = re.fullmatch(r'feature\s*=\s*"([^"]+)"', pred)
    if m:
        return m.group(1) in TEST_FEATURES
    m = re.fullmatch(r"(any|all|not)\s*\((.*)\)", pred, re.S)
    if m:
        kind, inner = m.group(1), m.group(2)
        parts = _split_top(inner)
        if kind == "any":
            # Predicates are evaluated, not word-matched: any(test-seams, timing) is available in a
            # non-test build, so one non-test branch of an `any` makes the whole predicate non-test.
            return bool(parts) and all(cfg_is_test_only(x) for x in parts)
        if kind == "all":
            return any(cfg_is_test_only(x) for x in parts)
        return False
    return False


def cfg_attrs(src: str):
    """Yields (start, end, predicate) for each #[cfg(..)] attribute, with balanced parentheses."""
    for m in CFG_ATTR.finditer(src):
        i = m.end() - 1
        depth, j = 0, i
        while j < len(src):
            if src[j] == "(":
                depth += 1
            elif src[j] == ")":
                depth -= 1
                if depth == 0:
                    break
            j += 1
        else:
            continue
        pred = src[i + 1:j]
        k = j + 1
        while k < len(src) and src[k] in " \t":
            k += 1
        if k < len(src) and src[k] == "]":
            k += 1
        yield m.start(), k, pred
FN_DEF = re.compile(r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:async\s+)?(?:unsafe\s+)?(?:extern\s+\"[^\"]*\"\s+)?fn\s+([A-Za-z0-9_]+)", re.M)


def cfg_test_ranges(src: str) -> list[tuple[int, int]]:
    """Returns the character ranges of items gated by a test-only cfg."""
    ranges = []
    for start, attr_end, pred in cfg_attrs(src):
        if not cfg_is_test_only(pred):
            continue
        m = type("M", (), {"start": lambda self, s=start: s, "end": lambda self, e=attr_end: e})()
        brace = src.find("{", m.end())
        semi = src.find(";", m.end())
        if brace < 0 or (0 <= semi < brace):
            continue
        depth, i = 0, brace
        while i < len(src):
            if src[i] == "{":
                depth += 1
            elif src[i] == "}":
                depth -= 1
                if depth == 0:
                    ranges.append((m.start(), i))
                    break
            i += 1
    return ranges


def call_args(src: str, open_paren: int) -> str:
    """Returns the balanced argument text of the call whose `(` is at open_paren."""
    if open_paren >= len(src) or src[open_paren] != "(":
        return ""
    depth, i = 0, open_paren
    while i < len(src):
        if src[i] == "(":
            depth += 1
        elif src[i] == ")":
            depth -= 1
            if depth == 0:
                return src[open_paren + 1:i]
        i += 1
    return ""


def activates(args: str) -> bool:
    """Says whether a call's arguments turn a forge on rather than pass the honest sentinel."""
    if "Some(" in args:
        return True
    return "None" not in args


def enclosing_fn(src: str, offset: int) -> str | None:
    """Returns the name of the nearest fn definition at or before offset."""
    last = None
    for m in FN_DEF.finditer(src, 0, offset):
        last = m.group(1)
    return last


def is_test_site(path: pathlib.Path, src: str, offset: int,
                 cfg_ranges: list[tuple[int, int]], seam_names: set[str]) -> bool:
    r = "/" + rel(path)
    if "/tests/" in r or "/benches/" in r:
        return True
    if any(a <= offset <= b for a, b in cfg_ranges):
        return True
    fn = enclosing_fn(src, offset)
    # A seam called from the body of another seam is still test-only; forge helpers layer.
    if fn and (fn in seam_names or fn.endswith("_for_test") or "forge" in fn or fn == "drop"):
        return True
    return False


def ungated_seams(seams: dict[str, str]) -> list[tuple[str, str]]:
    """Lists seams whose definition is not behind a test-only cfg."""
    out = []
    for name, defined_in in sorted(seams.items()):
        src = (ROOT / defined_in).read_text(errors="replace")
        base = name.split("::")[0]
        if name.endswith("::set"):
            pat = re.compile(r"^\s*impl(?: Drop for)?\s+" + re.escape(base) + r"\s*\{", re.M)
        else:
            pat = re.compile(r"^\s*(?:pub(?:\([^)]*\))?\s+)?fn " + re.escape(base) + r"\s*[(<]", re.M)
        m = pat.search(src)
        if not m:
            continue
        above = src[max(0, m.start() - 320):m.start()]
        attr = False
        for a_start, a_end, pred in cfg_attrs(above):
            tail = above[a_end:]
            if re.fullmatch(r"(?:\s*#\[[^\]]*\])*\s*(?:///[^\n]*\n\s*)*", tail) and cfg_is_test_only(pred):
                attr = True
                break
        inside = any(x <= m.start() <= y for x, y in cfg_test_ranges(src))
        if not (attr or inside):
            out.append((name, defined_in))
    return out

def main(argv: list[str]) -> int:
    seams: dict[str, str] = {}
    fn_seams, guard_seams = 0, 0
    for p in rust_files(CRATE_SRC):
        src = p.read_text(errors="replace")
        for m in SEAM_DEF.finditer(src):
            seams[m.group(1)] = rel(p)
            fn_seams += 1
        for m in GUARD_DEF.finditer(src):
            seams[m.group(1) + "::set"] = rel(p)
            guard_seams += 1
    MIN_FN, MIN_GUARD = 30, 4
    if fn_seams < MIN_FN or guard_seams < MIN_GUARD:
        print(f"  only {fn_seams} function seam(s) and {guard_seams} guard(s) matched "
              f"(floors {MIN_FN}/{MIN_GUARD}). A pattern stopped matching — this is a FAILURE,\n"
              f"  not a pass: the tool cannot report an escape among seams it never found.")
        return 2

    ungated = ungated_seams(seams)

    prod, test_only, uncalled = [], 0, []
    files = rust_files(SCAN)
    parsed = [(p, p.read_text(errors="replace")) for p in files]
    cfgs = {rel(p): cfg_test_ranges(s) for p, s in parsed}
    srcs = {rel(p): s for p, s in parsed}
    seam_fns = {n.split("::")[0] for n in seams}

    for name, defined_in in sorted(seams.items()):
        call = name.split("::")[0] + ("::set" if name.endswith("::set") else "")
        pat = re.compile(r"\b" + re.escape(call.replace("::set", "")) + (r"::set\b" if name.endswith("::set") else r"\s*[(<]"))
        sites = []
        for p, src in parsed:
            for m in pat.finditer(src):
                line_start = src.rfind("\n", 0, m.start()) + 1
                line = src[line_start:src.find("\n", m.start())]
                if re.match(r"\s*(pub )?fn |^\s*impl ", line):
                    continue
                paren = src.find("(", m.end() - 1)
                if paren >= 0 and not activates(call_args(src, paren)):
                    continue
                sites.append((p, m.start()))
        if not sites:
            uncalled.append((name, defined_in))
            continue
        bad = [(p, o) for p, o in sites
               if not is_test_site(p, srcs[rel(p)], o, cfgs[rel(p)], seam_fns)]
        if bad:
            prod.append((name, defined_in, bad))
        else:
            test_only += 1
        if "--list" in argv:
            print(f"  {name}  ({defined_in})  {len(sites)} site(s), "
                  f"{len(sites) - len(bad)} test / {len(bad)} production")

    print(f"\n  {len(seams)} seam(s) found; {test_only} called from tests only; "
          f"{len(uncalled)} never called")
    if uncalled and "--list" in argv:
        for name, d in uncalled:
            print(f"     uncalled: {name}  ({d})")

    if prod:
        print(f"\n  !! {len(prod)} seam(s) with a PRODUCTION call site:")
        for name, d, bad in prod:
            print(f"     {name}  (defined {d})")
            for p, o in bad[:4]:
                line = p.read_text(errors="replace").count("\n", 0, o) + 1
                print(f"        {rel(p)}:{line}")
        print("\n  A production caller makes a forged witness reachable without a test.")
        return 1
    if ungated:
        print(f"\n  !! {len(ungated)} seam(s) NOT behind a test-only cfg — a production build can call them:")
        for nm, d in ungated:
            print(f"     {nm}  ({d})")
        print("\n  Gate with #[cfg(feature = \"test-fixtures\")] (prover) or #[cfg(feature = \"test-seams\")]")
        print("  (fold), and give any reader an honest-CONSTANT #[cfg(not(feature = ...))] twin so a")
        print("  production build consults no hook at all.")
        return 1
    print(f"  ok       all {len(seams)} seam(s) behind a test-only cfg, and no production code activates one")
    return check_cpp_seams()


CPP_SEAM_NAMES = (
    "SeedBridgeForTest",
    "SeedBridgeParamsForTest",
    "SeedRegWordsForTest",
    "SeedRegParamsForTest",
    "ReplaceBridgeSnapshotForTest",
    "ReplaceSnapshotForTest",
)
CPP_DIRS = ("node/src", "node/consensus")
CPP_EXTS = (".h", ".hpp", ".cpp", ".cc")


def _strip_cpp_comments(text: str) -> list[str]:
    out: list[str] = []
    in_block = False
    for line in text.splitlines():
        res = []
        i = 0
        n = len(line)
        while i < n:
            if in_block:
                end = line.find("*/", i)
                if end < 0:
                    break
                in_block = False
                i = end + 2
                continue
            if line.startswith("//", i):
                break
            if line.startswith("/*", i):
                in_block = True
                i += 2
                continue
            res.append(line[i])
            i += 1
        out.append("".join(res))
    return out


def check_cpp_seams() -> int:
    """Verifies C++ bridge/registry test seams are gated by SPECIE_TEST_SEAMS in node/src and node/consensus."""
    seam_re = re.compile(r"\b(" + "|".join(CPP_SEAM_NAMES) + r")\b")
    advance_re = re.compile(r"\bErr\s+advance\s*\(|\.\s*advance\s*\(|->\s*advance\s*\(")
    if_re = re.compile(r"^\s*#\s*(if|ifdef|ifndef)\b(.*)$")
    elif_re = re.compile(r"^\s*#\s*elif\b(.*)$")
    else_re = re.compile(r"^\s*#\s*else\b")
    endif_re = re.compile(r"^\s*#\s*endif\b")

    ungated: list[str] = []
    matched = 0
    for d in CPP_DIRS:
        base = ROOT / d
        if not base.is_dir():
            continue
        for p in sorted(base.rglob("*")):
            if not p.is_file() or p.suffix not in CPP_EXTS:
                continue
            r = rel(p)
            if any(x in "/" + r for x in EXCLUDE):
                continue
            lines = _strip_cpp_comments(p.read_text(errors="replace"))
            stack: list[bool] = []
            for lineno, line in enumerate(lines, 1):
                m_if = if_re.match(line)
                if m_if:
                    kind, expr = m_if.group(1), m_if.group(2)
                    gated = (
                        (kind == "ifdef" and expr.strip() == "SPECIE_TEST_SEAMS")
                        or (kind == "if" and "defined(SPECIE_TEST_SEAMS)" in expr and "!" not in expr)
                    )
                    stack.append(gated)
                    continue
                if elif_re.match(line) and stack:
                    expr = elif_re.match(line).group(1)
                    stack[-1] = "defined(SPECIE_TEST_SEAMS)" in expr and "!" not in expr
                    continue
                if else_re.match(line) and stack:
                    stack[-1] = False
                    continue
                if endif_re.match(line) and stack:
                    stack.pop()
                    continue
                in_guard = any(stack)
                for sm in seam_re.finditer(line):
                    matched += 1
                    if not in_guard:
                        ungated.append(f"{r}:{lineno}: {sm.group(1)}")
                if r == "node/consensus/registry_tree.hpp" or r.startswith("node/src/"):
                    if advance_re.search(line) and (r == "node/consensus/registry_tree.hpp" or "registry" in line.lower()):
                        matched += 1
                        if not in_guard:
                            ungated.append(f"{r}:{lineno}: RegistryTree::advance")

    if matched < len(CPP_SEAM_NAMES) + 1:
        print(f"  !! C++ seam scan matched only {matched} occurrence(s) (floor {len(CPP_SEAM_NAMES) + 1})")
        return 2
    if ungated:
        print(f"\n  !! {len(ungated)} C++ seam reference(s) NOT gated by SPECIE_TEST_SEAMS:")
        for item in ungated:
            print(f"     {item}")
        return 1
    print(f"  ok       all {matched} C++ bridge/registry seam occurrence(s) gated by SPECIE_TEST_SEAMS")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
