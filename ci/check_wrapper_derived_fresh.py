#!/usr/bin/env python3
"""Gate: every fixture that embeds a wrapper-derived `*_vk_commit` is bound to the current wrapper.

A `*_vk_commit` folds over the fold wrapper's `constants_sigmas_cap` and `circuit_digest`, so it
rotates whenever the wrapper does, even if no producer file changes. Pinning a fixture to its
producer's hash cannot see that, so fixtures can go stale unnoticed.

Each pinned fixture records the sha256 of its own bytes and the wrapper digest (sha256 over the
baked fold VKs) its values were generated against. It is fresh when the recorded digest equals
the current one. Changed bytes fail until the pin is re-recorded, so a reformat cannot claim
freshness. Stale fixtures must be listed in BASELINE with a reason; the gate blocks new staleness.

usage: check_wrapper_derived_fresh.py [--selftest] [--repin]
  --selftest  run the gate against mutated tables, then the real tree
  --repin     print pin entries for fixtures whose bytes differ from their pin
"""
import hashlib
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

DEPS = ["conformance/mainnet/fold_vk.bin", "conformance/regtest/fold_vk.bin"]

SEARCH = ["formal/kat/*.json", "formal/instances/*.lean", "conformance/*.json",
          "node/test/fixtures/*.json"]
DEF_LEAN = re.compile(r'^\s*def\s+(\w*vk_commit)\b', re.M)
DEF_JSON = re.compile(r'"(\w*vk_commit)"\s*:')

NON_CANDIDATES = {
    ("conformance/consensus_constants.json", "dom_vk_commit"): (
        'a literal DOMAIN TAG, 0x564b434d = ASCII "VKCM" -- a separator, not a commitment to any '
        "VK. Emitted as a constant by prover/validity/src/bin/gen_conformance.rs and pinned by "
        "prover/fold/specie-fold/src/vk.rs::dom_vk_commit_matches_the_exported_consensus_constant.",
        lambda text: '"dom_vk_commit": "0x564b434d"' in text,
    ),
}

PINS = {
    "formal/kat/chain130_register_vectors.json":
        ("fbd806a791bf", "8bbb67d1dc35"),
    "formal/kat/chain131_lock_vectors.json":
        ("3cd738518f52", "8bbb67d1dc35"),
    "formal/kat/chain132_release_vectors.json":
        ("7bab94ecaea8", "8bbb67d1dc35"),
    "formal/instances/RefChain130Register.lean":
        ("8c0c21723114", "8bbb67d1dc35"),
    "formal/instances/RefChain131Lock.lean":
        ("97ee890eed2f", "8bbb67d1dc35"),
    "formal/instances/RefChain132Release.lean":
        ("cedde83582bb", "8bbb67d1dc35"),
    "formal/kat/accept_vectors.json":
        ("2f5165abc4a2", "8bbb67d1dc35"),
    "node/test/fixtures/release_accept.json":
        ("027439ce9f3c", "d5cb0c27d8bb"),
}

# Wrapper-derived fixtures that are stale against the current tree because the circuit-rebake
# rotated the baked fold VKs and these fixtures regenerate only at the one bake (ci/circuit.sh
# bake on the merged branch). Every entry MUST be removed when the bake refreshes it — the gate
# fails a baselined fixture that is fresh again.
BASELINE = {
    "formal/kat/chain130_register_vectors.json":
        "2026-12-18: bytes regenerate at the circuit-bake-batch merge bake (wrapper rotates there)",
    "formal/kat/chain131_lock_vectors.json":
        "2026-12-18: bytes regenerate at the circuit-bake-batch merge bake (wrapper rotates there)",
    "formal/kat/chain132_release_vectors.json":
        "2026-12-18: bytes regenerate at the circuit-bake-batch merge bake (wrapper rotates there)",
    "formal/instances/RefChain130Register.lean":
        "2026-12-18: regenerates at the circuit-bake-batch merge bake (wrapper rotates there)",
    "formal/instances/RefChain131Lock.lean":
        "2026-12-18: regenerates at the circuit-bake-batch merge bake (wrapper rotates there)",
    "formal/instances/RefChain132Release.lean":
        "2026-12-18: regenerates at the circuit-bake-batch merge bake (wrapper rotates there)",
    "formal/kat/accept_vectors.json":
        "2026-12-18: bytes regenerate at the circuit-bake-batch merge bake (wrapper rotates there)",
}

class ScopeError(Exception):
    pass


PLACEHOLDER = "FILL-IN-THE-WRAPPER-THESE-BYTES-WERE-GENERATED-AGAINST"
PLACEHOLDER_REPR = '"%s"' % PLACEHOLDER

SHORT = 12


def sha_file(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()[:SHORT]


def wrapper_digest():
    """Short sha256 over the baked fold VKs, or None if one is missing."""
    h = hashlib.sha256()
    for d in DEPS:
        full = os.path.join(ROOT, d)
        if not os.path.exists(full):
            return None
        with open(full, "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:SHORT]


def defining_files():
    """Maps each tracked file that defines a `*vk_commit` key to its sorted key names."""
    if not SEARCH:
        raise ScopeError("SEARCH is empty: `git ls-files` would list the whole tree")
    out = {}
    for pat in SEARCH:
        hits = subprocess.run(["git", "-C", ROOT, "ls-files", pat],
                              capture_output=True, text=True).stdout.split()
        if not hits:
            raise ScopeError("the search glob %r matches no tracked file" % pat)
    r = subprocess.run(["git", "-C", ROOT, "ls-files", *SEARCH], capture_output=True, text=True)
    for f in r.stdout.split():
        try:
            with open(os.path.join(ROOT, f), encoding="utf-8", errors="replace") as fh:
                text = fh.read()
        except OSError:
            continue
        keys = (DEF_JSON if f.endswith(".json") else DEF_LEAN).findall(text)
        if keys:
            out[f] = sorted(set(keys))
    return out


def main():
    """Runs the freshness gate and returns 1 on any problem, else 0."""
    fail = []
    cur = wrapper_digest()
    if cur is None:
        print("  WRAPPER  a baked VK is missing, so the wrapper cannot be identified; refusing to "
              "report freshness (every verdict would be vacuous)")
        return 1

    try:
        found = defining_files()
    except ScopeError as e:
        print("  BLIND    the search scope has gone blind: %s" % e)
        return 1

    for (path, key), (why, still_true) in NON_CANDIDATES.items():
        full = os.path.join(ROOT, path)
        if not os.path.exists(full):
            fail.append("EXCLUDE  %s is gone; the exclusion of %s cannot be re-checked" % (path, key))
            continue
        with open(full, encoding="utf-8", errors="replace") as fh:
            text = fh.read()
        if not still_true(text):
            fail.append("EXCLUDE  %s::%s no longer matches the reason it was excluded -- %s\n"
                        "               Re-argue the exclusion or watch the key." % (path, key, why))

    for f in sorted(found):
        for key in found[f]:
            if (f, key) in NON_CANDIDATES:
                continue
            if f not in PINS:
                fail.append("UNPINNED %s defines %s and has no pin. Record its bytes and the wrapper "
                            "digest it was generated against (--repin), or exclude the KEY with a "
                            "reason." % (f, key))
                break

    stale, fresh = {}, {}
    for f in sorted(PINS):
        full = os.path.join(ROOT, f)
        want_bytes, want_wrapper = PINS[f]
        if not os.path.exists(full):
            fail.append("PIN      %s is pinned but missing; remove its pin or restore the file" % f)
            continue
        if f not in found:
            fail.append("PIN      %s is pinned but defines no *vk_commit any more -- the pin is "
                        "stale itself and must be removed" % f)
            continue
        if want_wrapper == PLACEHOLDER:
            fail.append("PROVENANCE %s carries the placeholder: say which wrapper digest its bytes "
                        "were generated against. Nothing in the tree records it, so it cannot be "
                        "derived -- and a formatting change does not make a fixture fresh." % f)
            continue
        got_bytes = sha_file(full)
        if got_bytes != want_bytes:
            fail.append("CHANGED  %s has changed (%s != pinned %s). Re-record its pin WITH the "
                        "wrapper digest its new bytes were generated against -- a reformat may not "
                        "inherit the old freshness claim." % (f, got_bytes, want_bytes))
            continue
        (fresh if want_wrapper == cur else stale)[f] = want_wrapper

    for f in sorted(stale):
        if f not in BASELINE:
            fail.append("STALE    %s was generated against wrapper %s, the tree now builds %s, and "
                        "it is NOT in the baseline. Regenerate it, or add it with the reason and "
                        "the date." % (f, stale[f], cur))
    for f in sorted(BASELINE):
        if f not in PINS:
            fail.append("BASELINE %s is listed stale but has no pin; the entry cannot be checked" % f)
        elif f in fresh:
            fail.append("BASELINE %s has been REGENERATED against the current wrapper and is still "
                        "listed stale. Remove its entry: a baseline that never shrinks becomes "
                        "permission." % f)

    if not fresh:
        fail.append("BLIND    no pinned fixture matches the current wrapper, including the ones the "
                    "regenerate refreshed. The criterion is wrong, not the corpus.")
    if len(found) < 6:
        fail.append("BLIND    only %d defining file(s) found; the search globs or the key pattern "
                    "have gone blind (the 6 chain fixtures alone are known to define one)"
                    % len(found))

    print("  wrapper the tree builds: %s  (sha256 over %s)" % (cur, " + ".join(DEPS)))
    print("  %d file(s) define a *vk_commit: %d fresh, %d stale (%d baselined), %d key(s) excluded"
          % (len(found), len(fresh), len(stale), len(BASELINE), len(NON_CANDIDATES)))
    for f in sorted(fresh):
        print("      fresh    %s" % f)
    for f in sorted(stale):
        print("      stale    %s  built against %s%s"
              % (f, stale[f], "" if f in BASELINE else "   << NOT BASELINED"))

    if fail:
        print("  FAIL     %d problem(s):" % len(fail))
        for f in fail:
            print("      %s" % f)
        return 1
    print("  ok       every wrapper-derived fixture is bound to a wrapper digest, and none is stale "
          "beyond the pinned baseline")
    return 0


# Repin cannot know which wrapper the new bytes came from, so it leaves a placeholder
# to be filled by hand; touching a stale file does not make it fresh.
def repin():
    """Prints pin entries for fixtures whose bytes differ from their recorded pin."""
    cur = wrapper_digest()
    changed = []
    found = defining_files()
    for f in sorted(found):
        if all((f, k) in NON_CANDIDATES for k in found[f]):
            continue
        full = os.path.join(ROOT, f)
        got = sha_file(full)
        if f not in PINS or PINS[f][0] != got:
            changed.append((f, got))
    print("    # the wrapper this tree builds is %s." % cur)
    print("    # Fill each slot with the wrapper digest the file's CURRENT BYTES were generated")
    print("    # against. That is %s only if you regenerated it against this tree's VK; if you only" % cur)
    print("    # touched the file, its values still come from the older wrapper and it stays STALE.")
    print("    # This tool cannot tell the difference, which is exactly why it does not guess.")
    if not changed:
        print("    # (no fixture's bytes differ from its pin -- nothing to re-record)")
        return 0
    for f, got in changed:
        print('    "%s":\n        ("%s", %s),' % (f, got, PLACEHOLDER_REPR))
    return 0


def selftest():
    """Checks the gate fails on each mutated table, then runs it on the real tree."""
    import contextlib
    import copy
    import io
    ok = True

    def case(name, mutate, want):
        nonlocal ok
        saved = (copy.deepcopy(PINS), copy.deepcopy(BASELINE), copy.deepcopy(NON_CANDIDATES),
                 list(DEPS), list(SEARCH))
        try:
            mutate()
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = main()
            hit = want in buf.getvalue()
            print("    %-54s rc=%d  %s" % (name, rc, "ok" if (rc == 1 and hit) else "DID NOT FIRE"))
            if not (rc == 1 and hit):
                ok = False
        finally:
            PINS.clear(); PINS.update(saved[0])
            BASELINE.clear(); BASELINE.update(saved[1])
            NON_CANDIDATES.clear(); NON_CANDIDATES.update(saved[2])
            DEPS[:] = saved[3]
            SEARCH[:] = saved[4]

    print("    ==== controls ====")
    stale = "formal/kat/chain132_release_vectors.json"
    case("an unbaselined stale fixture fails",
         lambda: PINS.__setitem__(stale, (PINS[stale][0], "4d6aaca43d32")), "NOT BASELINED")
    case("a baselined entry with no pin fails",
         lambda: BASELINE.__setitem__("formal/kat/does_not_exist.json", "fabricated"),
         "has no pin")
    case("a missing dependency refuses to report",
         lambda: DEPS.__setitem__(0, "conformance/mainnet/no_such_vk.bin"), "cannot be identified")
    case("a broken exclusion reason fails",
         lambda: NON_CANDIDATES.__setitem__(
             ("conformance/consensus_constants.json", "dom_vk_commit"),
             ("fabricated", lambda t: False)),
         "no longer matches the reason")
    case("a search glob matching nothing fails",
         lambda: SEARCH.__setitem__(0, "formal/kat/*.no_such_ext"), "matches no tracked file")
    case("an empty search table fails",
         lambda: SEARCH.clear(), "would list the whole tree")
    case("TOUCHING a stale fixture cannot make it fresh",
         lambda: PINS.__setitem__("formal/kat/chain132_release_vectors.json",
                                  ("0" * SHORT, "4d6aaca43d32")), "has changed")
    EXCL_PATH = "conformance/consensus_constants.json"
    real_defining = defining_files

    def with_second_key():
        found = real_defining()
        found[EXCL_PATH] = sorted(set(found.get(EXCL_PATH, []) + ["reg_vk_commit"]))
        return found

    def inject():
        globals()["defining_files"] = with_second_key

    try:
        case("a commitment BESIDE the excluded key is still watched", inject, "reg_vk_commit")
    finally:
        globals()["defining_files"] = real_defining

    case("a pin whose provenance is unfilled fails",
         lambda: PINS.__setitem__("formal/kat/accept_vectors.json",
                                  (PINS["formal/kat/accept_vectors.json"][0], PLACEHOLDER)),
         "carries the placeholder")

    print("    ==== and the real tree ====")
    rc = main()
    print("    live run rc=%d  (0 is correct: every stale fixture is pinned and baselined with its "
          "reason, so the gate guards against NEW staleness)" % rc)
    return 0 if ok and rc == 0 else 1


if __name__ == "__main__":
    if "--repin" in sys.argv:
        sys.exit(repin())
    sys.exit(selftest() if "--selftest" in sys.argv else main())
