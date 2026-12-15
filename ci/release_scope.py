"""Committed inputs whose bytes a monorepo release verdict describes.

The release record and the separate formal audit must hash this same list. A node-only edit is
a new release input even when every prover artifact is unchanged. Documentation and the formal
corpus have their own review and audit provenance; build, test and gate sources belong here.
Operator deployment files live in a separate private repository.
"""

import subprocess

RELEASE_TREES = (
    "CMakeLists.txt",
    "ci",
    "cmake",
    "conformance",
    "node",
    "provenance",
    "prover",
    "wallet",
)


def object_oid_at(root, commit, path):
    """Return the git object ID of a required release input at a commit."""
    result = subprocess.run(
        ["git", "rev-parse", "--verify", f"{commit}:{path}"],
        cwd=root, capture_output=True, text=True,
    )
    if result.returncode == 0:
        return result.stdout.strip()
    raise RuntimeError(result.stderr.strip())
