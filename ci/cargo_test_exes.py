#!/usr/bin/env python3
"""Print the test executables built by `cargo test --no-run --message-format=json`.

Reads cargo's JSON messages on stdin and prints one executable path per line. It is a separate
script so the parallel test runner in gate.sh does not embed Python control flow that the shell
if/fi tier tracker would count.
"""
import json
import sys

for line in sys.stdin:
    try:
        m = json.loads(line)
    except ValueError:
        continue
    if m.get("reason") == "compiler-artifact" and m.get("executable") and m.get("profile", {}).get("test"):
        print(m["executable"])
