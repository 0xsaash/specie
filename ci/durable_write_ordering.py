#!/usr/bin/env python3
"""List C++ functions in node/src that call at least two distinct named persistence operations.
The scan is textual: it does not resolve callees or whether the calls share an execution path.
Persistence primitives and the durable wrappers around them are both counted; tx-location
writes are unsynced. The output feeds ci/durable_write_ordering.sh, which checks the list
against a manifest and the durable-write ordering document.
"""
# List C++ functions in node/src with at least two distinct named persistence calls.
# This textual scan does not resolve callees or branch exclusivity.
import os, re

PRIMS = [
    "CommitConnect", "CommitTip", "MarkFailedAtomic", "WriteJournal", "WritePendingConnect", "ClearPendingConnect",
    "WriteIndexSync", "WriteFinalityFloor", "AddFailedMark", "RemoveFailedMark", "WriteTxLocations", "EraseTxLocations",
    "MarkFailed", "Checkpoint", "Persist", "WriteBody",
    "OnConnect", "OnDisconnect", "OnInvalidBlock", "OnReconsiderBlock", "ConnectTip", "DisconnectTip",
]
call_re = re.compile(r'\b(' + "|".join(PRIMS) + r')\s*\(')
def_re = re.compile(r'^[A-Za-z_][\w:<>,&*\s]*\b([A-Za-z_~][\w]*(?:::[A-Za-z_~][\w]*)?)\s*\(')

results = {}
for root, _, files in os.walk("node/src"):
    for fn in files:
        if not fn.endswith((".cpp", ".cc")):
            continue
        path = os.path.join(root, fn)
        cur = None
        with open(path, encoding="utf-8", errors="replace") as f:
            for line in f:
                stripped = line.lstrip()
                is_def = False
                if line[:1] and not line[0].isspace() and not stripped.startswith(("#", "//", "/*", "*", "}", "{")):
                    m = def_re.match(line)
                    if m and not line.rstrip().endswith(";"):
                        cur = "%s::%s" % (path, m.group(1))
                        is_def = True
                if is_def:
                    continue
                for cm in call_re.finditer(line):
                    if cur:
                        results.setdefault(cur, set()).add(cm.group(1))

for k in sorted(k for k, v in results.items() if len(v) >= 2):
    print(k)
