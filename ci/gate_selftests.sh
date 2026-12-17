#!/usr/bin/env bash
# Run the gate controls before release. The Python checks also run on a Mac.
set -euo pipefail
cd "$(dirname "$0")/.."
case "$#:${1:-}" in
  0:|1:--python-only|1:--before-record) ;;
  *) echo "usage: $0 [--python-only|--before-record]" >&2; exit 2 ;;
esac
python3 ci/release_flow_selftest.py -v
python3 ci/prover_checks/validity_closure.py --check
# During release, assembly runs binding coverage and records the result.
if [[ ${1:-} != --before-record ]]; then
  python3 ci/check_binding_coverage.py
fi
python3 -m unittest discover -s ci/prover_checks -p 'test_*.py' -v
if [[ ${1:-} != --python-only ]]; then
  bash ci/prover_checks/surface_closure.sh
  bash ci/negative_controls.sh
  bash ci/prover_checks/negative_controls.sh
fi
