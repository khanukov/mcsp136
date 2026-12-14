#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
lake build
python3 audit.py
lake env lean --run Replay136.lean
lake env lean Smoke.lean
python3 isolation_tests.py
python3 tests.py
python3 historical.py
python3 horizon_tests.py
python3 -B ordered_tests.py
