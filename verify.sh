#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
lake build
python3 audit.py
python3 isolation_tests.py
python3 tests.py
python3 historical.py
