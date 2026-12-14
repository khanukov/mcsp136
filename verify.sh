#!/usr/bin/env bash
set -euo pipefail
lake build
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
{ echo 'import Core136'; sed -n 's/^theorem \([A-Za-z0-9_]*\).*/#print axioms MCSP.\1/p' Core136.lean; } > "$tmp/Audit.lean"
lake env lean "$tmp/Audit.lean" | tee "$tmp/report"
if grep -Eq 'sorryAx|^axiom |^opaque |\bsorry\b|\badmit\b' Core136.lean "$tmp/report"; then exit 1; fi
python3 historical.py
python3 tests.py
