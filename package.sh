#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
if [[ -n "$(git status --porcelain --untracked-files=normal)" ]]; then
  echo "Packaging requires a clean checkout" >&2
  exit 1
fi
bash verify.sh
lake env lean Inspect.lean
dir=$(mktemp -d)
id=$(git rev-parse HEAD)
git archive --format=zip --prefix=mcsp136/ -o "$dir/mcsp136-source.zip" "$id"
cp paper.pdf "$dir/paper.pdf"
printf '%s\n' "$id" >"$dir/COMMIT"
(cd "$dir"; sha256sum paper.pdf mcsp136-source.zip COMMIT > SHA256SUMS; sha256sum -c SHA256SUMS)
echo "Review files at $dir"
