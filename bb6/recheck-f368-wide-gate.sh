#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
for file in F368RawFourTrigger F368TwoSweep F368ThinGate F368WideGate; do
  cp "$here/$file.lean" .
  LEAN_PATH="$tmp" "${LEAN:-lean}" -o "$file.olean" "$file.lean"
done
node "$here/f368-wide-gate.cjs"
