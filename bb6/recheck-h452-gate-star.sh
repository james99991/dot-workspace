#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
for file in H452Backward H452GatePreimage H452GateCalendar H452DirectionalStar H452MixedTiles; do
  cp "$here/$file.lean" .
  LEAN_PATH="$tmp" "${LEAN:-lean}" -o "$file.olean" "$file.lean"
done
node "$here/h452-dfa-kernel.cjs"
node "$here/h452-gate-preimage.cjs" 60000 40
H452_BOTH=1 node "$here/h452-gate-preimage.cjs" 60000 50 widen 2,3,4 0
node "$here/h452-left-loop-preimage.cjs" 60000 24 clamped mixed
node "$here/h452-left-loop-preimage.cjs" 60000 24 clamped choice
