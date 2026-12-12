#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
for file in H452Backward H452GatePreimage H452GateCalendar H452DirectionalStar H452MixedTiles H452MaximalSweep H452TurnProvenance H452TurnLadder H452TurnClamps; do
  cp "$here/$file.lean" .
  LEAN_PATH="$tmp" "${LEAN:-lean}" -o "$file.olean" "$file.lean"
done
node "$here/h452-direction-saturation-audit.cjs" | tee "$tmp/direction-audit.json"
cmp "$here/h452-direction-saturation-audit.json" "$tmp/direction-audit.json"
