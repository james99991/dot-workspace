#!/usr/bin/env bash
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
for file in H452Backward H452ShortOriginTransport H452GateTileOrigin H452ShortRailSupport H452ShortRail H452ShortRailGate H452CoupledOrigin H452EntrancePeel H452EscapePeel H452DeepGateSupport H452CompressedBackward H452EscapeSmall; do
  cp "$here/$file.lean" .
done
export LEAN_PATH="$PWD"
check() { "${LEAN:-lean}" -j 1 -s 65536 -o "$1.olean" "$1.lean"; }
check H452Backward
for left in 111 110010 1110010 1100111 11100111; do
  node "$here/h452-deep-origin-audit.cjs" "$left" > "H452DeepOrigin$left.lean"
  check "H452DeepOrigin$left"
done
check H452ShortOriginTransport
check H452GateTileOrigin
check H452ShortRailSupport
node "$here/h452-short-rail-audit.cjs" json | node "$here/h452-short-rail-lean.cjs" > H452ShortRailStencils.lean
check H452ShortRailStencils
check H452ShortRail
check H452ShortRailGate
check H452CoupledOrigin
node "$here/h452-coupled-origin-replay.cjs"
check H452DeepGateSupport
node "$here/h452-entrance-peel-audit.cjs" json > entrance-peel.jsonl
for r in 1010000 101010010 base; do
  name="H452EntrancePeel$r"
  node "$here/h452-entrance-peel-lean.cjs" "$r" < entrance-peel.jsonl > "$name.lean"
  check "$name"
done
check H452EntrancePeel
node "$here/h452-escape-peel-audit.cjs" | node "$here/h452-entrance-peel-lean.cjs" 0111 > H452EntrancePeel0111.lean
check H452EntrancePeel0111
check H452EscapePeel
node "$here/h452-escape-peel-replay.cjs"
check H452CompressedBackward
for m in 1 2; do
  name="H452EscapeCover$m"
  node "$here/h452-escape-cover-audit.cjs" "$m" | node "$here/h452-escape-cover-lean.cjs" > "$name.lean"
  check "$name"
done
check H452EscapeSmall
