#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
cp "$here/H452Backward.lean" .
cp "$here/H452ShortOriginWitness.lean" "$here/H452ShortOriginTransport.lean" "$here/H452GateTileOrigin.lean" "$here/H452TileAuthentic.lean" .
export LEAN_PATH="$PWD"
"${LEAN:-lean}" -j 1 -s 65536 -o H452Backward.olean H452Backward.lean
for left in 111 00111 110010 1110010 1100111 11100111; do
  node "$here/h452-deep-origin-audit.cjs" "$left" > "H452DeepOrigin$left.lean"
  "${LEAN:-lean}" -j 1 -s 65536 -o "H452DeepOrigin$left.olean" "H452DeepOrigin$left.lean"
done
"${LEAN:-lean}" -j 1 -s 65536 H452ShortOriginWitness.lean
"${LEAN:-lean}" -j 1 -s 65536 -o H452ShortOriginTransport.olean H452ShortOriginTransport.lean
"${LEAN:-lean}" -j 1 -s 65536 -o H452GateTileOrigin.olean H452GateTileOrigin.lean
"${LEAN:-lean}" -j 1 -s 65536 H452TileAuthentic.lean
for left in 1110010 11100111; do
  node "$here/h452-deep-origin-audit.cjs" "$left" 2 > "H452TwoBlockOrigin$left.lean"
  "${LEAN:-lean}" -j 1 -s 65536 "H452TwoBlockOrigin$left.lean"
done
node "$here/h452-short-origin-raw.cjs" 2000000
node "$here/h452-origin-tile-audit.cjs"
