#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
node "$here/h452-counted-splice-witness.cjs"
node "$here/h452-counted-splice-witness.cjs" adjacent
node "$here/h452-counted-splice-witness.cjs" lean > "$tmp/H452CountedSpliceTrace.lean"
node "$here/h452-counted-splice-witness.cjs" lean adjacent > "$tmp/H452AdjacentSpliceTrace.lean"
node "$here/h452-counted-splice-back.cjs" lean > "$tmp/H452CountedSpliceBack.lean"
node "$here/h452-adjacent-splice-back.cjs" lean > "$tmp/H452AdjacentSpliceBack.lean"
cp "$here/"{H452Backward,H452CountedSplice,H452AdjacentSplice}.lean "$tmp/"
cd "$tmp"
for name in H452Backward H452CountedSpliceTrace H452CountedSplice H452CountedSpliceBack H452AdjacentSpliceTrace H452AdjacentSplice H452AdjacentSpliceBack; do
  LEAN_PATH="$tmp" "${LEAN:-lean}" -j1 -s65536 -o "$name.olean" "$name.lean"
done
