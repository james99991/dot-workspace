#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
for file in F368RawFourTrigger F368TwoSweep F368ThinGate F368WideGate F368RightEnd F368RightLanguage F368LeftProvenance F368NGramHazard; do
  cp "$here/$file.lean" .
  LEAN_PATH="$tmp" "${LEAN:-lean}" -o "$file.olean" "$file.lean"
done
node "$here/f368-left-provenance.cjs"
node --max-old-space-size=4096 "$here/f368-episode-ngram.cjs" 3 40 400000
for regime in linked observed; do
  F368_TRACE=1 node --max-old-space-size=4096 "$here/f368-episode-ngram.cjs" 25 25 400000 "$regime"
done
node --max-old-space-size=4096 "$here/f368-outer-preimage.cjs" --prune 180000 erasure
