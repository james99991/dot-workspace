#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
for file in F368RawFourTrigger F368TwoSweep F368ThinGate F368WideGate F368RightEnd F368EpisodePreimage; do
  cp "$here/$file.lean" .
  LEAN_PATH="$tmp" "${LEAN:-lean}" -o "$file.olean" "$file.lean"
done
for mode in 0 1; do
  F368_FUSED=$mode node --max-old-space-size=4096 "$here/f368-outer-preimage.cjs" "${1:-180000}"
done
node --max-old-space-size=4096 "$here/f368-outer-preimage.cjs" --prune "${1:-180000}" end101
