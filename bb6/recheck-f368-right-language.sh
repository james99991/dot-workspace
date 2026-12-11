#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
for file in F368RawFourTrigger F368TwoSweep F368ThinGate F368WideGate F368RightEnd F368RightLanguage; do
  cp "$here/$file.lean" .
  LEAN_PATH="$tmp" "${LEAN:-lean}" -o "$file.olean" "$file.lean"
done
node --max-old-space-size=4096 "$here/f368-right-language.cjs"
for shape in right9 seam101 leftend; do
  node --max-old-space-size=4096 "$here/f368-outer-preimage.cjs" --prune "${1:-180000}" "$shape"
done
