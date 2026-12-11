#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
export LEAN_PATH="$tmp"
for mod in F368RawFourTrigger F368TwoSweep; do
  cp "$here/$mod.lean" .
  "${LEAN:-lean}" -o "$mod.olean" "$mod.lean" | tee "$mod.log"
  if grep -Eq 'sorryAx|ofReduceBool|implemented_by' "$mod.log"; then exit 1; fi
done
node "$here/f368-two-sweep.cjs"
