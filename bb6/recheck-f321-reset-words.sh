#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
export LEAN_PATH="$tmp"
node "$here/f321-affine-branch.cjs" --lean > F321AffineBranch.generated
cmp "$here/F321AffineBranch.lean" F321AffineBranch.generated
for mod in F321 F321EvenValuation F321ResetTwoValuation F321OddSourceTower F321MovingHighGate F321BranchJoin F321Words F321AffineBranch F321ShortBlocks F321LastReset F321ShortCoverage F321ResetLowerBound; do
  cp "$here/$mod.lean" .
  "${LEAN:-lean}" -j "${LEAN_THREADS:-8}" -o "$mod.olean" "$mod.lean" | tee "$mod.log"
  if grep -Eq 'sorryAx|ofReduceBool|implemented_by' "$mod.log"; then exit 1; fi
done
node "$here/f321-affine-branch.cjs"
node "$here/f321-words.cjs"
node "$here/f321-reset-word.cjs"
