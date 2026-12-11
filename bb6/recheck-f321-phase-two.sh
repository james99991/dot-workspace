#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
export LEAN_PATH="$tmp"
for mod in F321 F321EvenValuation F321ResetTwoValuation F321OddSourceTower F321PhaseOneCut F321PhaseTwoConnector F321PhaseTwoPreparedCut; do
  cp "$here/$mod.lean" .
  "${LEAN:-lean}" -o "$mod.olean" "$mod.lean" | tee "$mod.log"
  if grep -Eq 'sorryAx|ofReduceBool|implemented_by' "$mod.log"; then exit 1; fi
done
node "$here/f321-phase-two-connector-audit.cjs"
