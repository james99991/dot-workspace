#!/usr/bin/env bash
# Run from any directory with Lean 4.36.0-rc2 available.
set -euo pipefail
src="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
cd "$src"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean_bin="${LEAN_BIN:-lean}"
for module in F321 F321HFInterval F321HFClipping F321HFNarrow \
  F321HFResetRay F321ClockStrict F321SmallResetCut F321ResetOneParity \
  F321HFOneSwitch F321HFOneSwitchReset F321HFReturnHigh \
  F321HFReturnHighEquation F321HFReturnHighCriterion; do
  "$lean_bin" -j1 -o "$out/$module.olean" "$module.lean" 2>&1 | tee -a "$out/audit.log"
done
grep -F 'BB6.F321.returnHighCriterion' "$out/audit.log"
if grep -Eq 'sorryAx|ofReduceBool|implemented_by' "$out/audit.log"; then
  echo 'Unexpected Lean proof dependency' >&2
  exit 1
fi
node f321-hf-three-block.cjs --exhaustive
