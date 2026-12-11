#!/usr/bin/env bash
# Run with Lean 4.36.0-rc2 and Node.js available.
set -euo pipefail
src="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
cd "$src"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
for mod in F321 F321EvenValuation F321InverseSlope F321ResetTwoValuation; do
  "${LEAN_BIN:-lean}" -j1 -o "$out/$mod.olean" "$mod.lean" 2>&1 | tee -a "$out/audit.log"
done
! grep -Eq 'sorryAx|ofReduceBool|implemented_by' "$out/audit.log"
grep -F 'BB6.F321.inverseBudgetCovered' "$out/audit.log"
grep -F 'BB6.F321.terminalWordOneResidue' "$out/audit.log"
node f321-backward-reset.cjs
node f321-gate-residue.cjs 18
node f321-phase-two-audit.cjs
