#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
lean=$(command -v "${LEAN:-lean}")
lean=$(realpath "$lean")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
node "$here/f321-g12-powers.cjs" > "$tmp/powers"
cmp "$tmp/powers" "$here/F321G12Powers.lean"
node "$here/f321-g12-equal-cuts.cjs" --lean > "$tmp/cuts"
cmp "$tmp/cuts" "$here/F321G12EqualCuts.lean"
node "$here/f321-g12-equal-cuts.cjs"
node "$here/f321-g12-older-audit.cjs" "$@"
node "$here/f321-g12-moving-window.cjs"
node "$here/f321-g12-twofar-affine-audit.cjs"
node "$here/f321-g12-twofar-complement-audit.cjs"
node "$here/f321-g12-adjacent-eight-onefar-audit.cjs"
node "$here/f321-g12-adjacent-eight-onefar-prepared-audit.cjs"
node "$here/f321-hf-reverse-audit.cjs"
node "$here/f321-g12-leading-tower-audit.cjs" | tee "$tmp/tower-audit"
head -n 1 "$here/f321-g12-leading-tower-audit.jsonl" | cmp - "$tmp/tower-audit"
node "$here/f321-g12-lift-counterexample-audit.cjs" | tee "$tmp/tower-lift"
cmp "$here/f321-g12-lift-counterexample-audit.json" "$tmp/tower-lift"
node "$here/f321-g12-terminal-far-audit.cjs" | tee "$tmp/terminal-far"
cmp "$here/f321-g12-terminal-far-audit.json" "$tmp/terminal-far"
node "$here/f321-g12-terminal-older-middle-audit.cjs" | tee "$tmp/terminal-older-middle"
cmp "$here/f321-g12-terminal-older-middle-audit.json" "$tmp/terminal-older-middle"
node "$here/f321-g12-older-allwords-audit.cjs" | tee "$tmp/older-allwords"
cmp "$here/f321-g12-older-allwords-audit.json" "$tmp/older-allwords"
node "$here/f321-hf-periodic-audit.cjs" | tee "$tmp/hf-periodic"
cmp "$here/f321-hf-periodic-audit.json" "$tmp/hf-periodic"
cd "$tmp"
export LEAN_PATH=.
for module in F321 F321EvenValuation F321ResetTwoValuation F321OddSourceTower \
  F321PhaseOneCut F321PhaseTwoConnector F321MovingHighGate F321DirectReset \
  F321OlderReset F321G12Powers F321G12Residues F321G12Equal F321G12EqualCuts \
  F321G12OlderHighCut F321G12EarlierDirect F321G12OlderMixed F321G12Determinant \
  F321G12DeterminantWindow F321G12OlderBounds F321MovingModulus F321G12MovingCut \
  F321G12AllScale F321G12ExactMod F321G12LowThree F321G12TwoFar \
  F321MovingBase F321G12TwoFarScale F321G12TwoFarCut F321G12TwoFarResidues F321G12TwoFarValuation F321G12TwoFarDual F321G12TwoFarReserve \
  F321G12TwoFarAdjacent F321G12TwoFarAdjacentFixed F321G12TwoFarComplement \
  F321G12TwoFarComplementScale F321G12TwoFarAdjacentVal F321G12AdjacentEightPrepared F321G12AdjacentEightOrigins \
  F321G12AdjacentEightOneFar F321G12AdjacentEightResidues F321G12AdjacentEightMiddleFar \
  F321G12AdjacentEightLowLedger F321G12AdjacentEightLowBranches F321G12AdjacentEightLowRefs \
  F321G12AdjacentEightLowPrepared F321G12AdjacentEightLowParentCuts \
  F321HFReverseLedger F321HFReverseGeometry F321HFReverseTerminal F321G12ReverseGeometry \
  F321HFReverseMassBudget F321G12ReverseTerminal F321G12ReversePhase F321G12ReverseAllWords F321HFReverseOffset \
  F321G12ReverseEdgeCuts F321HFReverseBits F321HFReverseCanonicalBits \
  F321HFLeadingTower F321HFLeadingTowerDual F321G12LeadingTower F321G12LeadingTowerBound \
  F321G12LeadingTowerPhase F321G12AdjacentTowerPhase F321G12AdjacentTowerFour \
  F321G12AdjacentThreePrepared F321G12AdjacentThreeLiftMod \
  F321G12TerminalFar F321G12TerminalFarHigh F321G12TerminalFarOlderMiddle F321G12TerminalFarOlderFar F321G12TerminalFarOlderTwoFar \
  F321G12TerminalFarOlderAllWords F321G12TerminalFarOlderMassBarrier F321G12TerminalFarGapThreeEqual \
  F321HFPeriodicBarrier F321HFResiduePeriod F321HFNonperiodic; do
  cp "$here/$module.lean" .
  printf 'Checking %s\n' "$module"
  "$lean" -o "$module.olean" "$module.lean" 2>&1 | tee "$module.log"
  if grep -Eq 'error:|sorryAx|ofReduceBool|implemented_by' "$module.log"; then exit 1; fi
done
