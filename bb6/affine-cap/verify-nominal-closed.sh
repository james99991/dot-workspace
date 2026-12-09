#!/usr/bin/env bash
# Usage: bash verify-nominal-closed.sh LEAN BASE_DIR PROBE_JSON NEW_WORK_DIR
# This independently verifies the same nominal trace without any descent batches.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
lean="$(realpath "$1")"
base="$(realpath "$2")"
probe="$(realpath "$3")"
mkdir -p "$4"
cd "$4"
export LEAN_PATH="$PWD:$base"
compile() {
  local name="$1" source="$2"
  if [[ "$(realpath "$source")" != "$PWD/$name.lean" ]]; then cp "$source" "$name.lean"; fi
  "$lean" -j1 -s 131072 -o "$name.olean" "$name.lean" | tee "$name.log"
  ! grep -Eq 'sorryAx|ofReduceBool|implemented_by' "$name.log"
}
audit() {
  local file="$1" theorem="$2"
  grep -Ex "'BB6\.H452\.${theorem}' depends on axioms: \[propext, (Classical\.choice, )?Quot\.sound\]" "$file.log"
}
compile H452TallCut "$src/H452TallCut.lean"
compile H452TallCutTail "$src/H452TallCutTail.lean"
compile H452TallClock "$src/H452TallClock.lean"
compile H452AffineClockBudget "$src/H452AffineClockBudget.lean"
compile H452TallClosedGuard "$src/H452TallClosedGuard.lean"
compile H452TallClosedEndpoint "$src/H452TallClosedEndpoint.lean"
compile H452TallClosedFast "$src/H452TallClosedFast.lean"
compile H452TallUnpaidBridge "$src/H452TallUnpaidBridge.lean"
python3 "$src/emit-tall-endpoints.py" "$probe" > H452TallNominalEndpoints.lean
compile H452TallNominalEndpoints H452TallNominalEndpoints.lean
compile H452TallNominalClosed "$src/H452TallNominalClosed.lean"
compile H452TallClosedNominalReplay "$src/H452TallClosedNominalReplay.lean"
cat > H452NominalTallThrough812.lean <<'LEAN'
import H452TallClosedNominalReplay
namespace BB6.H452
abbrev h452NominalTallThrough812 := h452NominalTallViaClosedGuard
end BB6.H452
LEAN
compile H452NominalTallThrough812 H452NominalTallThrough812.lean
python3 "$src/emit-machine-fixture.py" "$probe" > H452AffineRepairFullFixture.lean
compile H452AffineRepairFullFixture H452AffineRepairFullFixture.lean
compile H452NominalTallToW2 "$src/H452NominalTallToW2.lean"
audit H452TallClosedGuard h452TallFourthClosedGuardIff
audit H452TallClosedEndpoint h452TallClosedExact
audit H452TallClosedFast h452TallFastExact
audit H452TallClosedNominalReplay h452NominalTallViaClosedGuard
audit H452TallNominalClosed h452NominalTallFourthMaximum
audit H452NominalTallToW2 h452NominalF4FirstRecoveredCore
