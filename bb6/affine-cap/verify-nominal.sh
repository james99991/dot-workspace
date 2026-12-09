#!/usr/bin/env bash
# Usage: bash verify-nominal.sh LEAN BASE_DIR PROBE_JSON NEW_WORK_DIR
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
compile H452TallUnpaidBridge "$src/H452TallUnpaidBridge.lean"
python3 "$src/emit-machine-fixture.py" "$probe" > H452AffineRepairFullFixture.lean
compile H452AffineRepairFullFixture H452AffineRepairFullFixture.lean
for ((i=0;i<812;i+=32)); do
  j=$((i+32)); (( j>812 )) && j=812
  f="H452TallBatch${i}to${j}"
  python3 "$src/emit-tall-batch.py" "$probe" "$i" "$j" > "$f.lean"
  compile "$f" "$f.lean"
  audit "$f" "tallBatch${i}to${j}"
done
python3 "$src/link-tall-batch.py" 812 > H452NominalTallThrough812.lean
compile H452NominalTallThrough812 H452NominalTallThrough812.lean
audit H452NominalTallThrough812 h452NominalTallThrough812
compile H452NominalTallToW2 "$src/H452NominalTallToW2.lean"
audit H452NominalTallToW2 h452NominalF4ToUnpaidW2
audit H452NominalTallToW2 h452NominalF4PastUnpaidW2
audit H452NominalTallToW2 h452NominalF4FirstRecoveredCore
audit H452TallClock h452TallFourthCheckedClock
audit H452TallClock h452TallFourthCheckedRight
