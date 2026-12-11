#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
for file in F368RawFourTrigger F368TwoSweep F368ThinGate F368WideGate F368RightEnd F368RightLanguage F368LeftProvenance F368TailPhase F368HomogeneousSeam F368DigitGrammar F368SeparatorReset F368SeparatorResidue F368FusedBoundary F368FusedExcludedRay; do
  cp "$here/$file.lean" .
  LEAN_PATH="$tmp" "${LEAN:-lean}" -o "$file.olean" "$file.lean"
done
node "$here/f368-fused-boundary-audit.cjs"
F368_BOTH=1 node "$here/f368-regular-quotient.cjs" 8,12,24 0,1 50000 35
F368_TAGGED=1 F368_BOTH=1 node "$here/f368-regular-quotient.cjs" 8,12,24 0,1 50000 35
node "$here/f368-regular-ancestry.cjs" 25000 16 Q-ray
node "$here/f368-regular-ancestry.cjs" 25000 16 cut-8
node "$here/f368-regular-ancestry.cjs" 25000 16 cut-10-lineage
