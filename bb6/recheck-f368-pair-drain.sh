#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
for source in F368PairDrainCut F368RawFourTrigger; do
  log="$(mktemp)"
  "${LEAN:-lean}" "$source.lean" | tee "$log"
  if grep -Eq 'sorryAx|ofReduceBool|implemented_by' "$log"; then
    rm -f "$log"
    exit 1
  fi
  rm -f "$log"
done
node f368-pair-drain.cjs
if [[ "${1:-}" == --bdd ]]; then
  node f368-pair-hazard-backward.cjs 200000
  node f368-pair-hazard-bdd.cjs 220000
fi
