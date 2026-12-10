#!/usr/bin/env bash
# Usage: LEAN_BIN=lean LEAN_PATH=<prebuilt pinned imports> bash "$0" <bb6 dir>
# The latter directory contains h452-frontier-big.cjs and h452-fast-counted.cjs.
set -euo pipefail
bb6="$(realpath "$1")"
src="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
cd "$src"
export LEAN_PATH="$out:$src${LEAN_PATH:+:$LEAN_PATH}"
lean_bin="${LEAN_BIN:-lean}"
for pair in transfer:TransferLiteral return79:ReturnLiteral junction:Junction small-exit:SmallExitLiteral; do
  node "emit-post-w10-${pair%:*}.cjs" "$bb6" > "$out/Generated.lean"
  cmp "$out/Generated.lean" "H452PostW10${pair#*:}.lean"
done
for module in H452PostW10Reverse H452PostW10TransferLedger H452PostW10TransferLiteral \
  H452PostW10Transfer H452PostW10TransferFold H452PostW10GrowingBudget \
  H452PostW10ReturnLiteral H452PostW10Return H452PostW10Junction \
  H452PostW10SmallExitLiteral H452PostW10SmallExit; do
  "$lean_bin" -j1 -s262144 -o "$out/$module.olean" "$module.lean" 2>&1 | tee -a "$out/audit.log"
done
grep -F 'h452PostW10TransferOneWidth' "$out/audit.log"
grep -F 'h452PostW10TransferToReverse' "$out/audit.log"
grep -F 'h452PostW10ReverseToTransfer' "$out/audit.log"
grep -F 'h452PostW10SmallExit' "$out/audit.log"
if grep -Eq 'sorryAx|ofReduceBool|implemented_by' "$out/audit.log"; then
  echo 'Unexpected Lean proof dependency' >&2
  exit 1
fi
node audit-post-w10-normalization.cjs "$bb6" \
  fifth-repair-input/scale2592-proposal.jsonl \
  fifth-repair-input/uncertain-ranges.json
