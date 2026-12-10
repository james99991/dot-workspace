#!/usr/bin/env bash
# Use pinned Lean 4.36.0-rc2 with prebuilt imports on LEAN_PATH.
set -euo pipefail
bb6="$(realpath "$1")"
src="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
cd "$src"
export LEAN_PATH="$out:$src${LEAN_PATH:+:$LEAN_PATH}"
lean_bin="${LEAN_BIN:-lean}"
for m in H452ExactPostpayAbstract H452CanonPayerEnvelope H452FullDigitSingleMark; do
  "$lean_bin" -j1 -s262144 -o "$out/$m.olean" "$m.lean" 2>&1 | tee -a "$out/audit.log"
done
for name in h452ExactPostpayAbstract h452PayerEnvelope h452FullDigitsFromSingleMark h452FullDigitsExactExposedWidth; do
  grep -F "$name" "$out/audit.log"
done
! grep -Eq 'sorryAx|ofReduceBool|implemented_by' "$out/audit.log"
H452_CANONICAL_JSON=1 node audit-fifth-canonical-transfer.cjs "$bb6" \
  fifth-repair-input/scale2592-proposal.jsonl fifth-repair-input/uncertain-ranges.json \
  > "$out/canonical.json"
node audit-rooted-budget-band.cjs "$out/canonical.json"
