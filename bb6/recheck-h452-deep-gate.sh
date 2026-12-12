#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
node "$here/h452-deeper-c-gate-audit.cjs" json > data.json
for file in H452Backward H452GateRightPrefix H452DeepGateSupport H452DeepGate; do
  cp "$here/$file.lean" .
done
export LEAN_PATH="$PWD"
export LEAN_BIN="${LEAN:-lean}"
for file in H452Backward H452GateRightPrefix H452DeepGateSupport; do
  "$LEAN_BIN" -j 1 -s 65536 -o "$file.olean" "$file.lean"
done
for left in 110010 1100111 1110010 11100111; do
  node "$here/h452-deep-gate-index.cjs" data.json "$left" "${1:-12}" > "H452DeepGate$left.lean"
done
printf '%s\n' 110010 1100111 1110010 11100111 |
  xargs -P "${LEAN_PARALLEL:-2}" -I{} bash -c     '"$LEAN_BIN" -j 1 -s 65536 -o "H452DeepGate$1.olean" "H452DeepGate$1.lean"' _ '{}'
"$LEAN_BIN" -j 1 -s 65536 H452DeepGate.lean
