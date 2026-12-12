#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
for file in H452Backward H452GateRightPrefix H452DeepGateSupport H452DeepGate H452ShortRailSupport H452ShortOriginTransport H452GateTileOrigin; do
  cp "$here/$file.lean" .
done
export LEAN_PATH="$PWD"
check() { "${LEAN:-lean}" -j 1 -s 65536 -o "$1.olean" "$1.lean"; }
check H452Backward
check H452GateRightPrefix
check H452DeepGateSupport
check H452ShortRailSupport
node "$here/h452-deeper-c-gate-audit.cjs" json > data.json
for lhs in 110010 1100111 1110010 11100111; do
  name="H452DeepGate$lhs"
  node "$here/h452-deep-gate-index.cjs" data.json "$lhs" 7 > "$name.lean"
  check "$name"
done
check H452DeepGate
for lhs in 111 110010 1100111 1110010 11100111; do
  name="H452DeepOrigin$lhs"
  node "$here/h452-deep-origin-audit.cjs" "$lhs" > "$name.lean"
  check "$name"
done
check H452ShortOriginTransport
check H452GateTileOrigin
for lhs in 110010 1100111 1110010 11100111; do
  for rhs in 1001100 1001101 1011011 1011110; do
    name="H452OtherGate${lhs}R${rhs}"
    node "$here/h452-other-gate-proof.cjs" "$lhs" "$rhs" > "$name.lean"
    check "$name"
  done
done
node "$here/h452-all-gate-proof.cjs" > H452AllGateOrigin.lean
check H452AllGateOrigin
node "$here/h452-other-gate-replay.cjs"
