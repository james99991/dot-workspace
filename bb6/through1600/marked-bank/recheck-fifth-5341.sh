#!/usr/bin/env bash
# Run from the marked-bank directory. Supply the BB6 Node model
# directory (normally the parent parent bb6/) and an empty output folder.
set -euo pipefail
bb6=$(realpath "$1")
out=$(realpath -m "$2")
src=fifth-repair-input/scale2592-proposal.jsonl
ranges=fifth-repair-input/uncertain-ranges.json
bash verify-context-shards.sh "$bb6" "$src" "$ranges" "$out/contextual-parts"
python3 compose-context-shards.py "$out/contextual-parts" Context5341 \
  ContextPart500 ContextPart1000 ContextPart1500 ContextPart2000 ContextPart2500 ContextPart3000 \
  ContextPart3500 ContextPart4000 ContextPart4500 ContextPart5000 ContextPart5341 > "$out/H452Context5341.lean"
H452_USE_JSON=1 node emit-symbolic-slice.cjs "$bb6" "$src" "$ranges" 0 5341 Context5341 > "$out/whole.json"
python3 emit-context-root.py "$out/whole.json" 164 Context5341 > "$out/H452ContextRoot5341.lean"
proof_root=$PWD
(cd "$out"; sha256sum -c "$proof_root/fifth-repair-input/SHA256SUMS")
if [[ "${VERIFY_LEAN:-0}" == 1 ]]; then
  export LEAN_PATH="$out/contextual-parts:$out:$proof_root:${LEAN_PATH:-}"
  lean=${LEAN_BIN:-lean}
  cd "$out"
  run() {
    "$lean" -j1 -s262144 -o "$1.olean" "$1.lean" 2>&1 | tee "$1.log"
    ! grep -Eq 'sorryAx|ofReduceBool|implemented_by' "$1.log"
  }
  for n in 500 1000 1500 2000 2500 3000 3500 4000 4500 5000 5341; do
    run "contextual-parts/H452ContextPart$n"
  done
  run H452Context5341
  run H452ContextRoot5341
fi
