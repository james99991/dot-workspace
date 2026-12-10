#!/usr/bin/env bash
# First generate/compile the 5,341-call shard set with recheck-fifth-5341.sh.
# This shorter root uses the first 10 of those shards and an eight-call shard.
set -euo pipefail
bb6=$(realpath "$1")
out=$(realpath -m "$2")
src=fifth-repair-input/scale2592-proposal.jsonl
ranges=fifth-repair-input/uncertain-ranges.json
mkdir -p "$out/contextual-parts"
H452_USE_JSON=1 node emit-symbolic-slice.cjs "$bb6" "$src" "$ranges" 5000 5008 ContextPart5008 > "$out/contextual-parts/ContextPart5008.json"
k=$(python3 -c 'import json,sys; print(len(json.load(open(sys.argv[1]))["start"]["left"])-2260)' "$out/contextual-parts/ContextPart5008.json")
python3 emit-context-certificate.py "$out/contextual-parts/ContextPart5008.json" "$k" ContextPart5008 > "$out/contextual-parts/H452ContextPart5008.lean"
python3 compose-context-shards.py "$out/contextual-parts" Context5008 \
  ContextPart500 ContextPart1000 ContextPart1500 ContextPart2000 ContextPart2500 ContextPart3000 \
  ContextPart3500 ContextPart4000 ContextPart4500 ContextPart5000 ContextPart5008 > "$out/H452Context5008.lean"
H452_USE_JSON=1 node emit-symbolic-slice.cjs "$bb6" "$src" "$ranges" 0 5008 Context5008 > "$out/whole-5008.json"
python3 emit-context-root.py "$out/whole-5008.json" 164 Context5008 > "$out/H452ContextRoot5008.lean"
if [[ "${VERIFY_LEAN:-0}" == 1 ]]; then
  export LEAN_PATH="$out/contextual-parts:$out:$PWD:${LEAN_PATH:-}"
  lean=${LEAN_BIN:-lean}
  cd "$out"
  for m in contextual-parts/H452ContextPart5008 H452Context5008 H452ContextRoot5008; do
    "$lean" -j1 -s262144 -o "$m.olean" "$m.lean" 2>&1 | tee "$m.log"
    ! grep -Eq 'sorryAx|ofReduceBool|implemented_by' "$m.log"
  done
fi
