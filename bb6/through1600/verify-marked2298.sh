#!/usr/bin/env bash
# Run after building the pinned marked corridor, and the rooted scale-2298 link.
set -euo pipefail
lean="$(realpath "$1")"
work="$(realpath "$2")"
marked="$(realpath "$3")"
proposal="$(realpath "$4")"
src="$(cd "$(dirname "$0")" && pwd)"
cd "$work/e2"
export LEAN_PATH="$PWD:$marked:$PWD/final-wrappers:$PWD/p1-local:$PWD/pending-wrappers:$PWD/olean:$work/e1:$work/e1/olean:$work/e1/verify:$work/ordinary:$work:$work/proof:$work/split"
python3 "$src/emit-marked-start.py" "$proposal/ordinary2.jsonl" > H452ThroughMarked2298.lean
"$lean" -j1 -s 131072 -o H452ThroughMarked2298.olean H452ThroughMarked2298.lean | tee H452ThroughMarked2298.log
grep -Ex "'BB6\.H452\.blankH452ThroughMarked2298' depends on axioms: \[propext, (Classical\.choice, )?Quot\.sound\]" H452ThroughMarked2298.log
sha256sum H452ThroughMarked2298.olean
