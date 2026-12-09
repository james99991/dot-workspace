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
if [[ -f "$src/../H452MarkedAncestorClock.lean" ]]; then
  cp "$src/../H452MarkedAncestorClock.lean" .
  "$lean" -j1 -s 131072 -o H452MarkedAncestorClock.olean H452MarkedAncestorClock.lean
fi
if [[ "$src/H452RootedMark2298Lineage.lean" != "$PWD/H452RootedMark2298Lineage.lean" ]]; then
  cp "$src/H452RootedMark2298Lineage.lean" .
fi
if [[ ! -s H452RootedMark2298Lineage.olean || H452RootedMark2298Lineage.lean -nt H452RootedMark2298Lineage.olean ]]; then
  "$lean" -j1 -s 131072 -o H452RootedMark2298Lineage.olean H452RootedMark2298Lineage.lean | tee H452RootedMark2298Lineage.log
fi
grep -Ex "'BB6\.H452\.h452RootedMark2298Exact' depends on axioms: \[propext, (Classical\.choice, )?Quot\.sound\]" H452RootedMark2298Lineage.log
for _ in $(seq 1 300); do
  [[ -s "$marked/H452MarkedSuffixSpend.olean" ]] && break
  sleep 2
done
test -s "$marked/H452MarkedSuffixSpend.olean"
python3 "$src/emit-marked-start.py" "$proposal/ordinary2.jsonl" > H452ThroughMarked2298.lean
"$lean" -j1 -s 131072 -o H452ThroughMarked2298.olean H452ThroughMarked2298.lean | tee H452ThroughMarked2298.log
grep -Ex "'BB6\.H452\.blankH452ThroughMarked2298' depends on axioms: \[propext, (Classical\.choice, )?Quot\.sound\]" H452ThroughMarked2298.log
grep -Ex "'BB6\.H452\.blankH452HasScale2300Donor' depends on axioms: \[propext, (Classical\.choice, )?Quot\.sound\]" H452ThroughMarked2298.log
grep -Ex "'BB6\.H452\.blankH452Marked2300RetainedFunds' depends on axioms: \[propext, (Classical\.choice, )?Quot\.sound\]" H452ThroughMarked2298.log
sha256sum H452ThroughMarked2298.olean
