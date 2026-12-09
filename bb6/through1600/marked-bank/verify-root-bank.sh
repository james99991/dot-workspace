#!/usr/bin/env bash
# Requires the pinned marked corridor, rooted scale-2298 ancestors and original proposal.
set -euo pipefail
lean="$(realpath "$1")"
work="$(realpath "$2")"
marked="$(realpath "$3")"
proposal="$(realpath "$4")"
src="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$work/bank"
cd "$work/bank"
export LEAN_PATH="$PWD:$marked:$work/e3:$work/e2:$work/e2/final-wrappers:$work/e2/p1-local:$work/e2/pending-wrappers:$work/e2/olean:$work/e1:$work/e1/olean:$work/e1/verify:$work/ordinary:$work:$work/proof:$work/split"
compile() {
  local name="$1" path="$2"
  if [[ "$PWD/$name.lean" != "$path" ]]; then cp "$path" "$name.lean"; fi
  "$lean" -j1 -s 262144 -o "$name.olean" "$name.lean" | tee "$name.log"
  ! grep -Eq 'sorryAx|ofReduceBool|implemented_by' "$name.log"
}
compile H452WeakOrdinaryPrepay "$src/../H452WeakOrdinaryPrepay.lean"
for m in H452MarkedBankArithmetic H452NextGapBankTied H452NextLateBankTied H452MarkedBankOrdinaryLimit; do
  compile "$m" "$src/$m.lean"
done
python3 "$src/emit-root-bank.py" "$src/.." "$proposal" > H452Rooted2300ExactBank.lean
compile H452Rooted2300ExactBank "$PWD/H452Rooted2300ExactBank.lean"
for thm in blankH452Marked2300ExactPenult blankH452Marked2300ExactOrdinaryCap; do
  grep -Ex "'BB6\.H452\.${thm}' depends on axioms: \[propext, (Classical\.choice, )?Quot\.sound\]" H452Rooted2300ExactBank.log
done
