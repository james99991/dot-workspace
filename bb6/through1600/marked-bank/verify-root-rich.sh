#!/usr/bin/env bash
# Requires the pinned marked corridor, the proven scale-2298 ancestors and original proposal.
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
for m in H452MarkedBankArithmetic H452NextGapBankTied H452NextLateBankTied H452MarkedBankOrdinaryLimit   H452NextGapExactWire H452NextGapExactFullWire H452NextGapExactMachine H452NextGapExactBankTied   H452NextLateFrontTied H452F4ExposedRetain H452NextGapRichMachine H452NextGapRichBankTied   H452NextLateRichTied H452MarkedFullOrdinary; do
  compile "$m" "$src/$m.lean"
done
root=H452Rooted2592Floor
extra=()
if [[ "${5:-}" == "--with-residual" || "${5:-}" == "--with-exposed" || "${5:-}" == "--with-bands" || "${5:-}" == "--with-head" ]]; then
  compile H452MarkedOrdinaryResidual "$src/H452MarkedOrdinaryResidual.lean"
  root=H452Rooted2592Rich
  extra+=(--with-residual)
fi
python3 "$src/emit-root-rich.py" "$src/.." "$proposal" "${extra[@]}" > "$root.lean"
compile "$root" "$PWD/$root.lean"
grep -Ex "'BB6\.H452\.blankH452MarkedThrough2592' depends on axioms: \[propext, (Classical\.choice, )?Quot\.sound\]" "$root.log"
if [[ "$root" == H452Rooted2592Rich ]]; then
  for m in H452OrdinaryFullReadout H452OrdinaryOffsetReadout H452ExposedOffsetReadout H452ExactBankAfterOrdinary H452RetiredHeadFloor H452PayloadLiteral H452PayloadCore H452Rooted2592AnchorReadout H452Next2592FirstPayload H452SymbolicPrimitives H452SymbolicLiteral H452SymbolicCore H452SymbolicAcc; do
    compile "$m" "$src/$m.lean"
  done
  grep -Ex "'BB6\.H452\.blankH452Scale2592Readout' depends on axioms: \[propext, (Classical\.choice, )?Quot\.sound\]" H452Rooted2592AnchorReadout.log
fi

if [[ "${5:-}" == "--with-exposed" || "${5:-}" == "--with-bands" || "${5:-}" == "--with-head" ]]; then
  python3 "$src/emit-root-exposed.py" "$src/emit-root-rich.py" "$src/.." "$proposal" > H452Rooted2592Exposed.lean
  compile H452Rooted2592Exposed "$PWD/H452Rooted2592Exposed.lean"
  compile H452Rooted2592ExposedDeltas "$src/H452Rooted2592ExposedDeltas.lean"
  grep -Ex "'BB6\.H452\.blankH452Scale2592ExposedDeltas' depends on axioms: \[propext, (Classical\.choice, )?Quot\.sound\]" H452Rooted2592ExposedDeltas.log
  grep -Ex "'BB6\.H452\.blankH452MarkedThrough2592Exposed' depends on axioms: \[propext, (Classical\.choice, )?Quot\.sound\]" H452Rooted2592Exposed.log
fi

if [[ "${5:-}" == "--with-bands" ]]; then
  python3 "$src/emit-root-bands.py" "$src/emit-root-exposed.py" "$src/emit-root-rich.py" "$src/.." "$proposal" > H452Rooted2592Bands.lean
  compile H452Rooted2592Bands "$PWD/H452Rooted2592Bands.lean"
  grep -Ex "'BB6\.H452\.blankH452MarkedThrough2592Bands' depends on axioms: \[propext, (Classical\.choice, )?Quot\.sound\]" H452Rooted2592Bands.log
fi

if [[ "${5:-}" == "--with-head" ]]; then
  python3 "$src/emit-root-bands-head.py" "$src/emit-root-exposed.py" "$src/emit-root-rich.py" "$src/.." "$proposal" --with-head > H452Rooted2592BandsAndHead.lean
  compile H452Rooted2592BandsAndHead "$PWD/H452Rooted2592BandsAndHead.lean"
  grep -Ex "'BB6\.H452\.blankH452MarkedThrough2592BandsAndHead' depends on axioms: \[propext, (Classical\.choice, )?Quot\.sound\]" H452Rooted2592BandsAndHead.log
  for m in H452SymbolicMintedWidth H452SymbolicFrameProof H452SymbolicSeedBranches H452SymbolicExposureEven H452Rooted2592SymbolicSeed; do
    compile "$m" "$src/$m.lean"
  done
  grep -Ex "'BB6\.H452\.Symbolic\.blankH452HasSymbolicSeed' depends on axioms: \[propext, (Classical\.choice, )?Quot\.sound\]" H452Rooted2592SymbolicSeed.log
fi
