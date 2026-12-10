#!/usr/bin/env bash
# Run with Lean 4.36.0-rc2 and prebuilt imports available on LEAN_PATH.
set -euo pipefail
out="$(realpath "$1")"
src="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
(cd "$out"; sha256sum -c "$src/fifth-rooted-source.SHA256SUMS")
obj="$(mktemp -d)"
trap 'rm -rf "$obj"' EXIT
export LEAN_PATH="$obj:$out/contextual-parts:$out:$src${LEAN_PATH:+:$LEAN_PATH}"
lean_bin="${LEAN_BIN:-lean}"
cd "$src"
for module in H452CanonFrontBulk H452CanonicalRootBulk H452FifthCanonicalBudget \
  H452CanonJoinScaffold H452CanonJoinBudget H452CanonJoinEntryConcrete \
  H452CanonEntryFold H452CanonEntryRightFold H452CanonEntryLeftCalc \
  H452CanonEntryJoin H452CanonJoinFinishTransfer H452CanonJoinFinishExit; do
  "$lean_bin" -j1 -s262144 -o "$obj/$module.olean" "$module.lean" 2>&1 | tee -a "$obj/audit.log"
done
grep -F 'blankH452ThroughCanonical42661' "$obj/audit.log"
grep -F 'blankH452ThroughCanonical42796' "$obj/audit.log"
if grep -Eq 'sorryAx|ofReduceBool|implemented_by' "$obj/audit.log"; then
  echo 'Unexpected Lean proof dependency' >&2
  exit 1
fi
