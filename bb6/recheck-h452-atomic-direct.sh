#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
for file in H452Backward H452ShortRailSupport H452MixedTileSteps H452AtomicInverse H452AtomicCover H452MixedEntrance; do
  cp "$here/$file.lean" .
done
export LEAN_PATH="$PWD"
check() { "${LEAN:-lean}" -j 1 -s 65536 -o "$1.olean" "$1.lean"; }
check H452Backward
check H452ShortRailSupport
check H452MixedTileSteps
node "$here/h452-atomic-c-audit.cjs" json > atomic-c.json
out=H452AtomicStencil.lean; : > "$out"
first=1
for pair in 111:0 111:11 111:1000 111:10010 111:1010 110:0 110:11 110:1000 110:10010 110:10011 110:1010 110:1011 111:10011 111:1011 0011:00; do
  node "$here/h452-atomic-c-lean.cjs" "${pair%:*}" "${pair#*:}" < atomic-c.json > atomic-part.tmp
  if [ "$first" = 1 ]; then cat atomic-part.tmp; first=0; else tail -n +3 atomic-part.tmp; fi >> "$out"
done
check H452AtomicStencil
check H452AtomicInverse
check H452AtomicCover
check H452MixedEntrance
node "$here/h452-atomic-c-replay.cjs"
python3 - "$here" <<'PY' > "$tmp/deps"
from pathlib import Path
import shutil
import sys
repo = Path(sys.argv[1])
seen = set()
def visit(name):
    if name in seen:
        return
    seen.add(name)
    p = Path(f"{name}.lean")
    if not p.exists():
        shutil.copyfile(repo / p, p)
    for line in p.read_text().splitlines():
        if line.startswith("import "):
            for dep in line.split()[1:]:
                if (repo / f"{dep}.lean").is_file() or Path(f"{dep}.lean").is_file():
                    visit(dep)
    print(name)
visit("H452EscapeGuard")
PY
while IFS= read -r name; do
  if [ ! -f "$name.olean" ]; then check "$name"; fi
done < "$tmp/deps"
node "$here/h452-atomic-direct-product.cjs" lean > H452AtomicDirectCertificate.lean
check H452AtomicDirectCertificate
cp "$here/H452AtomicDirect.lean" .
check H452AtomicDirect
node "$here/h452-older-source-audit.cjs" > older-source.json
out=H452OlderStencil.lean; : > "$out"
first=1
for pair in 0100:1000 011:1000 0101:1000 1101:00; do
  node "$here/h452-atomic-c-lean.cjs" "${pair%:*}" "${pair#*:}" < older-source.json > older-part.tmp
  if [ "$first" = 1 ]; then cat older-part.tmp; first=0; else tail -n +3 older-part.tmp; fi >> "$out"
done
check H452OlderStencil
cp "$here/H452OlderSource.lean" .
check H452OlderSource
node "$here/h452-older-source-replay.cjs"
node "$here/h452-fork-pump-audit.cjs" > fork-pump.json
out=H452ForkPumpStencil.lean; : > "$out"
first=1
for pair in 00110:0100 00111:0100 00110010:0100100 001100111:0100100 001110010:0100100 0011100111:0100100 00010:0100100 000111:0100100; do
  node "$here/h452-atomic-c-lean.cjs" "${pair%:*}" "${pair#*:}" < fork-pump.json > fork-part.tmp
  if [ "$first" = 1 ]; then cat fork-part.tmp; first=0; else tail -n +3 fork-part.tmp; fi >> "$out"
done
check H452ForkPumpStencil
cp "$here/H452ForkPump.lean" .
check H452ForkPump
node "$here/h452-fork-aa-reader.cjs" json > terminal-reader.json
node "$here/h452-fork-aa-pad.cjs" < terminal-reader.json > terminal-padded.json
node "$here/h452-atomic-direct-product.cjs" lean fork-aa < terminal-padded.json > H452ForkAATerminalCertificate.lean
check H452ForkAATerminalCertificate
node "$here/h452-fork-aa-audit.cjs" json | node "$here/h452-fork-aa-adapt.cjs" > fork-aa-adapted.json
out=H452ForkAAStencil.lean; : > "$out"
first=1
for pair in 00101110:1101 000111:1101 01:110100100 01:110101 1111:100100 001101110:1010 0010111:1010 1:0 11:10; do
  node "$here/h452-atomic-c-lean.cjs" "${pair%:*}" "${pair#*:}" < fork-aa-adapted.json > fork-aa-part.tmp
  if [ "$first" = 1 ]; then cat fork-aa-part.tmp; first=0; else tail -n +3 fork-aa-part.tmp; fi >> "$out"
done
check H452ForkAAStencil
cp "$here/H452ForkAATerminal.lean" "$here/H452ForkAA.lean" .
check H452ForkAATerminal
check H452ForkAA
node "$here/h452-fork-aa-replay.cjs"
node "$here/h452-fork-bb-reader.cjs" | node "$here/h452-fork-aa-pad.cjs" > bb-terminal-padded.json
node "$here/h452-atomic-direct-product.cjs" lean fork-bb < bb-terminal-padded.json > H452ForkBBTerminalCertificate.lean
check H452ForkBBTerminalCertificate
cp "$here/H452ForkBBTerminal.lean" "$here/H452ForkBB.lean" .
check H452ForkBBTerminal
check H452ForkBB
node "$here/h452-debt-inverse-audit.cjs" > debt-inverse.json
node "$here/h452-atomic-c-lean.cjs" 110111 11 < debt-inverse.json > H452BBDebtStencil.lean
check H452BBDebtStencil
cp "$here/H452BBDebt.lean" "$here/H452BBDebtTerminal.lean" .
check H452BBDebt
node "$here/h452-fork-aa-pad.cjs" < "$here/bb-debt-terminal-reader.json" > debt-padded.json
node "$here/h452-atomic-direct-product.cjs" lean debt-terminal < debt-padded.json > H452BBDebtTerminalCertificate.lean
check H452BBDebtTerminalCertificate
check H452BBDebtTerminal
cp "$here/H452GuardedProduct.lean" "$here/H452ForkRailGuard.lean" .
check H452GuardedProduct
check H452ForkRailGuard
node "$here/h452-fork-bblong-reader.cjs" | node "$here/h452-fork-aa-pad.cjs" > bb-long-padded.json
node "$here/h452-atomic-direct-product.cjs" lean fork-bblong < bb-long-padded.json |
  node "$here/h452-fork-bblong-split.cjs" > long-rules
check H452ForkBBLongReaders
export FORK_LEAN_BIN="${LEAN:-lean}"
xargs -P "${FORK_LEAN_PARALLEL:-3}" -I{} bash -c   '"$FORK_LEAN_BIN" -j 1 -s 65536 -o "$1.olean" "$1.lean"' _ '{}' < long-rules
check H452ForkBBLongCertificate
cp "$here/H452ForkBBLong.lean" "$here/H452ForkBBLongBridge.lean" .
check H452ForkBBLong
check H452ForkBBLongBridge
