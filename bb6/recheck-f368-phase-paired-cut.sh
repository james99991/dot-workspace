#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
node "$here/f368-phase-parser-audit.cjs"
node "$here/f368-single-tag-and-terminal-audit.cjs" json > "$tmp/guard.json"
cmp "$tmp/guard.json" "$here/f368-phase-parser-guard.json"
node "$here/f368-phase-terminal-width10-audit.cjs" json > "$tmp/terminal.json"
cmp "$tmp/terminal.json" "$here/f368-phase-terminal-width10-guard.json"
OUT="$tmp/gaps.json" node "$here/f368-phase-gap-ancestry.cjs"
cmp "$tmp/gaps.json" "$here/f368-phase-gap-bounded-guard.json"
node "$here/f368-phase-paired-cut-audit.cjs" json > "$tmp/paired.json"
cmp "$tmp/paired.json" "$here/f368-phase-paired-cut-guard.json"
for spec in trailing-parametric:TrailingParametric pure-pair-left10:PurePairLeft10 phase-parser:PhaseParser phase-paired-cut:PhasePairedCut; do
  name="F368${spec#*:}Certificate"
  node "$here/f368-generate-${spec%:*}.cjs" > "$tmp/$name.lean"
  python3 "$here/f368-split-trailing-parametric.py" "$tmp/$name.lean" "$tmp/compile"
done
cd "$tmp/compile"
python3 - "$here" <<'PY' > "$tmp/order"
from pathlib import Path
import shutil
import sys
repo = Path(sys.argv[1])
seen = set()
def visit(name):
    if name in seen:
        return
    p = Path(f"{name}.lean")
    if not p.is_file():
        source = repo / p
        if not source.is_file():
            raise FileNotFoundError(source)
        shutil.copyfile(source, p)
    seen.add(name)
    for line in p.read_text().splitlines():
        if line.startswith("import "):
            for dep in line.split()[1:]:
                if (repo / f"{dep}.lean").is_file() or Path(f"{dep}.lean").is_file():
                    visit(dep)
    print(name)
visit("F368PhasePairedCut")
PY
while IFS= read -r name; do
  printf 'Building %s\n' "$name"
  LEAN_PATH="$PWD" "${LEAN:-lean}" -j "${LEAN_JOBS:-1}" -s 65536 -o "$name.olean" "$name.lean"
done < "$tmp/order"
