#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
node "$here/h452-ladder-literal-audit.cjs"
node "$here/h452-ladder-pumped-cone-audit.cjs" json > "$tmp/cone.json"
cmp "$tmp/cone.json" "$here/h452-ladder-pumped-cone.json"
node "$here/h452-ladder-product.cjs" lean > "$tmp/source.lean"
python3 "$here/h452-split-ladder-product.py" "$tmp/source.lean" "$tmp/compile"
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
visit("H452LadderExclusion")
PY
while IFS= read -r name; do
  printf 'Building %s\n' "$name"
  LEAN_PATH="$PWD" "${LEAN:-lean}" -j "${LEAN_JOBS:-1}" -s 65536 -o "$name.olean" "$name.lean"
done < "$tmp/order"
