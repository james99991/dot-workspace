#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
node "$here/f368-phase-stack-audit.cjs"
node "$here/f368-phase-gap-audit.cjs"
cd "$tmp"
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
    if not (repo/p).is_file():
        return
    seen.add(name)
    shutil.copyfile(repo/p,p)
    for line in p.read_text().splitlines():
        if line.startswith("import "):
            for dep in line.split()[1:]:
                visit(dep)
    print(name)
visit("F368PhaseStack")
visit("F368PhaseGap")
PY
while IFS= read -r name; do
  printf 'Building %s\n' "$name"
  LEAN_PATH="$PWD" "${LEAN:-lean}" -j "${LEAN_JOBS:-1}" -s 65536 -o "$name.olean" "$name.lean"
done < "$tmp/order"
