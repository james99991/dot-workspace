#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
node "$here/f368-trailing-parametric-widen.cjs" > "$tmp/guard.json"
cmp "$tmp/guard.json" "$here/f368-trailing-parametric-guard.json"
node "$here/f368-trailing-parametric-replay.cjs"
node "$here/f368-generate-trailing-parametric.cjs" audit
node "$here/f368-generate-trailing-parametric.cjs" > "$tmp/F368TrailingParametricCertificate.lean"
python3 "$here/f368-split-trailing-parametric.py" "$tmp/F368TrailingParametricCertificate.lean" "$tmp/compile"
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
            return
        shutil.copyfile(source, p)
    seen.add(name)
    for line in p.read_text().splitlines():
        if line.startswith("import "):
            for dep in line.split()[1:]:
                visit(dep)
    print(name)
visit("F368TrailingParametric")
PY
while IFS= read -r name; do
  printf 'Building %s\n' "$name"
  LEAN_PATH="$PWD" "${LEAN:-lean}" -j "${LEAN_JOBS:-1}" -s 65536 -o "$name.olean" "$name.lean"
done < "$tmp/order"
