#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
node "$here/f368-left-shards-candidate.cjs" compact json > "$tmp/guard.json"
cmp "$tmp/guard.json" "$here/f368-left-shards-guard.json"
mkdir "$tmp/monolith"
node "$here/f368-generate-stop-left.cjs" > "$tmp/monolith/F368StopLeftCertificate.lean"
python3 "$here/f368-split-stop-certificate.py" "$tmp/monolith/F368StopLeftCertificate.lean" "$tmp"
python3 - "$here" "$tmp" <<'PY' > "$tmp/order"
from pathlib import Path
import shutil
import sys
repo, root = map(Path, sys.argv[1:])
seen = set()
def visit(name):
    if name in seen:
        return
    seen.add(name)
    p = root / f"{name}.lean"
    if not p.is_file():
        shutil.copyfile(repo / p.name, p)
    for line in p.read_text().splitlines():
        if line.startswith("import "):
            for dep in line.split()[1:]:
                depfile = f"{dep}.lean"
                if (root / depfile).is_file() or (repo / depfile).is_file():
                    visit(dep)
    print(name)
visit("F368StopLeft")
PY
cd "$tmp"
while IFS= read -r name; do
  printf 'Building %s\n' "$name"
  LEAN_PATH="$tmp" "${LEAN:-lean}" -j "${LEAN_JOBS:-1}" -s 65536 -o "$name.olean" "$name.lean"
done < "$tmp/order"
