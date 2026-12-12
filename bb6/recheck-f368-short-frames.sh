#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
node "$here/f368-short-halt-candidate.cjs" literal json > "$tmp/guard.json"
cmp "$here/f368-short-halt-literal-guard.json" "$tmp/guard.json"
node "$here/f368-generate-short-frames.cjs" > "$tmp/generated.lean"
cmp "$here/F368ShortFramesCertificate.lean" "$tmp/generated.lean"
python3 - "$here" <<'PY' > "$tmp/order"
from pathlib import Path
import sys
root = Path(sys.argv[1])
seen = set()
def visit(name):
    if name in seen:
        return
    seen.add(name)
    for line in (root / f"{name}.lean").read_text().splitlines():
        if line.startswith("import "):
            for dep in line.split()[1:]:
                if (root / f"{dep}.lean").is_file():
                    visit(dep)
    print(name)
visit("F368ShortFrames")
PY
cd "$tmp"
while IFS= read -r name; do
  cp "$here/$name.lean" .
  printf 'Building %s\n' "$name"
  LEAN_PATH="$tmp" "${LEAN:-lean}" -j "${LEAN_JOBS:-2}" -s 65536 -o "$name.olean" "$name.lean"
done < "$tmp/order"

