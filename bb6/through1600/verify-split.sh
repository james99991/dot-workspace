#!/usr/bin/env bash
set -euo pipefail
root="$(realpath "$1")"
lean_exe="$(realpath "$2")"
shard="$3"
parts="${4:-4}"
[[ "$shard" =~ ^(E0P6|E0P11|E1P2|E1P3|E1P4|E1P6|E1P9|E1P14|E1P16|E1P21|E1P24|E1P25|E2P1|E2P8|E2P9|E2P11|E2P16|E2P18|E2P21|E2P26|E2P28|E2P29|E2P32)$ ]]
[[ "$parts" =~ ^[2-8]$ ]]
export LEAN_PATH="$root/proof:$root/split"
cd "$root/split"
check() {
  local f="$1" lemma="BB6.H452.h${1:1}"
  if [[ ! -s "$f.olean" ]] || ! grep -Fq "'$lemma'" "$f.log" || grep -Eq 'sorryAx|ofReduceBool|implemented_by' "$f.log"; then
    rm -f "$f.olean"
    (time "$lean_exe" -j1 -s 131072 -o "$f.olean" "$f.lean") > "$f.log" 2>&1
  fi
  python3 - "$f.log" "$lemma" <<'PY'
import re,sys
s=open(sys.argv[1]).read()
name=re.escape(f"'{sys.argv[2]}'")
m=re.search(name+r" depends on axioms: \[([^\]]+)\]",s)
assert m and set(re.sub(r"\s","",m[1]).split(",")) <= {"propext","Classical.choice","Quot.sound"},s
print(m[0],flush=True)
PY
}
for ((i=0;i<parts;i++)); do check "H452Late2298${shard}Part$i"; done
check "H452Late2298${shard}"
