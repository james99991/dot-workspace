#!/usr/bin/env bash
# Result sources are independently checked in Lean, not trusted as proposals.
set -euo pipefail
bb6=$1 donors=$2 ranges=$3 out=$4
mkdir -p "$out"
# Exactly the same original 2260-token suffix stays opaque at every cut.
cut=2260
for lo in {0..5000..500}; do
  hi=$((lo+500)); (( hi<=5341 )) || hi=5341
  name=ContextPart$hi
  H452_USE_JSON=1 node emit-symbolic-slice.cjs "$bb6" "$donors" "$ranges" "$lo" "$hi" "$name" > "$out/$name.json"
  n=$(python3 -c 'import json,sys; print(len(json.load(open(sys.argv[1]))["start"]["left"])-int(sys.argv[2]))' "$out/$name.json" "$cut")
  python3 emit-context-certificate.py "$out/$name.json" "$n" "$name" > "$out/H452$name.lean"
done
