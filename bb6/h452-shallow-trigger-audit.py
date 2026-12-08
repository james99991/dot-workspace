"""Audit the measured shallow bias at consecutive prepared/counting returns."""
import json
import sys

delta = 15250102 * 4**280 + 22
rows = {}
for path in sys.argv[1:]:
    with open(path) as f:
        for line in f:
            row = json.loads(line)
            i = row["index"]
            assert i not in rows or rows[i] == row
            rows[i] = row

count = 0
for i in [0, 10, 19, 28, 37, 46, 55]:
    if i not in rows or i+1 not in rows:
        continue
    a, b = rows[i], rows[i+1]
    N = int(a["afterScale"])
    M = int(b["beforeScale"])
    D = N // 4**3
    assert M == 4*N and M // 4**4 == D
    w = int(a["after"][2])
    v = int(b["before"][3])
    assert delta + 2 <= D//2
    assert w == 4*D-delta and v == D//2-delta
    assert w >= 7*D//2+2 and 4*w < 19*D+8 and v < D+2
    print(json.dumps({"returns": [i, i+1], "afterExponent": N.bit_length()-1,
        "markedBias": "15250102*4^280+22", "scope": "exact ledger arithmetic"}))
    count += 1
assert count
