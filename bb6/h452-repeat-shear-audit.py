"""Audit the next older-reserve return; both ledgers are prepared replay only.

Usage: python3 bb6/h452-repeat-shear-audit.py EVENTS58-61.jsonl
Or pass the event 58 and events 59–61 ledgers separately.
Coordinates are counted from the rightmost word, whose index is zero.
"""
from collections import Counter
import hashlib
import json
import sys


def load(path):
    with open(path) as f:
        return [json.loads(row) for row in f]


def widths(row, key):
    return list(map(int, reversed(row[key])))


def widths_at(row, key, j):
    return int(row[key][-1-j])


def power_of_two(x):
    x = int(x)
    assert x > 0 and x & (x - 1) == 0
    return x.bit_length() - 1


def credit(width, j):
    return (width - 2) // 4**j


def audit(old, middle, row):
    assert [old["index"], *(r["index"] for r in middle), row["index"]] == [58, 59, 60, 61]
    a, b = widths(row, "before"), widths(row, "after")
    assert a[0] == b[0] == 2 and len(a) == 4414 and len(b) == 4408
    assert power_of_two(row["beforeScale"]) == 8830
    assert power_of_two(row["afterScale"]) == 8818
    digest = hashlib.sha256(json.dumps([row["afterScale"], row["relativeTime"], row["after"]],
        separators=(",", ":")).encode()).hexdigest()
    assert digest == "0b82fb2e1f6819f3696c6452719a233fc4135b15c86cc926dc0b741d04d0e617"
    j0 = 1146
    pre, post = widths(old, "before"), widths(old, "after")
    for match in range(1, j0 - 1):
        assert a[match] - b[match] == 8*4**match
    edge = j0 - 1
    assert 3*(b[edge]-a[edge])+57368*4**edge == 15250106
    assert (credit(a[j0], j0), credit(b[j0], j0)) == (5, 57341)
    for j in range(1, j0+1):
        D = 4**j
        x = widths_at(old, "after", j)
        for previous in middle:
            assert widths_at(previous, "before", j) == x
            x -= 3*D
            assert widths_at(previous, "after", j) == x
        assert a[j] == x - 255*14*D


    # The first marked coordinate fixes the common residual shear coefficient.
    # Check all other matching bands independently at each right index.
    _, e0 = divmod(a[j0]-2, 4**j0)
    _, f0 = divmod(b[j0]-2, 4**j0)
    grad = f0 - 16*e0 + 5*4**j0 + 76250500
    assert grad < 0
    exact = Counter()
    cohort = Counter()
    for j in range(j0, len(b)-1):
        D = 4**j
        p, e = divmod(a[j]-2, D)
        q, f = divmod(b[j]-2, D)
        loss = 76250500 - grad*4**(j-j0)
        if f == 16*e - 5*D - loss:
            exact[q-16*p] += 1
        if j >= len(pre)-1:
            continue
        g = credit(post[j], j) - 4*credit(pre[j], j)
        if g in (13, 181, 3541, 14293, 229333) and q == 16*p+32*g-56051:
            assert p == credit(post[j], j) - 3576
            assert q == 64*credit(pre[j], j) + 48*g - 113267
            cohort[g] += 1
    assert exact == {7282605:1573, 57261:949, 401325:274, -50259:60}
    assert cohort == {229333:1559, 3541:950, 14293:273, 181:60}
    print(json.dumps({"scope": "prepared counted-model return, not blank reachability",
        "event": row["index"], "digest": digest, "protectedThrough": j0-2,
        "markedCredit": [5,57341], "exactShearBands": exact,
        "earlierGainCohorts": cohort, "unfittedShearCoordinates": len(b)-1-j0-sum(exact.values())}))


if __name__ == "__main__":
    if len(sys.argv) == 2:
        old, *middle, row = load(sys.argv[1])
    else:
        old = load(sys.argv[1])[-1]
        *middle, row = load(sys.argv[2])
    audit(old, middle, row)
