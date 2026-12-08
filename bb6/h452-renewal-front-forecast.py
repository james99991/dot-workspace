"""Fit two counted episodes and audit all words in holdouts and forecasts.

Usage: python3 bb6/h452-renewal-front-forecast.py episode-ledgers*.jsonl
Each ledger row has before/after decimal width arrays, scales and relativeTime.
Reports finite arithmetic evidence and forecasts, not transitions proved from blank.
"""
from fractions import Fraction as Q
import hashlib
import json
import sys

CUT = [281, 284, 349, 496, 497, 497, 502, 507, 601]
COST = [22, 26, 17, 3, 4, 22, 10, 14, 14]
EDGE = {0: (Q(22), -8), 1: (Q(974, 3), Q(-61000424, 3)),
        2: (Q(17), -8), 8: (Q(57386, 3), Q(-61000424, 3))}
ORDINARY = [281, 1, 63, 146, 0, 0, 0, 8, 97]


def unpack(row):
    return (int(row["beforeScale"]), list(map(int, row["before"])),
            int(row["afterScale"]), list(map(int, row["after"])),
            int(row["relativeTime"]))


def exact(x):
    assert x.denominator == 1
    return int(x)


def model(s, a, b):
    n0, w0, n1, v0, t0 = a
    m0, x0, m1, z0, u0 = b
    cut = CUT[s]
    offset = len(v0) - len(w0)
    assert len(z0) - len(x0) == offset
    scale = Q(n1, n0)
    assert scale == Q(m1, m0) == Q(4) ** offset
    widths = lambda p, q: [Q(y-x, m0-n0) for x, y in zip(p, q, strict=True)]
    left = widths(w0[:cut], x0[:cut])
    right = widths(v0[:cut+offset], z0[:cut+offset])
    tN = Q(u0-t0, m0-n0).limit_denominator(2**30)
    th = Q(u0-t0-tN*(m0-n0),len(x0)-len(w0))
    assert th.denominator == 1 and abs(th) < 1000

    def predict(n, w):
        h = len(w)
        assert w[-1] == 2 and n == 4**(h+1)
        front = [exact(v+a*(n-n0)) for v, a in zip(w0[:cut], left)]
        assert front == w[:cut], f"phase {s}: incompatible input front"
        out = [exact(v+a*(n-n0)) for v, a in zip(v0[:cut+offset], right)]
        for j in range(cut, h-1):
            D = 4**(h-j)
            a, c = EDGE.get(s, (Q(COST[s]), 0)) if j == cut else (Q(COST[s]), 0)
            out.append(w[j]-exact((a*D+c)/4))
        out.append(2)
        assert all(w >= 2 for w in out)
        t = exact(t0+tN*(n-n0)+th*(h-len(w0)))
        return exact(n*scale), out, t

    return predict, (tN, th)


def ordinary(n, w, k):
    for _ in range(k):
        assert n == 4**(len(w)+1)
        head_charge = n//4 + (1039*n//8-775823)//3
        assert w[0] >= head_charge
        cost = [7*n//(4**(j+1)*2) for j in range(1,len(w)-1)]
        assert all(v >= c+2 for v,c in zip(w[1:-1],cost))
        w = [2303*(4*n)//8+4824759, w[0]+2-head_charge,
             *(v-c for v,c in zip(w[1:-1],cost)), 2]
        n *= 4
    return n, w


def digest(data):
    return hashlib.sha256(json.dumps(data,separators=(",",":")).encode()).hexdigest()


def main(paths):
    rows = {}
    for p in paths:
        for line in open(p):
            x = json.loads(line); i=x["index"]
            a = unpack(x)
            assert i not in rows or a == rows[i]
            rows[i] = a
    rules = []
    for s in range(9):
        fit, clock = model(s, rows[s], rows[s+10])
        checked = 0
        for base in (0,10,19,28):
            if (r := rows.get(s+base)) is not None:
                assert fit(*r[:2]) == r[2:], f"phase {s}, event {s+base}"
                checked += int(base >=19)
        print(f"phase {s}: {checked} held-out complete packets and clocks passed; dT={clock[0]} dN+{clock[1]} dh")
        rules.append(fit)
    last = max(i for i in rows if 28<=i<=36)
    n,w,_=rows[last][2:]
    for i in range(last+1, 37):
        s=i-28
        n,w = ordinary(n,w,ORDINARY[s])
        e = n.bit_length()-1
        n,w,t = rules[s](n,w)
        print(json.dumps({"forecast":i, "inputExponent":e,"outputExponent":n.bit_length()-1,
                          "outputWords":len(w), "outputClockAndWordsSha256":digest([str(n),str(t),list(map(str,w))])}))


if __name__ == "__main__":
    main(sys.argv[1:])
