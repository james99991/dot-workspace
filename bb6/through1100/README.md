# H452: attempted blank-tape certificate through scale 1100

The starting point is the second exact scale-1080 configuration checked
by [run 48065406808](https://github.com/james99991/dot-workspace/actions/runs/48065406808).
The counted proposal crosses two exceptional portions: the next matching
configuration has scale 1090 after 720,426 counted calls, then the
machine returns to scale 1084 after another 249,345 counted calls.
At the latter configuration, eight ordinary returns pass the arithmetic
guards. The ninth is not covered: its inherited width at index 11 is too
small, even under the weaker width theorem.

The workflow checks every exceptional portion in Lean and links exact
clocks and entire configurations before applying the ordinary theorem.
The counted proposal alone is not a certificate. A successful run would
certify a finite blank-tape prefix, not a halt or nonhalt verdict.
