# F321: exact High/Far intervals and reset-ray terminal sieve

The known counter reduction for F321 starts at (1,1). This analysis
works on the counter map; it is not a new verification of that source
bridge or a blank-tape verdict.

Let T=a+d+4 and A=a+2. The real High move is
(T+1, 2A-T) with guard 2A >= T+2. The real Far move is (T+6, 4A)
with guard 4A <= T+3. Use virtual bit lengths one and two, respectively.
The stopping gate is 2A=T+1. No guard is imposed at the intermediate
virtual bit of Far.

At fixed T0 after j virtual bits, maintain A = p*A0-v with p=2^j,
and exactly update T and v. High clips A0 below by the integer
ceiling of (2v+T+2)/(2p); Far clips it above by the floor of
(4v+T+3)/(4p). Starting domain 2 <= A0 <= T0-3 enforces
a>=0 and d>=1. At a real boundary, a terminal value exists only if
T+1+2v is divisible by 2p, and that quotient lies in the surviving
interval. A cutoff in virtual bits can overshoot by one. For n near
log2(T0), at most a constant number of integers survive in each interval,
because the final width is O(T0+n) and p>=2^n. There are O(phi^n)
compositions of n or n+1 from block sizes one and two. Thus the set
without a reset or halt for that long is sublinear at fixed T0.
This argument alone does not exclude any specific authentic path.

There is a separate exact inverse sieve at fixed initial d, useful at
resets. In this case T=A0+t, A=h*A0-v. High changes (t,h,v) to
(t+1,2h-1,2v+t) and imposes (2h-1)A0 >= 2v+t+2. Far changes
it to (t+6,4h,4v) and imposes (4h-1)A0 <= 4v+t+3. The terminal
equation is (2h-1)A0=t+1+2v. Since h starts at 1 and never drops below
1, a fixed real word has at most one candidate initial A0 per ray.
A candidate is tested against every guard before claiming a hit.

## Independent tests

- node f321-hf-interval.cjs --selftest: 186,912 starts compared
  with forward counter evaluation, for both finite survival and terminal
  leaves. At T0=256, 65,536, 1,048,576, the respective survival counts
  were 44, 2,228, and 15,296 after 8, 16, and 20 virtual bits.
- node f321-hf-reset-ray.cjs: exact DFS for 2 <= A0 <= 100,000
  and at most 96 virtual bits, cross-checked against the forward
  counter. Found 23 terminal anchors at d=1 and 19 at d=2; of these,
  10 and 3 are in the image of the corresponding reset operations.
  A reset image is not the same thing as authentic reachability.
- For example Equal at prepared (10,10) resets to (24,1) and reaches
  gate (14,13) through HH; Middle at prepared (16,18) resets to (70,2)
  and reaches (38,37) through HHH. Merely requiring a genuine reset
  output cannot establish blank nonhalting.
- A mixed-word example also occurs in the genuine reset image:
  Equal at prepared (30,30) gives (64,1). Four Highs reach (8,61),
  then Far reaches (38,37), the terminal gate. This is not a blank-path
  witness and shows that the terminal obstruction is not limited to
  one repeated branch.

## Lean checks

Lean 4.36.0-rc2 accepts the exact High/Far ledger against the
repository's existing F321 counter-map module. In particular,
F321HFInterval proves equivalence to the legal real word and
soundness for the counter runner; F321HFClipping checks the complete
rounded interval equivalence for any word; F321HFResetRay checks
the affine reset guards and uniqueness of a terminal anchor for a
fixed word. The three prepared terminal examples, including HHHHF,
are kernel-checked without axioms. The generic statements use only
the standard Lean axioms. None of these steps reconnects the counter
reduction to a new original-machine trace or determines its verdict.

F321ClockStrict checks that every real counter move strictly raises
T; F321SmallResetCut checks the authentic **counter** seed at move
200, (109378,2), total 109384. Thus no later authenticated reset has
A0 <= 100,000 with d in {1,2}. The separate audit finds 20 such
anchors before the cut and none in the enumerated terminal set.
This small finite exclusion is subsumed by deeper replay; it
demonstrates how to join a finite inverse sieve to an actual cutoff.
