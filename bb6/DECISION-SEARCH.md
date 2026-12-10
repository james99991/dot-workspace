# BB(6) decision search, not longer forward simulation

The goal is an unconditional verdict for one of H452, F321 or F368.
Finite prefixes are now used for entry into proposed invariant families,
to validate a candidate halt, or to expose failures of an abstraction.
They are not a progress metric for all-time closure.

## Three small but exhaustive or bounded probes

- **Direct FAR.** Following [the BB(5) proof, §4.6](https://arxiv.org/html/2509.12337v2#S4.SS6),
  enumerate all reachable binary precursor DFAs with at most six states
  and a blank self-loop, up to renaming and in both tape orientations.
  Saturate the corresponding NFA backward from the halt transitions.
  Tested **1,307,582** candidates for each exact table; no hit. A known
  four-state FAR example passed; a known one-step halter did not yield
  a false certificate. A hit would require independent certification.
- **Two-sided unweighted closed language.** Enumerate left and right
  DFAs up to four states each and take forward closure of the abstract
  product with the head symbol and state retained. A pop considers
  every inverse DFA edge. No safe closure among **749,956** pairs per
  target. A safe all-time closure would exclude undefined transitions
  for every represented reachable tape, not just for a prefix.
- **Exact raw backward cylinders.** Start from every undefined transition
  and generate exact predecessors. All three hit the 200,000-cylinder
  cap, at candidate depths 45 (H452), 48 (F321), 45 (F368). No blank
  witness and no finite closure within that search. Neither a cap nor
  a finite-automata search miss is evidence of halting or nonhalting.

## Next decision-oriented experiment

For H452, replace the raw-bit backward cone with the verified one-sided
halt gate at B/E: 00, then an odd run of 1s, then 0, read leftward.
Compute guarded predecessors at macro boundaries. Retain the width
parity and deficit tests that separate true halt predecessors from
abstract false alarms. Test a family of configurations for closure
under positive-time returns, including both depleted and growing cases.
This is the structure used in the [BB(6) A6 proof](https://github.com/google-deepmind/cryptids/blob/main/artifacts/a6/README.md).
The small unweighted search above is a baseline, not a reason to run
the same search indefinitely. The verified 86,963-dispatch prefix serves
as a genuine entry witness when a candidate family is ready.

## Reproduce

```bash
g++ -std=c++20 -O3 -Wall -Wextra bb6-direct-far.cpp -o /tmp/bb6-direct-far
/tmp/bb6-direct-far 6 '1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA'
/tmp/bb6-direct-far -4 '1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA'
python3 bb6-halt-backward.py '1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA'
```

Other exact tables:
F321 `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD`;
F368 `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
The C++ search returns exit code 1 on a miss.
