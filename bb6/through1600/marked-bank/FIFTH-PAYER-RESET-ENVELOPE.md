# H452: pulling back the payer guard and splitting the reset

The [Skelet #26 proof](https://discuss.bbchallenge.org/t/skelet-26-and-15-do-not-halt-coq-proof/183)
handles its exceptional reset using a separate entry inequality and a
trailing-factor condition, then joins back to a normal reset. That
suggests testing which H452 repair branches can join the same paid
donor family, instead of treating every exact width as permanent state.

## Kernel-checked pieces

- `H452CanonExactPayerRootClosed.lean` locates the specific old payer
  width in the actual 5,008-call blank-root state (right token index 7).
  This is an exact read, not a prepared width or unknown even surplus.
  `H452CanonExactGate.lean` shows that if the 1,141-repeat canonical
  transfer takes that input rail, its 251-unit reserve fails the
  252-unit whole-bank gate. The transport remains conditional until
  the intervening sweep is joined to blank.
- `H452CanonReserve251.lean` verifies that the prepared lower-envelope
  canonical input can pay the sweep and leave **251** units in the
  resulting bank. Its `ClockBudget 1004` output supplies 251 at index 1,
  enough for the subsequent 135-call bridge after removing six more
  head rails. The transfer theorem is general; entry shape from blank
  remains a separate obligation.
- `H452PayerThresholdPullback.lean` checks the mathematical device:
  for a specified sequence of signed changes and local width floors,
  the terminal width test pulls back to one exact entrance threshold.
  This does not certify that the machine followed the sequence or that
  other guards hold. It avoids keeping an entire remainder vector if
  the marked rail's selected transports can be certified.

The 5,341-call theorem is kernel checked locally. The [green standard
CI job](https://github.com/james99991/dot-workspace/actions/runs/48476226957/job/148912343768)
does not list that theorem or its marked-bank recheck in its logs.

## Prepared reset experiment

At counted call 42,796, vary only the marked right width at index 1145
by even `delta`, retaining the same reserve quotient and parity.
Near the head the tests become discriminating:

| Sample delta | First differing call | Compared width |
| ---: | ---: | --- |
| −2 | 86,923 | right W6 vs W4: loses a tall-core guard |
| +2 | 86,956 | left W2 vs W4: gains a tall-core guard |
| +4 / +6 | 86,949 | right W2 vs W6/W8: gains an earlier guard |
| +8 / +16 / +32 | 86,908 | an even earlier split |

An every-call paired audit of the +2 prefix checked 2,724 used right
B-core payer reservations. The tightest lower floor is at call 86,923
and pulls back exactly to the unmodified input width. It is not safe
to model **all** corrections using only the later left-head W4 guard.

For these sampled corrections, class 2 mod 4 reaches a smaller donor
with scale parameter `2^2582` and 1,290 widths. Corrections −2 and +2,
for example, give different tapes (145 widths differ), both satisfy
the weak ordinary guard, and both forecast 109 paid ordinary returns.
The unmodified donor and sampled class 0 mod 4 instead reach
`2^2594` with 1,296 widths and require an immediate exception:
the first ordinary guard fails. This suggests two reset families,
not a shared always-paid donor and not a proven residue law. It is
a prepared counted result, with no halt/nonhalt verdict.

Reproduce an individual sample:
```bash
H452_COMPARE_DONORS=1 H452_PAYER_DELTA=-2 H452_DONOR_OUTPUT=/tmp/donor-minus2.json \
  node audit-payer-reset-envelope.cjs ../.. fifth-repair-input/scale2592-proposal.jsonl \
    fifth-repair-input/uncertain-ranges.json
python3 audit-payer-reset-budgets.py /tmp/donor-minus2.json
```
For the matched-prefix payer floor audit, set
`H452_AUDIT_FLOORS=1 H452_PAYER_DELTA=2` on the same Node command.
