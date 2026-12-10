# H452: from checked repairs to an all-time certificate

The finite certificates cannot imply a verdict merely by getting longer.
The useful comparison is how solved Busy Beaver machines made their
finite work repeat.

| Precedent | How it closed | What transfers to H452 |
| --- | --- | --- |
| [BB(5) sporadic machines, §5](https://arxiv.org/html/2509.12337v2#S5) | Skelet #1 had a translated cycle; shift-overflow machines needed an invariant valid *during* a reset, and Skelet #17 reduced to a growing list with exact updates and a separate forbidden condition. | A reset needs its own inductive contract. Tape scale alone isn't an invariant for H452; a prepared 2604→2598 return shrinks it. |
| [BB(6) A6 proof](https://github.com/google-deepmind/cryptids/blob/main/artifacts/a6/README.md) | A certified entry reaches a parameterized family. Every member returns to the family after a positive number of steps. | Use a union of families if necessary. Neither the scale nor the word count has to increase; it is the elapsed time that must increase. |
| [BB(6) Pomme/Baker source](https://github.com/google-deepmind/cryptids/blob/main/BusyBeaver/BB6/NonHalt/M_1RB1LA_1RC1RE_1LD0RB_1LA0LC_0RF0RD_0RBHHH.lean) | The code contracts a sweep to its first limiting counter and reduces the number of active counters. A separate arithmetic argument excludes the actual terminal orbit. | Contract paid ordinary returns to the first exhaustion, then require a reset theorem. The arithmetic of Pomme's terminal avoidance does not transfer. |

## Tested reduction for the retained bank

Write a physical width at depth (d) at least two as
`w = 2 + 4^d * reserve + remainder`, with `0 <= remainder < 4^d`.
A retained debit of `q * 4^d` leaves the remainder unchanged and
subtracts exactly `q` from reserve if the floor stays paid. The weak
ordinary guard consumes 14 reserve units per retained depth, in
addition to its head, parity and minimum length conditions.

The exact numerical check on four **prepared** returns reproduces
quotient debits 3, 4, 22 and 10 over depths up to 1145, 1293, 1292 and
1293 respectively. This is not a theorem that all future returns
have those costs or preserve those depths. The scale-2598 prepared
packet has 123 units at its limiting tail coordinate, depth 1294,
which pays for eight ordinary charges but not nine at that retained
depth. The separate head and new-width checks are still required.

A counterexample rules out using residue information *alone* for
the ordinary guard: on the prepared scale-2592 packet, adding
`14 * 4^1147` to just width 1147 preserves the tape shape, parity, head,
and every depth residue modulo its `4^d`. The unmodified packet fails
the weak ordinary guard and the modified one passes. Neither outcome
is a halting result.

Reproduce after building the prepared `all-donors.jsonl` as in
[SYMBOLIC-REPLAY.md](SYMBOLIC-REPLAY.md):

```sh
python3 audit-reserve-quotient.py all-donors.jsonl
```

The next closure target is a **positive return for every member of
one authenticated family**, not a fit to these four rows. Use reserve
quotients to select the first depleted width; carry immutable
remainders for widths that aren't touched; and separately prove
which repair re-enters the family, including replacements and
shrinking returns. A bounded debit ledger for one fixed inherited
coordinate is not a perpetual resource.

A **halt** still needs a certified blank-root transition to the
terminal criterion; a failed guard just changes which proof applies.
