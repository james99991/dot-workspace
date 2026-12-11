# F368: exact circuit exits and a rank that rules out periodic proofs

Machine `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`, group 265.
This is a result for the [normalized AA recurrence](F368.md), not a
blank-tape verdict. Its combination of a code cylinder with a strict
rank excludes every eventual periodic **joint suffix/phase** itinerary
in that recurrence. It does not exclude arbitrary nonperiodic traces.

The idea is to turn repeated phases into a fixed-point question over
formal power series, as in the
[Bernstein–Lagarias parity coding](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/3x-1-conjugacy-map/6975BB4A8C46CF6842217043AAF9EC13)
for the accelerated Collatz map. Skelet #17 provides a Busy Beaver
precedent for using an [exact valuation of a decoded tape quantity](https://arxiv.org/abs/2407.02426).
Neither paper supplies the identities below for this machine.

## A rank for every successful normalized return

Work over the field of two elements. Put `X=1+z`; degrees are
unchanged by changing basis. At a boundary the packed polynomial
`P` is nonzero and the canonical suffix starts with B, C, or b,
or is empty. The next normalized lead has length `n` and code
`L` of degree less than `n` (possibly zero). For the pending phase
`P(1)=0`, and for the clean phase `P(1)=1`. The two exact formulas are

```text
pending:   X Q = z^n     P + X L
clean:     X Q = z^(n+1) P + z^n + X L .
```

A successful pending phase writes at least one lead token, the first U.
Indeed, for empty/B/b the evaluator explicitly prepends U. On C it
calls `addFour`, whose output either fails in the nested call or starts
with U. For a lead of **exactly one** token on C, the pre-carry head of
the nested result must be V with no leading U: B would emit two U's,
and b would emit U followed by V. In the one-token case the normalized
C output therefore starts with suffix B, not b. In the other three
cases the one-token pending branch keeps the initial b status or
moves from the empty suffix to B. In particular it never enters
a b suffix from a non-b suffix. The only successful clean phase with
zero lead starts with b and changes the suffix head to C: empty and
B prepend V, and C prepends U.

If `d=deg P`, the pending quotient has degree `d-1` (the guard
implies `d>=1`), and the clean quotient has degree `d`.
The shifted quotient dominates the lower-degree `L` in both cases,
giving `deg Q=d+n-1` or `deg Q=d+n`, respectively. In
particular Q is nonzero. Let `v=v_X(P)` and let `b` say whether
the suffix starts with lower-case b. The rank

```text
d*d + d + (0 if b else d+1) + (d-v)
```

strictly increases at every return: a positive degree increase
dominates both local terms; a same-degree clean return leaves b;
and a same-degree pending return has `Q=zP/X`, spending precisely
one unit of valuation without entering b. This reasoning does not
assume a valuation bound or an all-U lead in a degree-growing step.
A normalized configuration cannot repeat, even up to translation
of the literal tape encoded by the polynomial and suffix. A
nonhalting run within this model must have unbounded degree, but
unbounded degree has not been proved for the blank trajectory.

## Compose a circuit and jump to its exact first exit

Take any nonempty successful *suffix circuit*: a structurally valid
finite word of phase choices starting and ending at the same suffix.
It need not be periodic in the actual run. Write each affine step as
`X Q=z^e P+C`. Sequentially compose to obtain

```text
X^N Q = z^E P + B
N = number of steps;  E = sum of e;
B is updated as B <- z^e B + X^N_so_far C.
```

The circuit's entire guard is exactly
`z^E P+B = 0 (mod X^N)`. To see sufficiency, reduction modulo X
forces the first phase: for pending it requires an even polynomial
in the sense of P(1)=0; for clean it requires P(1)=1. Once the first
formula is applied, divisibility of the full numerator is equivalent
to divisibility of the remaining numerator by `X^(N-1)`.
Induction proves that there is no hidden intermediate phase test
left over. Structural success of the declared suffix path is a
separate hypothesis. The same calculation works on finite prefixes
of formal X-adic series. Each path fixes exactly one input residue
modulo `X^N`, because z is a unit.

Let `D=z^E+X^N` and `R(P)=D P+B`. Then `D` has constant term one
as a polynomial in X, and

```text
division for one circuit is valid iff X^N divides R(P);
R(Q) = z^E R(P)/X^N.
```

If `R(P)=0` for a nonzero polynomial P, the first circuit is valid
and returns exactly P and the original suffix. The strict rank
contradicts this. Thus the exact number of full copies to execute is
`k=floor(v_X(R(P))/N)`. The polynomial after those copies is

```text
Q = (z^(kE) (R(P)/X^(kN)) + B)/D .
```

The displayed division by D is exact: the previous identity holds
on all k legal copies. The remainder `v_X(R(P)) mod N` is also
the zero-based index of the first **different** phase at the next
attempt. Indeed `R(Q)/D` is the difference from the unique formal
fixed input `B/D`. That formal input follows this phase circuit
indefinitely; a first differing X coefficient advances by one
under each matching normalized step.

A successful capped block `P^p D` writing only U on its pending
phases consumes `p+1` of those bits. The guards in the block fix
the low p+1 bits to `X^p` in X coordinates. If the discrepancy
within that block is at position j<p, the actual valuation is
j. If it is at position p, the actual valuation is strictly
larger than p. This identifies the first changed guard without
replaying the previous copies.

## Checks and limitations

Run from the repository root:

```sh
lean bb6/F368CycleRank.lean
node bb6/f368-cycle-quotient.cjs bb6
```

The Lean 4.36.0-rc2 file checks the natural-number rank argument
and the exact quotient-exit lemma **under the stated phase and
valuation laws**. It does not implement the polynomial or tape
grammar in the kernel. The Node audit independently checks
polynomial identities against per-return replay, including literal
tape checks on prepared circuits. The claims above about the
unbounded normalized recurrence use the structural and algebraic
proof, not an extrapolation from that audit.

For a concrete consequence, any infinite run confined to the
464-suffix, valuation-at-most-309 graph in
[F368-ADAPTIVE-STOP-GUARD.md](F368-ADAPTIVE-STOP-GUARD.md)
must have a non-eventually-periodic sequence of clean valuations.
If that sequence were periodic after some point, augmenting its
period position with the suffix would make the *joint* sequence
periodic by determinism on that finite graph, contradicting the
rank plus the circuit identity. The same exclusion applies to
eventual periodic joint phase and suffix sequences without the cap.
Neither observation excludes a finite stop or certifies that the
blank run avoids the seven stopping pairs or exits above 309.
A productive use of the circuit identity is to eliminate repeated
predecessor shapes algebraically while still testing nonperiodic
ancestry against the exact stopping cut.
