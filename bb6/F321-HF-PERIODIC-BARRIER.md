# F321: periodic reset-free words

**No blank-tape verdict.** Machine group 88:
`1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD`.

The [mass barrier](F321-G12-OLDER-MASS-BARRIER.md) leaves open
histories with an exceptionally large mass increment. This note
tests one possible source of such histories: indefinitely repeating
a finite High/Far itinerary. A long finite itinerary or an infinite
aperiodic one is not excluded by the reasoning below.

## What Lean proves

- **Reset-free periods:** `hfPeriodicAuthenticImpossible` rules
  out any nonempty finite High/Far word repeated forever from
  an authentic reachable state. The proof now checks the
  guarded block cut and rebuilding of the primitive orbit; no
  primitive-word assumption is left in the theorem.
- **Periods with a reset:** `lowSecondVisitsHaveUnboundedGaps`
  rules out an indefinitely continuing run with visits to second
  counter at most two at bounded positive counter-move gaps.
  Every actual reset writes one or two. Therefore a repeated
  branch itinerary containing a reset would violate this theorem.
  The proof uses strictly growing total mass: at late low-second
  visits the first counter forces a High run longer than the
  proposed gap bound.
- The prepared family `(4n−2,3n−3)` does follow `H,F` forever
  (`n` increases by one per pair), as Lean verifies. Its second
  coordinate is divisible by 3. Lean proves every such prepared
  state unreachable from blank.

Together these results exclude an eventually periodic word of
counter branches along any infinite authentic run. They do not
exclude a genuinely aperiodic infinite sequence or decide
whether the blank run halts.

## Reset-free proof

For any guarded repeating word, the shifted right counter obeys
an affine recurrence with fixed coefficients `δ,α,β` and linear
total mass `M(n)=M(0)+σn`. Its signed error
`(δ−1)(D(n+1)−D(n))−ασ` is multiplied by `δ≥2` at each period.
Because both counters are bounded by linear mass, a sequence that
lasts forever must have error zero. Lean verifies a fixed
increment and the divisibility `(δ−1) | ασ`. A pure High or
pure Far cycle is impossible because the increasing counter
cannot agree with that fixed-slope relation.

For a mixed period, cut at a High move and encode High by
`0` and Far by `11`. Let `w` be the shortest period in binary
digits. The first digit and the digit at index `w` are both
zero, so this shortest binary period also ends on a macro
boundary. Unique parsing into `0` and `11` makes it a period of
the actual moves. If there are `u` ones, the mass increment is
`σ=w+2u` since a Far has two ones and weight six. The reverse
ledger's `α` is the integer value of the binary word and
`δ=2^w`. The normalized slope `α/(δ−1)=N/q` in lowest terms
has expansion given by repeating those very digits. The
ordinary doubling-remainder construction therefore has period
exactly `w` and visits `w` different nonzero residues mod `q`,
so `q>w`. Its digit count is `u`. At each period boundary the
increment is integral, so `q | σ`.

If `w` is odd the odd-High theorem applies, because each Far
contributes an even number of bits. If `w` is even, `σ` is even
and `q` is odd (it divides `2^w−1`). The quotient `σ/q` is a
positive even integer strictly less than three, as
`σ≤3w<3q`. Thus `σ=2q` and `q<2w`. The residue orbit and its
negation cannot be disjoint; since doubling commutes with
negation, the initial intersection pairs the bits throughout
the cycle. Exactly half the bits are ones, so `σ=2w` and hence
`q=w`, contradicting `q>w`. In Lean, `hfWordActualBinaryRepetition`
checks the binary factorization; `hfRepeatedBitChunkDecodes` and
`hfAtomTraceShortenPeriod` check the cut and reconstruction
of an actual guarded counter path.

The diagnostic independently checks all 16,508 primitive mixed
cyclic words with 2–17 moves. Exactly one satisfies the integral
slope test: the odd-width prepared `H,F` translation. The
diagnostic is not extrapolated to other lengths.

    node f321-hf-periodic-audit.cjs
    bash recheck-f321-g12-older.sh
