# F368: exact adjacent-pair ancestry and a first-birth safety target

**No blank-tape verdict.** Exact table
`1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` (group 265).

## Four-slot birth bound (sharp)

[F368FirstExit.lean](F368FirstExit.lean) adds the actual
first-exit witness to the fused scan. It records both the exit
on the last consumed bit and the non-exit one bit before.
This matters because the scan's exit state is absorbing.

[F368NearSeam.lean](F368NearSeam.lean) traces every returned
left `11` to an exact old offset, or to the one possible birth
at the join of the deposited bank and the old left. Counting
from zero, a **new** pair cannot appear at offsets 0 through 3.
No assumption rules out older pairs elsewhere in the input.

The proof avoids a case split over restart histories. A first
exit cannot end on the second bit of `10`, or on the last bit
of `0101`, irrespective of the incoming parser state. A third
possible end stencil, `010001`, is excluded the same way.
The right-tape language rules out the two consecutive data
ones that could otherwise break that final stencil. These
are finite scanner identities applied to an unbounded bank.

The bound is sharp: a prepared A0 with left `1` and right
`1010111010101` returns after 29 defined moves with left
`101011`, giving its first new pair at index 4. In contrast,
with prepared A0, left `0101111` and right `10101101`, the
old pair at index 5 arrives at index 0 after 29 moves; D1
follows at move 68. Lean proves the prepared 68-move stop
even with a symbolic farther-left tail. These are not blank
ancestry claims. When an old four-slot window was clean,
bringing a pair into it must consume strictly past the entire
bank and into the old left.

## First-birth certificate

[F368CleanSeam.lean](F368CleanSeam.lean) proves that a clean
qualified checkpoint makes a positive return and stays
clean if the following two alarms are absent. They only
matter at head 0 with an old leading 1:

1. The scanner exits before consuming the last deposited bit.
2. It hits D1 on the first old left bit.

The first would leave a new pair at the bank seam, the
second would use it immediately. With neither alarm, a
left side without adjacent ones cannot halt or develop a
pair. `blankDefinedOfCleanCertificate` proves literal blank
nonhalting **if** supplied with a family containing the
28-move root, preserving qualification and cleanliness,
avoiding both alarms, and closed under the exact successful
cuts. No such family is supplied here.

The [separate executable search](f368-first-birth.cjs) builds
a 38-state DFA for the two alarms over 48 qualified clean
input states. The predicate agrees with 469 prepared cases;
the [offset audit](f368-first-exit-audit.cjs) checks 1,234
qualified prepared inputs and tracks inherited offsets
through 309 cuts of the previously verified blank prefix.
No pair is born in those 309 cuts. These checks do not prove
that later cuts remain clean.

Exact backward search for the first alarm runs into the
determinization cap after four layers. Two-sided forward
quotients still invent prepared right/left combinations.
They now report the **first birth** instead of a later
inherited-pair stop; the invented deep-cut examples still
share the same old leading seam, often left `10101`.
The compiler from the paper-level seam guard to the JavaScript
DFA is not yet a formal Lean equivalence theorem.

Run [the pinned checker](recheck-f368-fused-boundary.sh)
with Lean v4.36.0-rc2.
