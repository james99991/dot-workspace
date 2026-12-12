# H452: a regular invariant excludes the short escape at all lengths

H452 group 452: `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`.
This concerns one part of the halt gate, **not** a blank-tape halt or
nonhalt verdict.

Let P = `1110110` and let G be a gate left word beginning `1110010`
or `11100111`. Left words include the head. The
[unbounded entrance peel](H452-ENTRANCE-PEEL.md) reduces a short escape
to one of these earlier tape families:

* A0: `0110110 P^k G | 1001101110…`.
* C1: `1111 P^(k+1) G | 101110…`.

An entire regular backward-closed set contains both families for
arbitrary k and both farther tape tails. It rejects the blank seed.
The six mode-specific automata have 194, 176, 239, 100, 59, and 97 states.
The check uses three separately proved unreachable C0 patterns
(`basinPattern`, `zeroFourPattern`, and `oneSixPattern`), not any
assumption about the blank run's future. The verifier checks all
eleven defined primitive instructions, arbitrary leading and trailing
blank padding, and both complete repeating tape families.

Discovery compared compressed finite escape covers, generalized exposed
repeating words, then closed under literal predecessor transformations.
No bound on the number of blocks enters the certificate. The resulting
`BB6.H452.EscapeInvariant.forcedLongAll` leaves only the long ancestry
at the two three-leading-one W gate variants, for any number of consecutive
right blocks W=`1011001`. That long ancestry, the two-leading-one variants,
and the other halt routes are not excluded.

Recheck with `bash bb6/recheck-h452-escape-invariant.sh` (Lean 4.36.0-rc2).
The automata are data, and the script regenerates and checks the exact
primitive-predecessor products before checking the final theorem.

## The long predecessor must start with a valid right tile

The same invariant excludes an older state C with left `P^(m+1) G`
and a right half starting `0`, `11`, or `1000`. Here G can begin
either `1100` or `11100`, followed by any positive odd run of 1s
and then a zero. The excluded prefixes are exactly the complement
of `1001` or `101` on an infinite right half. No other right bits
or farther left bits are constrained. Lean theorem:
`BB6.H452.EscapeInvariant.invalidLongRight`.

This supplies a starting condition for continuing the long case through
mixed tile words. Once the older left stack starts with the shorter tile
instead of P, some short predecessor alternatives are still open.
