# H452: aggregate budget for the two guarded post-W10 bridges

This calculation concerns the proposed route from counted dispatch
86,963 to 93,924. It is not a blank-run attachment or a verdict.

Let P_i be the base-four value of the first i paid digits and
Δ_i = 4^i − P_i. After 769 threes, the 21 digits
`213300233333231023323` produce Δ_790 = g/16 + 1,
where g = 26,650,273,304,640. The next 334 digits are ones.
Put F_n = 8(4^n−1)/3. For n = 1,…,335, the complement recurrence
gives 16 Δ_(789+n) = g·4^(n−1) + F_n + 8.

If the proposed source relation for a fresh deposit is
a = V_i − 16P_i − 6, its physical input floor V_i ≥ 16·4^i+4
therefore gives a ≥ g·4^(n−1) + F_n + 6, two physical units
above the needed lower bound. This algebra does not establish
the source relation; the latter was identified by tagged replay.

For the 147 old deep widths, the combined aligned coefficient is
Q = 315,529,120 + 4^13 F_336 + 4^348 g. The first nonmaximal
digit guarantees a deficit of at least 4^366. The scalar bound
Q+512 ≤ 16·4^369 includes the W10 debit and replaces
individual numeric comparisons on these rails. Their stated
alignment through the guards remains a separate proof obligation.
The exposed head and final deposit retain separate guard obligations.

`node audit-early-bridge-budget.cjs` independently checks
every fresh inequality and the old-bank scalar sum using BigInt.
