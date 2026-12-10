# F321 terminal paths can return to High after a Far

For a legal H^h F^m H^r word, let B be a+2 after the first High
block, S=(d+3)2^h+6m, P=2^r, and Q=4^m. Immediately after the
Far block, the two shifted counters are T+1=B+S and A=QB. The
last High block ends with A=B+S+r+P((Q−1)B−S). Applying the
terminal gate 2A=T+1 gives the necessary equation
(2P(Q−1)+1)B+r=(2P−1)S. This does not bypass any guards.

There is an infinite concrete prepared family even inside the
image of Equal. Take m=1, r=4, h=48k+12, X=4·2^h and
B=(31X+182)/97. The denominator divides the numerator since
2^48≡1 and 2^12≡22 mod 97. Set a=B+X−h−6 and d=1. The
number a is even, and Equal at both counters (a−4)/2 produces
this pair. The long first High block reaches (B−2,X−3); one
Far reaches (4B−2,X−3B+3). The last four Highs reach the gate.
For k=0, Equal at (10800,10800) gives (21604,1); the path
H^12 F H^4 reaches (10814,10813). The script checks exact guards
and the ending equality on 128 family members.

This family concerns prepared starts only. It shows that the
previous one-switch classification does not exclude terminal words
with a second switch and is not a blank-tape nonhalting proof.

Lean 4.36.0-rc2 verified oneFarFourHighPrepared and
oneFarFourHighEqualFamily with standard axioms only.
