# F321: exact stopping test for three High/Far blocks

This is a test of a specified counter word from a specified start, not a
blank-tape verdict. Let the starting pair be (a,d) and consider H^h F^m H^r
with m >= 1 (the criterion also allows r = 0). Put

- X = (d+3)2^h, B = a+d+h+5-X;
- S = X+6m, P = 2^r, and Q = 4^m.

Then the complete word is legal and reaches the stopping diagonal exactly when
B >= 2, (Q-1)B <= S-4, and

    (2P(Q-1)+1)B + r = (2P-1)S.

The Lean definition uses natural B = a+d+h-(X-3)+2 and explicitly
requires B+X = a+d+h+5, so truncation cannot admit a spurious start.
The last guard of each High block controls all earlier guards. At the end
of the Far block the shifted second coordinate is w+3 = B+S-QB; the
Far guard floor is exactly w >= 1. The last High endpoint is now jointly
forced by the total counter mass and the checked stopping equation.

For each fixed (m,r,d), integrality of B becomes K*2^h = R modulo D,
where D=2P(Q-1)+1, K=(2P-1)(d+3), and R=r-6m(2P-1).
When gcd(K,D) divides R, cancel it and solve a doubling-subgroup check
modulo the remaining odd modulus. A solution is a single progression
modulo the doubling order. For h >= 2 the candidate reset image then
imposes an additional parity condition on h. For d=1 the image is
a even and a >= 6, with a prepared Equal predecessor. For d=2 it is
a = 2 (mod 4), a >= 10, with a prepared Middle predecessor.

Run `node f321-hf-three-block.cjs` to enumerate m=1..4 and r=1..9 for
d=1,2. Nineteen parameter triples pass integrality. Eight reset-image
progressions survive at h >= 2. The script replays each real guard and
the final diagonal on the first eight points of every progression.
For example (36,049,561,528,1) takes H^33 F^2 H to the diagonal.
Thus the exclusion of multiple consecutive Far moves for the two-block
word does not generalize to this three-block word.

These prepared reset points are not known to be reached from (1,1).
The test does not cover words with more alternations or rule out authentic
ancestry to even one of the prepared families.

Lean 4.36.0-rc2: `bash bb6/recheck-f321-hf.sh` compiles the original
counter model and the complete dependency chain, checks the axiom audit,
and runs the independent replay. The exhaustive audit includes 811,620
short-word/seed combinations, six reaching the gate, with no mismatch.
