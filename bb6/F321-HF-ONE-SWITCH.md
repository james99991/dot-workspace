# F321 terminal words consisting of one High block and one Far block

This analyzes the legal counter recurrence, not authentic reset
ancestry. Let the input phase be d=1 or d=2, with total T0=a+d+4.
After h legal Highs write U=T0+h and B for the resulting a+2.
Then B+(d+3)2^h=U+1. If m successive Fars end on the stopping
diagonal, then 2*4^m*B=U+6m+1. Subtraction gives
(2^(2m+1)-1)*B=(d+3)*2^h+6m.

For m≥3, put p=2m+1. Multiplication by a power of two modulo 2^p−1
rotates the one- or two-bit word 4 or 5. Its residue is no larger
than the two highest distinct powers added together, 3*2^(p−2).
But 6m+1 < 2^(p−2), so the residue plus 6m is strictly between
0 and the modulus. For m=2, checking h modulo 5 likewise excludes
a multiple of 31. This excludes all m≥2, not just small ones.

For m=1, modulo 7 only d=1 and h≡1 (mod 3) meet the equation.
The exact start must satisfy T0=(32*2^h−1)/7−h. These candidates
satisfy all the High and Far guards. A genuine d=1 reset output
has even first counter and odd T0, selecting h≡4 (mod 6).
Each selected start is the Equal output from a=d=(T0−9)/2.
For example: (h,T0) = (4,69), (10,4671), (16,299577).
The legal path reaches the gate, but none of these prepared
antecedents is claimed to occur on the blank orbit.

Run node f321-hf-one-switch.cjs to replay 167 members and to
enumerate both reset phases through T0=200,000 with the exact
reset-ray sieve (96 virtual-bit cutoff). The scan agrees on the
five one-switch candidates up to that total. The unbounded
exclusion rests on the modular inequality, not on the scan.

Lean 4.36.0-rc2 verified the exact gate multiple, exclusion for m≥2,
single-Far necessity and sufficiency, and the infinite prepared Equal
family. It also checked the restriction for actual preceding counter
outputs via the phase-one parity proof. Neither current definition
asserts that any of those antecedents is on the authentic blank run.
