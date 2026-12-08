# H452: from scale 1100 through the depletion input at scale 1644

This is a finite blank-tape certificate under construction. It depends
on the successful [scale-1100 run](https://github.com/james99991/dot-workspace/actions/runs/48131857241).
It independently checks the two exceptional paths (1100 to 1094 and
1288 to 1278), joins exact complete tapes and clocks, and checks 97
and 183 ordinary returns with the executable Lean certificate.
The counted model proposes the endpoints. It is not the verifier.
The first uncovered ordinary return is at scale 1644, inherited
width index 815. A passing run would not establish nonhalting.
