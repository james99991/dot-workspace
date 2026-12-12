# F368 larger separator certificate: verification branch

This branch holds the candidate Lean certificate for excluding
three separated halt families (trailing A counts 1, 3 and 6) at
the selected F368 blank-run return points. The existing main-branch
proofs for 1 and 3 are separate. The 635-state candidate for the
additional count 6 passes the independent finite forward and
backward inclusion checks on main. The new Lean proof is not
accepted until the complete literal bridge and its proof
dependencies have been checked. No blank-tape verdict is claimed.

The sharded checker uses 64-row blocks; its rules verify every
linked row and output exclusion. There are 1,340 relation rows
and 3,296 exclusion rows. The kernel proof does not trust the
generator or assume the sharded lookups are correct.

Reproduce with Lean 4.36.0-rc2:
~~~sh
LEAN=/path/to/lean bash bb6/recheck-f368-higher.sh
~~~
