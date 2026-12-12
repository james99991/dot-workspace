# F368: verified j=6 separator exclusion

Lean verifies that the three separated halt families with
trailing A counts 1, 3 and 6 cannot appear at the selected
successful return boundaries of literal blank F368. The
[dedicated CI run](https://github.com/james99991/dot-workspace/actions/runs/48945741512)
completed successfully. This includes the 97-step j=6 prepared
stop at the smallest N and m, uniformly over the older left
suffix. Other D1 paths remain open; no blank verdict is claimed.

The sharded checker uses 64-row blocks; its rules verify every
linked row and output exclusion. There are 1,340 relation rows
and 3,296 exclusion rows. The kernel proof does not trust the
generator or assume the sharded lookups are correct.

Reproduce with Lean 4.36.0-rc2:
~~~sh
LEAN=/path/to/lean bash bb6/recheck-f368-higher.sh
~~~
