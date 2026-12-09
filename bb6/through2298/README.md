# Extending the finite blank-tape certificate past H452's scale-1644 depletion

The starting point is the completed scale-1644 kernel check (run
48142601615). This workflow proposes three exceptional intervals:
1644→1600, 2162→2166, and 2168→2172. Individual Lean jobs check
their macro steps against the original semantics. The linker then
checks complete tape and clock equality at every shard boundary,
and 281, 1, and 63 ordinary returns via the weak width guard.
Ordinary proof calls are capped at 24 returns each to bound memory.

The final target is the marked donor at scale 2298. The counted
proposal is not a certificate. Only a passing link job establishes
the new finite prefix, and such a prefix is not a halt/nonhalt verdict.
