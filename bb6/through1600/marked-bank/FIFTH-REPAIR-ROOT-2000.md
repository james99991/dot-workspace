# H452: authentic fifth-repair prefix, 2,000 calls

For exact machine `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`,
`BB6.H452.Symbolic.blankH452ThroughContext2000` extends the
kernel-checked scale-2592 blank checkpoint by exactly
`95704415696513942849074108340184809412` word-stack macro transitions.
The checkpoint was reached after at least `10^784` macros. A call in
this proof is either one literal macro or a checked accelerated B core.

The 2,000 calls are four independent 500-call Lean certificates.
The root theorem opens exactly 129 left tokens at the start; the
remaining 2,462 tokens stay in the context. The joins check equality
of the retained frames; the generator's chosen boundary is not a
trusted input. The output is an authentic symbolic configuration with
the same environment as the root, not a result on an unrelated fixture.
This is a finite prefix, not completion of the fifth repair or nonhalting.

## Recheck

Using the same pinned Lean 4.36.0-rc2 and upstream/ancestor OLean import
closure as `H452Rooted2592SymbolicSeed`, add this directory and
`contextual-close` to LEAN_PATH. In order, compile
`contextual-close/H452ContextTight{500,1000,1500,2000}.lean`,
`H452Context2000.lean`, and `H452ContextRoot2000.lean`.
The four accepted Lean fixtures are included as source. Their exact
calls, elapsed clock, all state transitions and initial equality are
checked inside Lean. The local object for the last module had SHA-256
`2dbf027c4b94db743e3119744fd4b9de924ae73dd01aa45a1d4691f5e110dc00`;
its theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.
