# F368: symbolic transport across a packet relaunch

A zero-phase J does not discard older loaded material. The five-move relaunch writes a left marker P=101 over the exact remaining loaded tokens, and puts P in front of the output on the right. `F368PhaseStack.abstractExact` separates this suspended token word from both untouched tape tails. It gives each endpoint and its clock without unrolling the older tape.

If a later packet scan exposes the marker at A1, `peel` removes it in five moves and places the marker 011 onto the right. `resume` proves that the same parser resumes the saved left tokens at phase zero. `everyMarkedPacketWord` proves that a right-side 011 marker turns a load in four moves, starts the parser in phase two, and preserves the unscanned right tail. Neither result assumes finite old tails.

There is an actual trap in this stack interpretation. One retained A=01 over the left marker halts after five moves (`oneAboveMarkerHalts`). However, a phase-zero relaunch emits a leading K=011101, so the very next zero-terminated packet scan reads that K last and cannot leave exactly one A over the marker (`relaunchNoImmediateOne`). Two retained A instead yield an exact fifteen-move return (`twoAboveMarker`). A pending-J endpoint and multiple-marker interactions still need a full rooted closure proof; this is not a blank-tape verdict.

Local Lean checked the structural results without `sorryAx` or native evaluation. The independent literal audit checks 144 arbitrary-tail cases over the four local marker rules. Run `bash bb6/recheck-f368-phase-stack.sh` with Lean 4.36.0-rc2.
