# H452: a prepared turn ladder excluded from the blank orbit

**No blank-tape verdict.** Exact table (BB(6) group 452)
`1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`, undefined F0.

At a C0 right turn, read the left and right tapes outward, excluding the head. Consider left `0 (11000)^n 10010 U` and right `100 V`, with zeros after U and V. Here n is arbitrary; U and V can independently be any words of at most four bits. The [literal turn-ladder calculation](H452-MAXIMAL-SWEEPS.md) reaches F0 after exactly 18+15n defined moves, with 5+4n direction changes. The new `noBoundedTailTurnLadder` excludes every configuration in this family from the authentic blank orbit. Thus the exclusion is about all primitive times, not just certain selected return boundaries, and has no bound on the number of changes or moves.

The backward automaton uses 1,069 states across six modes; the 11 primitive checks total 3,883 product rows. Its discovery pumps the repeating left `11000` and right `11100` segments, retaining both sides of their shared configuration template. The finite sample from which the templates were found is not a proof premise. The proof checks the entire language of repeated target tapes, its exclusion of the blank seed, and exact primitive preimage closure. It uses only two already verified C clamps: the zero-four cylinder and the basin cylinder; both are independently proved impossible from blank. Zero padding at either far end is checked, so the reachable-rejection invariant transfers to every finite representation of an identical physical tape. A separate literal simulator checks 1,536 prepared instances and their clocks and reversal counts.

Nothing here rules out other gates or ladders whose farther tail has more than four bits. Reproduce the verifier with `bash bb6/recheck-h452-ladder-exclusion.sh` (Lean 4.36.0-rc2 and Node). The product generator enumerates all symbol-successors and does not rely on an unverified dead-state prune.
