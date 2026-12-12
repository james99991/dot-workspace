# F368: exact packet phase parser and a blank-rooted exclusion

Machine `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` (group 265). Undefined D1 is the only halt. All words below are head-outward. Write P=101, A=01, K=011101, J=000101 and B=A³.

`F368PhaseParser.everyPacketWord` gives the exact tape and clock through the first relaunch or first exposure of old left material on every prepared A0 right tape P W followed by zeros, for every word W over A and K, with arbitrary old left tape. The load writes A and J in reverse order. The drain keeps one of four phases (zero/one/two A symbols, or a pending J). A single J unloads in ten moves in phase two, an intervening A drains in twelve moves with a pending J, and a phase-zero J relaunches in five. The proof does not assume gap lengths are multiples of three.

`everyCapWordHalt` proves that acceptance by the four-state cap-phase test produces a literal D1 halt from old left 011 L. Rejection means only that this route did not hit that cap before the parser returned; other paths can halt. On the sublanguage W in (B|K)*A, `singleTagWordHalt` gives the exact clock 21+14b+16k, where b and k count the B and K letters. It leaves L and right P K^(1+b+k). The independent literal audit checks 32,760 arbitrary-tail endpoints and 4,800 cap-enabled halts.

`F368PhaseParserGuard.singleTagWidth10StopButNotAnchored` proves no covered blank-rooted return is such a stopping configuration when the canonical left word starts with 011 and has length at most ten. `terminalDoubleKAbsent` also excludes left 0110101 with right P A^(1+3m) K² for every m. An independent exact-model audit synthesizes the two backwards cones, checks their union against the forward image, and emits the same 179-state guard as the checked-in JSON. Lean lifts the padding-aware product check (181 padded states, 4,335 product rows) to literal selected returns; `authenticStableTrail` is a disjunction with an earlier actual blank D1, not a proof of nonhalting. No result here rules out the full cap language or establishes a blank-tape verdict.

Reproduce with `LEAN=lean bash bb6/recheck-f368-phase-parser.sh` under Lean 4.36.0-rc2 and Node.js. The finite product certificate is generated from the JSON and proved by kernel reduction; no generated proof table needs to be committed.

## Model-only follow-up

`f368-phase-terminal-width10-audit.cjs` extends the *terminal* double-K ray to every canonical left tape of width at most ten with prefix 011. Its exact backward cone closes in two nonempty layers on top of the new guard (84 states, 85 padded), retains the blank anchor, and passes an independent forward-image check. This additional guard is not yet a Lean theorem and does not cover arbitrary trailing B blocks or the full four-phase cap language.
