# F368: K-leading packet transfers and phase changes

F368 is `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` (D1
undefined). Let `P=101`, `A=01`, `B=A³`, `K=011101`,
`J=000101`, and `S=101101`; side words face outward. For the
B/K packet factorization, use the excess clock `e` and output map
`φ` from [the packet grammar](F368-PACKET-GRAMMAR.md).

The new Lean proofs cover an A0 tape with arbitrary left side `L` and
right `P K^N A^r W` for **every** `N≥1, r≥0`. These are exact
positive-time transfers, not assumptions that the machine reaches the
prepared input from blank.

- If `W` is even (number of K tokens), after `6+6N+2r+e(W)`
  defined moves the complete A1 left side is `A^(r+1) J^N A L` and
  the right side is `φ(W)`.
- If `W=B^j K Wₑ` is odd, after `12+6N+2r+42j+e(Wₑ)` moves the
  A1 left side is `A J A^r J^N A L` and the right side is
  `B^j φ(Wₑ)`. This leaves a single pending tag beyond the initial A.
- At offset `r=0`, when the total tag count is even, all tags unload
  in pairs at 44 moves each, prepending `K B` per pair. This works
  for even N/even W and odd N/odd W. It then leaves A1 with left
  `A² L`, rather than treating the two old tape tails as zeros.
- At offset `r=2`, the even payload proceeds to A0 with left
  `P J^(N−1) A L` and right `P K φ(W)` after `23+6N+e(W)`
  moves. Thus empty left is not preserved by every transfer.
- At offset `r=2` with odd payload and empty inherited left, the
  next wide A0 does preserve empty left. With leading count
  `N=2m+1` it takes `105+56m+42j+e(Wₑ)` moves and produces
  `P K² A² (A K A²)^m B^(j+1) φ(Wₑ)`. With `N=2m+2` it takes
  `159+56m+42j+e(Wₑ)` and produces
  `P K B (A K A²)^(m+1) B^(j+1) φ(Wₑ)`.

A single K in a P A input does not determine the next packet parity:
for an empty-left odd P A entrance, `emptyOddPayload` gives a
K-leading entrance with a payload whose K count equals the number
of factors of the old even suffix. Those factors can be either
banks or packet pairs. This is a distinction an all-time invariant
needs to retain.

The assembled endpoint is not always another input of the same
special grammar. In particular `A K A²` stamps can change the
alignment of the next packet, and the even branch may carry an older
left tail. No all-time blank-tape proof follows from these transfers.

Independent literal replay:
`node bb6/f368-k-leading-replay.cjs`. For a clean Lean check run
`bash bb6/recheck-f368-k-leading.sh`.
