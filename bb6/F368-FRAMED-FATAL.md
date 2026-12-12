# F368: two full prepared ancestor families excluded

**No blank-tape verdict.** Exact table (BB(6) community group
265): `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`. D1 is undefined.
Read each tape half head-outward. Set P=101, K=011101, A=01.

A prepared direct stop has A0, old left `1L`, and right
`P K^N A^(3m+2) P A^j` for N≥1, m≥0 and j=3t or 6t+1. The
[previous transfer proof](F368-SEPARATOR-CONNECTOR.md) traced two
empty-left prepared ancestors of it, one for N=1 and another
for N≥2. The new [literal invariant](F368FramedFatal.lean)
proves that **neither entire ancestor family can occur at the
selected successful return boundaries of the blank run**.
There is no bound on N, m or t.

The same invariant proves a separate necessary condition at a
direct stop: **there is an adjacent `01` somewhere in the old
left tape**. Because that tape begins with 1, an older,
separated 1 must already be present. The proof does not assume
that the remaining cases are reachable.

## Certificate and independent checks

Backward saturation found a 406-state guard relative to the
earlier allowed language. Its union with the prior forbidden
guard gives 466 states before padding. Lean checks the equivalent
407-state refined input, 1,010 agreement rows, and 3,021
successful-return exclusion rows. The DFA, row and bounded
lookup tables are kernel data, not hypotheses. The two
right-tail residue classes are checked by a separate finite
stage proof over repeated blocks. The physical bridge handles
the exact seven-move blank cut and exterior zero padding.
The earlier-D1 alternative remains in the literal theorem.

The independent [audit](f368-framed-connector-audit.cjs) checks
both directions of the model exclusions and replays 240 prepared
ancestors at their exact clocks. The two direct families have
the same 14-state projection to the old left tape. The
framed invariant alone retains L=101 at j=6 and j=7. A
[separate verified invariant](F368-HIGHER-CERTIFICATE.md) excludes
the full j=6 family, including its 97-step example.

## What remains

The 209-step prepared stop at N=1, m=0, j=7, left 101 survives
both invariants. [A different exact connector](F368OlderOneConnector.lean)
explains a nonempty-left source of such survivors: from A0 with
right `P A^r K` and old left `1000100010001 L`, in
`14r+88` moves the output has old left `1L` and right
`P K A² P A^(r+3)`. The far left suffix is symbolic. For r=4
and L=01 this is an explicit prepared parent of the 209-step
stop. The new connector does not start from the blank tape.

The [independent replay](f368-older-one-connector-audit.cjs)
checks both tape halves for 240 prepared transfers and retains
the 209-step stop as a regression. The remaining question is
whether this or another surviving origin can occur on the blank
run. Parity alignment alone cannot decide it.
