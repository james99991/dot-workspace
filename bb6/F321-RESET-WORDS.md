# F321: prepared words versus reset entrances

Exact machine `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD`.
No blank-tape halt or nonhalt verdict.

## Every finite H/F word has prepared halts

Lean proves that **every** finite sequence of High and Far branches
is the exact execution of some prepared counter tape up to a halt.
For each fixed word the starting counters and the terminal counter
can be made arbitrarily large. This is still true with the known
joint parity, odd-first, and full even-counter valuation tests
checked at **every** configuration of the word.

The proof builds a ray of predecessors backwards from the diagonal.
Its integer slopes on the two counters are odd, and the second
slope is 1 mod 3. Inverse High selects a residue mod 2 and changes
slopes (u,v) to (2u+v,v); inverse Far selects mod 4 and changes
them to (u,4v+3u). At the deepest end a residue mod 12 picks the
required phase with d odd and d=1 mod 4. Every edge in the resulting
word is an actual guarded counter step. It is not a blank-run trace.

This explains why applying the local tests to H/F words alone
cannot rule out any whole word. It does **not** prevent those tests
from removing infinite families of starting parameters. It also
does not count distinct terminal coordinates across different words.
The independent replay checked 4,130 words and 49,922 guarded moves.

## The exact reset boundary is much smaller

Lean also proves that two tapes with the **same second counter**
cannot follow the same word to the diagonal with different first
counters. Both branches preserve weak order in opposite directions
on the two coordinates, and their affine maps are injective. Once
the second counter is fixed at 1 or 2, there is at most one candidate
start for each word and phase.

The independent reset script keeps the *least* residue in each
inverse, allowing negative intercepts. This is different from the
large prepared ray, which deliberately skips small parameters to
keep all edges in bounds. The reset script solves the exact affine
equation for d=1 or 2, replays all guards, then checks the available
Equal/Middle images with the existing previous-phase filter. Among
all 65,535 words through length 15 it finds 42 guarded boundary
candidates, of which 11 are such prepared reset images (seven in
phase 1 and four in phase 2). A separate forward scan of 2,726
small prepared reset images confirms all six length-at-most-15
H/F halts it encounters are found in the inverse audit.

Lean independently certifies **coverage of all words through
length 10**, using the terminal equation to determine the only
possible first counter at each phase, then evaluating the exact
guards. This checker deliberately accepts a broader necessary
reset shape. Separately, the length-15 audit with that wider shape produces thirteen listed entrances rather than
eleven. A checked 291-step prefix from the exact counter seed
avoids all thirteen and crosses their maximum counter sum. Every
later defined step increases that sum, so none can be visited
later either.

Consequently any authentic halt has a last Equal/Middle reset
followed by **at least 11 consecutive High/Far moves**. This is
a theorem about the actual seed, but it does not show whether a
longer terminal suffix occurs.

## Sharper filters for the actual diagonal

The previous branch join left six residue classes mod 1536 inside
`d=85 mod 96`, before narrower cuts. The generated Lean certificates
restrict them further:

| Terminal d | Only possible n residues mod 16 |
|---|---|
| `384n+181` | 0, 2, 4, 6, 7, 10, 11, 14, 15 |
| `384n+277` | 8, 9, 12, 13 |

That leaves at most 13 of the original 64 classes mod 6144, before
any narrower exclusions. The generator is not trusted by Lean:
each certificate proves the affine substitutions, checks both
possible predecessors, and proves the contradiction at every leaf.
The independent audit checked 1,558 parameter choices, 3,280 guarded
edges, and 2,706 excluded endpoints. The surviving classes are
possible only in the sense that this proof does not exclude them.

The next job is to tie the exact reset images to the authentic
succession of resets, not to increase the maximum H/F word length.

Reproduce with:
```sh
LEAN=/path/to/lean bash bb6/recheck-f321-reset-words.sh
```
