# F368: a left-only decision for a thin episode

Target machine: `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.
This is **not** a blank-tape verdict.

Use the exact two-sweep recurrence to replace many individual normalized A
returns with one finite-state scan. A *thin entrance* is a normalized A
configuration whose right half, read outward, is `10110 T`. An episode
ends at a D1 stop or at the next normalized A whose right half does not
start `10110`.

## Return cut

From head bit x, 9 exact moves reach D0 with `!x L` on the left and
`1010 T` on the right, independently of both tails. Write P=`101`,
Q=`011`. Each D0 packet `010` pushes P onto the right; `10b` pushes Q.
A D0 packet `011` stops. For the other packets:

| Packet | Last right packet(s) | Outcome |
| --- | --- | --- |
| `00b` | P | Thin A, bit b |
| `00b` | Q | Nonthin A, bit b |
| `11` | P | Nonthin A through the 7-move connector |
| `11` | QP | Nonthin A |
| `11` | QQ | Thin A, bit 1; puts one zero back on the left |

The last two right packets therefore decide whether to restart or exit.
At a restart the next D0 pass receives at most two virtual left bits;
the scanner feeds these directly and never rereads a bit of the original
left tape. It needs no information from T. There are 20 reachable states
in the JS presentation, merging to 15 with halt and escape kept distinct.
The Lean theorem `finiteThinEpisode` proves that every finite left tape
resolves: acceptance gives a literal D1, and rejection gives an exact
nonthin A exit, in both cases for arbitrary right tail T. At most nine
implicit zero bits after the explicit input suffice to classify the scan.

## Pair bank and seam

For an old left tape entirely made of arbitrary pairs `0b`, then zeros,
the scan never accepts, and the episode exits without halting. This
quantifies over all finite bit lists.
For a pair bank followed by a single unpaired `1` and zeros, the scanner
accepts precisely when the pair-only state after the bank is the
pending-`01` state. The six-state pair transition table (inputs are b):

| Before | 0 | 1 |
| --- | --- | --- |
| P:0 (x=1 start) | P:1 | P:0 |
| P:1 (x=0 start) | QP: | QP: |
| QP: | QP:00 | QP:01 |
| QP:00 | escape | escape |
| QP:01 | P:0 | P:1 |
| escape | escape | escape |

This is a way to pull a halt condition back to wide-return junctions
without replaying arbitrary numbers of thin steps. It is not an
invariant of all wide returns. A concrete prepared x=0 tape with left
`1` and right `101010101111101` has no adjacent ones in its old left.
After 26 moves it enters thin A with left `01010101011` and right
`101101` (pair digits 11111, then the unpaired 1). It reaches D1 after
51 defined moves from the prepared source. Lean checks the literal
stop, and Node independently checks both the junction and the stop.
This is not a blank-run witness.

## Reproduce

```sh
LEAN=/path/to/lean bash bb6/recheck-f368-thin-gate.sh
```

The independent literal simulator checks 20,480 prepared tapes with
five different right tails, including 5,505 thin stops. All 304 thin
episode entries in the 73,000-return blank diagnostic prefix were
classified as escapes (72,690 individual thin returns). This finite
check is for orientation only. The remaining proof task is to exclude
the accepting scanner language on *every* authentic wide-to-thin
junction, and to exclude stops inside the complementary wide phases.
