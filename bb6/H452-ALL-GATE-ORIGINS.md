# H452: every halt-gate arm has an exact earlier C origin

H452 group 452: `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`.
The [width-seven check](H452-DEEPER-GATE.md) gives five right prefixes for
the necessary and sufficient reachable C gate. The new proof exhausts the
backward branches for the other four, then combines them with the existing
`1011001` branch. It does **not** show whether the blank run reaches an origin.

Let G be the left half of a gate, including its scanned cell. The older C
tape has the following form. The last column counts moves to the gate.

| Gate right prefix | Older left | Older right | Exact clock |
| --- | --- | --- | ---: |
| `1001100` | `11101110 G` | Arbitrary | 8 |
| `1001101` | `1101110 G` | Arbitrary | 7 |
| `1011001` | `1110110 G` | Arbitrary | 7 |
| `1011011` | `110110 G` | Starts `1` | 6 |
| `1011011` | `00 G` | Starts `00011` | 6 |
| `1011110` | `00 G` | Starts `00110` | 6 |

The sparse Lean stencils verify the displayed fixed prefixes and exact
clocks without assuming any farther cells. In the first row the transfer
also forces the gate’s eighth right bit to be 1 in the literal model.
An independent literal replay
checks whole tapes and retained tails on 1,280 prepared paths. The
reachability corollary `BB6.H452.AllGateOrigin.haltNeedsEarlierC` combines
these checks with the exact gate: if blank halts, one of these earlier
C origin patterns must occur on the actual run.

Run `bash bb6/recheck-h452-other-gate.sh` (Lean 4.36.0-rc2). The ordered
predecessor checker closes every rejected branch in the stencils without
auxiliary tape assumptions. Search caps only find candidate certificates;
the kernel checks the entire finite closure.
