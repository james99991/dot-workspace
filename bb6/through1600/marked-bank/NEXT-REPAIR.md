# H452: scale 2592 and the next repair

The rooted proof verifies 146 ordinary returns from the actual fourth
repair. The ending packet is reached from blank after at least
(10^{784}) macro steps. Its next ordinary guard fails; this is **not**
a halting configuration or a nonhalting proof.

The optional `--with-residual` build tracks the exact limiting width on
the actual ending witness. `H452Rooted2592AnchorReadout.lean` further
gives the exact starting head and the exact clock difference from the
scale-2300 packet. It does not give the absolute clock. See
[the fixed-schedule surplus audit](SYMBOLIC-REPLAY.md) for the next repair.

The next repair has only been replayed on prepared inputs. Six choices
of the 16 dimensions that were not yet exact gave the same 215,510
counted calls, duration, and scale-2594 donor shape with 1,296 words.
The tagged excess at depth 1148 moved to depth 1147; the 15 exposed
excesses retained their depths. The comparison records reads of the
tagged widths, so it is not an untouched-suffix argument.

`H452PayloadLiteral.lean` proves single-step symbolic-width rules and
soundness of a chosen sequence of ordinary and compressed steps.
`H452PayloadCore.lean` gives exact transport for guarded tall and
short paying cores with additional even surplus. In
`H452Next2592FirstPayload.lean`, 14 literal moves are checked
with arbitrary surplus at the first differing read of the prepared
trace. The prepared anchor and the remaining repair are not yet rooted.

To reproduce the prepared comparison, let `bb6` be the repository's
`bb6` directory and run from this directory. The earlier scale-2300
counted donor and marked scale-2298 fixture are inputs, not proof objects.

```sh
node propose-prepared2592.cjs "$scale2300_donors" scratch > donors.jsonl
python3 prepare-next-slip.py "$marked_fixture_tools" "$ordinary2" donors.jsonl > ranges.json
node prepared-next-slip.cjs "$bb6" donors.jsonl ranges.json
node emit-next-payload-anchor.cjs "$bb6" donors.jsonl ranges.json > H452Next2592FirstPayload.lean
```
