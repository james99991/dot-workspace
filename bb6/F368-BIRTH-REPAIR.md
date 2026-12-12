# F368: a newborn pair can repair itself, or kill

**No blank-tape verdict.** Exact F368 table (community group 265):
`1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.

The [clean-cut search](F368-SEAM-PROVENANCE.md) stopped on the
first new left `11`. That is too strong: a first birth can be
temporary. Take `P=101`, `Q=011`, `K=QP=011101`, `A=01`, with
tape words written from the head outward. Let the input be
A0 with a finite clean left beginning with one, and right
`P K^N A^(3m+2)`, where `N≥1, m≥0`.

> **Follow-up:** the [literal boundary invariant](F368-AUTHENTIC-ALLOWED.md) now connects this packed exclusion to the physical episodes and rules out the final-P family at the blank-rooted boundaries. The scope notes below describe this earlier checkpoint.

## Kernel-checked literal transfers

- The first return takes `6N+14m+23` moves. It leaves the entire
  old left intact behind `1 (010001)^(N−1) 0101`, creating a
  pair at offset `6N−2`. The right becomes `P K^(m+1)`.
- If `m+1` is odd, the next fused episode consumes the entire
  new seam. It reaches D0 with the old left untouched and then
  exits with a clean left. If `m+1` is even, it shifts the
  newborn pair one slot toward the head and rewrites the right
  to `P A (K A³)^r` with `r=(m+1)/2`. The **third** fused
  episode repairs the pair. Both proofs are uniform in the old
  clean left, not just for a homogeneous tail.
- Appending one final `P` to the input right **changes the
  verdict for that prepared family**. The first birth has the
  same left and costs two fewer moves. The new right suffix
  makes successive exits move the pair toward D1; the undefined
  query occurs after `30N+30m+39` defined moves. At `N=0`
  there is no birth first: the final-`P` family stops after
  `14m+21`. The EOF zero-group family takes `14m+23`.
  These are prepared-input results, not reachability claims.
- The right-language DFA itself forbids a nonempty tail past
  a final scanned zero-data pair and zero delimiter.
  `repairValidZeroData` uses that fact to apply the repair
  without an extra EOF hypothesis on that delimiter case.

The [repair certificate](F368BirthRepair.lean) is a positive-time
induction interface in the style of the
[A6 proof](https://github.com/google-deepmind/cryptids/blob/main/artifacts/a6/README.md).
An ordinary clean case can use the existing successful-cut rule;
a repairable case can skip a dirty intermediate state. No closed
family containing the authentic seed is supplied.

## Automata results and boundary of trust

The repair-aware executable quotient exactly composes two or
three successful modeled episodes on the repaired family before
widening. It checks 160 prepared macro images against literal
replay and no longer treats those births as stops. The search
still invents unrepairable alarms, including examples in the
final-`P` family. No forward closure was found.

Separate backward widening produced a **49-state forbidden
superset** for the *finite final-`P` family* in the existing
qualified word model. The exact predecessor and independent
forward-image inclusions both check over that whole model
language, and the superset rejects the blank seed. The allowed
language still contains other prepared stops. This is not a
certificate for every halt, and the full equivalence of the
encoded transducer with every literal F368 episode is not
proved here. Exact inclusions in that model must not be
reported as a literal blank-tape verdict. The independent audit
replays 309 already-known blank cuts and 243 prepared cases.

A third checker constructs a product of the allowed-input DFA,
the packed successful scanner, and the padded forbidden-output
DFA. The fixed graph has 899 reachable rows and 1,710 edges.
[`noSuccessfulAllowedToFatal`](F368FatalProductCertificate.lean)
checks graph closure and rejection in the Lean kernel for all
successful paths of the **encoded transducer**, not a sample.
The independently generated graph and exact automata checks
are reproducible below. The right-sweep half of the bridge is
now explicit in [`F368ReverseSweep.lean`](F368ReverseSweep.lean):
the aligned zero is unique; the first reversed datum is discarded;
and subsequent reversed data produce the actual D0 bank at
the exact move count. The compiled fused left scanner and the
connection to whole normalized episodes are still open.

The broad all-stop backward quotient did not close: tested
approximations either admitted known blank-prefix states or
hit state or memory caps. The next proof obligation is to
connect the useful model exclusions to physical right-tail
origins, or construct the repair-aware closed family on the
actual normalized run.

    node f368-birth-repair-audit.cjs
    node f368-fatal-family-certificate.cjs
    bash recheck-f368-fused-boundary.sh
