# H452: linked finite prefix and prepared older-reserve return

The [linked blank-tape proof](https://github.com/james99991/dot-workspace/actions/runs/48028123773) checks the exact tape and time at every join. Lean verified `blankH452Through390` and `blankH452Through646` with only its standard axioms. The [opening and eight segments of the next return](https://github.com/james99991/dot-workspace/actions/runs/48028433566) pass separately. Their [linked blank-tape proof through scale 2^648](https://github.com/james99991/dot-workspace/actions/runs/48035494535) reuses the checked artifacts and verifies all eight joins. All of these are finite. None rules out a halt after its endpoint.

The linked run through scale `2^648` passed. A [further linked Lean certificate](https://github.com/james99991/dot-workspace/actions/runs/48038588532) now follows the exact blank-tape run through the first buried depletion and its return at scale `2^652`. The [next certificate](https://github.com/james99991/dot-workspace/actions/runs/48045269809) checks the shallower depletion and return to `2^658`. These are still finite prefixes.

## How one weakly funded word creates the next shallow depletion

Across five ledger cases, let `N` be the clock just after the earlier exceptional return, and `D=N/64` the debit scale of left word 2 (zero-based). The width is exactly `4D−δ`, where `δ=15250102·4^280+22` is the same at every tested scale, from `2^652` to `2^5742`. This width can pay the ordinary debit `7D/2` and leave W2, but is too narrow for the stronger checked ordinary rule. When the measured ordinary return adds a new head, the same word moves to index 3 while keeping debit scale `D`. Its remaining width `D/2−δ` fails even the weaker opening guard. The [Lean arithmetic](renewal/shallow-trigger.inc) proves that implication for arbitrary `D` and `δ` under the exact width and divisibility assumptions. It does not show that the machine always follows the weaker ordinary route. [Ledger audit](h452-shallow-trigger-audit.py).

Successful B cores are good building blocks for an exception proof: [rail transport](renewal/clock-transport.inc) lifts a paying core to independently increased even widths, preserving the width increments, macro duration, and the exclusion of E/O3 during that core. Across any two paying rail vectors the sweep preserves signed coordinate differences. It doesn't make a nonpaying core safe or equate two different core choices.

## No ordinary-only proof can continue indefinitely

The [ordinary-horizon lemmas](renewal/ordinary-horizon.inc), checked with Lean's standard axioms, prove that the stronger checked ordinary recurrence fails its guard no later than its 282nd attempted return from any packet, or the 281st at the larger scales (`q≥16384`). The proof marks the new head, follows it after retirement, and charges its unchanged right-index debit until it can't meet the ordinary guard. This doesn't say the machine halts or that a weaker guard cannot extend the same numerical recurrence. It forces any proof based on the stronger ordinary recurrence to cover exceptions.

## A prepared tape rules out reusing the same four-fold renewal

On the replay starting from the fitted event-58 tape, the older word at right index 1146 recovered from 10 to 3581 usable quarters. Two intervening repairs spent three each and 255 ordinary returns spent 14 each, leaving five. The prepared event 61 then returned after 2,238,297 counted calls. The scale **decreased** from 2^8830 to 2^8818 and the same word rose from **5 to 57,341** quarters. The earlier four-fold regeneration rule doesn't describe this case. This is a prepared replay, not an observation of the blank orbit at that scale.

Let `D=4^j` at right index `j`, and write each width minus two as `pD+e`, with `0≤e<D`. At all 1,144 protected positions the width loss is exactly `8D`. The adjacent edge satisfies `3*(new-old)+57368D=15250106`. For 2,856 inherited active coordinates, the residual follows one common loss after a five-quarter carry, and the usable quarters obey `p'=16p+K`. Four shifts occur: −50259, 57261, 401325 and 7282605. There are 405 unfitted active coordinates, excluding the new head.

At 2,842 positions shared by this repeat and event 58, if the earlier event added `G` after multiplying the original usable quarters by four, then `K=32G−56051`. The 3,576 intervening quarters yield a measured combined map `p'=64p_original+48G−113267` there. [The Lean arithmetic](renewal/signed-carry.inc) proves how to transfer the carry and combine the two maps **given** the width identities; it doesn't prove the machine takes these branches in general.

## Reproduce the prepared fixture

```sh
# Generate counted-model rows 0 through 36, then use their fitted continuation.
# Use clean paths so the append-only ledgers don't duplicate rows.
H452_EVENT_CALLS=5000000 H452_PACKET_LEDGER=/tmp/h452-base.jsonl node bb6/h452-depletion-calendar.cjs 37
python3 bb6/h452-repeat-shear-seed.py /tmp/h452-base.jsonl > /tmp/h452-prepared-seed.jsonl
H452_EVENT_CALLS=5000000 H452_RESUME_LEDGER=/tmp/h452-prepared-seed.jsonl H452_PACKET_LEDGER=/tmp/h452-prepared-rows.jsonl node bb6/h452-depletion-calendar.cjs 62
python3 bb6/h452-repeat-shear-audit.py /tmp/h452-prepared-rows.jsonl
```

The forecast-generated seed was compared at every coordinate against the earlier frozen prepared fixture. The audit checks the full event-61 clock-and-width digest. The outcome of this fixture does not establish that blank reaches the seed.

## The single-depletion class is not closed either

A [prepared-tape probe](h452-d2-single-gap-probe.cjs) starts with one interior word below the weaker opening guard and all other interior words above the stronger ordinary guard. All 700 prepared seeds reached a D2-shaped boundary six times: 4,200 counted returns, with no modeled stop or cap. But 119 returns broke the link between clock scale and tape length, eight paths still had not recovered it at the sixth boundary, and some exact-geometry outputs had five words below the weaker opening guard. Even this seemingly favorable starting class isn't preserved by the return. These checks do not replace a proof that the reachable depletion cases are safe.

## Why the apparent nine-event phase must eventually change

At fixed depth d from the bottom of the tape (bottom marker at d=1),
put D=4^d. Comparing phase-aligned ledger rows 28 through 35 with
37 through 44, the retained protected suffix loses exactly 2119D per
nine-event return, with the bottom marker unchanged. The entire
1,990-word older suffix matches. This is a finite identity check,
not a proof of the next return law.

Under the fitted continuation past row 57, with three such debits
taken from row 30's output, depth 1147 has 430 usable quarters and
is the first protected width that cannot pay another ordinary cycle:
after 30 cycles at 14 quarters each it has 10 left. Depth 1148
can fund 94 cycles; the next six verified depths extend the same
64-cycle staircase. Thus the protected tail itself cuts the usual
146-cycle gap short. This independently predicts the older
position and the 10-quarter input in the separately prepared row-58
fixture. It does not show that the blank-tape run reaches that
fixture or that no other guard interrupts the fitted continuation
earlier.

`h452-protected-tail-phase.cjs` reproduces the comparisons from
JSONL calendar ledgers covering rows 28–44.
`H452ProtectedTailHorizon.lean` checks the arithmetic statement:
no finite width can keep paying 2119D indefinitely at fixed depth
and the 896-quarter staircase separates ordinary horizons by 64.

## The marked rail in the later buried renewal

For rows 12, 21, 30, and 39, a different inherited rail can be
followed back through the preceding two repairs at the same fixed
depth. Write D for its ordinary debit scale and E=D/2. All four
ledgers give these exact width equations, with one ordinary ageing
cycle between the repairs and 63 afterwards:

- Before repair A, `6t=10E+30500212`.
- After repair A, `a=4t+12E-30500208`.
- The intervening ordinary cycle gives `b=a-7E`.
- Repair B gives `c=4b+400E+15250090`.
- The receiving marked width is `m=c-63·7E`.

The [arithmetic](H452MarkedAncestorClock.lean) is checked in Lean:
when those two transfers occur at the same depth, they imply
`3m+76250530=17E`. At the calibrated depth, `E=8·4^(j+14)`,
which gives the precise later renewal residue. The two repair
maps remain fitted transition identities, not general machine
theorems. `h452-marked-ancestor-audit.cjs` checks the four
complete finite ledgers.
