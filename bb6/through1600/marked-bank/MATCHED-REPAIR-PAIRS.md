# Two recurring repair signatures, not a recurrent family yet

The known scale-1100/1288 exceptions in
[through1644](../../through1644/README.md) give an out-of-sample
comparison for the prepared continuation after scale 2598. The
new counted replay and ordinary projection reproduced two successive
exception signatures at a scale exponent 1514 larger:

| Item | Earlier tape | Later prepared tape |
| --- | --- | --- |
| First repair | 1100 → 1094 | 2614 → 2608 |
| Number of words lost | 3 | 3 |
| Uniform debit, from the right | 14 units for 534 depths | 14 units for 1,291 depths |
| Ordinary returns to next exception | 97 | 97 |
| Next deficient width, indexed from head starting at zero | 600 | 600 |
| Second repair | 1288 → 1278 | 2802 → 2792 |
| Number of words lost | 5 | 5 |
| Uniform debit, from the right | 14 units for 40 depths | 14 units for 797 depths |

Thus the index from the head where the uniformly debited suffix
begins is identical in each pair (14 and 602). This is a more
specific candidate for a parameterized reset rule than the
change in scale alone. The comparison does **not** close a cycle:
the old scale-1278 packet paid 183 ordinary returns and then
failed at index 815; the new prepared scale-2792 packet pays
281 and fails at index 280. An invariant cannot ignore the remaining
inherited reserves when selecting the next repair. A direct search
for small common affine intercepts (absolute value below 2^32) also
failed to match the first output width in either pair, so equal
signatures are not equality of scaled tapes.

Reproduce from the prepared donors and the existing counted calendar.
The starting row is explicitly prepared, not a claim about blank entry:

```sh
python3 - <<'PY'
import json
s=json.loads(open('all-donors.jsonl').readlines()[-1])['s']
open('closure-anchor.jsonl','w').write(json.dumps({
    'index':49, 'afterScale':s['r'][2][1],
    'after':[v for t,v in s['l'] if t=='W']
})+'\n')
PY
rm -f closure-ledger.jsonl
H452_RESUME_LEDGER=closure-anchor.jsonl H452_PACKET_LEDGER=closure-ledger.jsonl \
H452_EVENT_CALLS=3500000 node "$bb6/h452-depletion-calendar.cjs" 52
# Export the existing Lean fixtures, with the corresponding LEAN_PATH:
lean --run H452ExportOldDonors.lean > old-donors.csv
python3 compare-scaled-repairs.py old-donors.csv closure-ledger.jsonl
```

`H452PositiveReturn.lean` checks the A6-style bridge from an actual
entry and universally positive re-entry to absence of a terminal
macro. It does not construct the closed family.
`H452ReserveQuotient.lean` checks the arithmetic budget/remainder
transport independently. `H452RetainedBudgetCap.lean` places a
concrete cap of 8702 cumulative debit units at unchanged depth 801
on a scale-2592 donor reachable from blank; it does not assert that
later returns retain that width.

## An exact context rule for finite repair certificates

Lean proved `tickKeepsContext` in `H452AllFrames.lean`. Whenever
the retained left prefix has seven tokens, each successful chosen
literal transition or B-core transition commutes with appending
an arbitrary opaque left suffix. The proof covers all five modes,
not just the sampled traces. `contextualReplay_sound` composes
these checked steps. The first 25 truncated calls were accepted
by the kernel, with only standard axioms. The authentic root
join and longer truncated replay are separate obligations.
The certificate and root proposals are emitted by
`emit-context-certificate.py` and `emit-context-root.py`.
