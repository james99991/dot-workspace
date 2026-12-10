# H452 fifth repair: a smaller root-bridge target

The current blank-root theorem identifies the entire symbolic starting
family at scale 2592. The exact equality between its formula-defined
seed and the decimal replay fixture remains a separate kernel check.
Neither the fifth repair nor an unconditional verdict follows yet.

A prepared diagnostic isolates a smaller bridge. For the first 5,341
counted calls, keeping only the first 331 left tokens (head outward)
reproduces every counted branch, elapsed time, mode, right tape, and
left prefix. The remaining 2,260 left tokens are unchanged at every
observed boundary. Both the lower representative and the representative
with distinct even increments on all sixteen uncertain widths match.
The retained left prefix reaches its minimum of seven tokens at call
5,329. Thus a checked suffix-frame rule with at most seven tokens of
lookahead could bypass most of the root equality for this prefix.
Testing two representatives is not the frame proof.

After obtaining the input files as in [NEXT-REPAIR.md](NEXT-REPAIR.md):

```sh
node audit-repair-left-context.cjs "$bb6" donors.jsonl ranges.json 5341 331
node audit-repair-left-context.cjs "$bb6" donors.jsonl ranges.json 5341 331 tagged
```

## Next checked prepared tranche

Lean 4.36.0-rc2 also accepted the next 500 calls, from 5,341 to
5,841, as a separate symbolic certificate for every assignment
of the surplus variables. `actualRepairSmallPart000Sound` depends
only on `propext`, `Classical.choice`, and `Quot.sound`.
This certifies the tranche from its displayed input, not a blank
run extension. To reproduce it with the same pinned `LEAN_PATH` as
`H452SymbolicAcc`:

```sh
H452_SHARDS=symbolic-small H452_SHARD_LEN=500 node emit-symbolic-shards.cjs \
  "$bb6" donors.jsonl ranges.json 5341 6841 RepairSmallPart
lean -j1 -s262144 -o symbolic-small/H452RepairSmallPart000.olean \
  symbolic-small/H452RepairSmallPart000.lean
```

Checked source SHA-256:
`8c29407ab6d0a667fb7b4e7c1d0d0ca44b6bef2953ac3eee548d1a6b03ddba12`.
Local Lean object SHA-256:
`f6fbad3e6f2f73073e7b21fea6547851504ca4777c1cc09ea57d47e4b9d334cc`.
