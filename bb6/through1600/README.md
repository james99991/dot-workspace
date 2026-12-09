# H452: rooted prefix inside the first late repair

The pinned Lean 4.36.0-rc2 kernel checked `BB6.H452.blankH452ThroughE0Part5` on 2026-12-09. It connects the certified scale-1644 blank theorem to the end of the first **six** exceptional packets, at approximately **9.57871224304 × 10^498 macro steps**. The kernel checked the exact natural clock and the complete tape at every join. This is a finite blank-tape prefix, not a proof of halting or nonhalting. It does not complete the first late repair.

The local audit (Linux, one Lean thread): 10.509 s, peak RSS 3,492,660 KiB; the theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`. The current all-stage CI and the local partial link are distinct. The first six packet modules were individually kernel- and axiom-checked by run 48269276707 at `9872e71c9cc83dc3a6c0e4d1d946101501350866`; the original blank theorem was checked by run 48142601615 at `19017fe5eb69cce19e1641f867f4e859e6aab360`.

## Reproduce

Download the following GitHub Actions ZIP artifacts while they are retained. Keep the proposal separate from the Lean import archives. Save the latter as `archives/ARTIFACT_ID.zip`.

| Artifact | Workflow run | Artifact ID |
| --- | ---: | ---: |
| h452-through2298-proposal | 48269276707 | 16267141698 |
| h452-checked-blank658 | 48045269809 | 16162816626 |
| h452-checked-blank784 | 48050504534 | 16163351941 |
| h452-checked-blank786 | 48055391172 | 16165519075 |
| h452-checked-blank1076 | 48056326560 | 16165428885 |
| h452-checked-blank648 | 48035494535 | 16155969269 |
| h452-checked-blank1078 | 48058735385 | 16168920563 |
| h452-checked-blank1080-second | 48065406808 | 16171008790 |
| h452-checked-blank1100 | 48131857241 | 16205712256 |
| h452-checked-blank1644 | 48142601615 | 16214476074 |
| h452-through2298-checked-E0P3 | 48269276707 | 16268602100 |
| h452-through2298-checked-E0P4 | 48269276707 | 16268477116 |
| h452-through2298-checked-E0P1 | 48269276707 | 16267239298 |
| h452-through2298-checked-E0P5 | 48269276707 | 16266614536 |
| h452-through2298-checked-E0P2 | 48269276707 | 16266364760 |
| h452-through2298-checked-E0P0 | 48269276707 | 16266169819 |

Extract the proposal into `proposal/` (it contains `donors.jsonl`, `plan.json`, and the packet boundaries). With the above Lean toolchain installed and enough free disk, run:

```sh
python3 bb6/through1600/capacity.py work/proof archives/*.zip --extract
python3 bb6/through1600/link-e0.py proposal 6 > work/H452ThroughE0Part5.lean
python3 bb6/through1600/run-audited.py work/H452ThroughE0Part5.lean "$(command -v lean)" H452ThroughE0Part5 BB6.H452.blankH452ThroughE0Part5
```

Omit the `6` only when all 15 E0 packet modules are available; that emits the complete first-repair claim and still has to pass Lean. No ordinary-return proof modules are needed for this partial link. For all nine root archives plus the 13 already cached E0 archives, the central directories report 12,271,429,912 unique bytes of `.olean` files after 2,758,138,115 compressed bytes, with no differing duplicate Lean imports. This excludes the two missing packet archives and the toolchain. Archive sizes and CRCs are extraction diagnostics only; exact equalities, not archive hashes, justify the joins.
