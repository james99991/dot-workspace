# H452: rooted prefix inside the first late repair

The latest verified theorem is **`BB6.H452.blankH452ThroughE1Part5`**. Lean checked the first six packets inside the second exceptional repair, reaching **7.88120640411 × 10^654 macro steps** from blank. The clock and complete tape are exact, and the axiom audit allows only `propext`, `Classical.choice`, and `Quot.sound`. The second repair is still incomplete. This is not a halt/nonhalt verdict.

## Earlier two-packet checkpoint

The earlier theorem is **`BB6.H452.blankH452ThroughE1Part1`**. Lean checked another two packets inside the second exceptional repair, reaching **6.76970258830 × 10^654 macro steps** from blank. Only `propext`, `Classical.choice`, and `Quot.sound` appear in the audit. The repair is not finished, and this is not a halt/nonhalt verdict.

## First ordinary arc checkpoint

The end-of-arc theorem is **`BB6.H452.blankH452Through2162`**. The kernel checked the complete first repair and the following **281 ordinary returns**, reaching **6.70929477222 × 10^654 macro steps** on the exact blank-tape run. The next exceptional repair is **not** linked. The result is a finite prefix, not a proof of halting or nonhalting. The final arc link took 8.229 s on pinned Lean 4.36.0-rc2 with only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Full first-repair checkpoint

The pinned Lean 4.36.0-rc2 kernel checked **`BB6.H452.blankH452Through1600`** on 2026-12-09. It links the true blank tape to the end of **all 15 packets in the first late repair**, at **2.92823890883 × 10^499 macro steps**. The resulting exact tape is the scale-1600 donor (the scale decreased during this finite repair). The compiler checked all clock and tape equalities in 11.411 s for the final link, with peak RSS 3,631,648 KiB and only standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The two timed-out shards were each regenerated and checked in four pieces, then kernel-composed. No halting verdict or claim about the next ordinary arc follows from this link.

## Earlier eleven-packet checkpoint

The pinned Lean 4.36.0-rc2 kernel checked `BB6.H452.blankH452ThroughE0Part10` on 2026-12-09. It links the true blank tape to the end of the first **11** exceptional packets, at **2.92752619466 × 10^499 macro steps**. It has only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The proof checks the true clock and full tape at each join. It stops before the last four packets and does **not** decide halting or nonhalting. In the reproducer, E0P6 is checked in four sub-packets and recombined exactly rather than using the timed-out monolithic CI job.

## Earlier six-packet checkpoint and common inputs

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


## Reproduce the 11-packet checkpoint

Use the same proposal and import archives above, plus these four checked archives:

| Artifact | Workflow run | Artifact ID |
| --- | ---: | ---: |
| h452-through2298-checked-E0P8 | 48269276707 | 16271050385 |
| h452-through2298-checked-E0P10 | 48269276707 | 16269533651 |
| h452-through2298-checked-E0P7 | 48269276707 | 16268358195 |
| h452-through2298-checked-E0P9 | 48269276707 | 16268294378 |

Use the current repository's corrected `bb6/late-thin/emit.cjs` (which includes the file-backed certificate output fix). Compile the four pieces in sequence so they do not compete for memory:

```sh
python3 bb6/through1600/capacity.py work/proof archives/*.zip --extract
python3 bb6/through1600/split-shard.py bb6/late-thin/emit.cjs proposal work/split E0P6 4
bash bb6/through1600/verify-split.sh work "$(command -v lean)" E0P6 4
python3 bb6/through1600/link-e0.py proposal 11 > work/H452ThroughE0Part10.lean
python3 bb6/through1600/run-audited.py work/H452ThroughE0Part10.lean "$(command -v lean)" H452ThroughE0Part10 BB6.H452.blankH452ThroughE0Part10
```

The wrapper uses Lean exact definitional equality between each source and destination, not a tape hash. The checked local `.olean` artifact for this 11-packet theorem had SHA-256 `a4eccf3f51b8c1fd750f8f7b3905aff3eb335b07406e7ef8384c57ebd3dfdc2e`; use the axiom audit as the proof acceptance test, not the digest.

## Reproduce the complete first-repair link

Add these checked archives to the common and 11-packet inputs:

| Artifact | Workflow run | Artifact ID |
| --- | ---: | ---: |
| h452-through2298-checked-E0P12 | 48269276707 | 16271375273 |
| h452-through2298-checked-E0P13 | 48269276707 | 16268648417 |
| h452-through2298-checked-E0P14 | 48269276707 | 16269571219 |

Check E0P6 as above. Then split, audit and compose E0P11 before linking the 15-packet root:

```sh
python3 bb6/through1600/capacity.py work/proof archives/*.zip --extract
python3 bb6/through1600/split-shard.py bb6/late-thin/emit.cjs proposal work/split E0P11 4
bash bb6/through1600/verify-split.sh work "$(command -v lean)" E0P11 4
python3 bb6/through1600/link-e0.py proposal > work/H452Through1600Early.lean
python3 bb6/through1600/run-audited.py work/H452Through1600Early.lean "$(command -v lean)" H452Through1600Early BB6.H452.blankH452Through1600
```

The reproducibility digest of the local checked link was SHA-256 `51ccdcafedf2ab0e3309dbbc4fba8a298dee15fd247067fc24d0bf3b9562751a`. The kernel and axiom checks, not the digest, are the acceptance conditions.

## Reproduce the 281-return link

After checking the complete first repair, build the existing weak-return modules and check their individual arc batches:

```sh
mkdir -p work/ordinary
cp work/proof/H452LateBase.olean work/ordinary/
python3 bb6/through2298/build-ordinary.py work/ordinary
python3 bb6/through2298/ordinary-batches.py proposal work/ordinary
python3 bb6/through1600/link-after-e0.py proposal/ordinary0.jsonl > work/ordinary/H452Through2162Early.lean
(
  cd work/ordinary
  LEAN_PATH="$PWD:$PWD/..:$PWD/../proof:$PWD/../split" \
    lean -j1 -s 131072 -o H452Through2162Early.olean H452Through2162Early.lean
)
```

The existing batch script checks all three proposed ordinary arcs locally; the above root linker uses **only** the 12 checked pieces of the first arc. The unchecked gaps are not skipped. The exact checked local link had SHA-256 `07e5e824a0e6e372795dd856150c3c0b23963be2df3a006e5dcdaec016f98e26`. Require the actual Lean theorem and the standard-axiom audit.

## Reproduce the first two packets of the second repair

Download and extract `h452-through2298-checked-E1P0` (artifact 16270807214) and `h452-through2298-checked-E1P1` (artifact 16270038529), both from the pinned 48269276707 run, to `work/e1/olean`. Then link them through the previously verified 281-return result:

```sh
python3 bb6/through1600/link-e1.py proposal 2 > work/e1/H452ThroughE1Part1.lean
(
  cd work/e1
  LEAN_PATH="$PWD/olean:$PWD/../ordinary:$PWD/..:$PWD/../proof:$PWD/../split" \
    lean -j1 -s 131072 -o H452ThroughE1Part1.olean H452ThroughE1Part1.lean
)
```

The theorem checks every exact tape and clock boundary. The local checked link digest was `dbacb291ab4ac7d5b656352548c5b14760e3e667186caac27884b78675d7db62`; the Lean axiom audit is the acceptance test.

## Reproduce the six-packet second-repair link

After checking the two-packet link, also obtain:

| Packet | Artifact | Run |
| --- | ---: | ---: |
| E1P3 (wrapper and exact submodules) | 16324754113 | 48384280834 |
| E1P4 (wrapper and exact submodules) | 16325538590 | 48384280834 |
| E1P5 | 16312661054 | 48356379521 |

The E1P3 and E1P4 wrappers and all eight submodules passed pinned CI at commit `8946a35ef2ef1d38ffaa82c09037dbba51f6b9a1`. Extract all three into the Lean import directory alongside P0/P1. E1P2 was checked locally in four sub-packets and exactly composed, using the same splitter as E0:

```sh
python3 bb6/through1600/split-shard.py bb6/late-thin/emit.cjs proposal work/split E1P2 4
bash bb6/through1600/verify-split.sh work "$(command -v lean)" E1P2 4
python3 bb6/through1600/link-e1.py proposal 6 > work/e1/H452ThroughE1Part5.lean
(
  cd work/e1
  LEAN_PATH="$PWD/olean:$PWD/../ordinary:$PWD/..:$PWD/../proof:$PWD/../split" \
    lean -j1 -s 131072 -o H452ThroughE1Part5.olean H452ThroughE1Part5.lean
)
```

The audited local artifact digest was `41c1025e913e156e887d65ed32a0a90fa4519170abe13d3bd61840eb7911fc87`. Validate the Lean theorem and its axiom audit; a digest is not a proof.
