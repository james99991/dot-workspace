# H452: rooted prefix inside the first late repair

The latest verified theorem is **`BB6.H452.blankH452ThroughE2Part0`** at **3.95300694028 × 10^656 macro steps** from blank. It includes all of the second exceptional repair, the intervening ordinary return, and the first packet of the third repair. The whole tape and clock are checked exactly with only `propext`, `Classical.choice`, and `Quot.sound`. This remains a finite prefix, not a proof of halting or nonhalting.

## Earlier six-packet second-repair checkpoint

The earlier theorem is **`BB6.H452.blankH452ThroughE1Part5`**. Lean checked the first six packets inside the second exceptional repair, reaching **7.88120640411 × 10^654 macro steps** from blank. The clock and complete tape are exact, and the axiom audit allows only `propext`, `Classical.choice`, and `Quot.sound`. The second repair is still incomplete. This is not a halt/nonhalt verdict.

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

## Reproduce the full second repair

In addition to the earlier six packets, obtain all of the remaining checked E1 archives below. For combined wrappers, retain their imported exact submodules.

| Packet | Artifact | Run |
| --- | ---: | ---: |
| E1P7 | 16272005964 | 48269276707 |
| E1P8 | 16272189780 | 48269276707 |
| E1P10 | 16272298824 | 48269276707 |
| E1P11 | 16272788293 | 48269276707 |
| E1P12 | 16274042196 | 48269276707 |
| E1P13 | 16313733042 | 48356379521 |
| E1P15 | 16271754243 | 48269276707 |
| E1P17 | 16272789231 | 48269276707 |
| E1P18 | 16275915828 | 48269276707 |
| E1P19 | 16275202261 | 48269276707 |
| E1P20 | 16315396017 | 48356379521 |
| E1P22 | 16314282434 | 48356379521 |
| E1P23 | 16275505813 | 48269276707 |
| E1P26 | 16315493429 | 48356379521 |
| E1P27 | 16278840405 | 48269276707 |
| E1P28 | 16274997472 | 48269276707 |
| E1P6 | 16331435837 | 48391322027 |
| E1P9 | 16331605620 | 48391322027 |
| E1P14 | 16331001420 | 48391322027 |
| E1P16 | 16330771773 | 48391322027 |
| E1P21 | 16332440164 | 48391322027 |
| E1P24 | 16331001425 | 48391322027 |
| E1P25 | 16330931566 | 48391322027 |

The seven newly combined packets came from the pinned run 48391322027 at `4e1267b92a87fdbe6a123ffca85175a60029a4cd`. Run the same E1 linker as above with packet count 29, file name `H452ThroughE1Part28.lean`, and output `H452ThroughE1Part28.olean`. The resulting `blankH452ThroughE1Part28` reaches the scale-2166 donor at **7.24813249162 × 10^655** macro steps. The audited local link took 24.377 seconds and had digest `15ec7bc71ca0c7546e371d3bd77fc12f339b064f9a3f979c1bf1068ae8db2e8f`.

## Reproduce the ordinary bridge and first third-repair packet

The earlier `ordinary-batches.py` command checked `H452Late2298O1P0.olean`. Obtain E2P0 (artifact 16279441054, run 48269276707) and extract it to `work/e2/olean`. Then link the intervening ordinary return and one checked E2 packet:

```sh
python3 bb6/through1600/link-e2.py proposal 1 > work/e2/H452ThroughE2Part0.lean
(
  cd work/e2
  LEAN_PATH="$PWD/olean:$PWD/../e1:$PWD/../e1/olean:$PWD/../ordinary:$PWD/..:$PWD/../proof:$PWD/../split" \
    lean -j1 -s 131072 -o H452ThroughE2Part0.olean H452ThroughE2Part0.lean
)
```

The intermediate theorem `blankH452Through2168FromE1` reaches **3.94527473983 × 10^656** macro steps, then the E2 link takes the first checked packet. The audited local final link took 40.917 seconds and had digest `ee0b27069e0763a53d929ba27908b63faa10986783ed6c8c9846725650167cb5`.

## Reproduce the third-repair link through E2P7

The third-repair [frontier run](https://github.com/james99991/dot-workspace/actions/runs/48397450008) checked the three pieces of E2P1 (artifacts 16333256723, 16331612568, 16333054315, in order). Unpack them together and build the wrapper `H452Late2298E2P1.lean` included in part 0, with that directory and the pinned blank-648 ancestry on LEAN_PATH. Inspect the standard-axiom audit on each submodule and the wrapper. Add the previously checked E2P2 through E2P7 objects from the pinned proposal and corrected checker runs. Generate the same link as above with packet count 8 and file name `H452ThroughE2Part7.lean`, adding the E2P1 directory (or combined archive) to LEAN_PATH. The audited local theorem `blankH452ThroughE2Part7` certifies **4.177240753566 × 10^656** macro steps from blank; local object digest `aa7baf78360bf39ecc7893f87e0dccdf10c131db2deb71af64327d227a8690b8`. This is a finite prefix, not a verdict.

## Reproduce the full third repair and the next 63 ordinary returns

Use [the 33-entry archive manifest](e2-artifacts.json) to stage every verified E2 packet in `work/e2/olean`. Retain the three submodules shipped with each newly combined packet. The [frontier job](https://github.com/james99991/dot-workspace/actions/runs/48397450008) checked all missing submodules and wrappers at pinned commit `f02b95343f2e7b6a01d58ffdb9f449d90007d4a2`. The two earlier runs are pinned to `9872e71c9cc83dc3a6c0e4d1d946101501350866` and `ccf504` (see manifest run links in Actions). The same local proofs also passed when all eleven frontier wrappers were recompiled from the checked split modules.

```sh
python3 bb6/through1600/link-e2.py proposal 33 > work/e2/H452ThroughE2Part32.lean
python3 bb6/through1600/link-after-e2.py proposal/ordinary2.jsonl > work/e2/H452Through2298FromE2.lean
(
  cd work/e2
  export LEAN_PATH="$PWD:$PWD/olean:$PWD/../e1:$PWD/../e1/olean:$PWD/../e1/verify:$PWD/../ordinary:$PWD/..:$PWD/../proof:$PWD/../split"
  lean -j1 -s 131072 -o H452ThroughE2Part32.olean H452ThroughE2Part32.lean
  lean -j1 -s 131072 -o H452Through2298FromE2.olean H452Through2298FromE2.lean
)
```

`blankH452ThroughE2Part32` reaches **4.250099828692 × 10^658** macro steps (local SHA-256 `8ba0494cb6a046f05e5edb2f84bb07ed8a1d387e2695e6134a129dfa074a3792`). `blankH452Through2298FromE2` then checks the 63-return link through **5.844620045987 × 10^695** macro steps (local SHA-256 `a5fb79ff52c0b5c9c93246075aa02cb9a144c2428e592926b9582cfac6fd9e6b`). Both the exact clock and whole tape match at each join, and the kernel reports only standard axioms. The next marked repair has since been linked in Lean; see the rooted scale-2300 certificate below. No unconditional verdict follows.

## Fourth repair: marked input, exact guard arithmetic, and candidate horizon

The rooted scale-2298 tape matches the input shape of `bH452MarkedD2CompleteReturn` at `j=784`. `check-marked-start.py` extracts all parameters, checks the exact physical-quarter arithmetic, and `emit-marked-start.py` emits the Lean kernel test and application. The whole source tape comparison, each indexed guard, and the complete fourth-repair link now pass. Use the certificate recipe below.

```sh
node bb6/through1600/propose-marked2298.cjs proposal/ordinary2.jsonl candidate > candidate-donors.jsonl
python3 bb6/through1600/weak-ordinary-horizon.py candidate-donors.jsonl
python3 bb6/through1600/emit-candidate2300.py candidate-donors.jsonl > H452Weak2300Fixture.lean
```

The counted fourth-repair candidate has scale 2300, 1,149 W widths and proposed clock **6.379529074506 × 10^696** macro steps; the exact candidate tape digest is `b714532e400020d66087c6110140cc127dec76de65f09e2c8c5cab1a07a41b47`. That particular tape and clock are **counted-model proposals**, not a kernel-linked result. `H452WeakOrdinaryPrepay.lean` proves that for up to 281 weak ordinary turns the old widths and original head's retirement fund the entire span exactly; newly minted head funding is automatic. Compile it with the pinned corridor’s `H452OrdinaryRetainedSpend.olean` and then compile the generated fixture. Lean checked that the candidate pays 146 weak ordinary returns and fails the 147th guard. Its first limiting depth from the W2 marker is 1147. Guard failure is neither a failed machine instruction nor a halt.

### Where the marked width comes from

`H452RootedMark2298Lineage.lean` checks the same one-based right alignment (depth 800 counting terminal W2) on five authentic blank-run tapes, from 2162 through 2298. The kernel checks both exceptional width transfers and the intervening 1- and 63-return debits **on those five tapes**. The resulting exact receiving mark is not based on tolerances or visual tape similarity. `H452MarkedNormalizedGuards.lean` checks the exact reduced Deep/Bottom/Older floors on the original quarter convention, the head and anchors, and how signed slack and exact marked equality transform under a four-fold scale change.

`h452FirstMintedExactAge` now derives the ancestor width from any checked ordinary block: one mint, one retirement, then the actual aging debit. At 279 aging payments, it gives exactly the initial marked-ancestor equation. The weak checker cannot pay a 280th post-retirement debit in this family. `h452WeakOrdinaryClosedClock` verifies the exact elapsed clock and geometric scale of any checked ordinary span. `H452MarkedBirthJoin.lean` combines these facts with checked 1- and 63-return spans; only the two exceptional transfers and their retained coordinate alignment are hypotheses. If their algebra were unchanged under a different ordinary schedule, its three ages would have to satisfy `16*age + 4*gap1 + gap2 = 4531` to recreate the mark. With gap1 fixed at one and gap2 at most 281, age at most 265 cannot suffice. Those are conditional scope limits on a future invariant, not claims about which branch the blank machine takes.

A paired counted replay perturbs **one** ancestral physical width by ±2 without changing parity:

| Actual repair | Authentic output exponent | Prepared ±2 output exponents |
| --- | ---: | ---: |
| 2162 input | 2166 | 2158, 2158 |
| 2168 input | 2172 | 2178, 2178 |

For the first repair, the −2 run and authentic trace have identical counted boundaries through call 177,955 and differ at call 177,956 only by right W4 versus W6 at the counted-core entry. For +2 the first changed counted core is call 177,971, left W4 versus W2. These are divergence points in the *counted* engine, not assertions about the first differing literal microstep. A neighborhood of nearby width values does not justify using the same two fitted transfer rules. The perturbations are prepared tapes, not alternate authentic inputs.

```sh
node bb6/through1600/marked-ancestor-sensitivity.cjs bb6 proposal/donors.jsonl 1 near
node bb6/through1600/marked-ancestor-sensitivity.cjs bb6 proposal/donors.jsonl 2 near
node bb6/through1600/marked-ancestor-first-divergence.cjs bb6 proposal/donors.jsonl 1 -2
```

### Rooted scale-2300 certificate

Rebuild the guarded corridor from `8e10ae1a6a8fd0fc65fb0f36e806e91005c145cc` on the same blank-648 ancestry. Its pinned GitHub workflow passed at [48268340155](https://github.com/james99991/dot-workspace/actions/runs/48268340155); it was then rebuilt locally with the same pinned Lean version. The local guarded summary `H452NextLateFromTiedStrip.olean` has SHA-256 `4b31ca6edcc6556d2f0a0e10ee689158eef1b7277487d715fb90a992cb4169dc`; `H452MarkedSuffixSpend.olean` has `c5c7c31a380210d2d4db63257f4c2c7579652a61ffc9f75b7cb6d90c9468a0f0`.

```sh
bash bb6/through1600/verify-marked2298.sh "$(command -v lean)" work marked-work proposal
```

The linked Lean object SHA-256 is `206f203c4829c10b8713f28a3c54f894860c78b5ff281da96a52443261f54eb5`. Require all three theorem names and only the standard axioms:

- `blankH452ThroughMarked2298` applies the whole fourth repair to the authenticated scale-2298 tape.
- `blankH452HasScale2300Donor` proves that an authentic normalized scale-2300 donor is reached after the scale-2298 checkpoint. The end time and some widths are stated as witnesses, not as the proposed counted values.
- `blankH452Marked2300RetainedFunds` certifies the exact debit of 17 quarter-units at each of 785 positive right-aligned depths, and an even output width above the price for 123,296 ordinary payments at each of those depths individually. It does **not** prove that many ordinary returns, or even that the unverified front of the tape pays a single return. In the separate counted candidate, the first limiting depth is 1147, outside this proved suffix.

This completes a finite blank-root repair, not an unconditional halt or nonhalt proof. The counted candidate's exact full output tape and **6.379529074506 × 10^696** clock remain unlinked to the rooted witness; the 146-return horizon belongs to that candidate until the equality is proved. For the global argument, the missing piece remains coverage of all future repair classes and their exact guard inputs, not merely a larger finite simulation.

### The actual leading inherited width and its next ordinary limit

The penultimate right bank after the late gap becomes the first inherited physical width (immediately to the right of the leading left-tape word in its stored list). At the same fourth repair proved above, Lean now reads this width **exactly** at donor scale 2300. The value is independent of the unknown end-clock witness and equals the separately counted candidate's first inherited width. This is a match of **one width**, not of the entire counted tape.

At arbitrary guarded scale with parameter `j≥17`, the verified physical formula is `2045 · 4^(j+363) − B`, where the fixed debit `B` is defined in [H452MarkedBankArithmetic.lean](marked-bank/H452MarkedBankArithmetic.lean). At right-aligned depth `j+363`, that width alone pays 146 weak ordinary charges but not 147. The rooted theorem `blankH452Marked2300ExactOrdinaryCap` constructs the actual arithmetic donor at scale 2300 with 1,147 inherited widths and proves its weak ordinary checker **cannot certify 147 successive ordinary returns**. It does not assert that all 146 prior guards pass, nor that checker failure is a halt.

Run the linked local verification after building the pinned corridor and the exact scale-2298 ancestors:

```sh
bash bb6/through1600/marked-bank/verify-root-bank.sh "$(command -v lean)" work marked-work proposal
```

The checked local object SHA-256 was `e009c1721eb345ee95115c76ef44b96ebcc54b7e7dc6ffd3655d60eeaccb8887`; both rooted theorems use only standard axioms. The independently checked [wire readout](marked-bank/H452NextGapExactWire.lean) also recovers the first 344 bank widths directly from their raw source coordinates **given the checked strip interface**. It is not yet threaded through the remaining root wrappers. The next narrower proof obligation is to thread that exact bank readout and account for the exposed edge widths and head retirement to show what happens before the 147th ordinary attempt. No halt or nonhalt verdict.

### Exactly 146 verified ordinary returns after the fourth repair

`blankH452MarkedThrough2592` connects the authentic H452 run to a scale-2592 donor after **146** checked weak ordinary returns from the scale-2300 donor. It also checks that the next weak ordinary guard fails and that the reached time is **at least 10^784 macro steps**. This is a lower bound, not an exact absolute clock or an all-time verdict. The proof does not identify the exact time at which the fourth repair ends.

The machine proof keeps one actual output witness throughout. The inherited ordinary vector is split into **785** protected depths covered by the exact 17-quarter debit, **15** exposed depths whose lower bounds are retained from their two original raw inputs, and **347** outer-bank depths with exact source readouts. All three groups pay the required 146 charges; the actual head bound covers both its initial guard and every debit after its first retirement. The exact first inherited width still rules out a 147th successful weak ordinary check. In the formal arithmetic, that width's residual after 146 debits is its unit scale less the fixed bank debit; see `h452MarkedBankResidual146` for the separately audited identity. The next weak guard failure does not say the Turing machine halts or dictate its next repair.

```sh
bash bb6/through1600/marked-bank/verify-root-rich.sh "$(command -v lean)" work marked-work proposal
```

The generated `H452Rooted2592Floor.lean` matched the audited source (Git blob `676b20fe97b04ce302cf7f59588e01918cf19d22`). The local pinned Lean object SHA-256 is `c6f48717d1635a044b608e9717a08e79157f2954bb9e69678db4e959e95a5392`; the printed axioms are only `propext`, `Classical.choice`, and `Quot.sound`. The [standalone bank arithmetic CI](https://github.com/james99991/dot-workspace/actions/runs/48418492412) passed. This particular rooted 2592 proof was verified locally, not by that small CI run.
