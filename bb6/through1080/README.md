# H452: two different scale-1080 boundaries

The input is the last certified endpoint from [run 48058735385](https://github.com/james99991/dot-workspace/actions/runs/48058735385):
`blankH452Through1078` was verified with `propext`, `Classical.choice`, and `Quot.sound`.
This continuation proposes two successive exact configurations at the same
scale, not one repeated configuration. The first advance takes 79,250 counted
engine calls and the second 114,966. Their exact macro durations and distinct
configuration hashes are in `propose.cjs`; the replay checks both.

The [verification workflow](../../.github/workflows/h452-through1080.yml) should
verify each batch independently of that proposal, then link both checkpoints by
kernel-checked equality of full tapes and clocks. The two target theorems are
`blankH452Through1080First` and `blankH452Through1080Second`. This is a finite
blank-tape prefix, not a nonhalting argument. The separate [renewal
proof](../H452ShallowLeaf.md) aims to remove dependence on specific scales.
