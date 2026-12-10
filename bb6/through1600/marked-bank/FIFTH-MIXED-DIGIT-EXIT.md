# Exact prepared left tape and exit from H452's mixed digit phase

H452DigitExactIteration gives the exact left-stack effect, not just
existence of a left stack. The linear implementation pulls each removed
right head from the original tape width less the weighted costs already
owed. The independently replayed complete left tapes each have 4,854
tokens at counted boundary 151327. Four widths remain on the right, with
head W12; software checked all 4,589 subsequent literal stack macros
against the first legal tall block and got the exact new tape with
right head W9.

H452MixedExactPrepared and H452MixedTallExitPrepared check both whole
prepared advances and the tall exit in Lean 4.36.0-rc2 with exact clocks
and exact left and right tapes. Standard axioms only. This certificate
starts from explicitly stated prepared configurations. It does not show
that the blank tape reaches either one. W12 fails the mixed-phase
promoted-head budget, but it does not halt the machine.
