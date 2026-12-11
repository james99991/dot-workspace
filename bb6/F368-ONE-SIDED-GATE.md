# F368: exact one-sided stopping gate and an alternate stack reduction

Machine `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`, group 265.
The statements below reduce the stopping problem but **do not
decide the blank run**.

## An exact raw-tape gate

The blank machine halts **iff** it reaches state C reading 0,
with the left tape beginning `(001)^k 1` for some k>=1, read
outward from the head. Nothing beyond this prefix, or anywhere
on the right, matters. The number of defined transitions from
that gate to the undefined D1 read is exactly `1+3k`.

In one direction C0 moves left to D. Each `001` is read by
D0, E0, F1 in succession and returns the head to D one block
further left. The following 1 makes the D transition undefined.
Conversely a D1 stop has an incoming C0 or F1. The F1 predecessor
must have come from E0, which must have come from D0; undoing
that triple extends the left word by 001. This backward walk must
end at C0, because it strictly decreases time and the blank start
is A. The empty-block case cannot occur on a reached C: only A1
enters C, and it has just written the first left bit to 0.
Lean checks this on arbitrary integer-indexed tapes, not by
assuming a finite window or any property of the right tape.

The same file checks that **exactly four** defined moves before
any D1 read, the machine was in C0 or F1 with the four bits to
its left equal to 0011. In the Cryptids pair encoding, the general
left gate is a list prefix `(1,0)^(k-1) (1,1)`, if that left tape
is represented as a normalized pair stack: the first coordinate
is zero-run length minus one, and the second is one-run length
minus one. This gives a regular target for symbolic invariant
search rather than a requirement to simulate to D1. A proof must
still exclude the gate at **every** C0 on the actual run,
including internal steps of a summary.

## Alternate local drain summary

The [Cryptids stack acceleration](https://github.com/google-deepmind/cryptids/blob/main/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0RC_0LA0RA_0LD0RA_1LEHHH_0LF1LB_1LA1LD.lean)
provides a separate six-mode raw tape encoding from the
[packed-polynomial AA grammar](F368.md). It proves closure to
another encoded state **or an actual stop**. It is not a
nonhalting proof. In particular its odd-zero AL branch can run
a separate drain with token stack `t0,t1,t2`. The right tape
need not be blank.

In that drain, put `P0=(0,0)`, `P1=(0,1)`, and `P2=(0,2)`
for right-stack pairs. When its initial right scan has consumed
only P0 until the first delimiter (blank, a pair with a positive
first coordinate, or P1), let n be the number of P0 pairs,
plus one if the delimiter is P1. The scan enters D with n t0
tokens. One inverse-facing drain block consumes three t0 tokens
in eight steps without reading the right tail. The residue
n mod 3 determines the exact outcome of **this** drain:
0 hits D1, 1 returns to BR2, and 2 returns to AR. A return does
not certify that a later machine step cannot halt.

If the initial scan has one P2 among the P0 pairs, let m be
the number of P0 pairs before it, and n the number after it
(again count a P1 delimiter as one additional t0). Then:
- n=1 mod 3 reaches D1 through the F drain.
- n=2 mod 3 reduces exactly to the unmarked case at m+1.
- n=0 mod 3 resumes A with another token arrangement and is
  not decided by this summary.

The Lean drain theorems check the arbitrary-length token result
and exact clock from D, using a transcription of the local
rules in the upstream proof. They do not reprove the pair-to-tape
encoding. The independent JS interpreter checks that encoding
and clock against the literal transition table in both directions
at prepared gates and returns.

## Tests and open limits

`bash bb6/recheck-f368-pair-drain.sh` (Lean 4.36.0-rc2 and Node).
The raw gate was tested on all 3,072 nine-cell local windows
and on 1,028 exact clocks. The drain audit checked 16,316
prepared literal inputs, including the unmarked and single-P2
summaries. The 1,273,215-step blank prefix had no gate. The
older 14,978,808-step prepared fatal case entered the C0 gate
at step 14,978,804 with k=1; neither that prepared trace nor
the checked blank prefix entered the odd-zero AL drain. Neither
finite observation excludes a branch later in the run.

With `--bdd`, the script also uses exact backward binary
decision diagrams on relative tape variables. This retains
unbounded coordinate support as each iteration grows it and
deduplicates equivalent cylinders. The D1 four-transition
preimage matches the exact C0/F1 pair above. At the stated
resource cut, the AL odd-zero cone reached depth 62 while the
raw D1 cone reached depth 56, neither reaching blank nor
stabilizing. A resource cut is not an exclusion. The next
proof target is an inductive language separating the attained
C0 left prefixes from `(001)^+1`, or a verified witness that
the blank run enters it.
