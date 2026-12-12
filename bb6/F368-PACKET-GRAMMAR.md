# F368: exact packet parity and a wider pure-pair exclusion

Machine: `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` (group 265).
D1 is undefined. Read all side words outward from the head. Set
`P=101`, `A=01`, `B=A³`, `K=011101`.

## Literal packet grammar

Consider an A0 tape with right word `P A W` followed by zeros,
where `W` is any word of `B` and `K` tokens. Factor an even `W`
into lone `B` tokens and pairs `K B^j K`. For each factor set
`φ(B)=K` and `φ(K B^j K)=K B^(j+1)`, and concatenate in factor
order. Set `e=14` per lone `B`, plus `56+42j` per pair.

- **Even K count.** If the left side is `011 L`, the machine reaches
  D1 after exactly `21+e` defined transitions. Its left is `L` and
  its right is `P K φ(W)`. This includes the pure-pair and two-K
  families with no bound on interleavings. The left tail is arbitrary.
- **Odd K count.** Write `W=B^j K Wₑ`, where the first `K` is
  unpaired and `Wₑ` is even. For arbitrary initial left `L`, after
  `22+42j+e(Wₑ)` defined transitions the machine reaches A1 with left
  `B L` and right `101101 B^j φ(Wₑ)`. This transfer does not decide
  what happens after that A1 configuration.

Lean proves that the factorization covers every token word of the
appropriate parity, and composes the literal moves with symbolic
older tape tails. The independent literal replay checks 4,096 even
prepared inputs (946,512 defined moves) and 4,088 odd prepared inputs
(893,200 defined moves), including the exact output tapes and the
undefined D1 query for even inputs.

## Pure-pair ancestry

On the 825-state two-parameter domain, the target consisting of
A0, left **canonical width at most ten** with prefix `011`, and right
`P A B^m` for any `m≥0), closes with one layer of successful
predecessors. The 117-state candidate (121 when padded) has
2,247 padding-aware product rows and 3,974 edges; the blank-derived
anchor is retained. The successful forward image and the exact
predecessor check are independent.

`F368PurePairLeft10.purePairLeft10StopButNotAnchored` encodes this
exclusion for the certified selected return trail. It is not a
claim about arbitrary intermediate A0 configurations or the whole
even grammar with K packets. This trail still permits a literal D1
before another selected return, and F368's blank-tape verdict is open.

Reproduce with Node, Python 3 and Lean 4.36.0-rc2:

```sh
bash bb6/recheck-f368-packet-grammar.sh
```

## The odd branch past the seam

`F368PacketThinReturn.oddThinReturn` continues the odd branch through
three 12-move thin returns. It restores the **entire** inherited left
side `L` and places the new B after the seam on the right, giving
`101101 B^(j+1) φ(Wₑ)` at A1 after `58+42j+e(Wₑ)` moves.
For an empty inherited left tape, `oddEmptyWide` proves that a
further 31 moves give A0 with empty left and right
`P K A² B^(j+1) φ(Wₑ)`. No claim is made about later steps.

`node bb6/f368-packet-thin-replay.cjs` independently checks both
transfers, including the exact output tapes.
