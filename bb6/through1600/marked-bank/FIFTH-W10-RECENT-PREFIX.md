# H452: isolate the W10 exposed-prefix check

This is a finite **prepared-tape diagnostic**, not a claim that the
blank run reaches or survives W10.

An independent counted replay compares the first 45 left tokens
before and after the 48-dispatch W10 exit against a truncated
linear replay. The truncated replay uses only digit-entry bank
indices 1111 through 1135, and the exact preceding base-four
prefix spend. Even deliberately different initial left
registers and suffixes give the same 45-token window.

For both prepared fixtures tested, the post-W10 right bank starts
with four exposed tokens, then 147 widths. Its nonterminal
widths pay the first guarded bridge's 315,529,120 fee. The
prepared application of all 16 distinguishable even additions
affects only left token 1 in the 45-token window, exactly the
addition from tag 15. The first four right tokens are unchanged.

```bash
node audit-w10-recent-prefix.cjs <bb6-root> \
  fifth-repair-input/scale2592-proposal.jsonl \
  fifth-repair-input/uncertain-ranges.json
```

For the actual tape, the next check is to expose the corresponding
short window in the canonical output bank. Its deposited part is
just the aged reverse of the first 23 writes, which depend only on
the first 23 input words. The remaining relevant values are in
the first few swept old rails. None of the rest of the 1,286-wide
bank needs to be expanded to check this left window.
