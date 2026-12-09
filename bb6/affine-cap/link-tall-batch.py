"""Compose only the exact machine-checked nominal fourth-child checkpoints."""
import sys
n=int(sys.argv[1]) if len(sys.argv)>1 else 812
assert 1<=n<=812
blocks=[(i,min(i+32,n)) for i in range(0,n,32)]
for i,j in blocks: print(f'import H452TallBatch{i}to{j}')
print("""namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem exactTallJoin {p q : TallCutEntry} (E : p=q) (d : Nat) (T : List (TokL × Nat))
    (H : MacroAt (p.frame d T).time (p.frame d T).config) :
    MacroAt (q.frame d T).time (q.frame d T).config := E ▸ H
""")
start='tallBatch0to'+str(blocks[0][1])+'Source'
i,j=blocks[-1]
end=f'tallBatch{i}to{j}Target'
theorem=f'h452NominalTallThrough{n}'
print(f"""theorem {theorem} (d : Nat) (T : List (TokL × Nat))
    (H : MacroAt ({start}.frame d T).time ({start}.frame d T).config) :
    MacroAt ({end}.frame d T).time ({end}.frame d T).config := by""")
prev='H'
for k,(i,j) in enumerate(blocks):
    source=f'tallBatch{i}to{j}'
    proof=prev if k==0 else f'(exactTallJoin (by rfl) d T {prev})'
    print(f'  have P{k} := {source} d T {proof}')
    prev=f'P{k}'
print(f'  exact {prev}\n#print axioms {theorem}\nend BB6.H452')
