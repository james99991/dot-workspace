"""Generate a Lean check of actual normalized F-four caps from a counted-model fixture."""
import json,sys
row=json.load(open(sys.argv[1]))
b=int(row['base'])
assert row['call']==37328 and b==556
assert [z[0] for z in row['limits']]==[1636,1640]
print("""import H452AffineCap
namespace BB6.H452.AffineCap
set_option maxRecDepth 8192
set_option maxHeartbeats 0
""")
print("def e0F4Caps : List Int := ["+",".join(row['otherCaps'])+"]")
print(f"""theorem e0F4Fixture (x : Int) (L : -{b} ≤ x) (R : x ≤ {b}) :
    let n := if x ≤ 0 then {b}+x else {b}-x
    payCaps (({b}+x)::({b}-x)::e0F4Caps) n ∧
      ∀ m, payCaps (({b}+x)::({b}-x)::e0F4Caps) m → m ≤ n := by
  apply opposedCaps {b} x e0F4Caps L R
  intro c M
  have H : e0F4Caps.all (fun c => decide ({b} ≤ c)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp H c M)
""")
for k,(_,s,p) in enumerate(row['limits']):
    print(f"theorem e0F4RawRail{k} : ({s} : Int) / {p} = {b} := by decide +kernel")
print("#print axioms e0F4Fixture\n#print axioms e0F4RawRail0\n#print axioms e0F4RawRail1\nend BB6.H452.AffineCap")
