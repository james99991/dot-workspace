import sys
import json
j=json.load(sys.stdin)
N=int(j["N"]); aidx=j["j"]; ws=list(map(int,j["ws"])); h=len(ws)+1
K=N//256
sl=[(w-12*4**(h-i-2)-(1 if i==0 else 2))//2 for i,w in enumerate(ws)]
x,y,z,*xs=sl
U=[x]+[x-1 for x in sl[1:]]
a,p,q=512*K+51,384*K-14,32*K-1
tape=[p,q]+U
oldj,u=tape[-2],tape[-1]-1
charge=lambda z,k: (z+2)*4**k-2
ds=[2*v+1 for v in reversed(tape[:len(U)])]
raw=[v-charge(0,i) for i,v in enumerate(ds)]
d=charge(0,len(U));raw +=[2*a+1-d,9+4*d]
ix=h-aidx-3
A=raw[:ix-1]; c,*R=raw[ix:]
fmt=lambda v:"[\n"+",\n".join("  "+str(x) for x in v)+"\n]"
s=f'''
def aged323Xs : List Nat := {fmt(xs)}
def aged323RawA : List Nat := {fmt(A)}
def aged323RawTail : List Nat := {fmt(R)}
def aged323X : Nat := {x}
def aged323Y : Nat := {y}
def aged323Z : Nat := {z}
def aged323C : Nat := {c}
def aged323LastJ : Nat := {oldj}
def aged323LastU : Nat := {u}

def aged323Scale : Nat := arcPow (aged323Z::aged323Xs)
def aged323U : List Nat := ((aged323X+1)::aged323Y::aged323Z::aged323Xs).map (·-1)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem aged323VirtualBudget :
    ClockBudget 30 (aged323RawA++(30*4^aged323RawA.length+1)::aged323C::aged323RawTail) := by
  apply checkClockBudgetAgedSound
  rfl

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem aged323FourthInput :
    p7PeelInsert 14 (384*aged323Scale-14) (32*aged323Scale-1) aged323U ∧
    peelEnd (384*aged323Scale-14) (32*aged323Scale-1) aged323U=(aged323LastJ,aged323LastU+1) := by
  refine ⟨checkAgedInsertSound _ _ _ _ ?_,?_⟩ <;> rfl

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem aged323RawCoordinates :
    fourthRestartRight (512*aged323Scale+51) (384*aged323Scale-14) (32*aged323Scale-1) aged323U =
      aged323RawA++(agedFourthStored (4*4^aged323RawA.length)-(2*4^aged323RawA.length-2))::
        aged323C::aged323RawTail := by
  rfl

#print axioms aged323VirtualBudget
#print axioms aged323FourthInput
#print axioms aged323RawCoordinates
'''
print(s,end='')
