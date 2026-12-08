from pathlib import Path
import contextlib, json, re, sys

# The exact pre-return endpoint comes from the checked 128-return certificate.
# All later proposed tuples are individually validated by the Lean kernel.
source=Path(sys.argv[1]).read_text()
out=Path(sys.argv[2])
out.mkdir(parents=True,exist_ok=True)
m=re.search(r'def dTwoBeforeThin648 : DTwoArithmetic := ⟨(\d+),(\d+),\[([^]]+)\]⟩',source)
assert m
ns,ws,rs=m.groups()
n=int(ns); w=[int(ws),*map(int,rs.split(',')),2]; h=len(w); N=4**(h+1)
assert N==2**646 and w[-1]==2 and h==322
pw=lambda k:4**k
D=lambda j:N//pw(j+1)
f=24
def half(v):assert v>=0 and v%2==0;return v//2
x=half(w[0]-D(0)-1)
Y=[half(z-D(j)-2) for j,z in enumerate(w[1:-1],1)]
P=pw(h-3)
I=n+115200*P+24*(h-3)+4510
wd=[z-D(j)+(2 if j==0 else 0) for j,z in enumerate(w[:-1])]
xs=[half(z-(4+2*f)*pw(h-3-k)-2) for k,z in enumerate(wd[1:])]
xx=half(wd[0]-256*pw(h-5)-2*f*pw(h-2)-1)
yp,zp,u,t,*R=xs
P1=pw(len(R));assert 16384*P1==N
J=I+1800*N+24*len(R)+299626
w4=[1048576*P1+2,15466,131072*P1-3864,196608*P1-318,N-24]
w4 += [(2*f-12)*pw(len(xs)-k)+2*v+2 for k,v in enumerate([xx+1]+xs)]+[2]
def pairs(w):
 return ','.join(f'(.W,{v-1})'+(', (.Z,1)' if i+1<len(w) else '') for i,v in enumerate(w))
def nums(w):return '['+','.join(map(str,w))+']'
def zs(w):return [['W',str(v)] for v in w]
def physical(w,r):
 l=[]
 for v in w:l += [['W',str(v)],['Z','2']]
 return dict(q=1,l=l[:-1]+[['O','2']],r=r)
def emit_opening():
    print('section')
    print('set_option maxHeartbeats 0\nset_option maxRecDepth 8192\nset_option exponentiation.threshold 4096')
    print('def thin646Origin : Config := ⟨.mEL,[(.O,2),'+pairs(w)+',(.O,1)],[(.W,1),(.O,1),(.W,'+str(N-1)+'),(.O,1),(.W,9)]⟩')
    print('def thin646P4 : Config := ⟨.mBR,['+pairs(w4)+',(.O,1)],[(.O,0)]⟩')
    print("""local instance : DecidableEq Config := by
      letI : ∀ (M L R : Type) [DecidableEq M] [DecidableEq L] [DecidableEq R],
          DecidableEq (GLCState M L R) := @fun _ _ _ _ _ _ a b =>
        decidable_of_iff (a.mode=b.mode ∧ a.L=b.L ∧ a.R=b.R) (by cases a; cases b; simp)
      infer_instance""")
    print(f'''theorem thin646ThroughFour
      (H : MacroAt {n} thin646Origin) :
        MacroAt {J} thin646P4 := by
      have castAt {{i j : Nat}} {{s t : Config}} (h : MacroAt i s)
          (hi : i=j) (hs : s=t) : MacroAt j t := hi ▸ hs ▸ h
      have K := dTwoToDFourGeometric (n:={n}) {x} {Y[0]} {Y[1]} {nums(Y[2:])}
        (castAt H rfl (by decide +kernel))
      have R := dFourClosedPasses14 (n:={I}) 24 {xx} {yp} {zp} {u} {t} {nums(R)}
        (by decide) (castAt K (by decide +kernel) (by decide +kernel))
      exact castAt R (by decide +kernel) (by decide +kernel)
    #print axioms thin646ThroughFour''')
Z=[v-1 for v in w4]
off=[65537,8191,2047,511,255,63,31,105,33,1]
p,q,r,s,a,b,c,d,e,m=[half(Z[k]-x) for k,x in zip([0,*range(2,11)],off)]
T=[half(v-3) for v in Z[11:-1]]
P2=pw(len(T));assert N==65536*P2
J2=J+1152*N+6*len(T)+3340488
B=[2*c+27,2*b+47,2*a+191,2*s+255,2*r+1023,2*q+4097,2*p+2759,251113]
C=[2*d+103,2*c+23,2*b+31,2*a+127,2*s-1,2*r-1,2*q+1,2*p+2759-16384,316649]
def clockok(xs,k):
 return all(x%2==1 and (j==len(xs)-1 or 1+k*pw(j)<=x) for j,x in enumerate(xs))
assert clockok(B,4) and clockok(C,64*P2-2) and m>=1
Y5=[e+15,m-1]+T
assert Y5[-1]>=1 and all(2*x>=16*pw(len(Y5)-j-2)-2 for j,x in enumerate(Y5[:-1]))
v=list(reversed([x-(64*P2-2)*pw(j) if j+1<len(C) else x+(64*P2-2)*pw(j) for j,x in enumerate(C)]))
dY=[2*x+3-16*pw(len(Y5)-j-2) for j,x in enumerate(Y5[:-1])]+[2*Y5[-1]-1]
w5=[x+1 for x in v+dY]+[2]
# Original confirmed ordinary output rule, starting from the true low-width packet.
out_w=[2303*N//2+4824759,w[0]+2-N//4-(1039*N//8-775823)//3,
       *(v-7*D(k)//2 for k,v in enumerate(w[1:-1],1)),2]
assert min(out_w)>=2
L=[["O","3"]]+physical(out_w,[])["l"]
exit_packet={"q":4,"l":L,"r":[["W","2"],["O","2"],["W",str(4*N)],["O","2"],["W","10"]]}
end=n+29988*N+84*h+137250930
with (out/'donors.jsonl').open('w') as F:
    print(json.dumps(dict(i=str(J2),s=physical(w5,[['O','1']]))),file=F)
    print(json.dumps(dict(i=str(end),s=exit_packet)),file=F)

with (out/'opening.inc').open('w') as stream, contextlib.redirect_stdout(stream):
    emit_opening()
    print('def thin646P5 : Config := ⟨.mBR,['+pairs(w5)+',(.O,1)],[(.O,0)]⟩')
    print('''private def thin646DecPeel (p q : Nat) (xs : List Nat) : Decidable (peelInsertBudget p q xs) :=
      match xs with
      | [] => inferInstanceAs (Decidable (14≤2*p ∧ 1≤q))
      | s::xs =>
        letI := thin646DecPeel q s xs
        inferInstanceAs (Decidable (peelNeed (xs.length+1)≤2*p ∧ peelInsertBudget q s xs))
    local instance (p q : Nat) (T : List Nat) : Decidable (peelInsertBudget p q T) := thin646DecPeel p q T''')
    print(f'''theorem thin646ThroughFive (H : MacroAt {J} thin646P4) :
        MacroAt {J2} thin646P5 := by
      have castAt {{i j : Nat}} {{s t : Config}} (h : MacroAt i s)
          (hi : i=j) (hs : s=t) : MacroAt j t := hi ▸ hs ▸ h
      have K := dFourClosedPass5 (n:={J}) {p} {q} {r} {s} {a} {b} {c} {d} {e} {m} {nums(T)}
        (by decide)
        (checkClockBudgetAgedSound _ _ (by decide +kernel))
        (by decide +kernel)
        (checkClockBudgetAgedSound _ _ (by decide +kernel))
        (castAt H rfl (by decide +kernel))
      exact castAt K (by decide +kernel) (by decide +kernel)
    #print axioms thin646ThroughFive''')
    print('end')

# Dedent the multiline Lean fragments without changing top-level statements.
opening=out/'opening.inc'
opening.write_text("\n".join(line[4:] if line.startswith("    ") else line
                             for line in opening.read_text().splitlines())+"\n")
