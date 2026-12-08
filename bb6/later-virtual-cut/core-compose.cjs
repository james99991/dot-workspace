// Emit eighteen kernel-checked steps and their linked theorem.
// The snapshot supplies only token kinds and odd/even shape; no observed widths
// are trusted by the Lean proof. Parameters stand for arbitrary larger widths.
"use strict";
const A=require("assert/strict"),fs=require("fs");
const code=fs.readFileSync(process.argv[2],"utf8");
const fixture=JSON.parse(fs.readFileSync(process.argv[3],"utf8")).s.l;
const schedule=[[0,1,7,0],[0,1,18,1],[1,1,7,2],[1,1,18,3],[2,1,18,4],
 [3,0,18,5],[4,1,18,6],[5,0,7,7],[5,1,18,6],[6,0,7,7],
 [6,1,18,6],[7,0,7,2],[7,1,29,8],[9,0,7,9],[9,1,18,4],
 [10,0,18,4],[11,0,29,10],[13,1,18,4]];
const sharp=process.argv.includes("--sharp");
const sharpBounds={w1:70156091,w5:17539021,w9:4384755,w11:1096190,w15:274047,w17:68513,w19:17129,w21:4283,w25:1070,w27:269,w29:68,w31:18,w35:4,w39:3,w41:4,p:280624361};
const variant=sharp?"Sharp":"";
const C=2**30, num=(q)=>({b:q}), sym=(i,b)=>({i,b});
const toks=(s)=>Array.from(s.matchAll(/\(\.([OWZ]),([^()]*)\)/g),m=>[m[1],m[2]]);
const vcode=(a)=>a.i===undefined?String(a.b):`2*${a.i}+${a.b}`;
const ft=(a)=>"("+vcode(a)+")";
const st=(ls,t)=>ls.map(([c,x])=>`(.${c},${vcode(x)})`).concat(t).join("::");
const ns=(p)=>"["+p.map(vcode).join(",")+"]";
const K=(row)=>row[1]?4:2;
function parts(x){const m=x.match(/^2\*a(\d+)\+(\d+)$/);return m?[Number(m[1]),Number(m[2])]:[null,Number(x)];}
function constrain(param,str,x){let [i,k]=parts(str);if(i===null){A.equal(x.i,undefined);A.equal(x.b,k);return;}A.equal(x.i!==undefined,true);A(x.b>=k&&((x.b-k)%2===0));const a={i:x.i,b:(x.b-k)/2};if(isset(param[i]))A.deepEqual(a,param[i]);param[i]=a;}
const isset=x=>x!==undefined;
function impose(x,par){const [i,k]=parts(x);if(i===null)return num(k);return sym(par[i].i,2*par[i].b+k);}
function sub(a,b){A(a.b>=b);return {...a,b:a.b-b};}
function add(a,b){return {...a,b:a.b+b};}
const param=(a)=>`(${a.i}+${a.b})`;
const layout=(l,p,d)=>`⟨.mBR,${st(l,"T")},oddRelayFeed (${ns(p)}++clockSweep ${d} R)⟩`;
const ini=fixture.slice(0,42).map(([k,v],i)=>{v=BigInt(v);return [k,v<16n?num(Number(v)-1):sym("w"+i,sharp?sharpBounds["w"+i]:C+Number((v-1n)%2n))];});
const bound=new Map(ini.filter(([,a])=>isset(a.i)).map(([,a])=>[a.i,a.b]));
const p0=[sym("p",sharp?sharpBounds.p:C+1)];
const all=[];
const lim=18;let l=ini,p=p0,d=0;
for(let j=0;j<lim;j++){
 let [age,tall,hops,link]=schedule[j],q=K(schedule[j]);A.equal(p.length,age+1);
 const d2=d+q*4**(age+1), move=tall?2:4;
 const corel=[["O",num(1)],["W",add(l[move-1][1],tall?-1:1)],...l.slice(move)];
 A.equal(l[0][1].b,2);A.equal(l[1][0],"W");
 if(!tall)A.deepEqual(l.slice(0,3).map(([t,o])=>[t,o.b]),[["O",2],["W",0],["Z",0]]);
 const out=p.map((v,k)=>sub(v,q*4**k));
 const at=code.indexOf(`theorem bBuriedFloorLink${link} `);
 const lines=code.slice(at).split("\n");
 const split=s=>s.split("⟨.mBR,")[1].split("::T,");
 const [L1,R1]=split(lines[2]),[L2,R2]=split(lines[3]);
 A(L1&&R1&&L2&&R2);
 const need=toks(L1), par=[];
 need.forEach(([tag,str],i)=>{const [k,v]=corel[i];A.equal(k,tag);constrain(par,str,v);});
 const rIn=toks(R1);A.equal(rIn.length,2);constrain(par,rIn[0][1],add(out[0],1));
 const kept=corel.slice(need.length);
 const newL=toks(L2).map(([k,v])=>[k,impose(v,par)]).concat(kept);
 const newP=toks(R2).filter(([k])=>k==="W").map(([,v])=>impose(v,par)).concat(out.slice(1));
 A.deepEqual(newP.at(-1),sub(p0[0],d2/4));
 all.push({l,p,d,d2,newL,newP,out,age,tall,hops,link,par,kept,corel});
 l=newL;p=newP;d=d2;
}


function printChunk(start,lim) {
const t=(i)=>i===start?"n":"t"+i;
const oldR=(d)=>`clockSweep ${d} R`;
const budget=`ClockBudget ${4*280624360} R`;
console.log(`theorem bBuriedFloor${variant}Part${start} {n : Nat} (${[...bound.keys(),"p"].join(" ")} : Nat)
    (T : List (TokL × Nat)) (R : List Nat) (N : R≠[]) (B : ${budget})
    (H${start} : MacroAt n ${layout(all[start].l,all[start].p,all[start].d)}) :
    MacroAt (${all.slice(start,lim).reduce((res,x)=>res+"+"+(x.tall?"coreCount":"shortCount")+" (R.length+"+x.age+")+"+x.hops,"n")})
      ${layout(all[lim-1].newL,all[lim-1].newP,all[lim-1].d2)} := by`);
console.log(`  have nz (m : Nat) : clockSweep m R ≠ [] := by
    intro E
    have H := clockSweep_length m R
    rw [E] at H
    exact N (List.length_eq_zero_iff.mp H.symm)
  have ZR : clockSweep 0 R = R := leafClockSweepZero R`);
for(let j=start;j<lim;j++){
 const {l,p,d,d2,newL,newP,out,age,tall,hops,link,par,kept}=all[j];
 const q=tall?4:2,c=tall?"coreCount":"shortCount",op=tall?"Tall":"Short";
 const N1=ns(p), N2=ns(out);
 console.log(`  let t${j+1} := ${t(j)}+${c} (R.length+${age})+${hops}
  have HB${j} : ClockBudget ${q} (${N1}++${oldR(d)}) := by
    apply (dTwoFloorCoreBudgetPullback ${d} ${q} ${N1} R N (by decide)).2
    exact ⟨by simp only [dTwoFloorDepositBudget,and_true]; repeat' apply And.intro <;> omega,
      clockBudgetMono (by first | decide | (simp only [List.length_cons,List.length_nil] <;> decide)) _ B⟩
  have E${j} : clockSweep ${q} (${N1}++${oldR(d)}) = ${N2}++${oldR(d2)} := by
    rw [dTwoFloorSweepPrefix _ _ _ (nz ${d}),clockSweep_add]
    have DE : dTwoFloorDepositSweep ${q} ${N1} = ${N2} := by
      simp only [dTwoFloorDepositSweep]
      rw [${p.map((v,k)=>`show ${vcode(v)} - ${q*4**k} = ${vcode(out[k])} by omega`).join(",")}]
    rw [DE,show ${d}+${q}*4^${N1}.length=${d2} by first | decide | (simp only [List.length_cons,List.length_nil] <;> decide)]
  have C${j}_raw := bBuriedFloor${op}Core ${ft(tall?sub(l[1][1],2):l[3][1])}
      ${ft(p[0])} (${ns(p.slice(1))}++${oldR(d)})
      (${st(l.slice(tall?2:4),"T")}) (by simpa only [List.cons_append,List.nil_append] using HB${j})
      (by simpa [List.cons_append,List.nil_append,Nat.add_assoc] using H${j})
  have C${j} : MacroAt (${t(j)}+${c} ((${ns(p.slice(1))}++${oldR(d)}).length))
      ⟨.mBR,${st(all[j].corel,"T")},dTwoBuriedCoreOutput (clockSweep ${q} (${N1}++${oldR(d)}))⟩ := by simpa [List.cons_append,List.nil_append,Nat.add_assoc] using C${j}_raw
  have Len${j} : (${ns(p.slice(1))}++${oldR(d)}).length = (R : List Nat).length+${age} := by
    simp only [List.length_append,clockSweep_length,List.length_cons,List.length_nil]
    omega
  rw [Len${j},E${j}] at C${j}`);
 const act= (Q,sub)=>`    have J := bBuriedFloorLink${link} ${par.map(param).join(" ")}
      (${st(kept,"T")}) ${Q} (by
        simpa [${sub}dTwoBuriedCoreOutput,corePack,List.cons_append,List.nil_append,Nat.mul_add,Nat.add_assoc] using C${j})
    simpa [t${j+1},${sub}oddRelayFeed,corePack,List.cons_append,List.nil_append,Nat.mul_add,Nat.add_assoc] using J`;
 console.log(`  have H${j+1} : MacroAt t${j+1} ${layout(newL,newP,d2)} := by`);
 if(p.length===1){
   console.log(`    cases E' : ${oldR(d2)} with
    | nil => exact (nz ${d2} E').elim
    | cons h U =>`);
   console.log(act("((.W,h)::corePack U)","E',").split("\n").map(x=>"  "+x).join("\n"));
 }else console.log(act(`((.W,${vcode(out[1])})::corePack (${ns(out.slice(2))}++${oldR(d2)}))`,""));
}
console.log(`  exact H${lim}
#print axioms bBuriedFloor${variant}Part${start}`);

}
for(let i=0;i<18;i++) printChunk(i,i+1);

const args=[...bound.keys(),"p"].join(" ");
const elapsed=all.reduce((res,x)=>res+"+"+(x.tall?"coreCount":"shortCount")+" (R.length+"+x.age+")+"+x.hops,"n");
console.log(`theorem bBuriedFloor${variant}ThroughShort {n : Nat} (${args} : Nat)
    (T : List (TokL × Nat)) (R : List Nat) (N : R≠[]) (B : ClockBudget 1122497440 R)
    (H0 : MacroAt n ${layout(ini,p0,0)}) :
    MacroAt (${elapsed}) ${layout(l,p,d)} := by`);
for(let j=0;j<18;j++)console.log(`  have H${j+1} := bBuriedFloor${variant}Part${j} ${args} T R N B H${j}`);
console.log(`  exact H18
#print axioms bBuriedFloor${variant}ThroughShort`);


// Link the exact fixed floor to the already verified short chain and W1 recovery.
if(sharp&&!process.argv.includes("--floor-only")){
  const leftTail='ps.foldr (fun q U => (.Z,0)::(.W,2*q+4)::U) [(.Z,0),(.W,0)]';
  const pre=layout(ini,p0,0).replace(/::T,/, `::(${leftTail}),`);
  if(!pre.includes("ps.foldr"))throw new Error("Missing short-chain tail");
  console.log(`
/-- The guarded fixed floor, all short advances, and the W1 terminal
recovery. The old right tape has only one entrance reserve check. -/
theorem bBuriedFloorSharpThroughTerminal {n : Nat} (${args} : Nat)
    (ps R : List Nat) (N : R≠[])
    (B : ClockBudget (1122497440+dTwoShortWithResidual 10 ps.length*4^15) R)
    (D : dTwoFloorDepositBudget (dTwoShortWithResidual 10 ps.length) ${ns(p)})
    (DS : dTwoShortDepositsWithResidual 10 w41 ps)
    (H : MacroAt n ${pre}) :
    let right := ${ns(p)}++clockSweep 1122497440 R
    let f := agedShortChainResult w41 ps right
    let k := right.length+ps.length-1
    let entered := ${elapsed}
    ∃ c S, clockSweep 10 f.2.1=c::S ∧
      MacroAt (entered+f.2.2+shortCount k+29+coreCount k+7+coreCount k)
        ⟨.mBR,[(.O,1),(.W,2*f.1+1),(.Z,0),(.W,0),(.Z,0),(.O,0)],
          (.W,c+1)::corePack S⟩ := by
  let P : List Nat := ${ns(p)}
  let Q := P++clockSweep 1122497440 R
  let G := dTwoShortWithResidual 10 ps.length
  have E : P.length=15 := rfl
  have K : ClockBudget G Q := (dTwoFloorCoreBudgetPullback 1122497440 G P R N (by decide)).2
    ⟨D, by simpa only [E,G] using B⟩
  have KL : 2≤Q.length := by simp only [Q,List.length_append,E]; omega
  have BF : ClockBudget 1122497440 R := clockBudgetMono (by omega) _ B
  have HF := bBuriedFloorSharpThroughShort ${args} (${leftTail}) R N BF H
  exact bAgedShortChainThroughTerminal w41 ps Q KL K DS
      (by simpa only [agedShortChainLeft,Q,P] using HF)

#print axioms bBuriedFloorSharpThroughTerminal`);
  console.log(`
/-- The guarded floor through redistribution and restart. Spare
reserve is required only on the inherited suffix, not on the
temporary deposits introduced by the recovery. -/
theorem bBuriedFloorSharpThroughRestart {n : Nat} (${args} : Nat)
    (ps R : List Nat) (N : 3≤R.length)
    (B : ClockBudget (1122497440+dTwoShortWithResidual 10 ps.length*4^15) R)
    (BT : ClockBudget 2 (clockSweep (1122497440+dTwoShortWithResidual 10 ps.length*4^15) R))
    (D : dTwoFloorDepositBudget (dTwoShortWithResidual 10 ps.length) ${ns(p)})
    (DS : dTwoShortDepositsWithResidual 10 w41 ps)
    (H : MacroAt n ${pre}) :
    ∃ (t x y z u : Nat) (S : List Nat), n≤t ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*y+1)::(.O,0)::(.W,2*z)::
        (.Z,1)::passWidthStack (S++[2*u+1]) [(.W,1),(.O,1)],
        [(.O,0),(.Z,0),(.O,0),(.W,2*x+1),(.O,1),(.W,9)]⟩ := by
  let P : List Nat := ${ns(p)}
  let Q := P++clockSweep 1122497440 R
  let G := dTwoShortWithResidual 10 ps.length
  have E : P.length=15 := rfl
  have NR : R≠[] := by intro Z; simp [Z] at N
  have NQ : Q≠[] := by intro Z; have L := congrArg List.length Z; simp [Q,E] at L
  have K : ClockBudget G Q := (dTwoFloorCoreBudgetPullback 1122497440 G P R NR (by decide)).2
    ⟨D, by simpa only [E,G] using B⟩
  let f := agedShortChainResult w41 ps Q
  have C : ClockBudget 10 f.2.1 := (dTwoShortResidualIff 10 w41 ps Q NQ).2 ⟨K,DS⟩
  obtain ⟨c,S,EQ,At⟩ := bBuriedFloorSharpThroughTerminal ${args} ps R NR B D DS H
  change clockSweep 10 f.2.1=c::S at EQ
  have CC := clockBudgetSweep 10 0 f.2.1 (by decide) C
  rw [EQ] at CC
  obtain ⟨x,y,z,T,Final⟩ := bBuriedFloorTerminalIntoRestart w41 f.1 c ps P R S N E CC BT EQ At
  exact ⟨_,x,y,z,f.1,T,by omega,Final⟩

#print axioms bBuriedFloorSharpThroughRestart`);

  console.log(`
/-- The guarded floor through a complete ordinary peel. Reserve 26
covers the ten-unit W1 recovery and leaves sixteen units for the
reversed peel. The large old terminal rail supplies its separate clock. -/
theorem bBuriedFloorSharpThroughFirstPeel {n : Nat} (${args} : Nat)
    (ps R : List Nat) (L : 3≤R.length)
    (B : ClockBudget (1122497440+dTwoShortWithResidual 26 ps.length*4^15) R)
    (D : dTwoFloorDepositBudget (dTwoShortWithResidual 26 ps.length) ${ns(p)})
    (DS : dTwoShortDepositsWithResidual 26 w41 ps)
    (U : 2≤(w41::ps).getLast?.getD 0)
    (Pivot : 16*4^(R.length+ps.length+14)+1≤R.getLast?.getD 0)
    (H : MacroAt n ${pre}) :
    ∃ (t : Nat) (cS : List Nat), n≤t ∧
      cS.drop (ps.length+15)=clockSweep (1122497440+dTwoShortWithResidual 10 ps.length*4^15) R ∧
      (∀ w∈h452FirstPeelLayout ((w41::ps).getLast?.getD 0) cS, w%2=1) ∧
      MacroAt t ⟨.mBR,passWidthStack (h452FirstPeelLayout ((w41::ps).getLast?.getD 0) cS) [(.W,1),(.O,1)],[(.O,0)]⟩ := by
  let P : List Nat := ${ns(p)}
  let Q := P++clockSweep 1122497440 R
  let G := dTwoShortWithResidual 26 ps.length
  have E : P.length=15 := rfl
  have NR : R≠[] := by intro Z; simp [Z] at L
  have K : ClockBudget G Q := (dTwoFloorCoreBudgetPullback 1122497440 G P R NR (by decide)).2
    ⟨D, by simpa only [E,G] using B⟩
  have KL : 2≤Q.length := by simp only [Q,List.length_append,E]; omega
  have BF : ClockBudget 1122497440 R := clockBudgetMono (by omega) _ B
  have HF := bBuriedFloorSharpThroughShort ${args} (${leftTail}) R NR BF H
  let f := agedShortChainResult w41 ps Q
  obtain ⟨c,S,EQ,B16,LL,At⟩ := bAgedShortChainThroughTerminalReserve 26 w41 ps Q
    (by decide) KL K DS (by simpa only [agedShortChainLeft,Q,P] using HF)
  change clockSweep 10 f.2.1=c::S at EQ
  have Tail := dTwoFloorTerminalOldTail w41 ps P R NR E
  change (clockSweep 10 f.2.1).drop (ps.length+15)=_ at Tail
  rw [EQ] at Tail
  have NT : (c::S).drop (ps.length+15)≠[] := by
    rw [Tail]
    intro Z
    have H := clockSweep_length (1122497440+dTwoShortWithResidual 10 ps.length*4^15) R
    rw [Z] at H
    exact NR (List.length_eq_zero_iff.mp H.symm)
  have BT : ClockBudget 2 ((c::S).drop (ps.length+15)) :=
    clockBudgetMono (by decide : 2≤16) _ (dTwoFloorBudgetDrop 16 _ _ NT B16)
  obtain ⟨x,y,z,T,Rev⟩ := dTwoFloorTerminalReverse (c::S) R (ps.length+15) _
    L (by omega) Tail BT
  have TL := congrArg List.length Rev
  simp only [List.length_reverse,List.length_cons] at TL
  have XL : T.length+2=R.length+ps.length+14 := by
    change (c::S).length=Q.length+ps.length at LL
    simp only [Q,E,List.length_append,clockSweep_length,List.length_cons] at LL
    omega
  have XP : peelNeed (T.length+2)≤2*x :=
    dTwoFloorPivotFromSuffix _ R T _ _ x y z NR Tail Rev (by rwa [XL])
  have U' : 2≤f.1 := by
    have Z := dTwoFloorShortRetainsAnchor w41 ps Q
    change some f.1=(w41::ps).getLast? at Z
    rw [←Z] at U
    exact U
  have Res := bH452TerminalThroughFirstPeel f.1 c x y z S T B16 Rev XP U' At
  have E' : (w41::ps).getLast?.getD 0=f.1 := by
    have Z := dTwoFloorShortRetainsAnchor w41 ps Q
    change some f.1=(w41::ps).getLast? at Z
    exact congrArg (fun o : Option Nat => o.getD 0) Z.symm
  obtain ⟨At',Odd⟩ := Res
  rw [←E'] at At' Odd
  exact ⟨_,c::S,by omega,Tail,Odd,At'⟩

#print axioms bBuriedFloorSharpThroughFirstPeel`);
  console.log(`
theorem bBuriedFloorSharpThroughFirstPeelReserve32 {n : Nat} (${args} : Nat)
    (ps R : List Nat) (L : 3≤R.length)
    (B : ClockBudget (1122497440+dTwoShortWithResidual 42 ps.length*4^15) R)
    (D : dTwoFloorDepositBudget (dTwoShortWithResidual 42 ps.length) ${ns(p)})
    (DS : dTwoShortDepositsWithResidual 42 w41 ps)
    (Early : ∃ (A : List Nat) (g v : Nat), 21≤g ∧ w41::ps=A++[g,v])
    (U : 2≤(w41::ps).getLast?.getD 0)
    (Pivot : 16*4^(R.length+ps.length+14)+1≤R.getLast?.getD 0)
    (H : MacroAt n ${pre}) :
    ∃ (t : Nat) (cS : List Nat), n≤t ∧
      cS.drop (ps.length+15)=clockSweep (1122497440+dTwoShortWithResidual 10 ps.length*4^15) R ∧
      ClockBudget 32 cS ∧ 35≤cS.head?.getD 0 ∧
      (∀ w∈h452FirstPeelLayout ((w41::ps).getLast?.getD 0) cS, w%2=1) ∧
      MacroAt t ⟨.mBR,passWidthStack (h452FirstPeelLayout ((w41::ps).getLast?.getD 0) cS) [(.W,1),(.O,1)],[(.O,0)]⟩ := by
  let P : List Nat := ${ns(p)}
  let Q := P++clockSweep 1122497440 R
  let G := dTwoShortWithResidual 42 ps.length
  have E : P.length=15 := rfl
  have NR : R≠[] := by intro Z; simp [Z] at L
  have K : ClockBudget G Q := (dTwoFloorCoreBudgetPullback 1122497440 G P R NR (by decide)).2
    ⟨D, by simpa only [E,G] using B⟩
  have KL : 2≤Q.length := by simp only [Q,List.length_append,E]; omega
  have BF : ClockBudget 1122497440 R := clockBudgetMono (by omega) _ B
  have HF := bBuriedFloorSharpThroughShort ${args} (${leftTail}) R NR BF H
  let f := agedShortChainResult w41 ps Q
  obtain ⟨c,S,EQ,B32,LL,At⟩ := bAgedShortChainThroughTerminalReserve 42 w41 ps Q
    (by decide) KL K DS (by simpa only [agedShortChainLeft,Q,P] using HF)
  change clockSweep 10 f.2.1=c::S at EQ
  have Tail := dTwoFloorTerminalOldTail w41 ps P R NR E
  change (clockSweep 10 f.2.1).drop (ps.length+15)=_ at Tail
  rw [EQ] at Tail
  have NT : (c::S).drop (ps.length+15)≠[] := by
    rw [Tail]
    intro Z
    have H := clockSweep_length (1122497440+dTwoShortWithResidual 10 ps.length*4^15) R
    rw [Z] at H
    exact NR (List.length_eq_zero_iff.mp H.symm)
  have BT : ClockBudget 2 ((c::S).drop (ps.length+15)) :=
    clockBudgetMono (by decide : 2≤32) _ (dTwoFloorBudgetDrop 32 _ _ NT B32)
  obtain ⟨x,y,z,T,Rev⟩ := dTwoFloorTerminalReverse (c::S) R (ps.length+15) _
    L (by omega) Tail BT
  have TL := congrArg List.length Rev
  simp only [List.length_reverse,List.length_cons] at TL
  have XL : T.length+2=R.length+ps.length+14 := by
    change (c::S).length=Q.length+ps.length at LL
    simp only [Q,E,List.length_append,clockSweep_length,List.length_cons] at LL
    omega
  have XP : peelNeed (T.length+2)≤2*x :=
    dTwoFloorPivotFromSuffix _ R T _ _ x y z NR Tail Rev (by rwa [XL])
  have U' : 2≤f.1 := by
    have Z := dTwoFloorShortRetainsAnchor w41 ps Q
    change some f.1=(w41::ps).getLast? at Z
    rw [←Z] at U
    exact U
  have Res := bH452TerminalThroughFirstPeel f.1 c x y z S T (clockBudgetMono (by decide : 16≤32) _ B32) Rev XP U' At
  have E' : (w41::ps).getLast?.getD 0=f.1 := by
    have Z := dTwoFloorShortRetainsAnchor w41 ps Q
    change some f.1=(w41::ps).getLast? at Z
    exact congrArg (fun o : Option Nat => o.getD 0) Z.symm
  obtain ⟨At',Odd⟩ := Res
  rw [←E'] at At' Odd
  obtain ⟨A,g,v,G,PEN⟩ := Early
  have PTop := h452ShortPenultimateAfterTen A g v w41 ps Q PEN (by
    intro NQ
    rw [NQ] at KL
    simp at KL) G
  change 35≤(clockSweep 10 f.2.1).head?.getD 0 at PTop
  rw [EQ] at PTop
  exact ⟨_,c::S,by omega,Tail,B32,PTop,Odd,At'⟩

#print axioms bBuriedFloorSharpThroughFirstPeelReserve32`);

}
