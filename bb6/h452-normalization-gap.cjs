"use strict";
const A=require("node:assert/strict");
const {step}=require("./h452-frontier-big.cjs"),{skipCountOnly:skip}=require("./h452-fast-counted.cjs");
const q=["mAR","mBR","mCL","_","mEL","mFL"];
const O=a=>["O",BigInt(a)], W=a=>["W",BigInt(a)], Z=a=>["Z",BigInt(a)];
const T=[Z(2),W(555),O(2),W(216)];
// A symbolic version of the exposed 48-token left stencil and one
// right word. Large representative widths only select independent
// same-parity variables; the actual machine fixtures are not required.
const x=[O(1),W(100001),Z(1),W(100001),Z(1),W(100000),O(2),W(1),
 Z(1),W(100000),O(2),W(1),Z(1),W(100001),Z(1),W(100001),Z(1),W(1),
 Z(1),W(100001),Z(1),W(1),Z(1),W(100001),Z(1),W(100001),Z(1),W(1),
 Z(1),W(100000),O(2),W(1),Z(1),W(100000),O(2),W(100000),O(2),W(1),
 Z(1),W(100000),O(2),W(100001),Z(1),W(100000),O(1),W(100001),Z(2),W(100000)];
const y=[O(1),Z(1),O(1),Z(1),W(100001)];
const vars=[], begins=[];
for(const u of [x,y])for(const x of u)if(x[0]==='W'&&x[1]>40n){
   const b=x[1]%2n===1n?1n:2n;x[1]=vars.length;vars.push('v'+vars.length);begins.push(b);
}
const schedule=[22,41,49,68,98,139,158,177,196,204,223,242,261];
const rv=[10000000000n,40000000010n,160000000010n];
const RT=rv.flatMap(w=>[O(2),W(w)]);
function tape(V,T){
 const cnv=x=>x.map(([z,w])=>[z,typeof w==='number'?V[w]:w]);
 let s={q:1,l:[...cnv(x),...T],r:[...cnv(y),...RT]};
 let t=0n,h=[];
 for(let i=0;i<=275;i++){
  A(s);A.deepEqual(s.l.slice(-T.length),T);
  const R=s.r.slice(-RT.length);A.equal(R.length,RT.length);
  const debit=RT[1][1]-R[1][1];A(debit>=0n);
  A.deepEqual(R,rv.flatMap((w,j)=>[O(2),W(w+(j===rv.length-1?1n:-1n)*debit*4n**BigInt(j))]));
  const j=skip(s,null,false);
  h.push({q:s.q,t,l:s.l.slice(0,-T.length),r:s.r.slice(0,-RT.length),j:!!j,debit});
  if(i<275){s=j??step(s); t+=j?j.ms:1n;}
 }
 return h;
}
function run(v){try {
 const a=tape(v,T);
 if(a[275].q!==1||a[275].t!==13837314384n*4n**3n+57n||a[275].l.length!==6)return null;
 if(a.flatMap((s,i)=>s.j&&i<275?[i]:[]).join(",")!==schedule.join(","))return null;
 return a;
}catch(e){return null;}}
const starts=begins.map(m=>m+10000000000n);
const base=run(starts);A(base);
const mins=[...starts];
for(let f=0;f<3;f++) for(let i=0;i<vars.length;i++){
 let a=0n,b=(mins[i]-begins[i])/2n;
 while(a<b){const m=(a+b)/2n,S=[...mins];S[i]=begins[i]+2n*m;if(run(S))b=m;else a=m+1n;}
 mins[i]=begins[i]+2n*a;
}
process.stderr.write("mins "+mins.map(String).join(",")+"\n");
const tests=[vars.map(()=>0n),...vars.map((_,i)=>vars.map((_,j)=>BigInt(i===j))),vars.map((_,i)=>BigInt(i+13)),vars.map((_,i)=>BigInt(7*i+11))];
const h=tests.map(t=>run(t.map((x,i)=>2n*x+mins[i])));A(h.every(Boolean));
function term(i,k,j,sub=0n){
 const [tok,x]=h[0][i][k][j];
 const b=x-1n-sub;A(b>=0n);
 const ds=vars.map((_,p)=>h[1+p][i][k][j][1]-x);
 h.forEach((v,l)=>{
  A.deepEqual([v[i].q,v[i].t,v[i].j,v[i].debit,v[i][k].length],[h[0][i].q,h[0][i].t,h[0][i].j,h[0][i].debit,h[0][i][k].length]);
  A.deepEqual(v[i][k][j],[tok,x+ds.reduce((a,d,p)=>a+d*tests[l][p],0n)]);
 });
 A(ds.every(d=>d===0n||d===2n));const a=ds.flatMap((d,p)=>d?["2*"+vars[p]]:[]);
 if(b||!a.length)a.push(String(b));return a.join("+");
}
function form(i,k,cut=0,tail=null){
 return h[0][i][k].slice(cut).map(([z],j)=>"(."+z+","+term(i,k,j+cut)+")").concat(tail??(k==="l"?"T":"R")).join("::");
}
const frame=(i,tail="R")=>"⟨."+q[h[0][i].q]+","+form(i,"l")+","+form(i,"r",0,tail)+"⟩";
function shield(lo,hi,k){
 const f=(i,j)=>{const a=h[0][i][k];return a[a.length-j]?.[0]+":"+term(i,k,a.length-j);};
 let j=0;
 while(j<h[0][lo][k].length&&Array.from({length:hi-lo+1},(_,i)=>i+lo).every(i=>h[0][i][k].length>j&&f(i,j+1)===f(lo,j+1)))j++;
 return Math.max(j-2,0);
}
function prefix(i,k,suf){
 return h[0][i][k].slice(0,h[0][i][k].length-suf).map(([z],j)=>"(."+z+","+term(i,k,j)+")").concat(k==="l"?"T":"R").join("::");
}
if(process.argv[2]==='--emit'){
 console.log("section\nset_option linter.unusedSimpArgs false");
 let lo=0,j=0;
 const tac="by (simp [stepMacro,pushOL,pushWL,pushZ1L,pushZL,pushOR,pushZ1R,pushWR,push01PairsR,repZOR,tailOL,tailWL,tailZL,tailOR,tailZR,tailWR,Nat.add_mod,Nat.mul_mod,Nat.add_assoc] <;> first | omega | (split <;> simp only [List.cons.injEq,Prod.mk.injEq,and_true,true_and,Nat.reduceAdd] <;> omega))";
 const span=(i,k,S,Z)=>{
    const a=h[0][i][k];
    return a.slice(a.length-S,a.length-Z).map(([z],j)=>"(."+z+","+term(i,k,a.length-S+j)+")").concat(k==="l"?"T":"R").join("::");
 };
 for(const hi of [...schedule,275]){
  const L=shield(lo,hi,"l"),R=shield(lo,hi,"r");
  const frame=i=>"⟨."+q[h[0][i].q]+","+prefix(i,"l",L)+","+prefix(i,"r",R)+"⟩";
  const name="bH452NormalizeElevenGapLiteral"+j++;
  const terms=[];
  console.log("set_option maxRecDepth 4096");
  for(let i=lo;i<hi;i++){
    const L1=shield(i,i+1,"l"),R1=shield(i,i+1,"r");
    const fr=j=>"⟨."+q[h[0][j].q]+","+prefix(j,"l",L1)+","+prefix(j,"r",R1)+"⟩";
    const nm="h452NormalizeElevenGapStep"+i;
    const reg=/2\*(v\d+)(?:\+(\d+))?/g, mins=new Map();
    for(const z of [fr(i),fr(i+1)])for(const m of z.matchAll(reg)){
      const v=m[1], n=Number(m[2]??0);
      if(!mins.has(v)||n<mins.get(v))mins.set(v,n);
    }
    const offs=new Map([...mins].map(([v,n])=>[v,Math.max(0,Math.floor(n/2)-1)]));
    const reb=z=>z.replace(reg,(_,v,n)=>{
       const b=Number(n??0)-2*offs.get(v);
       return "2*"+v+(b?"+"+b:"");
    });
    const vs=vars.filter(v=>offs.has(v));
    console.log("private theorem "+nm+(vs.length?" ("+vs.join(" ")+" : Nat)":"")+" (T : List (TokL × Nat)) (R : List (TokR × Nat)) :");
    console.log("    stepMacro "+reb(fr(i))+" = some "+reb(fr(i+1))+" := "+tac);
    terms.push(nm+" "+vs.map(v=>offs.get(v)?"("+v+"+"+offs.get(v)+")":v).join(" ")+" ("+span(i,"l",L1,L)+") ("+span(i,"r",R1,R)+")");
  }
  console.log("set_option maxHeartbeats 32000000 in");
  console.log("theorem "+name+" {n : Nat} ("+vars.join(" ")+" : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))");
  console.log("    (H0 : MacroAt n "+frame(lo)+") :\n    MacroAt (n+"+(hi-lo)+") "+frame(hi)+" := by");
  for(let i=lo+1;i<=hi;i++)console.log("  have H"+(i-lo)+" : MacroAt (n+"+(i-lo)+") "+frame(i)+" := .next H"+(i-lo-1)+" (by simpa only [Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd] using "+terms[i-lo-1]+")");
  console.log("  exact H"+(hi-lo)+"\n#print axioms "+name);
  lo=hi+1;
 }
 console.log("end");
}
else if(process.argv[2]==='--join'){
 const end=275;
 const f=(i)=>frame(i,"corePack (X "+h[0][i].debit+")");
 const init=frame(0,"corePack R");
 const endf=frame(end,"corePack (clockSweep 3074958752 R)");
 const args=vars.join(" ");
 const list=xs=>xs.map(t=>"("+t+")").join("::");
 const defs=new Map;
 let pos=0, time="n", prev="Hbase";
 console.log("section\nset_option linter.unusedSimpArgs false\nset_option maxRecDepth 8192 in\nset_option maxHeartbeats 42000000 in");
 console.log("theorem bH452NormalizeElevenEndThroughTallShort {n : Nat} ("+args+" : Nat) (T : List (TokL × Nat)) (R : List Nat) (NR : R≠[]) (B : ClockBudget 3074958752 R)");
 console.log("    (H0 : MacroAt n "+init+") :\n    MacroAt (n+(13837314384*4^R.length+57)) "+endf+" := by");
 console.log("  let X := fun k => clockSweep k R");
 console.log("  have N (k : Nat) : X k≠[] := by\n    intro E\n    have L := clockSweep_length k R\n    change (X k).length=R.length at L\n    rw [E] at L\n    exact NR (List.length_eq_zero_iff.mp L.symm)");
 console.log("  have Len (k : Nat) : (X k).length=R.length := clockSweep_length k R");
 console.log("  have Paid (s k : Nat) (K : s+k≤3074958752) (Even : s%2=0) : ClockBudget k (X s) :=\n    clockBudgetSweep s k R Even (clockBudgetMono K R B)");
 console.log("  have Hbase : MacroAt n "+f(0)+" := by simpa [X,h452Normalize33SweepZero] using H0");
 for(const [j,i] of [...schedule,end].entries()){
   const d=i-pos,v=h[0][i]; 
   const TL=form(pos,"l",h[0][pos].l.length-shield(pos,i,"l"),"T");
   const TR=form(pos,"r",h[0][pos].r.length-shield(pos,i,"r"),"corePack (X "+v.debit+")");
   console.log("  have L"+j+" := bH452NormalizeElevenGapLiteral"+j+" "+args+" ("+TL+") ("+TR+") "+prev);
   time+="+"+d;
   if(i===end){prev="L"+j;break;}
   const out=h[0][i+1],sw=Number(out.debit-v.debit),sh=v.l[1][1]===1n, k=sh?2:4;
   const val=v.r.flatMap(([k],j)=>k==="W"?[term(i,"r",j)]:[]);
   const vals=out.r.flatMap(([k],j)=>k==="W"?[term(i+1,"r",j,BigInt(j===0))]:[]);
   const head=val[0],tail=val.slice(1);
   A.equal(k*4**val.length,sw);A.equal(val.length,vals.length);
   const ct=sh?"shortCount":"coreCount", dep=val.length-1, tm=ct+" (R.length+"+dep+")";
   defs.set(ct+dep,[ct,dep]);
   const input=list(val)+"::X "+v.debit, output=list(vals)+"::X "+out.debit;
   console.log("  have B"+j+" : ClockBudget "+k+" ("+input+") := by");
   console.log("    have P := Paid "+v.debit+" "+sw+" (by decide) (by decide)");
   console.log("    cases E : X "+v.debit+" with\n    | nil => exact (N "+v.debit+" E).elim\n    | cons h S =>\n      exact ⟨"+Array.from({length:2*val.length},()=>"by omega").join(",")+",E ▸ P⟩");
   console.log("  have E"+j+" : clockSweep "+k+" ("+input+")="+output+" := by");
   console.log("    cases E : X "+v.debit+" with\n    | nil => exact (N "+v.debit+" E).elim\n    | cons h S =>");
   console.log("      have K : clockSweep "+k+" ("+list(val)+"::h::S)="+list(vals)+"::clockSweep "+sw+" (h::S) := by");
   console.log("        simp only [clockSweep,Nat.reduceMul,Nat.reduceAdd,List.cons.injEq,and_true] <;> omega");
   console.log("      rw [K,←E,show X "+v.debit+"=clockSweep "+v.debit+" R from rfl,clockSweep_add]");
   const a=sh?term(i,"l",3):term(i,"l",1,2n);
   console.log("  have K"+j+" := "+(sh?"h452NormalizeTurnShortCore":"h452NormalizeFCore")+" ("+a+") ("+head+") ("+list(tail)+"::X "+v.debit+") ("+form(i,"l",sh?4:2)+") B"+j+" (by simpa only [oddRelayFeed,corePack,Nat.add_assoc,Nat.reduceAdd] using L"+j+")");
   console.log("  rw [E"+j+"] at K"+j);
   time+="+"+tm;
   console.log("  have H"+j+" : MacroAt ("+time+") "+f(i+1)+" := by");
   console.log("    simpa only [h452NormalizeFCoreOutput,corePack,List.length_cons,Len,Nat.add_assoc,Nat.reduceAdd] using K"+j);
   pos=i+1;prev="H"+j;
 }
 console.log("  have EQ : "+time+"=n+(13837314384*4^R.length+57) := by");
 for(const [ct,dep] of defs.values()){
   const hname="C_"+ct+"_"+dep;
   console.log("    have "+hname+" := "+ct+"_formula (R.length+"+dep+")");
   console.log("    simp only [Nat.pow_add,Nat.reducePow] at "+hname);
 }
 console.log("    omega\n  simpa only [EQ,X] using "+prev+"\n#print axioms bH452NormalizeElevenEndThroughTallShort\nend");
}
else{
 for(const i of [0,...schedule.flatMap(x=>[x,x+1]),275]){
  console.log(i,'deb',String(h[0][i].debit),'l',form(i,"l"),'r',form(i,"r"));
 }
}
