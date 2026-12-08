"use strict";
const A=require("node:assert/strict"),{step} = require("./h452-frontier-big.cjs"),{skip}=require("./h452-fast-counted.cjs");
const W=x=>["W",BigInt(x)],O=x=>["O",BigInt(x)],Z=x=>["Z",BigInt(x)];
const start={q:4,l:[O(3),W(53),Z(2),W(2),O(2)],r:[W(2),O(2),W(64),O(2),W(10)]};
const nm=i=>"dTwoSecondCertAt"+i;
const fm={0:"AR",1:"BR",2:"CL",4:"EL",5:"FL"};
const list=side=>"["+side.map(([k,a])=>"(. "+k+","+String(a-1n)+")").join(",").replaceAll(". ",".")+"]";
const nums=xs=>"["+xs.join(",")+"]";
const conf=({q,l,r})=>"⟨.m"+fm[q]+","+list(l)+","+list(r)+"⟩";
const words=(s,k)=>s.r.slice(k).filter(([x])=>x==="W").map(([,v])=>v-1n);
const stop=1657062n;let i=3357n,s=start;
console.log(`/- Compressed finite path from the blank-derived first D2
packet to the six-word return. No native evaluator is trusted. -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
`);
const publicEnd="dTwoSecondDonor";
const labels=new Map([[i,"dTwoRootDonor"],[stop,publicEnd]]);
const defs=[],proofs=[];
let p=i,a=s,count=0;
const def=(i,s)=>{if(!labels.has(i))labels.set(i,nm(i));const x=labels.get(i);if(x!=="dTwoRootDonor")defs.push((i===stop?"def ":"private def ")+x+" : Config := "+conf(s));return x;};
const make=(end,next,g)=>{
 const left=labels.get(p),right=def(end,next),q=String(p),len=end-p;
 const pr="dTwoSecondStep"+p;
 proofs.push(`private theorem ${pr} (h : MacroAt ${q} ${left}) : MacroAt ${end} ${right} := by`);
 if(!g){
  proofs.push(`  exact donorMacroAtOfRun ${len} h (by rfl)\n`);
 }else if(a.q===1){
  const [b,...R]=words(a,3),sh=a.l[1][1]===1n,op=sh?"shortCorePlanOfBudget":"corePlanOfBudget",k=sh?2n:4n;
  A.equal(a.l[0][1],3n);if(sh){A.equal(a.l[2][0],"Z");A.equal(a.l[2][1],1n);}
  const x=a.l[sh?3:1][1]-(sh?1n:3n),T=a.l.slice(sh?4:2);
  const out=words(next,0);out[0]--;
  proofs.push(`  have B : ClockBudget ${k} (${b}::${nums(R)}) := checkClockBudgetAgedSound _ _ (by rfl)`,
   `  obtain ⟨d,S,E,P⟩ := ${op} ${b} ${nums(R)} B`,
   `  have C : clockSweep ${k} (${b}::${nums(R)})=${nums(out)} := rfl`,
   `  rw [C] at E`,`  obtain ⟨rfl,rfl⟩ := List.cons.inj E`,
   `  exact (P.run ${x} ${q} ${list(T)} h).1\n`);
 }else{
  A(g.ffour);const [b,c,...R]=words(a,2);
  const rep=g.ms/(27n*4n**BigInt(R.length+2)),p0=(next.l[3][1]-1n)/2n,T=a.l.slice(4),out=words(next,2);
  A.equal(a.l[3][1]-1n,2n*(p0+rep));
  proofs.push(`  have B : ClockBudget ${6n*rep} (${b}::${c}::${nums(R)}) := checkClockBudgetAgedSound _ _ (by rfl)`,
   `  obtain ⟨d,e,S,E,H,_⟩ := fFourRepeat ${rep} ${p0} ${b} ${c} ${nums(R)} ${list(T)} B h`,
   `  have C : clockSweep ${6n*rep} (${b}::${c}::${nums(R)})=${nums(out)} := rfl`,
   `  rw [C] at E`,`  obtain ⟨EqD,EqRest⟩ := List.cons.inj E`,`  obtain ⟨EqE,EqS⟩ := List.cons.inj EqRest`,`  rw [←EqD,←EqE,←EqS] at H`,`  exact H\n`);
 }
};
for(;i<stop;){
 const g=skip(s);
 if(g){
  if(count){make(i,s,null);p=i;a=s;count=0;}
  make(i+g.ms,g,g);i+=g.ms;s=g;p=i;a=s;
 }else{
  const v=step(s);A(v);
  i++;s=v;count++;
  if(count===128||i===stop){make(i,s,null);p=i;a=s;count=0;}
 }
}
A.equal(i,stop);A.deepEqual(s.l,[O(3),W(2049),Z(2),W(18570),Z(2),W(10976),Z(2),W(13168),Z(2),W(228),Z(2),W(2),O(2)]);A.deepEqual(s.r,[W(2),O(2),W(16384),O(2),W(10)]);
console.log(defs.join("\n\n")+"\n");
console.log(proofs.join("\n"));
console.log("theorem dTwoSecondDonorMacroAt : MacroAt 1657062 dTwoSecondDonor := by");
let from="dTwoRootDonorMacroAt",jj=0;
for(const line of proofs.filter(x=>x.startsWith("private theorem "))){
 const pr=line.split(" ")[2]; console.log("  have h"+(++jj)+" := "+pr+" "+from);from="h"+jj;
}
console.log("  exact "+from+"\n\n#print axioms dTwoSecondDonorMacroAt\nend");
