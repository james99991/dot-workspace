"use strict";
const A=require("node:assert/strict"),{step} = require("./h452-frontier-big.cjs"),{skip}=require("./h452-fast-counted.cjs");
const W=x=>["W",BigInt(x)],O=x=>["O",BigInt(x)],Z=x=>["Z",BigInt(x)];
const cfg=(widths,N)=>({q:4,l:[O(3),W(widths[0]),...widths.slice(1).flatMap(w=>[Z(2),W(w)]),O(2)],
 r:[W(2),O(2),W(N),O(2),W(10)]});
const stages=[
 ["Root",3357n,64,[53,2]],
 ["Second",1657062n,16384,[2049,18570,10976,13168,228,2]],
 ["Third",7042284n,65536,[127113,29664,14564,10656,13088,208,2]],
 ["Fourth",1473904086n,4194304,[39567003,9926658,570024,281962,15332,10980,9760,12864,152,2]],
 ["Fifth",96658094712n,16777216,[3127240843,426306950,9009154,340648,224618,996,7396,8864,12640,96,2]],
 ["Sixth",266575817352n,1048576,[9438431671,424647046,8594178,236904,198682,8676,12592,84,2]],
 ["Seventh",298157766126n,4194304,[1212260023,9393033534,424417670,8536834,222568,195098,7780,12368,28,2]],
 ["Eighth",309105204257n,268435456,[50347113,37744872,51379906,4456424,1210228412,9392525630,424290694,8505090,214632,193114,7284,12244,2]],
 ["Ninth",436849442267n,268435456,[4311884099,515864552,45088452,2883560,1209835196,9392427326,424266118,8498946,213096,192730,7188,12220,2]],
 ["Tenth",5987798184869n,67108864,[188839971545,21505104108,334986432,1197798492,9392214334,424212870,8485634,209768,191898,6980,12168,2]],
];
const ledgerMode=process.argv[2]==="--ledger";
let publicStart,publicEnd,startAt,stop,start,target,prefix,sourceFact;
if(ledgerMode){
 const rows=require("node:fs").readFileSync(process.argv[3],"utf8").trim().split("\n").map(JSON.parse);
 const left=Number(process.argv[4]),right=Number(process.argv[5]);
 A(Number.isSafeInteger(left)&&Number.isSafeInteger(right)&&0<=left&&left<right&&right<rows.length);
 prefix=process.argv[6]??"dTwoLedger";
 A(/^[A-Za-z][A-Za-z0-9_]*$/.test(prefix));
 const unpack=r=>({q:r.s.q,l:r.s.l.map(([t,v])=>[t,BigInt(v)]),r:r.s.r.map(([t,v])=>[t,BigInt(v)])});
 startAt=BigInt(rows[left].i);stop=BigInt(rows[right].i);
 start=unpack(rows[left]);target=unpack(rows[right]);
 publicStart=prefix+"Start";publicEnd=prefix+"End";sourceFact=process.argv[7]??"--seed";
 A(sourceFact==="--seed"||/^[A-Za-z][A-Za-z0-9_]*$/.test(sourceFact));
}else{
 const stage=stages.findIndex(x=>x[0].toLowerCase()===(process.argv[2]??"second"));
 A(stage>=1,"unknown donor stage");
 const [startName,s,fromScale,fromWords]=stages[stage-1];
 const [endName,e,toScale,toWords]=stages[stage];
 startAt=s;stop=e;start=cfg(fromWords,fromScale);target=cfg(toWords,toScale);
 publicStart="dTwo"+startName+"Donor";publicEnd="dTwo"+endName+"Donor";
 prefix="dTwoSecond";sourceFact=process.env.H452_CONDITIONAL_SEED==="1"?"--seed":publicStart+"MacroAt";
}
const nm=i=>prefix+"CertAt"+i;
const fm={0:"AR",1:"BR",2:"CL",4:"EL",5:"FL"};
const list=side=>"["+side.map(([k,a])=>"(. "+k+","+String(a-1n)+")").join(",").replaceAll(". ",".")+"]";
const nums=xs=>"["+xs.join(",")+"]";
const conf=({q,l,r})=>"⟨.m"+fm[q]+","+list(l)+","+list(r)+"⟩";
const words=(s,k)=>s.r.slice(k).filter(([x])=>x==="W").map(([,v])=>v-1n);
let i=startAt,s=start;
console.log(`/- Compressed finite path between consecutive blank-derived D2 packets. No native evaluator is trusted. -/
section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
`);
const labels=new Map([[i,publicStart],[stop,publicEnd]]);
const defs=[],proofs=[];
let p=i,a=s,count=0;
const def=(i,s)=>{if(!labels.has(i))labels.set(i,nm(i));const x=labels.get(i);if(x!==publicStart || ledgerMode || sourceFact==="--seed")defs.push((i===stop||i===startAt?"def ":"private def ")+x+" : Config := "+conf(s));return x;};
const make=(end,next,g)=>{
 const left=labels.get(p),right=def(end,next),q=String(p),len=end-p;
 const pr=prefix+"Step"+p;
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
   `  let tail := ${left}.L.drop ${sh?4:2}`,
   `  have H := (P.run ${x} ${q} tail h).1`,
   `  exact H\n`);
 }else if(g.apacket){
  const rep=g.ms/(g.mw===2?432n:108n),p0=(next.l[6][1]-2n)/2n,T=a.l.slice(7);
  A.equal(a.l[6][1],2n*(p0+rep)+2n);
  if(g.mw===2){
   const b=(next.r[0][1]-2n)/2n,c=(a.r[2][1]-2n)/2n;
   proofs.push(`  exact (aTwoRepeat ${rep} ${p0} ${b} ${c} ${list(T)} h).1\n`);
  }else{
   const b=(a.r[0][1]-2n)/2n;
   proofs.push(`  exact (aOneRepeat ${rep} ${p0} ${b} ${list(T)} h).1\n`);
  }
 }else if(g.aodd){
  const rep=g.ms/108n,p0=(next.l[5][1]-1n)/2n,b=(a.r[1][1]-2n)/2n,T=a.l.slice(6);
  A.equal(a.l[5][1],2n*(p0+rep)+1n);
  proofs.push(`  exact (aOddRepeat ${rep} ${p0} ${b} ${list(T)} h).1\n`);
 }else if(g.along){
  const [b,c,...R]=words(a,0),out=words(next,0);
  const rep=g.ms/(27n*4n**BigInt(R.length+2)),p0=(next.l[6][1]-2n)/2n,x=(out[0]-3n)/2n,T=a.l.slice(7);
  A.equal(a.l[6][1]-1n,2n*(p0+rep)+1n);A.equal(b,2n*x+6n*rep+3n);
  proofs.push(`  have B : ClockBudget ${6n*rep} (${b}::${c}::${nums(R)}) := checkClockBudgetAgedSound _ _ (by rfl)`,
   `  obtain ⟨d,S,E,H,_⟩ := aLongRepeat ${rep} ${p0} ${x} ${c} ${nums(R)} ${list(T)} B h`,
   `  have C : clockSweep ${6n*rep} (${b}::${c}::${nums(R)})=${nums(out)} := rfl`,
   `  rw [C] at E`,`  have F := (List.cons.inj E).2`,`  obtain ⟨EqD,EqS⟩ := List.cons.inj F`,`  rw [←EqD,←EqS] at H`,`  exact H\n`);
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
if(ledgerMode||sourceFact==="--seed")def(i,s);
for(;i<stop;){
 const g=skip(s,stop-i);
 if(g){
  if(count){make(i,s,null);p=i;a=s;count=0;}
  make(i+g.ms,g,g);i+=g.ms;s=g;p=i;a=s;
 }else{
  const v=step(s);A(v);
  i++;s=v;count++;
  if(count===128||i===stop){make(i,s,null);p=i;a=s;count=0;}
 }
}
A.equal(i,stop);A.deepEqual({q:s.q,l:s.l,r:s.r},target);
console.log(defs.join("\n\n")+"\n");
console.log(proofs.join("\n"));
const binder=sourceFact==="--seed"?` (seed : MacroAt ${startAt} ${publicStart})`:"";
console.log(`theorem ${publicEnd}MacroAt${binder} : MacroAt ${stop} ${publicEnd} := by`);
let from=binder?"seed":sourceFact,jj=0;
for(const line of proofs.filter(x=>x.startsWith("private theorem "))){
 const pr=line.split(" ")[2]; console.log("  have h"+(++jj)+" := "+pr+" "+from);from="h"+jj;
}
console.log("  exact "+from+"\n\n#print axioms "+publicEnd+"MacroAt\nend");
