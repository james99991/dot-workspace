"use strict";
// Generates a finite guarded original-macro certificate after call 42796.
// The two artificial trailing widths are only model scaffolding: in Lean all
// of their values are replaced by an arbitrary bank with a proved budget.
const path=require("node:path"), fs=require("node:fs"), A=require("node:assert/strict");
const d=path.resolve(process.argv[2]??"../marked-repo/bb6");
const limit=Number(process.argv[3]??100);
const budget=BigInt(process.env.H452_GL_BUDGET??507904);
const {step}=require(path.join(d,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(d,"h452-fast-counted.cjs"));
const mode=["mAR","mBR","mCL",null,"mEL","mFL"];
const mk=(tag,w)=>[tag,BigInt(w)];
const deepHead=process.env.H452_GL_DEEP_HEAD ? [84192025056830n,398340736132670n,1839653533902398n,8343776538846782n,37315755814086206n,165025621936891454n,723152882515502654n,3144813109179508286n] : [];
const seed=[418867624,9370833350,16821225396,165993788352,7061925194,88361992814,593950889726,3337860983102,17199719379518];
const base=[["O",1n],["Z",1n],["O",1n],["W",BigInt(seed[0])]];
for(const v of seed.slice(1).concat(deepHead))base.push(["O",2n],["W",BigInt(v)]);
const fake=[10n**70n,10n**73n];
let s={q:1,l:[mk("O",3),mk("W",1),mk("Z",1),mk("W",7149321),mk("Z",1),mk("W",1),mk("Z",1),mk("O",1)],
  r:base.concat(fake.flatMap(w=>[["O",2n],["W",w]]))};
const opt=process.env.H452_GL_COMPARE;
const sample=opt?JSON.parse(fs.readFileSync(opt,"utf8")).focus:null;
let spent=0n, t="n";
const steps=[];
const flatten=(a,tail)=>a.map(([k,w])=>`(.${k},${w-1n})::`).join("")+tail;
const layout=(s,spent)=>{
 const tail=s.r.slice(-4);
 A.deepEqual(tail,[["O",2n],["W",fake[0]-spent],["O",2n],["W",fake[1]+4n*spent]]);
 return `⟨.${mode[s.q]},${flatten(s.l,"[]")},${flatten(s.r.slice(0,-4),"(corePack (clockSweep "+spent+" R))")}⟩`;
};
const start=layout(s,spent);
for(let i=0;i<limit;i++){
 if(sample?.[i]) {
   const f=sample[i];
   A.equal(s.q,f.mode);
   A.deepEqual(s.l.slice(0,12).map(([k,v])=>[k,String(v)]),f.L);
   const p=s.r.slice(0,-4).slice(0,12).map(([k,v])=>[k,String(v)]);
   A.deepEqual(p,f.R.slice(0,p.length));
 }
 const z=(sample?.[i] ? (sample[i].type==="T" ? skip(s) : null) : skip(s)), j=i+1;
 const prev=s,oldT=t,oldSpent=spent;
 if(z) {
   if(s.q!==1||s.l[0]?.[0]!=="O"||s.l[0]?.[1]!==3n||s.l[1]?.[0]!=="W"||s.l[1]?.[1]<4n||
      s.r[0]?.[0]!=="O"||s.r[1]?.[0]!=="Z"||s.r[2]?.[0]!=="O"||s.r[3]?.[0]!=="W") break;
   const a=s.l[1][1]-3n, left=flatten(s.l.slice(2),"[]");
   const p=s.r[3][1]-1n;
   const P=s.r.slice(4,-4).flatMap(([k,w])=>k==="W"?[w-1n]:[]);
   const Q=P.map((v,k)=>v-4n*4n**BigInt(k+1));
   const u=p-4n,k=P.length, after=spent+4n*4n**BigInt(k+1);
   if(after>budget||u<1n||Q.some(x=>x<1n))break;
   A.equal(z.ms,72n*4n**BigInt(k+fake.length)-19n);
   steps.push({kind:"tall",a,left,p,P,Q,u,k,spent,after,j,t});
   t=`(${t}+coreCount (R.length+${k}))`;
   s=z; spent=after;
 } else {
   const y=step(s); if(!y) break;
   steps.push({kind:"literal",j});
   t=`(${t}+1)`;s=y;
 }
 const e=steps.at(-1);
 try {e.layout=layout(s,spent);} catch(err){
  steps.pop();s=prev;t=oldT;spent=oldSpent;
  console.error(`first structural read at call ${42796+i}`);break;
 }
 e.end=t;
}
const fmt=V=>`[${V.join(",")}]`;
const split=Number(process.env.H452_GL_SPLIT??0);
const groups=[];
if(split) {
  for(let i=0;i<steps.length;i+=split) {
    const group=steps.slice(i,i+split).map(f=>({...f}));
    let tick="n";
    for(const f of group) {
      tick=f.kind==="literal"?`(${tick}+1)`:`(${tick}+coreCount (R.length+${f.k}))`;
      f.end=tick;
    }
    groups.push({tag:"Shard"+(groups.length+1),group,initial:i===0?start:steps[i-1].layout,end:tick});
  }
} else groups.push({tag:String(steps.length),group:steps,initial:start,end:t});
const files=[];
for(const {tag,group,initial,end} of groups) {
 const name="h452RootedPostpay"+tag;
 const body=[];
 const print=str=>body.push(str);
 print(`import UnifiedMixedSuffix0
namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- A bounded dispatch from the rooted transfer endpoint; the old bank is
unchanged except for proved uniform debits. -/
theorem ${name} {n : Nat} (R : List Nat)
    (N : R≠[]) (B : ClockBudget ${budget} R)
    (H0 : MacroAt n ${initial}) :
    MacroAt ${end} ${group.at(-1)?.layout??initial} := by`);
for(let ix=0;ix<group.length;ix++){
 const f=group[ix],j=ix+1,prev=`H${ix}`;
 if(f.kind==="literal")print(`  have H${j} : MacroAt ${f.end} ${f.layout} := .next ${prev} rfl`);
 else {
  const {p,P,Q,u,k,spent,after,a,left}=f;
  print(`  have P${j} : ClockBudget 4 ((${p}::${fmt(P)})++clockSweep ${spent} R) := by
    apply (dTwoFloorCoreBudgetPullback ${spent} 4 (${p}::${fmt(P)}) R N (by decide)).2
    exact ⟨by simp [dTwoFloorDepositBudget], clockBudgetMono (by decide : ${after}≤${budget}) R B⟩
  have H${j} : MacroAt ${f.end} ${f.layout} := by
    have V := bH452MixedTallPrefix ${a} ${p} ${u} ${spent} ${after} ${k} ${fmt(P)} ${fmt(Q)} R (${left})
      N P${j} (by decide +kernel) (by decide) rfl (by simpa only [corePack,List.cons_append,List.nil_append] using ${prev})
    simpa only [corePack,List.cons_append,List.nil_append] using V`);
 }
}
 print(`  exact H${group.length}

#print axioms ${name}
end BB6.H452`);
 const out=body.join("\n")+"\n";
 if(split) {
  const file="H452Postpay"+tag;
  fs.writeFileSync(file+".lean",out);files.push(file);
 } else process.stdout.write(out);
}
if(split) {
  const out=[...files.map(x=>"import "+x),"namespace BB6.H452","set_option maxRecDepth 8192","set_option maxHeartbeats 0",
    `theorem h452RootedPostpay${steps.length} {n : Nat} (R : List Nat)
    (N : R≠[]) (B : ClockBudget ${budget} R)
    (H0 : MacroAt n ${start}) :
    MacroAt ${t} ${layout(s,spent)} := by`];
  groups.forEach(({tag},i)=>out.push(`  have P${i+1} := h452RootedPostpay${tag} R N B ${i===0?"H0":"P"+i}`));
  out.push(`  exact P${groups.length}`,`#print axioms h452RootedPostpay${steps.length}`,"end BB6.H452","");
  fs.writeFileSync("H452RootedPostpayRefined.lean",out.join("\n"));
  console.log(files.join(" "));
}
console.error(JSON.stringify({calls:steps.length,tall:steps.filter(x=>x.kind==="tall").map(x=>x.j),spent:String(spent)}));
