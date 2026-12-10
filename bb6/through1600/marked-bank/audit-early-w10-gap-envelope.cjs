"use strict";
// Derive a small exposed prefix and a single geometric budget for each of the
// two remaining early post-W10 connectors. Model replay, not Lean reachability.
const A=require("node:assert/strict"),path=require("node:path"),fs=require("node:fs");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const raw=JSON.parse(fs.readFileSync(process.argv[3],"utf8").trim().split("\n")[1]);
const rng=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
let s={q:raw.s.q,l:raw.s.l.map(([k,w])=>[k,BigInt(w)]),r:raw.s.r.map(([k,w])=>[k,BigInt(w)])};
const names=s.l.flatMap(([k],i)=>k==="W"?[i]:[]);
for(const [d,w] of Object.entries(rng))s.l[names.at(-1-Number(d))][1]=BigInt(w);
const pp=i=>4n**BigInt(i);
const tape=x=>({q:x.q,l:x.l,r:x.r});
const fake=[10n**151n,10n**173n], mk=(w)=>[["O",2n],["W",w]];
const marker=["O",141n];
const window=(a,b)=>{
 const t=[];
 for(let i=a;i<b;i++){
  const z=skip(s),y=z??step(s);A(y);
  t.push({s:tape(s),kind:z?(s.l[1][1]===1n?"short":"tall"):"literal",cost:z?.ms??1n});
  s=y;
 }
 return {steps:t,final:tape(s)};
};
const replay=(w,L,R,emit=null)=>{
 const in0=w.steps[0].s;
 let x={q:in0.q,l:[...in0.l.slice(0,L),marker],r:[...in0.r.slice(0,R),...fake.flatMap(mk)]};
 const lt=in0.l.slice(L), rt=in0.r.slice(R), rn=rt.length/2;
 A.equal(rt.length%2,0);A(rn>=2);
 let fee=0n,clock=0n,arith=0n;const core=[];
 const proof=[];
 const finalAt=(x,ref)=>{
  A.deepEqual(x.l.at(-1),marker);
  A.deepEqual(x.r.slice(-4),[...mk(fake[0]-fee),...mk(fake[1]+4n*fee)]);
  A.equal(x.q,ref.q);
  A.deepEqual([...x.l.slice(0,-1),...lt],ref.l);
  const old=rt.map(([k,w],i)=>[k,k==="O"?w:w+(i===rt.length-1?1n:-1n)*fee*pp((i-1)/2)]);
  A.deepEqual([...x.r.slice(0,-4),...old],ref.r);
 };
 for(let i=0;i<w.steps.length;i++){
  const g=w.steps[i];finalAt(x,g.s);
  const z=skip(x), row={in:x,fee,kind:g.kind};
  if(g.kind==="literal"){
   A(!z);
   x=step(x);A(x);
   clock++;arith++;
  }else{
   A(z);A.equal(x.l[1][1]===1n?"short":"tall",g.kind);
   const v=x.r.slice(4,-4).filter(([k])=>k==="W").length;
   const debit=g.kind==="tall"?4n:2n;
   const base=g.kind==="tall"?72n:36n, loss=g.kind==="tall"?19n:13n;
   A.equal(z.ms,base*pp(v+2)-loss);
   A.equal(g.cost,base*pp(v+rn)-loss);
   const P=x.r.slice(4,-4).filter(([k])=>k==="W").map(([,w])=>w-1n);
   const Q=P.map((v,i)=>v-debit*pp(i+1));
   Object.assign(row,{p:x.r[3][1]-1n,u:x.r[3][1]-1n-debit,k:v,P,Q,
      a:g.kind==="tall"?x.l[1][1]-3n:x.l[3][1]-1n,T:x.l.slice(g.kind==="tall"?2:4,-1)});
   fee+=debit*pp(v+1);
   arith-=loss;clock+=g.cost;
   core.push([i,g.kind,v,String(fee)]);
   x=z;
  }
  proof.push({...row,out:x,after:fee});
 }
 finalAt(x,w.final);
 // Weighted clock = coeff*4^tailLength + shift.
 const coeff=core.reduce((a,[,k,v])=>a+(k==="tall"?72n:36n)*pp(v),0n);
 A.equal(clock,coeff*pp(rn)+arith);
 for(let i=1;i<rt.length-2;i+=2)A(rt[i][1]>=2n+fee*pp((i-1)/2));
 if(emit)writeLean(emit,proof,fee);
 return {leftTokens:L,rightTokens:R,deepWidths:rn,fee:String(fee),clockCoefficient:String(coeff),clockShift:String(arith),core};
};
const writeLean=(label,proof,fee)=>{
 const ref=`H452EarlyGap${label}`, dir=process.env.H452_GAP_LEAN;
 fs.mkdirSync(dir,{recursive:true});
 const groupSize=24, modules=[];
 const parts=Math.ceil(proof.length/groupSize);
 const modes=["mAR","mBR","mCL",null,"mEL","mFL"];
 const aliases=new Map();
 const v=x=>{
  if(x<1000000000000n)return String(x);
  const k=String(x);
  if(!aliases.has(k))aliases.set(k,`gapN${aliases.size}`);
  return aliases.get(k);
 };
 const ts=(xs,rest)=>xs.map(([k,w])=>`(.${k},${v(w-1n)})::`).join("")+rest;
 const layout=(x,b)=>`⟨.${modes[x.q]},${ts(x.l.slice(0,-1),"L")},${ts(x.r.slice(0,-4),`(corePack (clockSweep ${b} R))`)}⟩`;
 const ns="BB6.H452";
 const state=`import UnifiedMixedSuffix0
namespace ${ns}
set_option maxHeartbeats 0
set_option maxRecDepth 8192
`;
 const rowCost=f=>f.kind==="literal"?"1":`${f.kind==="tall"?"coreCount":"shortCount"} (R.length+${f.k})`;
 const form=(block,i)=>block.slice(0,i).reduce((t,f)=>`(${t}+${rowCost(f)})`,"n");
 for(let g=0;g<parts;g++){
  aliases.clear();const block=proof.slice(g*groupSize,(g+1)*groupSize);
  const tag=ref+"Part"+g, name="h452EarlyGap"+label+"Part"+g, n=block.length;
  modules.push(tag);
  const start=layout(block[0].in,block[0].fee), stop=layout(block.at(-1).out,block.at(-1).after);
  const t=[`theorem ${name} {n : Nat} (R : List Nat) (L : List (TokL × Nat))
    (N : R≠[]) (B : ClockBudget ${fee} R) (H0 : MacroAt n ${start}) :
    MacroAt ${form(block,n)} ${stop} := by`];
  for(let i=0;i<n;i++){
   const j=i+1,f=block[i],target=`MacroAt ${form(block,j)} ${layout(f.out,f.after)}`;
   if(f.kind==="literal")t.push(`  have H${j} : ${target} := .next H${i} rfl`);
   else {
    const {p,P,Q,u,k,T,fee:spent,after,a}=f,q=f.kind==="tall"?4:2,F=f.kind==="tall"?"Tall":"Short";
    const pl=`[${P.map(v).join(",")}]`, ql=`[${Q.map(v).join(",")}]`;
    const extras=`(${ts(T,"L")}) N P${j}`;
    t.push(`  have P${j} : ClockBudget ${q} ((${v(p)}::${pl})++clockSweep ${spent} R) := by
    apply (dTwoFloorCoreBudgetPullback ${spent} ${q} (${v(p)}::${pl}) R N (by decide)).2
    exact ⟨by simp only [dTwoFloorDepositBudget]; decide +kernel, clockBudgetMono (by decide : ${after}≤${fee}) R B⟩
  have H${j} : ${target} := by
    have V := bH452Mixed${F}Prefix ${v(a)} ${v(p)} ${v(u)} ${spent} ${after} ${k} ${pl} ${ql} R
      ${extras} (by decide +kernel) (by decide) rfl (by simpa only [corePack,List.cons_append,List.nil_append] using H${i})
    simpa only [corePack,List.cons_append,List.nil_append] using V`);
   }
  }
  t.push(`  exact H${n}`,`#print axioms ${name}`,"end BB6.H452");
  const defs=Array.from(aliases,([k,x])=>`private def ${x} : Nat := ${k}`).join("\n");
  fs.writeFileSync(path.join(dir,tag+".lean"),state+defs+"\n"+t.join("\n")+"\n");
 }
};
let j=0;
const to=k=>{while(j<k){s=skip(s)??step(s);A(s);j++;}};
for(const [a,b] of [[86963,87216],[93600,93924]]){
 to(a);const w=window(a,b);j=b;
 const startR=w.steps[0].s.r[0][0]==="W"?1:4;
 let base,firstError;
 for(let v=1;v<=20&&!base;v++){
  const R=startR+2*(v-1);
  try{base=replay(w,120,R);}catch(e){if(v===20)firstError=e.message;}
 }
 if(!base)throw new Error(firstError);
 let best=base;
 for(let L=1;L<120;L++){
  if(w.steps[0].s.l[L]?.[0]!=="O"&&w.steps[0].s.l[L]?.[0]!=="Z")continue;
  try{best=replay(w,L,base.rightTokens);break;}catch{}
 }
 if(process.env.H452_GAP_LEAN)replay(w,best.leftTokens,best.rightTokens,String(a));
 console.log(JSON.stringify({a,b,...best}));
}
