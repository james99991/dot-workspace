"use strict";
// Prepared-model check: no blank-tape reachability is asserted.
const A=require("node:assert/strict"),path=require("node:path"),fs=require("node:fs");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const row=JSON.parse(fs.readFileSync(process.argv[3],"utf8").trim().split("\n")[1]);
const rng=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
let s={q:row.s.q,l:row.s.l.map(([k,w])=>[k,BigInt(w)]),r:row.s.r.map(([k,w])=>[k,BigInt(w)])};
const names=s.l.flatMap(([k],i)=>k==="W"?[i]:[]);
for(const [d,w] of Object.entries(rng)) s.l[names.at(-1-Number(d))][1]=BigInt(w);
const pp=i=>4n**BigInt(i);
const bank=x=>x.r.filter(([k])=>k==="W").map(([,w])=>w-1n);
const core=(x,i)=>{
 const z=skip(x);
 A(z,`unpaid expected core at ${i}`);
 return z;
};
let j=0;
for(;j<258345;j++){s=skip(s)??step(s);A(s);}
let v={q:s.q,l:s.l.map(x=>[...x]),r:s.r.map(x=>[...x])};
const depths=[...Array.from({length:15},(_,i)=>786+i),1147];
const heads=s.r.flatMap(([k],i)=>k==="W"?[i]:[]);
for(let i=0;i<depths.length;i++)v.r[heads[depths[i]-2]][1]+=2n*BigInt(i+1);
const samePlan=(choice=null)=>{
 const z=choice===false?null:skip(s);
 if(choice===true)A(z);
 const y=z?core(v,j):null;
 if(y)A.equal(z.ms,y.ms);
 const x=z??step(s),u=y??step(v);
 A(x&&u);A.equal(x.q,u.q);A.equal(x.l.length,u.l.length);A.equal(x.r.length,u.r.length);
 s=x;v=u;j++;
 return z?.ms??1n;
};
for(;j<310291;)samePlan();
const direct=(R,k)=>R.slice(k).map((w,i)=>w+(i+k+1===R.length?1n:-1n)*16n*(pp(i+k)-pp(i)));
const source=bank(s),vSource=bank(v),r=source.length;
A.equal(r,1296);
let tripleTime=0n;
for(let i=0;i<776;i++)for(let k=0;k<49;k++)tripleTime+=samePlan([0,8,34].includes(k));
A.equal(j,348315);
A.deepEqual(bank(s),direct(source,776));
A.deepEqual(bank(v),direct(vSource,776));
A.equal(tripleTime,72n*(pp(1296)-pp(520))-11n*776n);
const fixturePath=process.argv[5]??path.join(__dirname,"H452DigitPrepayBase.lean");
const text=fs.readFileSync(fixturePath,"utf8");
const vals=text=>Array.from(text.matchAll(/\d+/g),x=>BigInt(x[0]));
const fixture=Array.from(text.matchAll(/private def digitBaseChunk\d+ : List Nat := \[([\s\S]*?)\]/g),x=>vals(x[1])).flat();
const choice=vals(text.match(/def mixedScheduleBase : List Nat := \[([^\]]*)\]/)[1]).map(Number);
A.equal(fixture.length,520);A.equal(choice.length,516);
A.deepEqual(bank(s),fixture);
const offsets=Object.fromEntries(depths.map((d,i)=>[d-779,2n*BigInt(i+1)]));
A.deepEqual(bank(v),fixture.map((w,i)=>w+(offsets[i]??0n)));
const cs=[[],[0],[0,8],[0,8,34]],lens=[7,15,41,49],hist=[0,0,0,0];
let elapsed=0n;
for(let k=0;k<516;k++){
 const mark=516-k, r=bank(s), alt=bank(v), m=Number((r[mark]-1n)/(4n*pp(mark)));
 A.equal(m,choice[k]);A.equal(alt[mark],r[mark]);hist[m]++;
 const planned=BigInt(m)*(72n*pp(r.length-1)-19n)+BigInt(lens[m]-m);
 let t=0n;
 for(let h=0;h<lens[m];h++)t+=samePlan(cs[m].includes(h));
 A.equal(t,planned);elapsed+=t;
}
A.equal(j,366837);A.deepEqual(s.r,v.r);A.equal(bank(s).length,4);A.equal(bank(s)[0],11n);
const exitText=fs.readFileSync(path.join(path.dirname(fixturePath),"H452DigitAdvanceBase.lean"),"utf8");
const leanExit=vals(exitText.match(/def mixedEndingBase : List Nat := \[([^\]]*)\]/)[1]);
const leanTime=BigInt(exitText.match(/def mixedElapsedBase : Nat := (\d+)/)[1]);
A.deepEqual(bank(s),leanExit);A.equal(elapsed,leanTime);
console.log({prepared:true,entry:348315,exit:j,knownWidths:fixture.length,exactDigits:choice.length,
 digits:hist,equalFinalWidths:4,physicalHead:12,surplusPositions:Object.keys(offsets).map(Number),
 exactClockMatchesLean:true,elapsedDigits:String(elapsed).length});
