"use strict";
// Conditional model check; neither the prepared seed nor a synthetic
// tape is asserted reachable from blank.
const A=require("node:assert/strict"),path=require("node:path"),fs=require("node:fs");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const p=k=>4n**BigInt(k),w=x=>["W",x],o=x=>["O",x],z=()=>["Z",2n];
const B=(a,h)=>({q:1,l:[o(2n),w(a[0]),o(1n),w(a[1]),...a.slice(2).flatMap(x=>[z(),w(x+1n)]),z(),w(h+1n),z(),w(2n),o(2n)],r:[w(7n)]});
const replay=(v,n)=>{
 let t=0n;
 for(let i=0;i<n;i++){
  const h=skip(v);t+=h?.ms??1n;v=h??step(v);
  A(v,"model stopped after "+i+" of "+n);
 }
 return [{q:v.q,l:v.l,r:v.r},t];
};
function check(a,h){
 const k=a.length,stages=j=>33*j+79+7*(j+2)+53;
 const [s,t]=replay(B(a,h),stages(k));
 const b=a.map((x,j)=>x-p(k+1-j));
 A.deepEqual(s,B([p(k+2)+1n,...b],h-4n));
 const [q,u]=replay(s,stages(k+1));
 const c=b.map((x,j)=>x-p(k+1-j));
 A.deepEqual(q,B([p(k+3)+1n,1n,...c],h-8n));
 const [e,v]=replay(q,28);
 A.deepEqual(e,{q:4,l:[o(3n),w(c[0]),...c.slice(1).flatMap(x=>[z(),w(x+1n)]),z(),w(h-7n),z(),w(2n),o(2n)],r:[w(2n),o(2n),w(p(k+3)),o(2n),w(10n)]});
 A.equal(stages(k)+stages(k+1)+28,80*k+360);
 A.equal(t+u+v,1440n*p(k)+12n*BigInt(k)+218n);
}
let n=0;
for(const k of [2,3,4,8,16,24,40])for(const h of [11n,13n,35n])for(const pad of [0n,2n,6n,20n]){
 const a=Array.from({length:k},(_,j)=>2n*p(k+1-j)+1n+pad);check(a,h);n++;
}
const src=JSON.parse(fs.readFileSync(process.argv[3],"utf8").trim().split("\n")[1]);
const rng=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
let s={q:src.s.q,l:src.s.l.map(([k,w])=>[k,BigInt(w)]),r:src.s.r.map(([k,w])=>[k,BigInt(w)])};
const names=s.l.flatMap(([k],i)=>k==="W"?[i]:[]);
for(const [d,w] of Object.entries(rng))s.l[names.at(-1-Number(d))][1]=BigInt(w);
[s]=replay(s,111630);
const a=s.l.filter(([k])=>k==="W").map(([,v],j)=>j<2?v:v-1n);
A.equal(a.length,1296);
const h=a[1294],b=a.slice(0,1294);
A.deepEqual(s,B(b,h));check(b,h);
console.log({prepared:true,syntheticCases:n,fixtureK:b.length,fixtureCalls:80*b.length+360,forcedSecondHead:"W1",
 fixtureReturnPower:2*(b.length+3),H:h.toString()});
