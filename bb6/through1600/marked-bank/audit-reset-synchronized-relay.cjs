"use strict";
const A=require("node:assert/strict"),path=require("node:path"),fs=require("node:fs");
const {step}=require(path.resolve(process.argv[2],"h452-frontier-big.cjs"));
const W=x=>["W",x],O=x=>["O",x],Z=x=>["Z",x];
const ir=(r,t,n)=>r?.[0]===t&&(n==null||r[1]===n);
const same=(x,y)=>A.deepEqual([x.q,x.l,x.r],[y.q,y.l,y.r]);
const run=(s,k)=>{for(let i=0;i<k;i++){s=step(s);A(s,"prepared macro stopped");}return s;};
const head=(r,k)=>ir(r[0],k);
function prep(s){
 const {q,l,r}=s;
 A(q===5&&ir(l[0],"O",3n)&&ir(l[1],"W")&&ir(l[2],"O",2n)&&ir(l[3],"W",1n)&&ir(l[4],"Z",1n));
 A(ir(r[0],"Z",1n)&&ir(r[1],"W")&&r[1][1]>=2n&&ir(r[2],"O",2n));
 const wide=l[1][1]!==1n,rest=l.slice(5);
 const T=wide?[W(1n),Z(1n),W(l[1][1]-1n),O(2n),W(1n),Z(1n),...rest]:[W(3n),Z(1n),...rest];
 const t=run(s,17);
 const odd=r[1][1]%2n===1n;
 same(t,odd?{q:0,l:[O(1n),r[1],O(2n),...T],r:r.slice(2)}:
   {q:1,l:[r[1],O(2n),...T],r:[O(3n),...r.slice(3)]});
 return {t,T};
}
function relay(s){
 let t=s,rounds=0;
 while(t.q===1&&head(t.l,"W")&&t.l[0][1]%2n===0n&&ir(t.r[0],"O",3n)&&ir(t.r[1],"W")&&t.r[1][1]%2n===0n){
  const rr=t.r.slice(2);
  const outR=rr.length&&head(rr,"O")?[O(rr[0][1]+1n),...rr.slice(1)]:[O(1n),...rr];
  const next=run(t,7);
  same(next,{q:1,l:[t.r[1],Z(2n),...t.l],r:outR});
  t=next;rounds++;
 }
 while(t.q===0&&ir(t.l[0],"O",1n)&&ir(t.l[1],"W")&&t.l[1][1]>=3n&&t.l[1][1]%2n===1n&&
    ir(t.r[0],"O",2n)&&ir(t.r[1],"W")&&t.r[1][1]%2n===0n){
  const next=run(t,7);
  same(next,{q:0,l:[O(1n),W(t.r[1][1]+1n),O(2n),W(t.l[1][1]-1n),...t.l.slice(2)],r:t.r.slice(2)});
  t=next;rounds++;
 }
 return {t,rounds};
}
let samples=0;
for(const a of [1n,3n,11n,1000000001n])for(const b of [2n,6n,82n,3n,7n,83n])for(const n of [1,2,6,40]){
 const L=[O(1n),W(8n),Z(2n),W(2n),O(2n)];
 const R=[Z(1n),W(b),O(2n),W(32n),...Array.from({length:n-1},(_,i)=>[O(2n),W(2n*BigInt(i+1))]).flat()];
 const s={q:5,l:[O(3n),W(a),O(2n),W(1n),Z(1n),...L],r:R};
 const {t,T}=prep(s), out=relay(t);
 A.equal(out.rounds,n);A.deepEqual(out.t.l.slice(-(T.length+1)),[O(2n),...T]);
 A.deepEqual(out.t.r,b%2n===0n?[O(1n)]:[]);samples++;
}
const out={preparedModelOnly:true,samples};
if(process.argv[3]){
 const x=JSON.parse(fs.readFileSync(process.argv[3],"utf8")).map(s=>({q:s.q,l:s.l.map(([k,w])=>[k,BigInt(w)]),r:s.r.map(([k,w])=>[k,BigInt(w)])}));
 out.equalRightAtEntry=JSON.stringify(x[0].r,(_,v)=>typeof v==="bigint"?String(v):v)===
    JSON.stringify(x[1].r,(_,v)=>typeof v==="bigint"?String(v):v);
 A(out.equalRightAtEntry);
 let pair=x;
 for(let i=0;i<31;i++){
  pair=pair.map(s=>run(s,1));
  A.deepEqual(pair[0].r,pair[1].r);
  A.equal(pair[0].q,pair[1].q);
 }
 out.identicalRightThroughout31=true;
 let common=0;
 while(common<Math.min(pair[0].l.length,pair[1].l.length)&&pair[0].l[common][0]===pair[1].l[common][0]&&pair[0].l[common][1]===pair[1].l[common][1])common++;
 out.exactSharedLeftTokens=common;
 let literal=31;
 const eq=(a,b)=>a.length===b.length&&a.every(([k,w],i)=>b[i][0]===k&&b[i][1]===w);
 while(literal<1000&&pair[0].q===pair[1].q&&eq(pair[0].r,pair[1].r)){
  pair=pair.map(s=>run(s,1));literal++;
 }
 out.firstUnequalRightOrMode=literal;
 out.unequalRightTop=pair.map(s=>[s.r[0][0],s.r[0][1].toString(2).length]);
 A.equal(literal,578); A.equal(pair[0].q,pair[1].q); A.equal(pair[0].r[0][1],2n);
 A.equal(pair[1].r[0][1],x[1].l[1][1]+1n);
 A.deepEqual(pair[0].r.slice(1),pair[1].r.slice(1));
 out.wideWordDeltaOnReappearance=1;
 out.rightSuffixStillEqual=true;
 out.actualPreparedFork=x.map(s=>{
  const {t,T}=prep(s), z=relay(t);
  A.deepEqual(z.t.l.slice(-(T.length+1)),[O(2n),...T]);
  return {rounds:z.rounds,literalPrefix:17+7*z.rounds,mode:z.t.q,
          remainingRight:z.t.r.map(([k,w])=>[k,w.toString(2).length])};
 });
}
console.log(JSON.stringify(out));
