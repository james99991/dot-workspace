"use strict";
const A=require("node:assert/strict");
const {fullStep,resetPred}=require("./f321-backward-reset.cjs");
function factor4(A){
 let k=0n,U=A;
 while(U>0n&&U%4n===0n){U/=4n;k++;}
 return {k,U};
}
function v2(A){
 A=BigInt(A);if(A<=0n)return null;
 let e=0;while(A%2n===0n){A/=2n;e++;}return e;
}
// A rejection has the exact Far-tower/High certificate. A null is
// inconclusive: do not infer reachability from passing this test.
function rejection(a,d){
 if(d<=2n||d%2n!==0n)return null;
 const {k,U}=factor4(a+2n);
 if(k===0n||U%2n!==1n||U<3n)return null;
 const C=a+d+5n-6n*k,X=C-U;
 if(X<96n)return null;
 const c=C%4n,e=v2(X);
 if(c===1n&&e===2&&v2(C-2n-X/4n)%2===1)return {kind:"two",k,U,C,X,n:2};
 if(c===3n&&e===3)return {kind:"three",k,U,C,X,n:2};
 if(c===3n&&e===4&&v2(C-4n-X/16n)%2===1)return {kind:"four",k,U,C,X,n:4};
 return null;
}
function parity(a,d){
 if(a===1n&&d===1n)return true;
 return d%3n===1n&&a%2n===0n&&d%2n===1n || d%3n===2n&&a%2n===d%2n;
}
function olderEven(a,d){
 const {k,U}=factor4(a+2n);
 return k>0n&&U%2n===1n&&U>=3n&&(a+d)%4n===(U-1n+6n*k)%4n;
}
function replay(a,d,w){
 const [a0,d0]=[a,d];
 const trace=[];
 for(let j=0n;j<w.k;j++){
  A(d%2n===0n&&d>2n&&(a+2n)%4n===0n&&a>=6n);
  const x=(a-6n)/4n,y=d+3n*x;
  A.deepEqual(fullStep(x,y),[a,d,"F"]);
  trace.push([x,y]);a=x;d=y;
 }
 A.equal(a+2n,w.U);A.equal(d+3n,w.X);
 for(let j=0;j<w.n;j++){
  A(d>2n&&d%2n===1n&&(a+2n)%4n!==0n);
  const y=(d-3n)/2n,x=a+y+2n;
  A.deepEqual(fullStep(x,y),[a,d,"H"]);
  trace.push([x,y]);a=x;d=y;
 }
 if(w.kind==="three")A(a%2n===1n&&d%4n!==1n);
 else A(d%2n===0n&&v2(a+2n)%2===1);
 return {terminal:[a0,d0],ancestor:[a,d],steps:trace.length};
}
function exactParents(a,d){
 if(d<=2n)return [];
 const p=[];
 if(d%2n===1n){
  const y=(d-3n)/2n,x=a+y+2n;
  const r=fullStep(x,y);
  if(r&&r[0]===a&&r[1]===d)p.push([x,y,"H"]);
 }
 if(a>=6n&&(a+2n)%4n===0n){
  const x=(a-6n)/4n,y=d+3n*x;
  const r=fullStep(x,y);
  if(r&&r[0]===a&&r[1]===d)p.push([x,y,"F"]);
 }
 return p;
}
function forcedChain(a,d,fuel=64){
 let word="";
 for(let i=0;i<fuel && d>2n;i++){
  const w=rejection(a,d);
  if(w)return {a,d,word,rule:w};
  const p=exactParents(a,d);
  if(p.length!==1)return null;
  const [x,y,z]=p[0];A(x+y<a+d);word+=z;a=x;d=y;
 }
 return null;
}
function audit(){
 let n=0,passed=0,extra={two:0,three:0,four:0};
 for(let s=4n;s<65536n;s+=2n){
  const d=2n*s+3n,a=3n*s+6n;
  A.deepEqual(fullStep(a,s),[d+1n,d,"H"]);n++;
  const {k,U}=factor4(a+2n), X=a+s+5n-6n*k-U;
  if(!parity(d+1n,d)||!olderEven(a,s)||X<96n)continue;
  passed++;
  const w=rejection(a,s);if(w){extra[w.kind]++;replay(a,s,w);}
 }
 A.equal(passed,1819);A.deepEqual(extra,{two:485,three:90,four:30});
 for(const [d,step,label] of [[211n,6144n,"two"],[1267n,1536n,"three"],[3571n,6144n,"four"]]){
  for(let j=0n;j<64n;j++){
   const h=d+step*j,s=(h-3n)/2n,a=3n*s+6n,w=rejection(a,s);
   A.equal(w?.kind,label);replay(a,s,w);
   A.deepEqual(fullStep(a,s),[h+1n,h,"H"]);
  }
 }
 for(let j=0n;j<96n;j++){
  const t=1771n+24576n*j, immediate=exactParents(t+1n,t);
  A.equal(immediate.length,1);A.equal(rejection(...immediate[0]),null);
  const c=forcedChain(t+1n,t);A.equal(c?.word,"HFHH");
  A.equal(c.rule.kind,"two");replay(c.a,c.d,c.rule);
 }
 let seed=[1n,1n],auth=0;
 for(;auth<100000;auth++){
  A.equal(rejection(...seed),null);
  const p=fullStep(...seed);A(p);seed=p.slice(0,2);
 }
 let prepared=0;
 for(const [base,delta,label] of [[162n,384n,"three"],[474n,1536n,"two"],[482n,1536n,"four"]]){
  for(let h=base;h<20000n;h+=delta){
   const initial=(8n*(1n<<h)-10n-h)/2n, a0=2n*initial+4n;
   const w=rejection(initial,initial);A.equal(w?.kind,label);replay(initial,initial,w);
   let a=a0,d=1n;
   A.deepEqual(fullStep(initial,initial),[a,d,"E"]);
   for(let j=0n;j<h;j++){const v=fullStep(a,d);A.equal(v?.[2],"H");[a,d]=v;}
   A.equal(a,d+1n);A.equal(fullStep(a,d),null);prepared++;
  }
 }
 const solver=[];
 for(const h of [12n,22n,29n,36n,50n,62n]){
  const a=8n*(1n<<h)-6n-h,d=1n;
  const opts={cap:120000,maxWord:130};
  const old=resetPred(a,d,opts), withGate=resetPred(a,d,{...opts,rejectAuthentic:rejection});
  if(h===12n){A(old.complete&&withGate.complete);A.deepEqual([old.visited,withGate.visited,withGate.authenticPruned],[2394,2323,19]);}
  if(old.complete&&withGate.complete){
   A([...withGate.pred.keys()].every(k=>old.pred.has(k)));
   for(const v of withGate.pred.values())A.equal(rejection(v.a,v.d),null);
  }
  solver.push({h:Number(h),before:old.visited,after:withGate.visited,pruned:withGate.authenticPruned});
 }
 console.log(JSON.stringify({scanned:n,passed,extra,auth,prepared,repeatedRayReplay:96,solver}));
}
if(require.main===module)audit();
module.exports={rejection,replay,exactParents,forcedChain};
