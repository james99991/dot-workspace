"use strict";
// Exact inverse ancestry from one specified target, keeping Middle
// predecessors as bounded affine integer progressions. Model-level
// search; returning incomplete does not exclude any target.
const A=require("node:assert/strict");
const {fullStep,checkRoute,outputs,clip,high,far,forcedFarTower}=require("./f321-backward-reset.cjs");
const {phaseTwoPieces}=require("./f321-phase-two-pieces.cjs");
const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
function atD(s,d){
 const v=d-s.d;
 if(v<0n)return null;
 if(s.dd===0n){
  if(v!==0n)return null;
  A(s.len===0n||s.da===0n);
  return s.a;
 }
 if(v%s.dd!==0n||v/s.dd>s.len)return null;
 return s.a+s.da*(v/s.dd);
}
function low(a,d){
 if(d<1n)return false;
 if(d%3n===1n?(a%2n!==0n||d%2n!==1n):d%3n!==2n||a%2n!==d%2n)return false;
 if(a%2n===1n&&d%4n!==1n)return false;
 if(d===1n&&a%8n!==6n&&a%24n!==8n)return false;
 if(d%2n===0n&&(a+2n)%4n!==0n)return false;
 return true;
}
function exactEven(a,d){
 if(d%2n!==0n)return true;
 let U=a+2n,k=0n;
 while(U%4n===0n){U/=4n;k++;}
 return k>0n&&U>=3n&&U%2n===1n&&
   (d<=2n||(a+d)%4n===(U-1n+6n*k)%4n);
}
function narrow(s){
 // Treat tiny d separately: whether d is exactly 1 is not periodic.
 if(s.len===0n){
  if(s.a===1n&&s.d===1n)return [s];
  return low(s.a,s.d)&&exactEven(s.a,s.d)?[s]:[];
 }
 const result=[];
 if(s.d<=2n){
  A(s.dd>0n);
  const c=(2n-s.d)/s.dd+1n;
  for(let i=0n;i<c&&i<=s.len;i++){
   // Force singleton even if the remaining progression is longer.
   const a=s.a+s.da*i,d=s.d+s.dd*i;
   result.push(...narrow({...s,a,d,da:0n,dd:0n,len:0n}));
  }
  if(c>s.len)return result;
  s=clip(s,c,1n);
  if(s.len===0n)return result.concat(narrow(s));
 }
 const m=24n/gcd(gcd(24n,s.da%24n),s.dd%24n);
 const good=[];
 for(let i=0n;i<m&&i<=s.len;i++)if(low(s.a+s.da*i,s.d+s.dd*i))good.push(i);
 if(BigInt(good.length)===(m<s.len+1n?m:s.len+1n))return result.concat(s);
 for(const i of good){
  const t=clip(s,i,m);
  if(t.len!==0n||exactEven(t.a,t.d))result.push(t);
 }
 return result;
}
function rootAncestry(a,d,{cap=1000000,prune=true,jump=true,phaseTwo=false}={}){
 const init={a,d,da:0n,dd:0n,len:0n,word:"",lastR:""};
 const q=[init],seen=new Set();
 let expanded=0,popped=0,frontier=1,exactResets=0,farJumps=0,phaseTwoConnectors=0;
 const push=t=>q.push(t);
 while(q.length&&popped<cap){
  let S=q.pop();popped++;
  // d=0 has no authentic predecessor. Strip it even in the control search.
  if(S.d===0n){
   if(S.dd===0n||S.len===0n)continue;
   S=clip(S,1n,1n);
  }
  const split=prune?narrow(S):[S];
  for(const s of split){
   const key=s.a+","+s.d+","+(s.len===0n?"0,0":s.da+","+s.dd)+","+s.len;
   if(seen.has(key))continue;
   seen.add(key);expanded++;
   if(atD(s,1n)===1n){
    A.deepEqual(checkRoute(1n,1n,s.word),[a,d]);
    return {root:true,complete:true,popped,expanded,pending:q.length,frontier,exactResets,farJumps,phaseTwoConnectors,word:s.word};
   }
   if(phaseTwo&&s.d===2n&&s.len===0n){
    for(const t of phaseTwoPieces(s.a,s.word,true,true))push(t);
    phaseTwoConnectors++;
    frontier=Math.max(frontier,q.length);
    continue;
   }
   for(const p of [1n,2n]){
    const a=atD(s,p);
    if(a===null)continue;
    for(const r of outputs(a,p)){
     push({...r,lastR:"",word:r.lastR+s.word});
     exactResets++;
    }
   }
   const t=jump?forcedFarTower(s):null;
   if(t){push(t);farJumps++;}
   else{
    for(const t of high(s))push(t);
    for(const t of far(s))if(t.d>0n)push(t);
   }
   frontier=Math.max(frontier,q.length);
  }
 }
 return {root:q.length?null:false,complete:q.length===0,popped,expanded,pending:q.length,frontier,exactResets,farJumps,phaseTwoConnectors};
}
function selfTest(){
 const bound=240n,F=new Set();
 let a=1n,d=1n;
 while(a+d<=bound){F.add(a+","+d);const r=fullStep(a,d);if(!r)break;[a,d]=r;}
 let cases=0,old=0,now=0;
 for(let a=0n;a<=bound;a++)for(let d=1n;a+d<=bound;d++){
  const baseline=rootAncestry(a,d,{prune:false,jump:false});
  const proof=rootAncestry(a,d);
  A(baseline.complete&&proof.complete);
  A.equal(baseline.root,F.has(a+","+d));
  A.equal(proof.root,baseline.root);
  cases++;old+=baseline.popped;now+=proof.popped;
 }
 console.log(JSON.stringify({exhaustiveSmallQueries:cases,authenticPoints:F.size,
  withoutPruningNodes:old,withPruningNodes:now}));
}
const rows=[[1,3,1,21,42],[1,7,2,174,384],[2,2,1,70,110],[3,1,1,71,110],[3,9,2,20892,32256]];
function prepared(row,j=0n){
 const [m,r,d,h,g]=row.map(BigInt),k=h+g*j,X=(d+3n)*2n**k,P=2n**r,Q=4n**m,N=2n*P*(Q-1n)+1n;
 const V=(2n*P-1n)*(X+6n*m)-r;
 A.equal(V%N,0n);
 const a=V/N+X-d-k-5n;
 let p=a,q=d;
 for(const [z,f] of [["H",k],["F",m],["H",r]])for(let i=0n;i<f;i++){
  const x=fullStep(p,q);A(x&&x[2]===z);[p,q]=x;
 }
 A.equal(p,q+1n);A.equal(fullStep(p,q),null);
 return {a,d,h:k,gate:q};
}
if(require.main===module){
 selfTest();
 let rayMax=0;
 for(const i of [...Array.from({length:129},(_,i)=>BigInt(i)),2n**128n,2n**256n]){
  const r=rootAncestry(11928n+32768n*i,1n,{cap:100});
  A(r.complete&&r.root===false);
  rayMax=Math.max(rayMax,r.popped);
 }
 console.log(JSON.stringify({phaseOneResidueRay:11928,modulus:32768,rayQueries:131,rayMaxNodes:rayMax}));
 for(const row of rows)for(const j of [0n,1n,2n,3n]){
  const t=prepared(row,j);
  if(t.h>800n)continue;
  const r=rootAncestry(t.a,t.d,{cap:150000});
  console.log(JSON.stringify({row,j:Number(j),h:Number(t.h),digits:String(t.a).length,...r}));
 }
}
module.exports={rootAncestry,prepared,narrow};
