"use strict";
// Model evidence for a sufficient guard, not a Lean theorem.
// Literal steps are forced so optimizer dispatches cannot create false splits.
const A=require("node:assert/strict"),path=require("node:path"),fs=require("node:fs");
const {step}=require(path.resolve(process.argv[2],"h452-frontier-big.cjs"));
const W=x=>["W",x],O=x=>["O",x],Z=x=>["Z",x];
const eq=(a,b)=>a.length===b.length&&a.every(([k,w],i)=>b[i][0]===k&&b[i][1]===w);
const raw=JSON.parse(fs.readFileSync(process.argv[3],"utf8")).map(s=>({l:s.l.map(([k,w])=>[k,BigInt(w)])}));
const [L,M]=raw.map(s=>s.l.slice(5,17));
function probe(u,x,y,z,N=L,B=M){
 const r=[Z(1n),W(x),O(2n),W(y),O(2n),W(z)];
 let s=[{q:5,l:[O(3n),W(1n),O(2n),W(1n),Z(1n),...N],r},
        {q:5,l:[O(3n),W(u),O(2n),W(1n),Z(1n),...B],r}];
 let i=0;
 for(;i<750;i++){
  if(s.some(v=>!v)||s[0].q!==s[1].q||!eq(s[0].r,s[1].r))break;
  s=s.map(step);
 }
 const suffix=[O(2n),W(x-3n),O(2n),W(y-8n),O(2n),W(z+32n)];
 const exactOutput=s.every(Boolean)&&s[0].q===4&&s[1].q===4&&
   eq(s[0].l,[O(2n),W(1n),Z(1n),...N])&&eq(s[1].l,[O(2n),W(1n),Z(1n),...B])&&
   eq(s[0].r,[W(2n),...suffix])&&eq(s[1].r,[W(u+1n),...suffix]);
 return {steps:i,exactOutput,transfersU:s[1]?.r[0]?.[1]===u+1n,
  narrowW2:s[0]?.r[0]?.[1]===2n,sameRightSuffix:s.every(Boolean)&&eq(s[0].r.slice(1),s[1].r.slice(1)),
  bothE:s[0]?.q===4&&s[1]?.q===4};
}
let n=0;
for(const u of [3n,11n,1000000001n])for(let x=5n;x<=35n;x+=2n)for(let y=10n;y<=50n;y+=2n)for(const z of [2n,4n,10n,46n]){
 const d=probe(u,x,y,z);
 A.deepEqual(d,{steps:578,exactOutput:true,transfersU:true,narrowW2:true,sameRightSuffix:true,bothE:true});
 n++;
}
const controls=[];
for(const [x,y] of [[3n,10n],[5n,8n],[5n,6n],[5n,4n],[5n,2n]])
 controls.push({x:Number(x),y:Number(y),...probe(11n,x,y,46n)});
let boundaryContexts=0;
for(const a of [[],[W(8n)],[O(3n),W(5n)],[W(2n),O(2n),W(2n)]])
for(const b of [[],[W(6n)],[O(2n),W(7n)],[W(22n),O(2n),W(2n)]])
for(const [x,y,z] of [[5n,10n,2n],[9n,18n,4n],[41n,32n,42n]]){
 const d=probe(23n,x,y,z,a,b);
 A.deepEqual(d,{steps:578,exactOutput:true,transfersU:true,narrowW2:true,sameRightSuffix:true,bothE:true});
 boundaryContexts++;
}
console.log(JSON.stringify({modelOnly:true,payingGrid:n,boundaryContexts,guard:"x odd >= 5, y even >= 10, z even >= 2, U odd >= 3",controls}));
