"use strict";
const A=require("node:assert/strict"),path=require("node:path");
const {step}=require(path.resolve(process.argv[2],"h452-frontier-big.cjs"));
const modes=["mAR","mBR","mCL",null,"mEL","mFL"];
const run=(a,p,q)=>{
 let s={q:1,l:[["O",2n],["W",2n*a+3n],["O",2n],["W",1n],["O",141n]],
 r:[["W",2n*p+3n],["O",2n],["W",2n*q+2n],["O",241n]]};
 let out=[s];
 for(let i=0;i<14;i++){s=step(s);A(s);out.push(s);}
 return out;
};
const base=run(0n,0n,0n), x=run(1n,0n,0n),y=run(0n,1n,0n),z=run(0n,0n,1n),probe=run(27n,43n,71n);
function cut(d,a,p,q,t,tag){
 const end=["O",tag==="L"?141n:241n];
 A([a,p,q,t].every(r=>r.length===d.length));
 for(const r of [d,a,p,q,t])A.deepEqual(r.at(-1),end);
 return d.slice(0,-1).map(([k,w],i)=>{
  A([a,p,q,t].every(r=>r[i][0]===k));
  const parts=[a,p,q].map(r=>r[i][1]-w);
  A(w>0n&&parts.every(v=>v>=0n));
  A.equal(t[i][1],w+parts[0]*27n+parts[1]*43n+parts[2]*71n);
  const c=parts.flatMap((v,j)=>v===0n?[]:[v===1n?"apq"[j]:`${v}*${"apq"[j]}`]);
  if(w>1n||!c.length)c.push(String(w-1n));
  return `(.${k},${c.join("+")})::`;
 }).join("")+tag;
}
const configs=base.map((t,i)=>{
 const a=x[i], p=y[i], q=z[i],r=probe[i];A([a,p,q,r].every(x=>x.q===t.q));
 return `⟨.${modes[t.q]},${cut(t.l,a.l,p.l,q.l,r.l,"L")},${cut(t.r,a.r,p.r,q.r,r.r,"R")}⟩`;
});
console.log(`import CanonicalRenewal
namespace BB6.H452
set_option maxHeartbeats 1500000
theorem h452LateTripleAlignmentLiteral {n : Nat} (a p q : Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat)) (H0 : MacroAt n ${configs[0]}) :
    MacroAt (n+14) ${configs.at(-1)} := by`);
for(let i=1;i<=14;i++)console.log(
 `  have H${i} : MacroAt (n+${i}) ${configs[i]} := .next H${i-1} (by core_step)`);
console.log("  exact H14\n#print axioms h452LateTripleAlignmentLiteral\nend BB6.H452");
