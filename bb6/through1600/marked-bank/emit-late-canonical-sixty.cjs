"use strict";
const A=require("node:assert/strict"),path=require("node:path");
const {step}=require(path.resolve(process.argv[2],"h452-frontier-big.cjs"));
const modes=["mAR","mBR","mCL",null,"mEL","mFL"];
const M=["O",241n];
const parts=[
 [18,(a,b,p)=>[[["O",2n],["W",2n*a+8n],["Z",1n],["W",2n*b+4n],["O",1n],["W",1n],["O",2n]],[["W",2n*p+27n],M]]],
 [10,(a,b,p)=>[[["O",2n],["W",2n*b+3n],["O",1n],["W",1n],["O",2n]],[["W",2n*a+7n],["O",2n],["W",2n*p+18n],M]]],
 [29,(a,b,p)=>[[["O",2n],["W",2n*b+2n],["Z",1n],["W",1n]],[["W",2n*a+3n],["O",2n],["W",2n*p+2n],M]]],
];
console.log("import CanonicalRenewal\nnamespace BB6.H452\nset_option maxHeartbeats 1500000");
for(const [[n,init],j] of parts.map((p,j)=>[p,j])){
 const run=(a,b,p)=>{
  const [l,r]=init(a,b,p);let s={q:1,l,r},out=[s];
  for(let i=0;i<n;i++){s=step(s);A(s);out.push(s);}
  return out;
 };
 const base=run(0n,0n,0n), x=run(1n,0n,0n), y=run(0n,1n,0n),z=run(0n,0n,1n),probe=run(37n,59n,73n);
 const tape=(d,a,b,p,t,right)=>{
  A([a,b,p,t].every(r=>r.length===d.length));
  if(right)for(const r of [d,a,b,p,t])A.deepEqual(r.at(-1),M);
  return d.slice(0,right?-1:undefined).map(([k,w],i)=>{
   A([a,b,p,t].every(r=>r[i][0]===k));
   const parts=[a,b,p].map(r=>r[i][1]-w);
   A(w>0n&&parts.every(v=>v>=0n));
   A.equal(t[i][1],w+parts[0]*37n+parts[1]*59n+parts[2]*73n);
   const v=parts.flatMap((f,j)=>f===0n?[]:[f===1n?"abp"[j]:`${f}*${"abp"[j]}`]);
   if(w>1n||!v.length)v.push(String(w-1n));
   return `(.${k},${v.join("+")})::`;
  }).join("")+(right?"R":"[]");
 };
 const cfg=base.map((s,i)=>{
  const a=x[i], b=y[i],p=z[i],t=probe[i];
  A([a,b,p,t].every(x=>x.q===s.q));
  return `⟨.${modes[s.q]},${tape(s.l,a.l,b.l,p.l,t.l,false)},${tape(s.r,a.r,b.r,p.r,t.r,true)}⟩`;
 });
 const tag="h452LateCanonicalSixtyLit"+j;
 console.log(`theorem ${tag} {n : Nat} (a b p : Nat) (R : List (TokR × Nat))
    (H0 : MacroAt n ${cfg[0]}) : MacroAt (n+${n}) ${cfg.at(-1)} := by`);
 for(let i=1;i<=n;i++)console.log(
  `  have H${i} : MacroAt (n+${i}) ${cfg[i]} := .next H${i-1} (by core_step)`);
 console.log(`  exact H${n}\n#print axioms ${tag}`);
}
console.log("end BB6.H452");
